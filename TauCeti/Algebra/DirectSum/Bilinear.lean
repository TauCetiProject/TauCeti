/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Graded algebra structures from degree-indexed bilinear products

Cohomological products are often defined in a requested output degree
together with an equality witnessing its value. This construction takes
the unit and associativity identities in those same degrees and handles
the transports needed to build the direct sum ring and algebra.
-/

public noncomputable section

namespace TauCeti.DirectSum

open _root_.DirectSum
open scoped _root_.DirectSum

variable {ι : Type*} [AddMonoid ι] {R : Type*} [CommRing R] {A : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  (mul : ∀ i j k, i + j = k → A i →ₗ[R] A j →ₗ[R] A k)
  (one : A 0)
  (hl : ∀ i (x : A i), mul 0 i i (zero_add _) one x = x)
  (hr : ∀ i (x : A i), mul i 0 i (add_zero _) x one = x)
  (ha : ∀ i j k (x : A i) (y : A j) (z : A k),
    mul (i + j) k (i + (j + k)) (add_assoc i j k) (mul i j (i + j) rfl x y) z =
      mul i (j + k) (i + (j + k)) rfl x (mul j k (j + k) rfl y z))

theorem mk_bilinear {i j k : ι} (h : i + j = k) (x : A i) (y : A j) :
    GradedMonoid.mk (A := A) (i + j) (mul i j _ rfl x y) =
      GradedMonoid.mk (A := A) k (mul i j k h x y) := by
  subst k
  rfl

/-- Make a graded ring from bilinear products with specified output degrees. -/
@[expose, instance_reducible] def gRingOfBilinear : GRing A :=
  gRingOfMul
    (fun i j ↦ LinearMap.toAddMonoidHom'.comp (mul i j _ rfl).toAddMonoidHom) one
    (fun {i} x ↦ (mk_bilinear mul (zero_add i) one x).trans
      (congrArg (GradedMonoid.mk (A := A) i) (hl i x)))
    (fun {i} x ↦ (mk_bilinear mul (add_zero i) x one).trans
      (congrArg (GradedMonoid.mk (A := A) i) (hr i x)))
    (fun {i j k} x y z ↦ (mk_bilinear mul (add_assoc i j k) (mul i j _ rfl x y) z).trans
      (congrArg (GradedMonoid.mk (A := A) _) (ha i j k x y z)))

theorem gRingOfBilinear_mul {i j : ι} (x : A i) (y : A j) :
    letI := gRingOfBilinear mul one hl hr ha
    GradedMonoid.GMul.mul (A := A) x y = mul i j (i + j) rfl x y := rfl

include hl in
theorem mk_bilinear_smul_one (r : R) {i : ι} (x : A i) :
    GradedMonoid.mk (A := A) (0 + i) (mul 0 i _ rfl (r • one) x) =
      GradedMonoid.mk (A := A) i (r • x) := by
  rw [mk_bilinear mul (zero_add i), map_smul, LinearMap.smul_apply, hl]

include hr in
theorem mk_bilinear_one_smul (r : R) {i : ι} (x : A i) :
    GradedMonoid.mk (A := A) (i + 0) (mul i 0 _ rfl x (r • one)) =
      GradedMonoid.mk (A := A) i (r • x) := by
  rw [mk_bilinear mul (add_zero i), map_smul, hr]

/-- The compatible graded algebra, with structure map given by the unit. -/
@[expose, instance_reducible] def gAlgebraOfBilinear :
    @GAlgebra ι R A _ _ _ _ (gRingOfBilinear mul one hl hr ha).toGSemiring :=
  letI := gRingOfBilinear mul one hl hr ha
  { toFun := (LinearMap.toSpanSingleton R _ one).toAddMonoidHom
    map_one := one_smul R one
    map_mul r s := by
      refine Eq.trans ?_ (mk_bilinear_smul_one mul one hl r (s • one)).symm
      exact congrArg (GradedMonoid.mk (A := A) 0) (mul_smul r s one)
    commutes r x := (mk_bilinear_smul_one mul one hl r x.2).trans
      (mk_bilinear_one_smul mul one hr r x.2).symm
    smul_def r x := (mk_bilinear_smul_one mul one hl r x.2).symm }

variable [DecidableEq ι]

/-- Multiply two homogeneous summands in any specified output degree. -/
theorem of_mul_of_bilinear {i j k : ι} (h : i + j = k) (x : A i) (y : A j) :
    letI := gRingOfBilinear mul one hl hr ha
    of A i x * of A j y = of A k (mul i j k h x y) := by
  let := gRingOfBilinear mul one hl hr ha
  exact (of_mul_of x y).trans (of_eq_of_gradedMonoid_eq (mk_bilinear mul h x y))

theorem algebraMap_gAlgebraOfBilinear (r : R) :
    letI := gRingOfBilinear mul one hl hr ha
    letI := gAlgebraOfBilinear mul one hl hr ha
    algebraMap R (⨁ i, A i) r = of A 0 (r • one) := rfl

end TauCeti.DirectSum
