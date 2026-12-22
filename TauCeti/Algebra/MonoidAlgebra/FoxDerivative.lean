/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup

/-!
# Fox derivatives and the augmentation ideal of a free group algebra

Let `F = F(ι)` be the free group on a type `ι` and `R` a commutative ring. For a generator `t`,
the **Fox derivative** `∂/∂t : R[F] → R[F]` is the `R`-linear map determined by the product rule
`∂(x y) = (∂x) ε(y) + x ∂y`, where `ε` is the augmentation, and the values
`∂(s)/∂t = δ_{st}` on the generators (`TauCeti.MonoidAlgebra.foxDerivative`). On group
elements it is the one-cocycle of the left regular action of `F` on `R[F]` with value `1` on `t`
and `0` on the other generators, that is the free cocycle `Representation.foxMap` of that
representation.

The Fox derivatives detect the coefficients of a combination of the elements `s - 1`:
`∂(∑ₛ cₛ (s - 1))/∂t = c_t`. So these elements are linearly independent over `R[F]`; since they
generate the augmentation ideal `I_F`, they form a basis of it. Thus `I_F` is a free `R[F]`-module
on the generators, and `0 → R[F]^{(ι)} → R[F] → R → 0` is a free resolution of the trivial module
of length one.

## Main definitions

* `TauCeti.MonoidAlgebra.foxDerivative`: the Fox derivative `∂/∂t` on `R[F(ι)]`.
* `TauCeti.MonoidAlgebra.basisKerAugmentationFreeGroup`: the basis `(s - 1)_{s ∈ ι}` of the
  augmentation ideal of `R[F(ι)]`.

## Main statements

* `TauCeti.MonoidAlgebra.foxDerivative_mul`: the product rule `∂(x y) = (∂x) ε(y) + x ∂y`.
* `TauCeti.MonoidAlgebra.foxDerivative_single_of`: `∂(s)/∂t = δ_{st}` on the generators.
* `TauCeti.MonoidAlgebra.eq_foxDerivative`: these two properties characterise `∂/∂t` among
  `R`-linear maps.
* `TauCeti.MonoidAlgebra.sum_foxDerivative_mul_sub_one`: the fundamental formula
  `∑ₛ (∂x/∂s) (s - 1) = x - ε(x)` for finitely many generators.
* `TauCeti.MonoidAlgebra.linearIndependent_single_of_sub_one`: the elements `s - 1` are linearly
  independent over `R[F(ι)]`.
* `TauCeti.MonoidAlgebra.basisKerAugmentationFreeGroup_repr_apply`: the coordinates of an element
  of the augmentation ideal in the basis `(s - 1)ₛ` are its Fox derivatives.

## References

* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Annals of
  Mathematics 57 (1953), 547–560.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter IV, §2, Exercise 3, and Chapter VIII, §6.
-/

public section

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

universe u

variable (R : Type u) [CommRing R] {ι : Type u}

/-- The left regular representation of `F(ι)` on `R[F(ι)]`, by left multiplication. -/
private noncomputable abbrev leftMulRep :
    Representation R (FreeGroup ι) (MonoidAlgebra R (FreeGroup ι)) :=
  (Algebra.lmul R (MonoidAlgebra R (FreeGroup ι))).toMonoidHom.comp (of R (FreeGroup ι))

private theorem leftMulRep_apply (w : FreeGroup ι) (y : MonoidAlgebra R (FreeGroup ι)) :
    leftMulRep R w y = single w 1 * y := by
  simp [leftMulRep]

/-- The **Fox derivative** `∂/∂t` on the group algebra of the free group `F(ι)`, with respect to
the generator `t`. It is the `R`-linear map sending a group element `w` to the value at `w` of the
one-cocycle of the left regular action that is `1` on `t` and `0` on the other generators; it is
characterised by the product rule `TauCeti.MonoidAlgebra.foxDerivative_mul` and its values
`TauCeti.MonoidAlgebra.foxDerivative_single_of` on the generators
(`TauCeti.MonoidAlgebra.eq_foxDerivative`). -/
noncomputable def foxDerivative (t : ι) :
    MonoidAlgebra R (FreeGroup ι) →ₗ[R] MonoidAlgebra R (FreeGroup ι) :=
  Finsupp.linearCombination R
      (fun w ↦ Representation.foxMap (leftMulRep R) w (Finsupp.single t 1)) ∘ₗ
    (coeffLinearEquiv R).toLinearMap

variable {R}

private theorem foxDerivative_single (t : ι) (w : FreeGroup ι) (r : R) :
    foxDerivative R t (single w r) =
      r • Representation.foxMap (leftMulRep R) w (Finsupp.single t 1) := by
  simp [foxDerivative]

/-- The Fox derivative of a generator: `∂(s)/∂t` is `1` if `s = t` and `0` otherwise. -/
theorem foxDerivative_single_of (t s : ι) :
    foxDerivative R t (single (FreeGroup.of s) 1) = Finsupp.single t 1 s := by
  rw [foxDerivative_single, Representation.foxMap_of, one_smul]

/-- The Fox derivative of a generator with respect to itself is `1`. -/
@[simp]
theorem foxDerivative_single_of_self (t : ι) :
    foxDerivative R t (single (FreeGroup.of t) 1) = 1 := by
  rw [foxDerivative_single_of, Finsupp.single_eq_same]

/-- The Fox derivative of a generator with respect to another generator vanishes. -/
theorem foxDerivative_single_of_of_ne {t s : ι} (h : s ≠ t) :
    foxDerivative R t (single (FreeGroup.of s) 1) = 0 := by
  rw [foxDerivative_single_of, Finsupp.single_eq_of_ne h]

/-- The Fox derivative of `1` vanishes. -/
@[simp]
theorem foxDerivative_one (t : ι) : foxDerivative R t 1 = 0 := by
  rw [one_def, foxDerivative_single, Representation.foxMap_one, LinearMap.zero_apply, smul_zero]

/-- **The product rule for Fox derivatives**, `∂(x y) = (∂x) ε(y) + x ∂y`, where `ε` is the
augmentation. -/
theorem foxDerivative_mul (t : ι) (x y : MonoidAlgebra R (FreeGroup ι)) :
    foxDerivative R t (x * y) =
      augmentation R (FreeGroup ι) y • foxDerivative R t x + x * foxDerivative R t y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', smul_add]; abel
  | single v a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_smul]; abel
    | single w b =>
      have h : single v a = a • single v (1 : R) := by rw [smul_single', mul_one]
      rw [single_mul_single, foxDerivative_single, Representation.foxMap_mul, leftMulRep_apply,
        foxDerivative_single, foxDerivative_single, augmentation_single, h, smul_mul_smul_comm]
      module

/-- **The Fox derivative is characterised by the product rule and its values on the
generators**: an `R`-linear map `D` on `R[F(ι)]` with `D(x y) = (D x) ε(y) + x D y` and
`D(s) = δ_{st}` for the generators `s` is the Fox derivative `∂/∂t`. -/
theorem eq_foxDerivative {t : ι}
    (D : MonoidAlgebra R (FreeGroup ι) →ₗ[R] MonoidAlgebra R (FreeGroup ι))
    (hmul : ∀ x y, D (x * y) = augmentation R (FreeGroup ι) y • D x + x * D y)
    (hof : ∀ s, D (single (FreeGroup.of s) 1) = Finsupp.single t 1 s) :
    D = foxDerivative R t := by
  -- On group elements, both maps are one-cocycles for the left regular action; they agree on the
  -- generators, hence everywhere.
  have hcoc (D' : MonoidAlgebra R (FreeGroup ι) →ₗ[R] MonoidAlgebra R (FreeGroup ι))
      (hmul' : ∀ x y, D' (x * y) = augmentation R (FreeGroup ι) y • D' x + x * D' y) :
      (fun w ↦ D' (single w 1)) ∈ groupCohomology.cocycles₁ (Rep.of (leftMulRep R (ι := ι))) := by
    refine (groupCohomology.mem_cocycles₁_iff _).2 fun v w ↦ ?_
    rw [← mul_one (1 : R), ← single_mul_single, hmul', augmentation_single, one_smul, add_comm]
    simp
  have hfox := hcoc (foxDerivative R t) (foxDerivative_mul t)
  have key : (⟨_, hcoc D hmul⟩ : groupCohomology.cocycles₁ (Rep.of (leftMulRep R (ι := ι)))) =
      ⟨_, hfox⟩ :=
    groupCohomology.cocycles₁_ext_of_closure_eq_top (FreeGroup.closure_range_of ι) <| by
      rintro _ ⟨s, rfl⟩
      exact (hof s).trans (foxDerivative_single_of t s).symm
  refine lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simpa using congrFun (congrArg Subtype.val key) w

/-- The Fox derivative of `c (s - 1)` is `c` times `δ_{st}`. -/
theorem foxDerivative_mul_single_of_sub_one (t s : ι) (c : MonoidAlgebra R (FreeGroup ι)) :
    foxDerivative R t (c * (single (FreeGroup.of s) 1 - 1)) = c * Finsupp.single t 1 s := by
  rw [foxDerivative_mul, map_sub, augmentation_single, map_one, sub_self, zero_smul, zero_add,
    map_sub, foxDerivative_single_of, foxDerivative_one, sub_zero]

/-- **The inverse rule for Fox derivatives**, `∂(w⁻¹) = -w⁻¹ ∂w` for a group element `w`. -/
theorem foxDerivative_single_inv (t : ι) (w : FreeGroup ι) :
    foxDerivative R t (single w⁻¹ 1) = -(single w⁻¹ 1 * foxDerivative R t (single w 1)) := by
  have := foxDerivative_mul (R := R) t (single w⁻¹ 1) (single w 1)
  rw [single_mul_single, inv_mul_cancel, mul_one, ← one_def, foxDerivative_one,
    augmentation_single, one_smul] at this
  exact eq_neg_of_add_eq_zero_left this.symm

private theorem sum_foxDerivative_single_mul_sub_one [Fintype ι] (w : FreeGroup ι) :
    ∑ s, foxDerivative R s (single w 1) * (single (FreeGroup.of s) 1 - 1) = single w 1 - 1 := by
  induction w with
  | one => simp [← one_def]
  | of s =>
    classical
    simp [foxDerivative_single_of, Finsupp.single_apply]
  | inv_of s hs =>
    simp only [foxDerivative_single_inv, neg_mul, Finset.sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum, hs]
    rw [mul_sub, single_mul_single, inv_mul_cancel, mul_one, mul_one, ← one_def, neg_sub]
  | mul u v hu hv =>
    have h : single (u * v) (1 : R) = single u 1 * single v 1 := by rw [single_mul_single, mul_one]
    simp only [h, foxDerivative_mul, augmentation_single, one_smul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hu, hv]
    rw [mul_sub, mul_one]
    abel

/-- **The fundamental formula of Fox calculus**: for finitely many generators,
`∑ₛ (∂x/∂s) (s - 1) = x - ε(x)`, where `ε` is the augmentation. -/
theorem sum_foxDerivative_mul_sub_one [Fintype ι] (x : MonoidAlgebra R (FreeGroup ι)) :
    ∑ s, foxDerivative R s x * (single (FreeGroup.of s) 1 - 1) =
      x - algebraMap R _ (augmentation R (FreeGroup ι) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]; abel
  | single w r =>
    have h : single w r = r • single w (1 : R) := by rw [smul_single', mul_one]
    rw [augmentation_single, Algebra.algebraMap_eq_smul_one, h]
    simp only [map_smul, smul_mul_assoc, ← Finset.smul_sum,
      sum_foxDerivative_single_mul_sub_one, smul_sub]

/-- **The elements `s - 1` are linearly independent** in the group algebra of the free group on
the generators `s`: the Fox derivative `∂/∂t` recovers the coefficient of `t - 1`. -/
theorem linearIndependent_single_of_sub_one :
    LinearIndependent (MonoidAlgebra R (FreeGroup ι))
      fun s : ι ↦ single (FreeGroup.of s) (1 : R) - 1 := by
  refine linearIndependent_iff.2 fun c hc ↦ Finsupp.ext fun t ↦ ?_
  have := congrArg (foxDerivative R t) hc
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at this
  classical
  simpa [smul_eq_mul, foxDerivative_mul_single_of_sub_one, Finsupp.single_apply,
    Finsupp.sum_ite_self_eq] using this

variable (R ι)

/-- **The augmentation ideal of a free group algebra is free on the generators**: the elements
`s - 1`, for the generators `s` of `F(ι)`, form a basis of the kernel of the augmentation
`R[F(ι)] → R` as a left `R[F(ι)]`-module. -/
noncomputable def basisKerAugmentationFreeGroup :
    Module.Basis ι (MonoidAlgebra R (FreeGroup ι)) (RingHom.ker (augmentation R (FreeGroup ι))) :=
  (Module.Basis.span linearIndependent_single_of_sub_one).map <| .ofEq _ _ <| by
    rw [ker_augmentation_eq_span_of_closure_eq_top R (FreeGroup.closure_range_of ι),
      ← Set.range_comp, Ideal.submodule_span_eq, Function.comp_def]

/-- The basis vector of the augmentation ideal of `R[F(ι)]` at a generator `s` is `s - 1`. -/
@[simp]
theorem coe_basisKerAugmentationFreeGroup (s : ι) :
    (basisKerAugmentationFreeGroup R ι s : MonoidAlgebra R (FreeGroup ι)) =
      single (FreeGroup.of s) 1 - 1 := by
  simp [basisKerAugmentationFreeGroup]

/-- **The coordinates of an element of the augmentation ideal are its Fox derivatives**: an
element `x` of augmentation zero is `∑ₛ (∂x/∂s) (s - 1)`. -/
@[simp]
theorem basisKerAugmentationFreeGroup_repr_apply
    (x : RingHom.ker (augmentation R (FreeGroup ι))) (t : ι) :
    (basisKerAugmentationFreeGroup R ι).repr x t = foxDerivative R t x := by
  classical
  conv_rhs => rw [← (basisKerAugmentationFreeGroup R ι).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, map_sum]
  simp [Finsupp.single_apply, foxDerivative_mul_single_of_sub_one]

end TauCeti.MonoidAlgebra
