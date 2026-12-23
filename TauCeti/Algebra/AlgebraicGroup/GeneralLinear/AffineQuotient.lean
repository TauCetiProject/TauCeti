/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.StableIdeal
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GeometricReductivity
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-!
# The affine quotient by the general linear group in any characteristic

Let `k` be an infinite field and let `GL_n` act on an affine scheme `X = Spec A` over `k`. So `A` is
a commutative comodule algebra over the coordinate ring of `GL_n`, and the coinvariants are the
functions on the affine quotient `X // GL_n`. This file proves that `X → X // GL_n` is surjective,
on prime ideals and, for a finitely generated `A`, on points with values in an algebraically closed
field.

In characteristic zero `GL_n` is linearly reductive, and the result is a case of
`TauCeti.ComoduleAlgebra.comap_surjective_coinvariants`. In positive characteristic `GL_n` is not
linearly reductive for `2 ≤ n`, and `TauCeti.GeneralLinearGroup.comap_map_le_radical` replaces the
Reynolds operator. No finite generation of the coinvariants is necessary.

## Main results

* `TauCeti.GeneralLinear.mem_coinvariants_iff_forall_rationalPointAct`: the coinvariants are the
  elements that the group `GL_n(k)` fixes.
* `TauCeti.GeneralLinear.comap_map_coinvariants_le_radical`: the contraction of the extension of an
  ideal of the coinvariants is contained in the radical of the ideal.
* `TauCeti.GeneralLinear.comap_surjective_coinvariants`: the quotient map is surjective.
* `TauCeti.GeneralLinear.surjective_comp_val_coinvariants`: the quotient map is surjective on
  algebraically closed points.

## References

* W. J. Haboush, *Reductive groups are geometrically reductive*, Annals of Mathematics 102 (1975).
* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. 26 (1977), Theorem 3.
-/

public section

open WithConv Matrix MvPolynomial TauCeti.ComoduleAlgebra
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u w

variable {k : Type u} [Field k] {n : ℕ} {A : Type w} [CommRing A] [Algebra k A]

/-- The value of a tensor at the points of `GL_n(k)` is a polynomial in the matrix entries, up to a
power of the determinant. -/
private theorem exists_eval_eq_det_pow_mul_lift (z : A ⊗[k] coordinateHopfAlgebra k n) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin n × Fin n) A), ∀ g : GL (Fin n) k,
      eval (fun i ↦ algebraMap k A (g.val i.1 i.2)) P = algebraMap k A (g.val.det ^ d) *
        Algebra.TensorProduct.lift (AlgHom.id k A)
          ((Algebra.ofId k A).comp (generalLinearToPoint n g).ofConv) (fun _ _ ↦ .all _ _) z := by
  have hdet (g : GL (Fin n) k) (d : ℕ) : eval (fun i ↦ algebraMap k A (g.val i.1 i.2))
      ((mvPolynomialX (Fin n) (Fin n) A).det ^ d) = algebraMap k A (g.val.det ^ d) := by
    have h : (of fun i j ↦ algebraMap k A (g.val i j)) = g.val.map (algebraMap k A) := by
      ext i j
      rw [of_apply, Matrix.map_apply]
    rw [map_pow, eval_det_mvPolynomialX, h, map_pow, RingHom.map_det, RingHom.mapMatrix_apply]
  induction z with
  | tmul a h =>
    obtain ⟨d, (P : MvPolynomial (Fin n × Fin n) k), hP⟩ :=
      exists_mul_det_genericMatrix_pow_eq k n h
    refine ⟨d, C a * MvPolynomial.map (algebraMap k A) P, fun g ↦ ?_⟩
    have hg := congr((generalLinearToPoint (R := k) n g).ofConv $hP)
    rw [map_mul, map_pow, generalLinearToPoint_det, generalLinearToPoint_coordinateRingMap] at hg
    have hmap : eval (fun i ↦ algebraMap k A (g.val i.1 i.2))
        (MvPolynomial.map (algebraMap k A) P) =
          algebraMap k A (aeval (fun ij : Fin n × Fin n ↦ g.val ij.1 ij.2) P) := by
      rw [eval_map, ← aeval_def]
      exact aeval_algebraMap_apply A _ P
    rw [map_mul, eval_C, hmap, ← hg, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      AlgHom.comp_apply, Algebra.ofId_apply, map_mul]
    ring
  | add x y hx hy =>
    obtain ⟨d, P, hP⟩ := hx
    obtain ⟨e, Q, hQ⟩ := hy
    refine ⟨d + e, (mvPolynomialX (Fin n) (Fin n) A).det ^ e * P
      + (mvPolynomialX (Fin n) (Fin n) A).det ^ d * Q,
      fun g ↦ ?_⟩
    rw [map_add, map_mul, map_mul, hdet, hdet, hP, hQ, map_add, pow_add, map_mul]
    ring

variable [ComoduleAlgebra k (coordinateHopfAlgebra k n) A]

/-- Over an infinite field, an element of a comodule algebra over the coordinate ring of `GL_n` is a
coinvariant if and only if each matrix in `GL_n(k)` fixes it. -/
theorem mem_coinvariants_iff_forall_rationalPointAct [Infinite k] {a : A} :
    a ∈ coinvariants k (coordinateHopfAlgebra k n) A ↔ ∀ g : GL (Fin n) k,
      rationalPointAct k (coordinateHopfAlgebra k n) A (generalLinearToPoint n g) a = a := by
  refine ⟨fun h g ↦ rationalPointAct_apply_of_mem_coinvariants h _, fun h ↦ ?_⟩
  rw [mem_coinvariants, ← sub_eq_zero, ← (TensorProduct.comm k A _).map_eq_zero_iff]
  refine tensor_eq_zero_of_forall_rTensor_eq_zero
    (fun g : GL (Fin n) k ↦ (generalLinearToPoint (R := k) n g).ofConv.toLinearMap)
    (fun x hx ↦ eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ (hx g).trans (map_zero _).symm)
    _ fun g ↦ (TensorProduct.lid k A).injective ?_
  have hz (z : A ⊗[k] coordinateHopfAlgebra k n) :
      TensorProduct.lid k A ((generalLinearToPoint (R := k) n g).ofConv.toLinearMap.rTensor A
        (TensorProduct.comm k A _ z)) = Algebra.TensorProduct.lift (AlgHom.id k A)
          ((Algebra.ofId k A).comp (generalLinearToPoint n g).ofConv) (fun _ _ ↦ .all _ _) z := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => simp [Algebra.smul_def, mul_comm]
  rw [hz, map_sub, ← rationalPointAct_apply, h g]
  simp

/-- **Extended ideals and invariants of `GL_n`.** Let `k` be an infinite field of any characteristic
and let `I` be an ideal of the coinvariants of a commutative comodule algebra `A` over the
coordinate ring of `GL_n`. If a coinvariant lies in the ideal of `A` that `I` generates, then a
power of it lies in `I`. -/
theorem comap_map_coinvariants_le_radical [Infinite k]
    (I : Ideal (coinvariants k (coordinateHopfAlgebra k n) A)) :
    (I.map (algebraMap (coinvariants k (coordinateHopfAlgebra k n) A) A)).comap
      (algebraMap (coinvariants k (coordinateHopfAlgebra k n) A) A) ≤ I.radical := by
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain hp' | rfl := CharP.char_is_prime_or_zero k p
  · have : Fact p.Prime := ⟨hp'⟩
    let ρ : GL (Fin n) k →* (A →ₐ[k] A) :=
      (rationalPointAct k (coordinateHopfAlgebra k n) A).comp (pointsMulEquiv n).symm.toMonoidHom
    let : MulSemiringAction (GL (Fin n) k) A :=
      { smul g a := ρ g a
        one_smul a := by exact DFunLike.congr_fun (map_one ρ) a
        mul_smul g h a := by exact DFunLike.congr_fun (map_mul ρ g h) a
        smul_zero g := map_zero (ρ g)
        smul_add g := map_add (ρ g)
        smul_one g := map_one (ρ g)
        smul_mul g := map_mul (ρ g) }
    have hsmul (g : GL (Fin n) k) (a : A) : g • a =
        rationalPointAct k (coordinateHopfAlgebra k n) A (generalLinearToPoint n g) a := by
      -- The action is defined by `ρ`.
      change ρ g a = _
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pointsMulEquiv_symm_apply]
    have : SMulCommClass (GL (Fin n) k) k A := ⟨fun g c a ↦ by simp only [hsmul, map_smul]⟩
    have hS : coinvariants k (coordinateHopfAlgebra k n) A =
        FixedPoints.subalgebra k A (GL (Fin n) k) := by
      ext a
      exact mem_coinvariants_iff_forall_rationalPointAct.trans
        ⟨fun h g ↦ (hsmul g a).trans (h g), fun h g ↦ (hsmul g a).symm.trans (h g)⟩
    have key (S : Subalgebra k A) (hS : S = FixedPoints.subalgebra k A (GL (Fin n) k))
        (I : Ideal S) : (I.map (algebraMap S A)).comap (algebraMap S A) ≤ I.radical := by
      subst hS
      refine TauCeti.GeneralLinearGroup.comap_map_le_radical p (fun a ↦ ?_) I
      simp only [hsmul, rationalPointAct_apply]
      exact exists_eval_eq_det_pow_mul_lift _
    exact key _ hS I
  · have := CharP.charP_to_charZero k
    exact (comap_map_coinvariants ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k n)) I).le.trans I.le_radical

/-- **The affine quotient by `GL_n` is surjective**, over an infinite field of any characteristic:
each prime of the coinvariants is the contraction of a prime of `A`. -/
theorem comap_surjective_coinvariants [Infinite k] :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap (coinvariants k (coordinateHopfAlgebra k n) A) A)) := fun P ↦
  (PrimeSpectrum.mem_range_comap_iff _).2 <| le_antisymm
    ((comap_map_coinvariants_le_radical _).trans P.isPrime.radical.le) Ideal.le_comap_map

/-- **The affine quotient by `GL_n` is surjective on algebraically closed points**, over an infinite
field `k` of any characteristic. If `A` is finitely generated, then each point of the coinvariants
with values in an algebraically closed field over `k` extends to a point of `A`. -/
theorem surjective_comp_val_coinvariants [Infinite k] [Algebra.FiniteType k A] {K : Type*}
    [Field K] [IsAlgClosed K] [Algebra k K] :
    Function.Surjective fun ψ : A →ₐ[k] K ↦
      ψ.comp (coinvariants k (coordinateHopfAlgebra k n) A).val :=
  Subalgebra.surjective_comp_val_of_comap_surjective _ comap_surjective_coinvariants

end TauCeti.GeneralLinear
