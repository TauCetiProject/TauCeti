/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation

/-!
# Rational points of `SLₙ` separate coordinate functions

Over an infinite field `k` an element of the coordinate Hopf algebra `O(SLₙ)` is determined by its
values at the points of `SLₙ(k)`. This is the Zariski density of `SLₙ(k)` in `SLₙ`. It follows from
the same statement for `GLₙ`, because `SLₙ` is a retract of `GLₙ` as a scheme: divide the first row
of an invertible matrix by the determinant.

## Main results

* `TauCeti.SpecialLinear.eq_of_forall_algHom_apply_eq`: over an infinite field, the rational points
  of `SLₙ` separate coordinate functions.
-/

public section

open WithConv

namespace TauCeti.SpecialLinear

/- The retraction of `GLₙ` to `SLₙ`, as a point of `SLₙ` with values in `O(GLₙ)` that restricts to
the generic point of `SLₙ`. -/
private theorem exists_map_eq_genericMatrix (R : Type*) [CommRing R] (n : ℕ) :
    ∃ s : Matrix.SpecialLinearGroup (Fin n) (GeneralLinear.coordinateHopfAlgebra R n),
      Matrix.SpecialLinearGroup.map (coordinateMap R n).hom.toAlgHom.toRingHom s =
        pointsMulEquiv (R := R) (A := coordinateHopfAlgebra R n) n
          (toConv (AlgHom.id R (coordinateHopfAlgebra R n))) := by
  obtain ⟨u, hu⟩ := GeneralLinear.isUnit_det_genericMatrix R n
  have hπ : (coordinateMap R n).hom (↑u⁻¹ : GeneralLinear.coordinateHopfAlgebra R n) = 1 := by
    have h1 : (coordinateMap R n).hom (u : GeneralLinear.coordinateHopfAlgebra R n) = 1 := by
      rw [hu, ← det_map_genericMatrix_coordinateMap R n, ← BialgHom.coe_toAlgHom,
        AlgHom.map_det, AlgHom.mapMatrix_apply]
    have h2 := congrArg (coordinateMap R n).hom u.inv_mul
    rwa [map_mul, h1, mul_one, map_one] at h2
  rcases n with - | n
  · exact ⟨1, Subsingleton.elim _ _⟩
  -- Dividing the first row of the generic matrix by the determinant gives determinant one.
  let d : Fin (n + 1) → GeneralLinear.coordinateHopfAlgebra R (n + 1) := Fin.cons ↑u⁻¹ 1
  have hd (i) : (coordinateMap R (n + 1)).hom (d i) = 1 := by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rwa [show d 0 = ↑u⁻¹ from Fin.cons_zero _ _]
    · rw [show d i.succ = 1 from Fin.cons_succ _ _ _, map_one]
  have hdet : (Matrix.diagonal d * GeneralLinear.genericMatrix R (n + 1)).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ, ← hu]
    simp [d]
  refine ⟨.mk _ hdet, Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_⟩
  rw [coe_pointsMulEquiv_apply, ofConv_toConv, AlgHom.id_apply, Matrix.map_apply,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_mk,
    Matrix.map_apply, Matrix.diagonal_mul, map_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, BialgHom.coe_toAlgHom, hd, one_mul]

/-- **Rational points of `SLₙ` separate coordinate functions** over an infinite field: two elements
of `O(SLₙ)` with the same value at every point of `SLₙ(k)` are equal. -/
theorem eq_of_forall_algHom_apply_eq {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {x y : coordinateHopfAlgebra k n}
    (h : ∀ p : coordinateHopfAlgebra k n →ₐ[k] k, p x = p y) : x = y := by
  obtain ⟨s, hs⟩ := exists_map_eq_genericMatrix k n
  let ρ :=
    ((pointsMulEquiv (R := k) (A := GeneralLinear.coordinateHopfAlgebra k n) n).symm s).ofConv
  have hρ : (coordinateMap k n).hom.toAlgHom.comp ρ = AlgHom.id k _ := by
    have := mapValue_pointsMulEquiv_symm_apply k n (coordinateMap k n).hom.toAlgHom s
    rw [hs, MulEquiv.symm_apply_apply, AlgHom.mapValue_apply] at this
    exact toConv_injective this
  have hxy : ρ x = ρ y := GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq fun g ↦
    h ((GeneralLinear.generalLinearToPoint n g).ofConv.comp ρ)
  simpa using (DFunLike.congr_fun hρ x).symm.trans
    ((congrArg (coordinateMap k n).hom hxy).trans (DFunLike.congr_fun hρ y))
end TauCeti.SpecialLinear
