/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Linarith

/-!
# Real and quaternionic structures on complex vector spaces

A real structure is a conjugate-linear map that squares to the identity.
A quaternionic structure is a conjugate-linear map that squares to the negative identity.
For a quaternionic structure, the determinant of its coordinate matrix times its conjugate
equals the determinant of the negative identity. This forces even dimension.
Conjugation of coordinates gives a real structure. Exchanging two conjugated coordinate blocks
and negating one gives a quaternionic structure.

## Main results

* `TauCeti.exists_conjLinear_sq_eq_neg_iff`: a quaternionic structure exists exactly in
  even dimension.
* `TauCeti.exists_conjLinear_sq_eq_self`: a real structure exists in every finite dimension.

## References

* Tau Ceti roadmap, Motives and Algebraic Cycles, §7.9, the determinant argument for
  torsion descent.
-/

public section

open Module

namespace TauCeti

/-- Apply complex conjugation separately to each coordinate. -/
private def coordinateConj {ι : Type*} : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) where
  toFun x i := starRingEnd ℂ (x i)
  map_add' x y := by
    funext i
    exact (starRingEnd ℂ).map_add (x i) (y i)
  map_smul' c x := by
    funext i
    exact (starRingEnd ℂ).map_mul c (x i)

/-- Applying coordinate conjugation twice recovers the original vector. -/
private theorem coordinateConj_sq {ι : Type*} (x : ι → ℂ) :
    coordinateConj (coordinateConj x) = x := by
  funext i
  exact star_star (x i)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Every finite-dimensional complex vector space admits a conjugate-linear involution. -/
theorem exists_conjLinear_sq_eq_self :
    ∃ J : V →ₗ⋆[ℂ] V, ∀ x, J (J x) = x := by
  let e := (Module.finBasis ℂ V).equivFun
  refine ⟨e.symm.toLinearMap.comp (coordinateConj.comp e.toLinearMap), ?_⟩
  intro x
  change e.symm (coordinateConj (e (e.symm (coordinateConj (e x))))) = x
  rw [e.apply_symm_apply, coordinateConj_sq, e.symm_apply_apply]

/-- The determinant of the matrix of a quaternionic structure forces even complex dimension. -/
private theorem even_finrank_of_conjLinear_sq_eq_neg (J : V →ₗ⋆[ℂ] V)
    (hJ : ∀ x, J (J x) = -x) : Even (finrank ℂ V) := by
  rcases Nat.even_or_odd (finrank ℂ V) with he | ho
  · exact he
  let b := Module.finBasis ℂ V
  let A : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    b.toMatrix (fun j => J (b j))
  have hA : A * A.map (starRingEnd ℂ) = -1 := by
    apply Matrix.ext
    intro i j
    calc
      (A * A.map (starRingEnd ℂ)) i j = b.coord i (J (J (b j))) := by
        have hsum := congrArg (fun v => b.coord i (J v)) (b.sum_repr (J (b j)))
        simp only [map_sum, J.map_smulₛₗ, (b.coord i).map_smul] at hsum
        simpa only [Matrix.mul_apply, Matrix.map_apply, A, Basis.toMatrix_apply,
          Basis.coord_apply, smul_eq_mul, mul_comm] using hsum
      _ = (-1 : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ) i j := by
        rw [hJ, (b.coord i).map_neg]
        change -(b.toMatrix b) i j = _
        rw [b.toMatrix_self, Matrix.neg_apply]
  have hd := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin] at hd
  have hc : (starRingEnd ℂ) A.det = (A.map (starRingEnd ℂ)).det :=
    (starRingEnd ℂ).map_det A
  rw [← hc, ho.neg_one_pow, Complex.mul_conj] at hd
  have hr := congrArg Complex.re hd
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hr
  linarith only [hr, Complex.normSq_nonneg A.det]

/-- A conjugate-linear map that squares to the negative identity exists exactly in even
dimension. -/
theorem exists_conjLinear_sq_eq_neg_iff :
    (∃ J : V →ₗ⋆[ℂ] V, ∀ x, J (J x) = -x) ↔ Even (finrank ℂ V) := by
  constructor
  · rintro ⟨J, hJ⟩
    exact even_finrank_of_conjLinear_sq_eq_neg J hJ
  · rintro ⟨k, hk⟩
    let e : V ≃ₗ[ℂ] (Fin k → ℂ) × (Fin k → ℂ) :=
      LinearEquiv.ofFinrankEq V ((Fin k → ℂ) × (Fin k → ℂ)) (by
        rw [Module.finrank_prod, Module.finrank_fin_fun, hk])
    let K : ((Fin k → ℂ) × (Fin k → ℂ)) →ₗ⋆[ℂ] ((Fin k → ℂ) × (Fin k → ℂ)) :=
      { toFun := fun x => (-coordinateConj x.2, coordinateConj x.1)
        map_add' := fun x y => by
          apply Prod.ext
          · change -coordinateConj (x.2 + y.2) = -coordinateConj x.2 + -coordinateConj y.2
            rw [coordinateConj.map_add, neg_add]
          · exact coordinateConj.map_add x.1 y.1
        map_smul' := fun c x => by
          apply Prod.ext
          · change -coordinateConj (c • x.2) = (starRingEnd ℂ c) • (-coordinateConj x.2)
            rw [coordinateConj.map_smulₛₗ, smul_neg]
          · exact coordinateConj.map_smulₛₗ c x.1 }
    have hK (x : (Fin k → ℂ) × (Fin k → ℂ)) : K (K x) = -x := by
      change (-coordinateConj (coordinateConj x.1), coordinateConj (-coordinateConj x.2)) =
        (-x.1, -x.2)
      simp only [LinearMap.map_neg, coordinateConj_sq]
    refine ⟨e.symm.toLinearMap.comp (K.comp e.toLinearMap), ?_⟩
    intro x
    change e.symm (K (e (e.symm (K (e x))))) = -x
    rw [e.apply_symm_apply, hK, map_neg, e.symm_apply_apply]

end TauCeti
