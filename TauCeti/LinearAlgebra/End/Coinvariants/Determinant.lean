/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.End.Coinvariants
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Determinant-one endomorphisms with free rank-one coinvariants

Free rank-one coinvariants force the difference from the identity to have determinant zero.
In rank two, a determinant-one endomorphism with these coinvariants has square-zero
difference from the identity and retains its coinvariants on squaring when two is a unit.
-/

public section

open Module

namespace Module.End

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- An endomorphism with free rank-one coinvariants has determinant zero after subtracting one. -/
theorem HasRankOneCoinvariants.det_sub_one_eq_zero [Module.Free O T]
    [Module.Finite O T] {u : End O T} (h : HasRankOneCoinvariants u) :
    LinearMap.det (u - 1) = 0 := by
  nontriviality O
  classical
  let b := Module.Free.chooseBasis O T
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex O T)
  let m := LinearMap.toMatrixAlgEquiv b
  let a := m.symm (m (u - 1)).adjugate
  have ha : (u - 1) * a = LinearMap.det (u - 1) • 1 := by
    apply m.injective
    rw [map_mul, map_smul, map_one]
    simp only [a, AlgEquiv.apply_symm_apply, Matrix.mul_adjugate, m,
      LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.det_toMatrix]
  obtain ⟨e⟩ := hasRankOneCoinvariants_iff.mp h
  obtain ⟨x, hx⟩ := (LinearMap.range (u - 1)).mkQ_surjective (e.symm 1)
  have hz : (LinearMap.range (u - 1)).mkQ (((u - 1) * a) x) = 0 := by
    rw [mul_apply_eq_comp, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  have he := congrArg e hz
  rw [ha] at he
  simpa only [LinearMap.smul_apply, one_apply_eq_self, map_smul, hx, e.apply_symm_apply,
    smul_eq_mul, mul_one, map_zero] using he

/-- On a free rank-two module, determinant-one endomorphisms with free rank-one
coinvariants have square-zero difference from the identity. -/
theorem HasRankOneCoinvariants.sub_one_sq_eq_zero [Module.Free O T]
    {u : End O T} (h : HasRankOneCoinvariants u) (hrank : finrank O T = 2)
    (hdet : LinearMap.det u = 1) : (u - 1) ^ 2 = 0 := by
  nontriviality T
  have := Module.nontrivial O T
  have : Module.Finite O T := Module.finite_of_finrank_pos (by rw [hrank]; decide)
  classical
  let b := Module.finBasisOfFinrankEq O T hrank
  let A := LinearMap.toMatrixAlgEquiv b u
  have hA : A.det = 1 := by
    simpa only [A, LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.det_toMatrix] using hdet
  have hD : (A - 1).det = 0 := by
    rw [← map_one (LinearMap.toMatrixAlgEquiv b), ← map_sub]
    simpa only [LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.det_toMatrix] using
      h.det_sub_one_eq_zero
  have htr : A.trace = 2 := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    rw [Matrix.det_fin_two] at hA hD
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hD
    linear_combination hA - hD
  have hc := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two, htr, hA] at hc
  have hc' : A ^ 2 - (2 : O) • A + 1 = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using hc
  apply (LinearMap.toMatrixAlgEquiv b).injective
  simp only [map_pow, map_sub, map_one, map_zero]
  calc
    (A - 1) ^ 2 = A ^ 2 - (2 : O) • A + 1 := by rw [two_smul]; noncomm_ring
    _ = 0 := hc'

/-- Squaring preserves free rank-one coinvariants of a determinant-one endomorphism
of a free rank-two module when two is invertible. -/
theorem HasRankOneCoinvariants.pow_two [Module.Free O T]
    {u : End O T} (h : HasRankOneCoinvariants u) (hrank : finrank O T = 2)
    (hdet : LinearMap.det u = 1) (h2 : IsUnit (2 : O)) :
    HasRankOneCoinvariants (u ^ 2) := by
  have hs : u ^ 2 - 1 = (2 : O) • (u - 1) := by
    calc
      u ^ 2 - 1 = (u - 1) ^ 2 + (2 : O) • (u - 1) := by rw [two_smul]; noncomm_ring
      _ = _ := by rw [h.sub_one_sq_eq_zero hrank hdet, zero_add]
  have hr : LinearMap.range ((2 : O) • (u - 1)) = LinearMap.range (u - 1) := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.smul_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(2 : O) • y, map_smul _ _ _⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨a, ha⟩ := h2
      refine ⟨(↑a⁻¹ : O) • y, ?_⟩
      rw [map_smul, smul_smul, ← ha, Units.mul_inv, one_smul]
  rw [hasRankOneCoinvariants_iff, hs, hr]
  exact hasRankOneCoinvariants_iff.mp h

end Module.End
