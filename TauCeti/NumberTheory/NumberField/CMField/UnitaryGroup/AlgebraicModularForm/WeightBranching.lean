/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.BlockSucc
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight

/-!
# Branching of weight representations of definite unitary groups

The weight representations `TauCeti.CMType.schurWeightRep` of `U(n + 1)^Φ` and `U(n)^Φ` read the
components of a point through the CM type and conjugate them. A branching matrix with multiplicity
one for the block inclusion `TauCeti.glBlockSucc` at the level of unitary matrices, such as the one
of `TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`, therefore describes every linear map
intertwining `z ↦ ρ_ν(diag(z, 1))` with `ρ_{κ₀}`: on coordinates it is a multiple of the branching
matrix. Here `diag(z, 1)` is read in `U(n + 1)^Φ` through
`TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`.

## Main results

* `TauCeti.CMType.exists_coords_eq_smul_mulVec_of_intertwines`: multiplicity one for the
  restriction of a weight representation of `U(n + 1)^Φ` to `U(n)^Φ`.

## Attribution

This is the archimedean reading of the uniqueness clause `hb_uniq` of
`New.Exchange.exists_branching_matrix`, as used in `New.Exchange.exists_isBranchingPairing` in
`src/New/Determinant/AuxiliaryForms/LastPath.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There it enters through the period formula
`New.Seesaw.integral_algFormCoeff_blockEmb`; here it is stated for the representations alone.
-/

public section

open Matrix NumberField

namespace TauCeti

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

variable [DecidableEq (InfinitePlace E)]

/-- **Multiplicity one for the restriction of a weight representation.** Let `B` be a matrix from
the coordinates of the weight `ν` of `U(n + 1)` to those of `κ₀` of `U(n)` such that every matrix
`T` with `T ρ_ν(glBlockSucc u) = ρ_{κ₀}(u) T` for all families `u` of unitary matrices is a
multiple of `B`. Then every linear map intertwining `z ↦ ρ_ν(diag(z, 1))` with `ρ_{κ₀}`, for the
weight representations `TauCeti.CMType.schurWeightRep` of `U(n + 1)^Φ` and `U(n)^Φ`, acts on
coordinates as a multiple of `B`. -/
theorem exists_coords_eq_smul_mulVec_of_intertwines {n : ℕ} {ν κ₀ : InfinitePlace E → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]
    (e : InfinitePlace E → ℤ)
    {B : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ}
    (hB : ∀ T : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ,
      (∀ u : InfinitePlace E → unitaryGroup (Fin n) ℂ,
        T * (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
            (fun τ ↦ glBlockSucc ℂ n (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
          (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e
            (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) →
      ∃ c : ℂ, T = c • B)
    (T : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν →ₗ[ℂ]
      DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) κ₀)
    (hT : ∀ z w, T (Φ.schurWeightRep (n + 1) ν e (infiniteAdelicUnitaryGroup.blockSuccEquiv E n
        (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1))) w) = Φ.schurWeightRep n κ₀ e z (T w)) :
    ∃ c : ℂ, ∀ w, (T w).coords = c • (B *ᵥ w.coords) := by
  -- The matrix `M` of `T` in coordinates.
  let M := LinearMap.toMatrix' ((DualWeylModule.WeylCoord.toCoords _ κ₀).toLinearMap ∘ₗ T ∘ₗ
    (DualWeylModule.WeylCoord.toCoords _ ν).symm.toLinearMap)
  have hM (w : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :
      M *ᵥ w.coords = (T w).coords := by
    simp [M, LinearMap.toMatrix'_mulVec]
  -- `M` intertwines the block inclusion at the level of unitary matrices.
  obtain ⟨c, hc⟩ := hB M fun u ↦ by
    -- The family `u` is the family of conjugated components of a point `z` of `U(n)^Φ`.
    have hu (τ : InfinitePlace E) : Unitary.toUnits (Matrix.UnitaryGroup.conj (u τ)) ∈
        unitaryGroupOf (diagonal fun i ↦ (((1 : Fin n → ℤˣ) i : ℤ) : ℂ)) := by
      simpa [unitaryGroupOf_one] using (Matrix.UnitaryGroup.conj (u τ)).property
    let z := Φ.ofPlaces 1 fun τ ↦ ⟨_, hu τ⟩
    have hz (τ : InfinitePlace E) :
        GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ) =
          Unitary.toUnits (u τ) :=
      Units.ext <| by
        ext i j
        simp [z, unitaryAt_ofPlaces, Matrix.UnitaryGroup.conj_apply]
    have hblock (τ : InfinitePlace E) :
        GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1
            (infiniteAdelicUnitaryGroup.blockSuccEquiv E n
              (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1))) : GL (Fin (n + 1)) ℂ) =
          glBlockSucc ℂ n (Unitary.toUnits (u τ)) := by
      rw [← hz τ, unitaryAt_blockSuccEquiv_sumHom, map_glBlockSucc]
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    have h := congrArg DualWeylModule.WeylCoord.coords
      (hT z (DualWeylModule.WeylCoord.ofCoords v))
    rw [coords_schurWeightRep_apply, ← hM, ← hM, coords_schurWeightRep_apply] at h
    simp only [hblock, hz] at h
    change (M * _) *ᵥ v = (_ * M) *ᵥ v
    simpa only [← Matrix.mulVec_mulVec] using h
  refine ⟨c, fun w ↦ ?_⟩
  rw [← hM, hc, smul_mulVec]

end CMType

end TauCeti
