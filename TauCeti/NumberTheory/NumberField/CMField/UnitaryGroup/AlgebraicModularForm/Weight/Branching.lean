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
* `TauCeti.CMType.exists_eq_smul_of_intertwines_blockSuccWeightRep`: the same for
  `TauCeti.CMType.blockSuccWeightRep`, the weight representation read through `blockSuccEquiv`,
  with the multiple written as a linear map on Weyl coordinates.
* `TauCeti.CMType.coords_branchingIntertwiner`: the branching intertwiner acts on Weyl
  coordinates by its matrix.

## Main definitions

* `TauCeti.CMType.blockSuccWeightRep`: `ρ_{ν,e}` on the group of `n` and one definite line.
* `TauCeti.CMType.branchingIntertwiner`: for an equivariant branching matrix `br`, the linear map
  with matrix `br` in Weyl coordinates, as an intertwining map from `z ↦ ρ_{ν,e}(diag(z, 1))` to
  `ρ_{κ₀,e}`.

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
      by rw [unitaryAt_ofPlaces, ← Matrix.UnitaryGroup.toUnits_conj, Matrix.UnitaryGroup.conj_conj]
    have hblock (τ : InfinitePlace E) :
        GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1
            (infiniteAdelicUnitaryGroup.blockSuccEquiv E n
              (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1))) : GL (Fin (n + 1)) ℂ) =
          glBlockSucc ℂ n (Unitary.toUnits (u τ)) := by
      rw [← hz τ, unitaryAt_blockSuccEquiv_sumHom, RingHom.map_glBlockSucc]
    refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
    have h := congrArg DualWeylModule.WeylCoord.coords
      (hT z (DualWeylModule.WeylCoord.ofCoords v))
    rw [coords_schurWeightRep_apply, ← hM, ← hM, coords_schurWeightRep_apply] at h
    simp only [hblock, hz] at h
    simpa only [← Matrix.mulVec_mulVec] using h
  refine ⟨c, fun w ↦ ?_⟩
  rw [← hM, hc, smul_mulVec]

/-- The weight representation `ρ_{ν,e}` of `U(n + 1)^Φ`, read on the archimedean group of the
orthogonal sum of `n` and one definite line through
`TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv`. -/
noncomputable def blockSuccWeightRep (n : ℕ) (ν : InfinitePlace E → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] (e : InfinitePlace E → ℤ) :
    Representation ℂ (infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ)))
      (DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :=
  (Φ.schurWeightRep (n + 1) ν e).comp (infiniteAdelicUnitaryGroup.blockSuccEquiv E n).toMonoidHom

/-- `blockSuccWeightRep` acts through `blockSuccEquiv`. -/
@[simp]
theorem blockSuccWeightRep_apply (n : ℕ) (ν : InfinitePlace E → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] (e : InfinitePlace E → ℤ)
    (z : infiniteAdelicUnitaryGroup E (Sum.elim (1 : Fin n → ℤˣ) (1 : Unit → ℤˣ))) :
    Φ.blockSuccWeightRep n ν e z =
      Φ.schurWeightRep (n + 1) ν e (infiniteAdelicUnitaryGroup.blockSuccEquiv E n z) :=
  (rfl)

/-- The weight representation `ρ_{ν,e}` read through `blockSuccEquiv` is continuous in the group
element. -/
theorem continuous_blockSuccWeightRep_apply (n : ℕ) (ν : InfinitePlace E → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] (e : InfinitePlace E → ℤ)
    (w : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :
    Continuous fun z ↦ Φ.blockSuccWeightRep n ν e z w := by
  simpa only [blockSuccWeightRep_apply, Function.comp_def] using
    (Φ.continuous_schurWeightRep_apply (n + 1) ν e w).comp
      (map_continuous (infiniteAdelicUnitaryGroup.blockSuccEquiv E n))

/-- **Multiplicity one for `blockSuccWeightRep`.** If a matrix `B` has multiplicity one for
`glBlockSucc` on unitary matrices, every linear map intertwining `z ↦ ρ_{ν,e}(diag(z, 1))` with
`ρ_{κ₀,e}` is a multiple of the linear map with matrix `B` in Weyl coordinates. -/
theorem exists_eq_smul_of_intertwines_blockSuccWeightRep {n : ℕ}
    {ν κ₀ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))]
    [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))] (e : InfinitePlace E → ℤ)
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
    (hT : ∀ z w, T (Φ.blockSuccWeightRep n ν e (infiniteAdelicUnitaryGroup.sumHom E 1 1 (z, 1)) w) =
      Φ.schurWeightRep n κ₀ e z (T w)) :
    ∃ C : ℂ, T = C • (DualWeylModule.WeylCoord.toCoords _ ν).symm.arrowCongr
      (DualWeylModule.WeylCoord.toCoords _ κ₀).symm (Matrix.toLin' B) := by
  obtain ⟨C, hC⟩ := Φ.exists_coords_eq_smul_mulVec_of_intertwines e hB T fun z w ↦ by
    simpa only [blockSuccWeightRep_apply] using hT z w
  refine ⟨C, LinearMap.ext fun w ↦ DualWeylModule.WeylCoord.ext ?_⟩
  rw [hC, LinearMap.smul_apply, DualWeylModule.WeylCoord.coords_smul,
    DualWeylModule.WeylCoord.coords_arrowCongr_toLin']

/-- **The branching intertwiner.** Let `br` be a matrix from the coordinates of the weight `ν` of
`U(n + 1)` to those of `κ₀` of `U(n)` with `br ρ_ν(glBlockSucc g) = ρ_{κ₀}(g) br` for every family
`g` of invertible matrices. The linear map with matrix `br` in Weyl coordinates intertwines
`z ↦ ρ_{ν,e}(diag(z, 1))`, for `blockSuccWeightRep`, with the weight representation `ρ_{κ₀,e}` of
`U(n)^Φ`. When at every place `τ` the diagram `ν τ` has at most `n + 1` rows, `κ₀ τ` has at
most `n` rows, and the highest weights of `κ₀ τ` and `ν τ`, both shifted by `e τ`, interlace, a
nonzero such `br` exists by
`TauCeti.DualWeylModule.exists_ne_zero_prodSchurRep_glBlockSucc_equivariant`. -/
noncomputable def branchingIntertwiner {n : ℕ} {ν κ₀ : InfinitePlace E → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]
    (e : InfinitePlace E → ℤ)
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br) :
    Representation.IntertwiningMap (MonoidHom.comp (Φ.blockSuccWeightRep n ν e)
      (MonoidHom.comp (infiniteAdelicUnitaryGroup.sumHom E 1 1)
        (MonoidHom.inl _ _))) (Φ.schurWeightRep n κ₀ e) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((DualWeylModule.WeylCoord.toCoords _ ν).symm.arrowCongr
      (DualWeylModule.WeylCoord.toCoords _ κ₀).symm (Matrix.toLin' br))
    fun z w ↦ DualWeylModule.WeylCoord.ext <| by
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, blockSuccWeightRep_apply,
        DualWeylModule.WeylCoord.coords_arrowCongr_toLin', coords_schurWeightRep_apply,
        unitaryAt_blockSuccEquiv_sumHom, RingHom.map_glBlockSucc, mulVec_mulVec, hbr]

/-- The branching intertwiner acts on Weyl coordinates by `br`. -/
@[simp]
theorem coords_branchingIntertwiner {n : ℕ} {ν κ₀ : InfinitePlace E → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]
    (e : InfinitePlace E → ℤ)
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br)
    (w : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :
    (Φ.branchingIntertwiner e br hbr w).coords = br *ᵥ w.coords := by
  simp only [branchingIntertwiner, LinearMap.toIntertwiningMap,
    DualWeylModule.WeylCoord.coords_arrowCongr_toLin']

end CMType

end TauCeti
