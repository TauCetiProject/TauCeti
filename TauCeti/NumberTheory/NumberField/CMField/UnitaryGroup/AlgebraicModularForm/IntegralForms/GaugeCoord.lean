/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms

/-!
# Pulled-back Weyl gauge coordinates for integral modular forms

Given a prime-adic isomorphism `ι : PrimePadicIso`, pulling the Weyl-gauge translating matrix at
each finite adelic point `g` back to `ℂ` via `ι.iso.symm` and applying it to the Weyl coordinates
of an algebraic modular form `φ` defines a `ℂ`-linear map `TauCeti.CMType.weylGaugeCoord`.
The Weyl gauge of `φ` at `g` is then the supremum of `‖ι.iso z‖` over the pulled-back coordinates
`z = Φ.weylGaugeCoord μ e ι φ (g, A)`, so `φ` lies in `CMType.integralFormsOfLevel` if and only if
every pulled-back coordinate lies in `ι.integers`.

## Main definitions

* `TauCeti.CMType.weylGaugeCoord`: the `ℂ`-linear map sending a form of level `(K, χ)` to its
  `ι.iso.symm`-pulled-back translated Weyl coordinates.

## Main results

* `TauCeti.CMType.map_weylGaugeCoord`: applying `ι.iso` to `weylGaugeCoord` recovers the translated
  `p`-adic Weyl coordinate.
* `TauCeti.CMType.weylGauge_le_iff_forall_norm_weylGaugeCoord_le`: for `0 ≤ B`, the Weyl gauge at
  `g` is at most `B` iff every pulled-back coordinate `z` satisfies `‖ι.iso z‖ ≤ B`.
* `TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_weylGaugeCoord_mem_integers`: a form lies in
  `CMType.integralFormsOfLevel` iff every pulled-back coordinate lies in `ι.integers`.
-/

public section
noncomputable section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- Pull the Weyl-gauge translating matrix at each finite adelic point `g` back to `ℂ` via
`ι.iso.symm` and apply it to the Weyl coordinates of a form of level `(K, χ)`. -/
def weylGaugeCoord {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    (ι : PrimePadicIso) :
    (X).algebraicModularFormsOfLevel ρ K χ →ₗ[ℂ]
      (finiteAdelicUnitaryGroup E (Fin n) × (∀ τ, BoundedSSYT n (μ τ)) → ℂ) where
  toFun φ p :=
    Matrix.mulVecLin
      ((prodSchurRep (N := fun _ ↦ n) μ e
        (padicComponents ι.prime (fun τ ↦
          ι.iso.toRingHom.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) p.1⁻¹)).val.map
        ι.iso.symm)
      (φ.val.val p.1).coords p.2
  map_add' φ ψ := by
    ext ⟨g, A⟩
    simp [WeylCoord.coords_add, map_add]
  map_smul' c φ := by
    ext ⟨g, A⟩
    simp [WeylCoord.coords_smul, map_smul]

/-- Applying `ι.iso` to `weylGaugeCoord` recovers the translated `p`-adic Weyl coordinate at
`(g, A)`. -/
theorem map_weylGaugeCoord {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    (ι : PrimePadicIso) (φ : (X).algebraicModularFormsOfLevel ρ K χ)
    (g : finiteAdelicUnitaryGroup E (Fin n)) (A : ∀ τ, BoundedSSYT n (μ τ)) :
    ι.iso (Φ.weylGaugeCoord μ e ι φ (g, A)) =
      ((prodSchurRep (N := fun _ ↦ n) μ e
        (padicComponents ι.prime (fun τ ↦
          ι.iso.toRingHom.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) g⁻¹)).val *ᵥ
        (ι.iso.toRingHom ∘ (φ.val.val g).coords)) A := by
  simp only [weylGaugeCoord, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
  change ι.iso.toRingHom _ = _
  rw [ι.iso.toRingHom.map_mulVec]
  simp only [Matrix.map_map, Function.comp_def, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply, Matrix.map_id']

/-- For a nonnegative bound `B`, the Weyl gauge of `φ` at `g` is at most `B` if and only if every
pulled-back coordinate `z = Φ.weylGaugeCoord μ e ι φ (g, A)` satisfies `‖ι.iso z‖ ≤ B`. -/
theorem weylGauge_le_iff_forall_norm_weylGaugeCoord_le
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    (ι : PrimePadicIso) (φ : (X).algebraicModularFormsOfLevel ρ K χ)
    (g : finiteAdelicUnitaryGroup E (Fin n)) {B : ℝ} (hB : 0 ≤ B) :
    weylGauge (N := fun _ ↦ n) ι.iso.toRingHom μ e
        (padicComponents ι.prime fun τ ↦
          ι.iso.toRingHom.comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
        g (φ.val.val g).coords ≤ B ↔
      ∀ A, ‖ι.iso (Φ.weylGaugeCoord μ e ι φ (g, A))‖ ≤ B := by
  rw [weylGauge_apply, pi_norm_le_iff_of_nonneg hB]
  exact forall_congr' fun A ↦ by rw [Φ.map_weylGaugeCoord μ e ι φ g A]

/-- A form of level `(K, χ)` lies in `CMType.integralFormsOfLevel` for `ι` if and only if every
pulled-back Weyl gauge coordinate lies in `ι.integers`. -/
theorem mem_integralFormsOfLevel_iff_forall_weylGaugeCoord_mem_integers
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    (ι : PrimePadicIso) {φ : (X).algebraicModularFormsOfLevel ρ K χ} :
    φ ∈ Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom K χ ↔
      ∀ p, Φ.weylGaugeCoord μ e ι φ p ∈ ι.integers := by
  simp only [Φ.mem_integralFormsOfLevel,
    Φ.weylGauge_le_iff_forall_norm_weylGaugeCoord_le μ e ι φ _ zero_le_one,
    PrimePadicIso.mem_integers, Prod.forall]

end TauCeti.CMType
