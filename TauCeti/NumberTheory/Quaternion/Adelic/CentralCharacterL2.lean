/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.CentralCharacterL2
public import TauCeti.NumberTheory.Quaternion.Adelic.Character
public import TauCeti.NumberTheory.Quaternion.Adelic.Cocompact
import TauCeti.Analysis.RCLike.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.Character
import TauCeti.Topology.Algebra.Group.Units

/-!
# One-dimensional constituents of the spectrum of a quaternion algebra

Let `F` be a number field, `D = ℍ[F,a,b]` a quaternion algebra over `F` with adelic points
`D(𝔸) = ℍ[𝔸_F,a,b]`, and `ω` a unitary character of the ideles of `F` that is trivial on `Fˣ`. If
`D` is a division algebra, then the space `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω)` is a Hilbert direct sum of
irreducible representations of `D(𝔸)ˣ` with finite multiplicities
(`TauCeti.GlobalNumberFields.isDiscretelyDecomposable_unitsCentralCharacterL2`,
`TauCeti.GlobalNumberFields.finiteDimensional_contIntertwiningMap_unitsCentralCharacterL2`). This
file determines its one-dimensional constituents: they are the lines spanned by the functions
`χ ∘ Nrd`, for the Hecke characters `χ` of `F` with `χ² = ω`, and each occurs with multiplicity one
if the measure is nonzero.

These are the constituents that the Jacquet–Langlands correspondence with cuspidal representations
of `GL₂` leaves out. The results on them only need a finite invariant measure on
`Dˣ 𝔸ˣ \ D(𝔸)ˣ`, and the space is nonzero only if the measure is. A nonzero one exists if `D` is a
division algebra (`TauCeti.GlobalNumberFields.exists_smulInvariantMeasure_unitsMulIdeles`).

## Main definitions

* `TauCeti.QuaternionAlgebra.rationalUnitsMulIdelesCharacter`: the character `d z ↦ ω z` on the
  subgroup `Dˣ 𝔸ˣ` of `D(𝔸)ˣ`, which is `TauCeti.QuaternionAlgebra.rationalUnitsMulIdeles`.

The space `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` is `TauCeti.GlobalNumberFields.UnitsCentralCharacterL2`, for the
coefficientwise map `ℍ[F,a,b] → ℍ[𝔸_F,a,b]`.

## Main results

* `TauCeti.QuaternionAlgebra.isEquivariantL2_heckeCharacter_comp_normIdeleClass`: `χ ∘ Nrd` lies in
  the space if `χ² = ω`.
* `TauCeti.QuaternionAlgebra.toEquivariantL2_heckeCharacter_comp_normIdeleClass_ne_zero`: it is
  nonzero if the measure is.
* `TauCeti.QuaternionAlgebra.mem_span_heckeCharacter_comp_normIdeleClass_iff`: the vectors on
  which `D(𝔸)ˣ` acts through `χ ∘ Nrd` are its multiples. So it has multiplicity one if the measure
  is nonzero.
* `TauCeti.QuaternionAlgebra.existsUnique_heckeCharacter_comp_normIdeleClass_eq_span`: every
  one-dimensional invariant subspace is spanned by `χ ∘ Nrd` for a unique Hecke character `χ` with
  `χ² = ω`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §14.
-/

public section

open MeasureTheory Module MulAction NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Quaternion

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] (a b : Fˣ)

variable {ω : 𝔸[F]ˣ →* unitary ℂ}
  (hω : ∀ x : Fˣ, ω (Units.map (algebraMap F 𝔸[F] : F →* 𝔸[F]) x) = 1)

/-- The character `d z ↦ ω z` of `Dˣ 𝔸ˣ`, for `D = ℍ[F,a,b]`. -/
noncomputable abbrev rationalUnitsMulIdelesCharacter :
    rationalUnitsMulIdeles a b →* unitary ℂ :=
  (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl).unitsMulScalarsCharacter
    ω hω

variable [MeasurableSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ]
  {ρ : Measure (orbitRel.Quotient (rationalUnitsMulIdeles a b)
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)}
  [IsFiniteMeasure ρ]
  [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [BorelSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ]

/-- A character `χ` with `χ² = ω` is unitary, so `χ ∘ Nrd` is a unitary character of `D(𝔸)ˣ`. It
is measurable, and restricts to `d z ↦ ω z` on `Dˣ 𝔸ˣ`. -/
private theorem exists_unitary_eq_heckeCharacter_comp_normIdeleClass (χ : HeckeCharacter F)
    (hχ : ∀ z : 𝔸[F]ˣ, (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z) :
    ∃ ψ : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →* unitary ℂ,
      (∀ x, (ψ x : ℂ) = χ (normIdeleClass a b x)) ∧ (Measurable fun x ↦ (ψ x : ℂ)) ∧
        ∀ h : rationalUnitsMulIdeles a b, ψ h = rationalUnitsMulIdelesCharacter a b hω h := by
  have hnorm (c : IdeleClassGroup (𝓞 F) F) : ‖(χ c : ℂ)‖ = 1 := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, hχ,
      CStarRing.norm_coe_unitary]
  let ψ : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →* unitary ℂ :=
    ((Units.coeHom ℂ).comp (χ.comp (normIdeleClass a b)).toMonoidHom).codRestrict (unitary ℂ)
      fun _ ↦ TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 (hnorm _)
  -- Restricting the codomain does not change the underlying values.
  have hψ (x) : (ψ x : ℂ) = χ (normIdeleClass a b x) := rfl
  refine ⟨ψ, hψ, ?_, DFunLike.congr_fun ((isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl
    (map_zero _) rfl).eq_unitsMulScalarsCharacter ω hω (φ := ψ.comp (Subgroup.subtype _)) ?_ ?_)⟩
  · simp only [hψ]
    exact (Units.continuous_val.comp (χ.comp (normIdeleClass a b)).continuous).measurable
  · refine fun d ↦ Subtype.ext ((hψ _).trans ?_)
    rw [Subgroup.subtype_apply, unitsMap_mapAlgHom, normIdeleClass_adelicUnitEmbedding, map_one]
    simp
  · refine fun z ↦ Subtype.ext ((hψ _).trans ?_)
    rw [Subgroup.subtype_apply, normIdeleClass_algebraMap, map_pow, Units.val_pow_eq_pow_val, hχ]

variable {a b} in
/-- **The function `χ ∘ Nrd`.** Let `χ` be a Hecke character of `F` with `χ² = ω`. Then the
character `χ ∘ Nrd` of `D(𝔸)ˣ` lies in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`. -/
theorem isEquivariantL2_heckeCharacter_comp_normIdeleClass {χ : HeckeCharacter F}
    (hχ : ∀ z : 𝔸[F]ˣ, (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z) :
    IsEquivariantL2 (rationalUnitsMulIdelesCharacter a b hω) ρ
      fun x ↦ (χ (normIdeleClass a b x) : ℂ) := by
  obtain ⟨ψ, hψ, hm, hψω⟩ := exists_unitary_eq_heckeCharacter_comp_normIdeleClass a b hω χ hχ
  simpa only [hψ] using isEquivariantL2_character (ρ := ρ) hm hψω

variable {a b} in
/-- For `ρ ≠ 0`, the function `χ ∘ Nrd` is a nonzero element of `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`. So it
spans a one-dimensional subspace. -/
theorem toEquivariantL2_heckeCharacter_comp_normIdeleClass_ne_zero [NeZero ρ] {χ : HeckeCharacter F}
    (hχ : ∀ z : 𝔸[F]ˣ, (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z) :
    (isEquivariantL2_heckeCharacter_comp_normIdeleClass (ρ := ρ) (a := a) (b := b)
      hω hχ).toEquivariantL2 ≠ 0 := by
  obtain ⟨ψ, hψ, hm, hψω⟩ := exists_unitary_eq_heckeCharacter_comp_normIdeleClass a b hω χ hχ
  simpa only [hψ] using
    EquivariantL2.toEquivariantL2_character_ne_zero (isEquivariantL2_character (ρ := ρ) hm hψω)

variable [SMulInvariantMeasure ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣᵐᵒᵖ
  (orbitRel.Quotient (rationalUnitsMulIdeles a b)
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) ρ]

variable {a b} in
/-- **`χ ∘ Nrd` has multiplicity at most one**, and exactly one if `ρ ≠ 0`, by
`TauCeti.QuaternionAlgebra.toEquivariantL2_heckeCharacter_comp_normIdeleClass_ne_zero`. Let `χ` be a
Hecke character of `F` with `χ² = ω`. The vectors of `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` on which `D(𝔸)ˣ`
acts through the character `χ ∘ Nrd` are the multiples of the function `χ ∘ Nrd`. -/
theorem mem_span_heckeCharacter_comp_normIdeleClass_iff {χ : HeckeCharacter F}
    (hχ : ∀ z : 𝔸[F]ˣ, (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z)
    {u : UnitsCentralCharacterL2 (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl
      (map_zero _) rfl) hω ρ} :
    u ∈ Submodule.span ℂ
        {(isEquivariantL2_heckeCharacter_comp_normIdeleClass (ρ := ρ) hω hχ).toEquivariantL2} ↔
      ∀ x, EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
        (rationalUnitsMulIdelesCharacter a b hω) ρ x u =
        (χ (normIdeleClass a b x) : ℂ) • u := by
  have := isClosed_unitsMulIdeles
    (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl)
  -- Given explicitly, since the search for this instance times out on `rationalUnitsMulIdeles`.
  have : IsFiniteMeasureOnCompacts ρ := ⟨fun _ _ ↦ measure_lt_top ρ _⟩
  obtain ⟨ψ, hψ, hm, hψω⟩ := exists_unitary_eq_heckeCharacter_comp_normIdeleClass a b hω χ hχ
  simpa only [hψ] using
    EquivariantL2.mem_span_character_iff (isEquivariantL2_character (ρ := ρ) hm hψω) (u := u)

/-- **The one-dimensional constituents of the spectrum of a quaternion algebra.** Every
one-dimensional invariant subspace of `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` is spanned by the function
`χ ∘ Nrd`, for a unique Hecke character `χ` of `F`, and `χ² = ω`. -/
theorem existsUnique_heckeCharacter_comp_normIdeleClass_eq_span
    {W : Submodule ℂ (UnitsCentralCharacterL2 (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl
      (map_zero _) rfl) hω ρ)} (hW : finrank ℂ W = 1)
    (hinv : ∀ x, ∀ u ∈ W,
      EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
        (rationalUnitsMulIdelesCharacter a b hω) ρ x u ∈ W) :
    ∃! χ : HeckeCharacter F, ∃ hχ : ∀ z : 𝔸[F]ˣ, (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z,
      W = Submodule.span ℂ
        {(isEquivariantL2_heckeCharacter_comp_normIdeleClass (ρ := ρ) hω hχ).toEquivariantL2} := by
  have := isClosed_unitsMulIdeles
    (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl)
  -- Given explicitly, since the search for this instance times out on `rationalUnitsMulIdeles`.
  have : IsFiniteMeasureOnCompacts ρ := ⟨fun _ _ ↦ measure_lt_top ρ _⟩
  obtain ⟨ψ, hc, hψω, hψ, hWψ⟩ :=
    EquivariantL2.exists_character_eq_span_of_finrank_eq_one hW hinv
  -- The character `ψ` is trivial on `Dˣ`, so it is `χ ∘ Nrd` for a unique `χ`.
  let π : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →ₜ* ℂˣ :=
    ⟨Unitary.toUnits.comp ψ,
      (MonoidHom.continuous_iff_continuous_val _).2 (continuous_subtypeVal.comp hc)⟩
  -- The value of `Unitary.toUnits u` is `u`, by definition.
  have hπ (x) : (π x : ℂ) = ψ x := rfl
  obtain ⟨χ, hχπ, huniq⟩ := existsUnique_heckeCharacter_comp_normIdeleClass π fun γ ↦ by
    have hγ := hψω ⟨_, Subgroup.mem_sup_left ⟨γ, rfl⟩⟩
    rw [IsBaseChange.unitsMulScalarsCharacter_map] at hγ
    exact Units.ext (by rw [hπ, ← unitsMap_mapAlgHom, hγ, Submonoid.coe_one, Units.val_one])
  have hχψ (x) : (χ (normIdeleClass a b x) : ℂ) = ψ x := by
    rw [← hπ, ← hχπ, ContinuousMonoidHom.coe_comp, Function.comp_apply]
  have hχ (z : 𝔸[F]ˣ) : (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z := by
    have hz := hψω ⟨_, Subgroup.mem_sup_right ⟨z, rfl⟩⟩
    rw [IsBaseChange.unitsMulScalarsCharacter_algebraMap] at hz
    rw [← hz, ← hχψ, normIdeleClass_algebraMap, map_pow, Units.val_pow_eq_pow_val]
  refine ⟨χ, ⟨hχ, by simpa only [hχψ] using hWψ⟩, fun χ' ⟨hχ', hWχ'⟩ ↦ huniq χ' ?_⟩
  -- On a nonzero vector of `W` the group acts through both `χ' ∘ Nrd` and `ψ`.
  obtain ⟨⟨v, hv⟩, hv0, -⟩ := finrank_eq_one_iff'.1 hW
  have hv0' : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext (smul_left_injective ℂ hv0' ?_)
  exact ((mem_span_heckeCharacter_comp_normIdeleClass_iff hω hχ').1 (hWχ' ▸ hv) x).symm.trans
    ((EquivariantL2.mem_span_character_iff hψ).1 (hWψ ▸ hv) x)

end TauCeti.QuaternionAlgebra
