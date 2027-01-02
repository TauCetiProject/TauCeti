/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.MeasureTheory.Group.CharacterIdempotent
public import TauCeti.NumberTheory.LocalField.GL2.ExtendedIwahori
public import TauCeti.NumberTheory.LocalField.Unramified.Character
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring

/-!
# The Steinberg projector difference on `GL₂` of a local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪` and residue field of cardinality
`q`, let `Z` be the centre of `GL₂(F)`, and let `H` be the extended Iwahori subgroup
(`TauCeti.GL2.extendedIwahori`). For a character `χ` of `Fˣ` let `ξ = μ₋₁ χ`, where `μ₋₁` is the
unramified character with value `-1` at the uniformizers. This file studies the function

`ζ_χ = e_H^{ξ ∘ det} - e_{Z GL₂(𝒪)}^{χ ∘ det}`

on `GL₂(F)`, the difference of two idempotents (`Subgroup.characterIdempotent`) for a measure on
`GL₂(F) ⧸ Z`. For a Haar measure, which is assumed in the rest of this introduction, they act by the
projectors onto the vectors on which `H` acts by `ξ ∘ det` and onto those on which `Z GL₂(𝒪)` acts
by `χ ∘ det`. The function `ζ_χ` transforms under `Z` by the inverse of `χ²`, and it is continuous
with compact support modulo `Z`.

The name comes from the Steinberg representation `St`. For unitary `χ`, the function `ζ_χ` has trace
`1` on the twist `St ⊗ (χ ∘ det)`, trace `-1` on `χ ∘ det`, and trace `0` on the other irreducible
unitary representations with the same central character. Jacquet and Langlands use it as a local
test function when they compare the trace formulas of `GL₂` and of a quaternion algebra. As its
constant term averaged over `GL₂(𝒪)` vanishes, so do its split orbital integrals, and with them the
corresponding terms of the trace formula. This is background: the traces are computed in
`TauCeti.NumberTheory.LocalField.GL2.SteinbergProjector.Trace`, and the orbital integrals are not
treated in this file, which proves the following.

* Among the characters `η ∘ det` with `η² = χ²`, the function `ζ_χ` acts by `-1` on `χ ∘ det` and
  by `0` on the others. So `-ζ_χ` isolates `χ ∘ det` among the one-dimensional representations.
* The constant term of `ζ_χ` averaged over `GL₂(𝒪)` vanishes: for every diagonal matrix `t`
  `∫_{GL₂(𝒪)} ∫_F ζ_χ(k⁻¹ t !![1, x; 0, 1] k) dx dk = 0`.

As in `TauCeti.MeasureTheory.Group.CharacterIdempotent`, an integral over `GL₂(F) ⧸ Z` of a function
of `g ∈ GL₂(F)` that is invariant under `Z` is stated for a function `f` on `GL₂(F) ⧸ Z` with the
given values at the classes of the elements `g`. For `ζ_χ · (η ∘ det)` such an `f` exists if
`η² = χ²` (`TauCeti.GL2.exists_forall_eq_steinbergProjectorDifference_mul`).

## Main definitions

* `TauCeti.GL2.steinbergProjectorDifference`: the function `ζ_χ`.

## Main results

* `TauCeti.GL2.unramifiedCharacter_det_atkinLehnerUnitGL`,
  `TauCeti.GL2.center_sup_map_iwahori_le_ker_unramifiedCharacter_comp_det`: for
  the unramified character `μ_a` with value `a` at the uniformizers, `μ_a ∘ det` is `a` at their
  Atkin–Lehner elements, and it is trivial on `Z` and on the Iwahori subgroup if `a² = 1`.
* `TauCeti.GL2.steinbergProjectorDifference_scalar_mul`,
  `TauCeti.GL2.steinbergProjectorDifference_mul_character`: the behaviour of `ζ_χ` under translation
  by scalars and under twisting `χ`.
* `TauCeti.GL2.continuous_steinbergProjectorDifference`,
  `TauCeti.GL2.exists_isCompact_support_steinbergProjectorDifference_subset`: `ζ_χ` is continuous,
  with compact support modulo `Z`.
* `TauCeti.GL2.steinbergProjectorDifference_one_ne_zero`: `ζ_χ(1) ≠ 0`.
* `TauCeti.GL2.exists_forall_eq_steinbergProjectorDifference_mul`: `ζ_χ · (η ∘ det)` descends to
  `GL₂(F) ⧸ Z` if `η² = χ²`, and for a Haar measure only then
  (`TauCeti.GL2.exists_forall_eq_steinbergProjectorDifference_mul_iff`).
* `TauCeti.GL2.integral_steinbergProjectorDifference_mul_eq_neg_one`,
  `TauCeti.GL2.integral_steinbergProjectorDifference_mul_eq_zero`: the action of `ζ_χ` on
  characters.
* `TauCeti.GL2.integral_integral_steinbergProjectorDifference_eq_zero`: the averaged constant term
  of `ζ_χ` vanishes.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open HeckeRing.GLn Matrix MeasureTheory Subgroup ValuativeRel
open scoped Pointwise

namespace TauCeti.GL2

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] {𝕜 : Type*} [RCLike 𝕜]

local notation "𝓩" => center (GL (Fin 2) F)

local notation "𝓘" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori (Fin 2) 𝒪[F])

/-- The product of a character `χ` of `Fˣ` and the unramified character with value `-1` at the
uniformizers. -/
local notation "ξ[" χ "]" => (unramifiedCharacter F (-1 : 𝕜ˣ) * χ : Fˣ →ₜ* 𝕜ˣ)

/-- The restriction to a subgroup `H` of the character `χ ∘ det` of `GL₂(F)`. -/
local notation "detChar[" χ ", " H "]" =>
  MonoidHom.domRestrict (MonoidHom.comp ((χ : Fˣ →ₜ* 𝕜ˣ) : Fˣ →* 𝕜ˣ) GeneralLinearGroup.det) H

section UnramifiedCharacter

variable {A : Type*} [Group A] [TopologicalSpace A]

omit [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))]

/-- The unramified character with value `a` at the uniformizers takes the value `a` at the
determinant of the Atkin–Lehner element of a uniformizer. -/
theorem unramifiedCharacter_det_atkinLehnerUnitGL (a : A) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    unramifiedCharacter F a (GeneralLinearGroup.det (atkinLehnerUnitGL ϖ)) = a := by
  rw [unramifiedCharacter_apply, normalizedValuation_det_atkinLehnerUnitGL hϖ, zpow_one]

/-- If `a² = 1`, the composition of the determinant and the unramified character with value `a` at
the uniformizers is trivial on the centre and on the Iwahori subgroup. -/
theorem center_sup_map_iwahori_le_ker_unramifiedCharacter_comp_det {a : A} (ha : a ^ 2 = 1) :
    𝓩 ⊔ 𝓘 ≤ ((unramifiedCharacter F a : Fˣ →* A).comp GeneralLinearGroup.det).ker :=
  fun g hg ↦ by
    obtain ⟨n, hn⟩ := even_normalizedValuation_det_of_mem_center_sup_map_iwahori hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_ofClass, unramifiedCharacter_apply,
      hn, ← two_mul, _root_.zpow_mul, zpow_ofNat, ha, _root_.one_zpow]

end UnramifiedCharacter

/-- The **Steinberg projector difference** `ζ_χ = e_H^{ξ ∘ det} - e_{Z GL₂(𝒪)}^{χ ∘ det}`
attached to a character `χ` of `Fˣ` and a measure `μ` on `GL₂(F) ⧸ Z`. Here `H` is the extended
Iwahori subgroup and `ξ` is the product of `χ` and the unramified character with value `-1` at the
uniformizers. -/
noncomputable def steinbergProjectorDifference (μ : Measure (GL (Fin 2) F ⧸ 𝓩))
    (χ : Fˣ →ₜ* 𝕜ˣ) : GL (Fin 2) F → 𝕜 :=
  characterIdempotent (extendedIwahori F) μ detChar[ξ[χ], extendedIwahori F] -
    characterIdempotent (𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)) μ detChar[χ, 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)]

variable (μ : Measure (GL (Fin 2) F ⧸ center (GL (Fin 2) F))) (χ : Fˣ →ₜ* 𝕜ˣ)

/-- The function `ζ_χ` is the difference of the two idempotents. -/
theorem steinbergProjectorDifference_apply (g : GL (Fin 2) F) :
    steinbergProjectorDifference μ χ g =
      characterIdempotent (extendedIwahori F) μ detChar[ξ[χ], extendedIwahori F] g -
        characterIdempotent (𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)) μ
          detChar[χ, 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)] g :=
  (rfl)

/-- The function `ζ_χ` vanishes outside the extended Iwahori subgroup and `Z GL₂(𝒪)`. -/
@[simp]
theorem steinbergProjectorDifference_apply_of_notMem {g : GL (Fin 2) F}
    (h : g ∉ extendedIwahori F) (h' : g ∉ 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)) :
    steinbergProjectorDifference μ χ g = 0 := by
  simp [steinbergProjectorDifference_apply, h, h']

omit [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] in
private theorem comp_det_scalar (χ' : Fˣ →ₜ* 𝕜ˣ) (c : Fˣ) :
    (χ' : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) c) =
      (χ' ^ 2) c := by
  simp [GeneralLinearGroup.det_scalar]

/-- The function `ζ_χ` transforms under the centre by the inverse of `χ²`. -/
theorem steinbergProjectorDifference_scalar_mul (c : Fˣ) (g : GL (Fin 2) F) :
    steinbergProjectorDifference μ χ (GeneralLinearGroup.scalar (Fin 2) c * g) =
      ((χ c ^ 2)⁻¹ : 𝕜ˣ) * steinbergProjectorDifference μ χ g := by
  have hc : GeneralLinearGroup.scalar (Fin 2) c ∈ 𝓩 := scalar_mem_center c
  have h₁ := characterIdempotent_mul_left (μ := μ) (ψ := detChar[ξ[χ], extendedIwahori F])
    ⟨_, center_le_extendedIwahori hc⟩ g
  have h₂ := characterIdempotent_mul_left (μ := μ)
    (ψ := detChar[χ, 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)]) ⟨_, Subgroup.mem_sup_left hc⟩ g
  rw [MonoidHom.domRestrict_apply, comp_det_scalar] at h₁ h₂
  rw [unramifiedCharacter_mul_pow neg_one_sq] at h₁
  rw [steinbergProjectorDifference_apply, h₁, h₂, ← mul_sub, steinbergProjectorDifference_apply]
  simp

/-- Twisting `χ` by a character `η` multiplies `ζ_χ` by `(η ∘ det)⁻¹`. -/
theorem steinbergProjectorDifference_mul_character (η : Fˣ →ₜ* 𝕜ˣ) (g : GL (Fin 2) F) :
    steinbergProjectorDifference μ (χ * η) g =
      ((η (GeneralLinearGroup.det g))⁻¹ : 𝕜ˣ) * steinbergProjectorDifference μ χ g := by
  have h₁ : detChar[ξ[χ * η], extendedIwahori F] =
      detChar[ξ[χ], extendedIwahori F] * detChar[η, extendedIwahori F] := by
    ext; simp [mul_assoc]
  have h₂ (H : Subgroup (GL (Fin 2) F)) : detChar[χ * η, H] = detChar[χ, H] * detChar[η, H] := by
    ext; simp
  rw [steinbergProjectorDifference_apply, h₁, h₂, characterIdempotent_mul_character,
    characterIdempotent_mul_character, ← mul_sub, steinbergProjectorDifference_apply]
  simp

omit [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] in
private theorem continuous_comp_det (χ' : Fˣ →ₜ* 𝕜ˣ) :
    Continuous ((χ' : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2))) :=
  χ'.continuous_toFun.comp GeneralLinearGroup.continuous_det

omit [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] in
private theorem continuous_domRestrict_comp_det (H : Subgroup (GL (Fin 2) F)) (χ' : Fˣ →ₜ* 𝕜ˣ) :
    Continuous detChar[χ', H] :=
  (continuous_comp_det χ').comp continuous_subtypeVal

/-- The function `ζ_χ` is continuous. -/
theorem continuous_steinbergProjectorDifference :
    Continuous (steinbergProjectorDifference μ χ) :=
  (continuous_characterIdempotent isOpen_extendedIwahori
    (continuous_domRestrict_comp_det _ _)).sub
    (continuous_characterIdempotent (isOpen_center_sup_integralGL_integer F (Fin 2))
      (continuous_domRestrict_comp_det _ χ))

/-- The function `ζ_χ` has compact support modulo the centre. -/
theorem exists_isCompact_support_steinbergProjectorDifference_subset :
    ∃ C : Set (GL (Fin 2) F), IsCompact C ∧
      Function.support (steinbergProjectorDifference μ χ) ⊆ C * (𝓩 : Set (GL (Fin 2) F)) := by
  obtain ⟨C, hC, h⟩ := exists_isCompact_extendedIwahori_subset (F := F)
  refine ⟨C ∪ integralGL 𝒪[F] F (Fin 2), hC.union (isCompact_integralGL_integer F (Fin 2)),
    fun g hg ↦ ?_⟩
  rw [Set.union_mul]
  by_cases hg' : g ∈ 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)
  · obtain ⟨k, hk, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (sup_comm 𝓩 _ ▸ hg')
    exact .inr (Set.mul_mem_mul hk hz)
  · exact .inl (h (by_contra fun h' ↦
      hg (steinbergProjectorDifference_apply_of_notMem μ χ h' hg')))

section Volume

variable [BorelSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))]

/-- The function `ζ_χ` does not vanish at `1`. -/
theorem steinbergProjectorDifference_one_ne_zero [μ.IsHaarMeasure] :
    steinbergProjectorDifference μ χ 1 ≠ 0 := by
  have ho := QuotientGroup.isOpenMap_coe (N := 𝓩) _ (isOpen_extendedIwahori (F := F))
  have h₀ := ENNReal.toReal_ne_zero.2 ⟨(ho.measure_pos μ ⟨_, 1, one_mem _, rfl⟩).ne',
    isCompact_image_extendedIwahori.measure_ne_top (μ := μ)⟩
  rw [← measureReal_def, measureReal_image_extendedIwahori] at h₀
  have hq : (1 : ℝ) < Nat.card 𝓀[F] := by exact_mod_cast one_lt_natCard_residueField (K := F)
  rw [steinbergProjectorDifference_apply, characterIdempotent_one, characterIdempotent_one,
    sub_ne_zero, Ne, _root_.inv_inj, RCLike.ofReal_inj, measureReal_image_extendedIwahori,
    measureReal_image_center_sup_integralGL]
  intro h
  linarith [mul_right_cancel₀ (right_ne_zero_of_mul h₀) h]

end Volume

section CharacterTrace

variable {μ} {χ} {η : Fˣ →ₜ* 𝕜ˣ} {f : GL (Fin 2) F ⧸ center (GL (Fin 2) F) → 𝕜}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- If `η² = ψ²`, the function `e_H^ψ · η` descends to the quotient by the centre. -/
private theorem exists_forall_eq_characterIdempotent_comp_det_mul {H : Subgroup (GL (Fin 2) F)}
    (hH : 𝓩 ≤ H) {ψ : Fˣ →ₜ* 𝕜ˣ} (hψ : η ^ 2 = ψ ^ 2) :
    ∃ f : GL (Fin 2) F ⧸ 𝓩 → 𝕜, ∀ g : GL (Fin 2) F, f g =
      characterIdempotent H μ detChar[ψ, H] g *
        ((η : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det g : 𝕜ˣ) := by
  refine exists_forall_eq_characterIdempotent_mul hH fun ⟨h, _⟩ hh ↦ ?_
  dsimp only at hh
  rw [GeneralLinearGroup.center_eq_range_scalar] at hh
  obtain ⟨c, rfl⟩ := hh
  rw [MonoidHom.domRestrict_apply, comp_det_scalar, comp_det_scalar, hψ]

/-- If `η² = χ²`, the products of `η ∘ det` with the two idempotents in `ζ_χ` descend to functions
`f₁` and `f₂` on the quotient by the centre, and `ζ_χ · (η ∘ det)` descends to `f₁ - f₂`. -/
private theorem exists_forall_eq_mul_and_sub_eq (μ : Measure (GL (Fin 2) F ⧸ 𝓩))
    (hη : η ^ 2 = χ ^ 2) :
    ∃ f₁ f₂ : GL (Fin 2) F ⧸ 𝓩 → 𝕜,
      (∀ g : GL (Fin 2) F, f₁ g = characterIdempotent (extendedIwahori F) μ
        detChar[ξ[χ], extendedIwahori F] g *
          ((η : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det g : 𝕜ˣ)) ∧
      (∀ g : GL (Fin 2) F, f₂ g = characterIdempotent (𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)) μ
        detChar[χ, 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)] g *
          ((η : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det g : 𝕜ˣ)) ∧
      ∀ g : GL (Fin 2) F,
        f₁ g - f₂ g = steinbergProjectorDifference μ χ g * η (GeneralLinearGroup.det g) := by
  obtain ⟨f₁, h₁⟩ := exists_forall_eq_characterIdempotent_comp_det_mul (μ := μ)
    center_le_extendedIwahori (hη.trans (unramifiedCharacter_mul_pow neg_one_sq χ).symm)
  obtain ⟨f₂, h₂⟩ := exists_forall_eq_characterIdempotent_comp_det_mul (μ := μ)
    (le_sup_left : 𝓩 ≤ 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)) hη
  refine ⟨f₁, f₂, h₁, h₂, fun g ↦ ?_⟩
  simp only [h₁, h₂, ← sub_mul, steinbergProjectorDifference_apply, MonoidHom.comp_apply,
    MonoidHom.coe_ofClass]

/-- If `η² = χ²`, the function `ζ_χ · (η ∘ det)` descends to the quotient by the centre. This
supplies the function `f` in `TauCeti.GL2.integral_steinbergProjectorDifference_mul_eq_neg_one` and
`TauCeti.GL2.integral_steinbergProjectorDifference_mul_eq_zero`. -/
theorem exists_forall_eq_steinbergProjectorDifference_mul (μ : Measure (GL (Fin 2) F ⧸ 𝓩))
    (hη : η ^ 2 = χ ^ 2) :
    ∃ f : GL (Fin 2) F ⧸ 𝓩 → 𝕜, ∀ g : GL (Fin 2) F,
      f g = steinbergProjectorDifference μ χ g * η (GeneralLinearGroup.det g) :=
  have ⟨f₁, f₂, _, _, h⟩ := exists_forall_eq_mul_and_sub_eq μ hη
  ⟨f₁ - f₂, h⟩

variable [BorelSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] [μ.IsHaarMeasure]

/-- The integral of `f₁ - f₂` is the difference of the integrals, for the products `f₁` and `f₂` of
`η ∘ det` with the two idempotents in `ζ_χ`. -/
private theorem integral_eq_sub {f₁ f₂ : GL (Fin 2) F ⧸ 𝓩 → 𝕜}
    (h₁ : ∀ g : GL (Fin 2) F, f₁ g = characterIdempotent (extendedIwahori F) μ
      detChar[ξ[χ], extendedIwahori F] g * ((η : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det g : 𝕜ˣ))
    (h₂ : ∀ g : GL (Fin 2) F, f₂ g = characterIdempotent (𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)) μ
      detChar[χ, 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)] g *
        ((η : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det g : 𝕜ˣ))
    (hf : ∀ g : GL (Fin 2) F, f g = f₁ g - f₂ g) :
    ∫ q, f q ∂μ = ∫ q, f₁ q ∂μ - ∫ q, f₂ q ∂μ := by
  rw [← integral_sub
    (integrable_characterIdempotent_mul isOpen_extendedIwahori isCompact_image_extendedIwahori
      (continuous_domRestrict_comp_det _ _) (continuous_comp_det η) h₁)
    (integrable_characterIdempotent_mul (isOpen_center_sup_integralGL_integer F (Fin 2))
      (isCompact_image_center_sup_integralGL_integer F (Fin 2))
      (continuous_domRestrict_comp_det _ _) (continuous_comp_det η) h₂)]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  induction q using QuotientGroup.induction_on with
  | H g =>
    exact hf g

/-- The function `ζ_χ` acts by `-1` on the one-dimensional representation `χ ∘ det`. -/
theorem integral_steinbergProjectorDifference_mul_eq_neg_one
    (hf : ∀ g : GL (Fin 2) F, f g = steinbergProjectorDifference μ χ g *
      χ (GeneralLinearGroup.det g)) : ∫ q, f q ∂μ = -1 := by
  obtain ⟨f₁, f₂, h₁, h₂, h⟩ := exists_forall_eq_mul_and_sub_eq (χ := χ) μ rfl
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  rw [integral_eq_sub h₁ h₂ fun g ↦ (hf g).trans (h g).symm,
    integral_characterIdempotent_mul_eq_one_of_isOpen
    (isOpen_center_sup_integralGL_integer F (Fin 2))
    (isCompact_image_center_sup_integralGL_integer F (Fin 2)) h₂
      fun h ↦ (MonoidHom.domRestrict_apply _ _ h).symm,
    integral_characterIdempotent_mul_eq_zero h₁
      (h := ⟨_, atkinLehnerUnitGL_mem_extendedIwahori hϖ⟩) ?_, zero_sub]
  simp [unramifiedCharacter_det_atkinLehnerUnitGL (-1 : 𝕜ˣ) hϖ, -unramifiedCharacter_apply,
    -det_atkinLehnerUnitGL]

/-- If `ζ_χ · (η ∘ det)` descends to the quotient by the centre, then `η² = χ²`. -/
theorem sq_eq_sq_of_forall_eq_steinbergProjectorDifference_mul
    (hf : ∀ g : GL (Fin 2) F, f g = steinbergProjectorDifference μ χ g *
      η (GeneralLinearGroup.det g)) : η ^ 2 = χ ^ 2 := by
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  have hc : ((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) F) : GL (Fin 2) F ⧸ 𝓩) =
      (1 : GL (Fin 2) F) :=
    (QuotientGroup.eq_one_iff _).2 (scalar_mem_center c)
  have h1 : steinbergProjectorDifference μ χ (GeneralLinearGroup.scalar (Fin 2) c) =
      ((χ c ^ 2)⁻¹ : 𝕜ˣ) * steinbergProjectorDifference μ χ 1 := by
    simpa using steinbergProjectorDifference_scalar_mul μ χ c 1
  have h2 : (η (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) c)) : 𝕜ˣ) = η c ^ 2 := by
    simp [GeneralLinearGroup.det_scalar]
  have h3 : steinbergProjectorDifference μ χ (GeneralLinearGroup.scalar (Fin 2) c) *
      (η c ^ 2 : 𝕜ˣ) = steinbergProjectorDifference μ χ 1 := by
    rw [← h2, ← hf, hc, hf]
    simp
  -- Cancel the nonzero value `ζ_χ(1)`.
  have h4 : (((χ c ^ 2)⁻¹ * η c ^ 2 : 𝕜ˣ) : 𝕜) = 1 := by
    refine mul_right_cancel₀ (steinbergProjectorDifference_one_ne_zero μ χ) ?_
    rw [Units.val_mul]
    linear_combination h3 - (η c ^ 2 : 𝕜ˣ) * h1
  simpa using (inv_mul_eq_one.1 (Units.ext h4)).symm

/-- The function `ζ_χ · (η ∘ det)` descends to the quotient by the centre exactly when `η² = χ²`,
that is when `η ∘ det` and `χ ∘ det` have the same central character. -/
theorem exists_forall_eq_steinbergProjectorDifference_mul_iff :
    (∃ f : GL (Fin 2) F ⧸ 𝓩 → 𝕜, ∀ g : GL (Fin 2) F,
      f g = steinbergProjectorDifference μ χ g * η (GeneralLinearGroup.det g)) ↔ η ^ 2 = χ ^ 2 :=
  ⟨fun ⟨_, hf⟩ ↦ sq_eq_sq_of_forall_eq_steinbergProjectorDifference_mul hf,
    exists_forall_eq_steinbergProjectorDifference_mul μ⟩

/-- The function `ζ_χ` acts by `0` on the one-dimensional representations `η ∘ det` with `η ≠ χ` and
the same central character as `χ ∘ det`. The condition `η² = χ²` on the central characters holds
because `ζ_χ · (η ∘ det)` descends to a function `f` on the quotient by the centre. -/
theorem integral_steinbergProjectorDifference_mul_eq_zero (hne : η ≠ χ)
    (hf : ∀ g : GL (Fin 2) F, f g = steinbergProjectorDifference μ χ g *
      η (GeneralLinearGroup.det g)) : ∫ q, f q ∂μ = 0 := by
  have hη := sq_eq_sq_of_forall_eq_steinbergProjectorDifference_mul hf
  obtain ⟨f₁, f₂, h₁, h₂, h⟩ := exists_forall_eq_mul_and_sub_eq μ hη
  rw [integral_eq_sub h₁ h₂ fun g ↦ (hf g).trans (h g).symm]
  by_cases hu : ∀ u : Fˣ, valuation F (u : F) = 1 → η u = χ u
  · obtain rfl := (eq_or_eq_unramifiedCharacter_neg_one_mul hη hu).resolve_left hne
    rw [integral_characterIdempotent_mul_eq_one_of_isOpen isOpen_extendedIwahori
        isCompact_image_extendedIwahori h₁ fun h ↦ (MonoidHom.domRestrict_apply _ _ h).symm,
      integral_characterIdempotent_mul_eq_one_of_isOpen
        (isOpen_center_sup_integralGL_integer F (Fin 2))
        (isCompact_image_center_sup_integralGL_integer F (Fin 2)) h₂ ?_, sub_self]
    rintro ⟨g, hg⟩
    obtain ⟨z, hz, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    rw [GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨c, rfl⟩ := hz
    have hk' : valuation F (GeneralLinearGroup.det k : F) = 1 := by
      rw [GeneralLinearGroup.val_det_apply, valuation_det_eq_one_of_mem_integralGL_integer hk]
    have h1 := DFunLike.congr_fun hη c
    simp only [pow_apply] at h1
    simp only [MonoidHom.domRestrict_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass]
    rw [map_mul, map_mul, map_mul, GeneralLinearGroup.det_scalar, hu _ hk', map_pow, map_pow]
    simpa using h1
  · push Not at hu
    obtain ⟨u, hu, hne⟩ := hu
    have hK : GeneralLinearGroup.diagonal ![u, 1] ∈ integralGL 𝒪[F] F (Fin 2) :=
      diagGL_mem_integralGL_integer_iff.2 (by simp [Fin.forall_fin_two, hu])
    have hI : GeneralLinearGroup.diagonal ![u, 1] ∈ extendedIwahori F :=
      map_iwahori_le_extendedIwahori
        ((mem_map_iwahori_integer_fin_two_iff_of_mem_integralGL hK).2 (by simp))
    have hdet : GeneralLinearGroup.det (GeneralLinearGroup.diagonal ![u, 1]) = u := by
      simp [det_diagGL]
    have h1 := unramifiedCharacter_apply_of_valuation_eq_one (-1 : 𝕜ˣ) hu
    rw [integral_characterIdempotent_mul_eq_zero h₁ (h := ⟨_, hI⟩)
        (by simpa [hdet, h1, -unramifiedCharacter_apply] using hne),
      integral_characterIdempotent_mul_eq_zero h₂ (h := ⟨_, Subgroup.mem_sup_right hK⟩)
        (by simpa [hdet] using hne), sub_self]

end CharacterTrace

section ConstantTerm

variable [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]

omit [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] in
/-- For `p` and `r` in `𝒪`, the set of `x ∈ 𝒪` such that `p (r - x p)` lies in the maximal ideal is
`𝒪` if `p` lies in the maximal ideal, and a residue class modulo the maximal ideal otherwise. -/
private theorem measureReal_setOf_valuation_mul_sub_lt_one {p r : F} (hp : valuation F p ≤ 1)
    (hr : valuation F r ≤ 1) :
    ν.real {x | valuation F x ≤ 1 ∧ valuation F (p * (r - x * p)) < 1} =
      if valuation F p < 1 then ν.real 𝒪[F] else (Nat.card 𝓀[F] : ℝ)⁻¹ * ν.real 𝒪[F] := by
  split_ifs with h
  · congr 1
    ext x
    refine and_iff_left_of_imp fun hx ↦ ?_
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le h ((valuation F).map_sub_le hr ?_)
    rw [map_mul]
    exact mul_le_one hx hp
  · have hp1 : valuation F p = 1 := hp.antisymm (not_lt.1 h)
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
    have hm : ν.real {x | valuation F x < 1} = (Nat.card 𝓀[F] : ℝ)⁻¹ * ν.real 𝒪[F] := by
      rw [measureReal_def, ν.addHaar_setOf_valuation_lt_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, measureReal_def]
    rw [← hm, measureReal_def, measureReal_def,
      ← measure_preimage_add_right ν (-(r / p)) {x | valuation F x < 1}]
    congr 2
    ext x
    have hx : p * (r - x * p) = -(p * p) * (x + -(r / p)) := by field
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hx, map_mul, Valuation.map_neg, map_mul, hp1, one_mul, one_mul]
    refine and_iff_right_of_imp fun h ↦ ?_
    have h1 := (valuation F).map_add_le h.le (show valuation F (r / p) ≤ 1 by simp [hp1, hr])
    simpa using h1

omit [MeasurableSpace F] [BorelSpace F] in
/-- The values of `ζ_χ` at the matrices `k⁻¹ diag(t₀, t₁) !![1, x; 0, 1] k` for `k ∈ GL₂(𝒪)` and
`v(t₀) = v(t₁)`. -/
private theorem steinbergProjectorDifference_inv_mul_mul {k : GL (Fin 2) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin 2)) {t : Fin 2 → Fˣ}
    (ht : valuation F (t 0) = valuation F (t 1)) (x : F) :
    steinbergProjectorDifference μ χ
        (k⁻¹ * (GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x) * k) =
      ((χ (t 0 * t 1))⁻¹ : 𝕜ˣ) *
        ({x | valuation F x ≤ 1 ∧ valuation F
            (k 1 0 * ((t 1 / t 0 - 1) * k 0 0 - x * k 1 0)) < 1}.indicator (fun _ ↦
              ((μ.real ((↑) '' (extendedIwahori F : Set (GL (Fin 2) F))) : ℝ) : 𝕜)⁻¹) x -
          (𝒪[F] : Set F).indicator (fun _ ↦ ((μ.real ((↑) '' ((𝓩 ⊔ integralGL 𝒪[F] F (Fin 2) :
            Subgroup (GL (Fin 2) F)) : Set (GL (Fin 2) F))) : ℝ) : 𝕜)⁻¹) x) := by
  set g := k⁻¹ * (GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x) * k with hg
  have hdet : GeneralLinearGroup.det g = t 0 * t 1 := by
    rw [hg, map_mul, map_mul, map_mul, map_inv, inv_mul_cancel_comm, det_diagGL]
    ext
    simp
  -- The two characters agree at `t₀ t₁`, which has even valuation.
  have hu : unramifiedCharacter F (-1 : 𝕜ˣ) (t 0 * t 1) = 1 := by
    have h1 : unramifiedCharacter F (-1 : 𝕜ˣ) (t 0 / t 1) = 1 :=
      unramifiedCharacter_apply_of_valuation_eq_one _ (by simp [ht])
    rw [map_div, div_eq_one] at h1
    rw [map_mul, h1, unramifiedCharacter_apply, ← mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow]
  have hH : g ∈ extendedIwahori F ↔ x ∈ {x | valuation F x ≤ 1 ∧ valuation F
      (k 1 0 * ((t 1 / t 0 - 1) * k 0 0 - x * k 1 0)) < 1} := by
    rw [inv_mul_mul_mem_extendedIwahori_iff_of_mem_integralGL hk, and_iff_right ht,
      Set.mem_ofPred_eq]
  have hK : g ∈ 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2) ↔ x ∈ (𝒪[F] : Set F) := by
    rw [inv_mul_mul_mem_center_sup_integralGL_integer_iff hk, and_iff_right ht, SetLike.mem_coe,
      Valuation.mem_integer_iff]
  rw [steinbergProjectorDifference_apply, mul_sub]
  congr 1
  · by_cases h : g ∈ extendedIwahori F
    · rw [characterIdempotent_apply_coe ⟨g, h⟩, Set.indicator_of_mem (hH.1 h), mul_comm]
      simp [hdet, hu, -unramifiedCharacter_apply, -map_mul]
    · rw [characterIdempotent_apply_of_notMem h, Set.indicator_of_notMem (hH.not.1 h), mul_zero]
  · by_cases h : g ∈ 𝓩 ⊔ integralGL 𝒪[F] F (Fin 2)
    · rw [characterIdempotent_apply_coe ⟨g, h⟩, Set.indicator_of_mem (hK.1 h), mul_comm]
      simp [hdet, -map_mul]
    · rw [characterIdempotent_apply_of_notMem h, Set.indicator_of_notMem (hK.not.1 h), mul_zero]

omit [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] in
/-- The Iwahori subgroup has index `q + 1` in `GL₂(𝒪)`, so a function equal to `a` on it and to `b`
off it has mean value `(a + q b) / (q + 1)`. -/
private theorem integral_ite_valuation_lt_one [MeasurableSpace (integralGL 𝒪[F] F (Fin 2))]
    [BorelSpace (integralGL 𝒪[F] F (Fin 2))] (κ : Measure (integralGL 𝒪[F] F (Fin 2)))
    [κ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts κ] (a b : ℝ) :
    ∫ k : integralGL 𝒪[F] F (Fin 2),
        (if valuation F ((k : GL (Fin 2) F) 1 0) < 1 then a else b) ∂κ =
      κ.real Set.univ * ((a + Nat.card 𝓀[F] * b) / (Nat.card 𝓀[F] + 1)) := by
  set I' : Subgroup (integralGL 𝒪[F] F (Fin 2)) := (𝓘).subgroupOf (integralGL 𝒪[F] F (Fin 2))
  have hmem (k : integralGL 𝒪[F] F (Fin 2)) : valuation F ((k : GL (Fin 2) F) 1 0) < 1 ↔ k ∈ I' :=
    (mem_map_iwahori_integer_fin_two_iff_of_mem_integralGL k.property).symm
  have hI' : MeasurableSet (I' : Set (integralGL 𝒪[F] F (Fin 2))) := by
    have hf : Continuous fun k : integralGL 𝒪[F] F (Fin 2) ↦ (k : GL (Fin 2) F) 1 0 :=
      (Units.continuous_val.comp continuous_subtypeVal).matrix_elem 1 0
    convert hf.measurable measurableSet_setOf_valuation_lt_one using 1
    ext k
    exact (hmem k).symm
  have hindex : I'.index = Nat.card 𝓀[F] + 1 := by
    -- `Subgroup.relIndex` is by definition the index of `Subgroup.subgroupOf`.
    rw [← index_iwahori_fin_two, ← (algebraMap 𝒪[F] F).relIndex_map_iwahori, Subgroup.relIndex]
  have : I'.FiniteIndex := ⟨hindex ▸ Nat.succ_ne_zero _⟩
  have : CompactSpace (integralGL 𝒪[F] F (Fin 2)) :=
    isCompact_iff_compactSpace.1 (isCompact_integralGL_integer F (Fin 2))
  have hκ : κ.real Set.univ = (Nat.card 𝓀[F] + 1) * κ.real I' := by
    rw [measureReal_def, ← I'.index_mul_measure hI' κ, hindex, ENNReal.toReal_mul, measureReal_def]
    norm_cast
  have h (k : integralGL 𝒪[F] F (Fin 2)) :
      (if valuation F ((k : GL (Fin 2) F) 1 0) < 1 then a else b) =
        (I' : Set (integralGL 𝒪[F] F (Fin 2))).indicator (fun _ ↦ a - b) k + b := by
    by_cases hk : k ∈ I'
    · rw [ite_eq_left ((hmem k).2 hk), Set.indicator_of_mem hk, sub_add_cancel]
    · rw [ite_eq_right ((hmem k).not.2 hk), Set.indicator_of_notMem hk, zero_add]
  simp only [h]
  rw [integral_add ((integrable_indicator_iff hI').2 (integrableOn_const (measure_ne_top _ _)))
    (integrable_const _), integral_indicator_const _ hI', integral_const, hκ, smul_eq_mul,
    smul_eq_mul]
  field

variable [BorelSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] [μ.IsMulLeftInvariant]

/-- The volume of the Iwahori subgroup modulo the centre. -/
local notation "u" => μ.real ((↑) '' (𝓘 : Set (GL (Fin 2) F)))

/-- The integral of `ζ_χ` over the matrices `k⁻¹ diag(t₀, t₁) !![1, x; 0, 1] k` with `x ∈ F`, for
`k ∈ GL₂(𝒪)` and `v(t₀) = v(t₁)`, only depends on whether `k` lies in the Iwahori subgroup. -/
private theorem integral_steinbergProjectorDifference_inv_mul_mul {k : GL (Fin 2) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin 2)) {t : Fin 2 → Fˣ}
    (ht : valuation F (t 0) = valuation F (t 1)) :
    ∫ x : F, steinbergProjectorDifference μ χ
        (k⁻¹ * (GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x) * k) ∂ν =
      ((χ (t 0 * t 1))⁻¹ : 𝕜ˣ) *
        ((if valuation F (k 1 0) < 1 then
          ν.real 𝒪[F] * (2 * u)⁻¹ - ν.real 𝒪[F] * ((Nat.card 𝓀[F] + 1) * u)⁻¹ else
          (Nat.card 𝓀[F] : ℝ)⁻¹ * ν.real 𝒪[F] * (2 * u)⁻¹ -
            ν.real 𝒪[F] * ((Nat.card 𝓀[F] + 1) * u)⁻¹ : ℝ) : 𝕜) := by
  have hent (i j) : valuation F (k i j) ≤ 1 := (mem_integralGL_integer_iff.1 hk).1 i j
  have hr : valuation F ((t 1 / t 0 - 1) * k 0 0) ≤ 1 := by
    rw [map_mul]
    exact mul_le_one ((valuation F).map_sub_le (by simp [ht]) (by simp)) (hent 0 0)
  have hO : MeasurableSet (𝒪[F] : Set F) := Valuation.isOpen_integer.measurableSet
  have hOt : ν 𝒪[F] ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_ne_top
  have hS : MeasurableSet {x | valuation F x ≤ 1 ∧ valuation F
      (k 1 0 * ((t 1 / t 0 - 1) * k 0 0 - x * k 1 0)) < 1} := by
    have hf : Measurable fun x : F ↦ k 1 0 * ((t 1 / t 0 - 1) * k 0 0 - x * k 1 0) := by fun_prop
    exact hO.inter (hf measurableSet_setOf_valuation_lt_one)
  have hSt : ν {x | valuation F x ≤ 1 ∧ valuation F
      (k 1 0 * ((t 1 / t 0 - 1) * k 0 0 - x * k 1 0)) < 1} ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx ↦ hx.1) hOt
  simp only [steinbergProjectorDifference_inv_mul_mul μ χ hk ht,
    measureReal_image_extendedIwahori, measureReal_image_center_sup_integralGL]
  rw [integral_const_mul, integral_sub ((integrable_indicator_iff hS).2 (integrableOn_const hSt))
    ((integrable_indicator_iff hO).2 (integrableOn_const hOt)), integral_indicator_const _ hS,
    integral_indicator_const _ hO, measureReal_setOf_valuation_mul_sub_lt_one ν (hent 1 0) hr]
  split_ifs <;> simp [RCLike.real_smul_eq_coe_mul]

/-- **The averaged constant term of the Steinberg projector difference vanishes.** For every
diagonal matrix `diag(t₀, t₁)`, the integral of `ζ_χ(k⁻¹ diag(t₀, t₁) !![1, x; 0, 1] k)` over
`x ∈ F` and `k ∈ GL₂(𝒪)` is zero. -/
theorem integral_integral_steinbergProjectorDifference_eq_zero
    [MeasurableSpace (integralGL 𝒪[F] F (Fin 2))] [BorelSpace (integralGL 𝒪[F] F (Fin 2))]
    (κ : Measure (integralGL 𝒪[F] F (Fin 2))) [κ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts κ]
    (t : Fin 2 → Fˣ) :
    ∫ k : integralGL 𝒪[F] F (Fin 2), ∫ x : F, steinbergProjectorDifference μ χ
      ((k : GL (Fin 2) F)⁻¹ *
        (GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x) * k) ∂ν ∂κ = 0 := by
  by_cases ht : valuation F (t 0) = valuation F (t 1)
  swap
  · refine integral_eq_zero_of_ae (.of_forall fun k ↦
      integral_eq_zero_of_ae (.of_forall fun x ↦ ?_))
    refine steinbergProjectorDifference_apply_of_notMem μ χ (fun h ↦ ht ?_) fun h ↦ ht ?_
    · exact ((inv_mul_mul_mem_extendedIwahori_iff_of_mem_integralGL k.property t x).1 h).1
    · exact ((inv_mul_mul_mem_center_sup_integralGL_integer_iff k.property).1 h).1
  simp only [integral_steinbergProjectorDifference_inv_mul_mul μ χ ν (Subtype.property _) ht]
  rw [integral_const_mul, integral_ofReal]
  have hq : (Nat.card 𝓀[F] : ℝ) ≠ 0 := by exact_mod_cast natCard_residueField_pos.ne'
  have hq1 : (Nat.card 𝓀[F] + 1 : ℝ) ≠ 0 := by positivity
  -- The volume `1` of the Iwahori subgroup and `q` of its complement balance the two values.
  have hzero : (ν.real 𝒪[F] * (2 * u)⁻¹ - ν.real 𝒪[F] * ((Nat.card 𝓀[F] + 1) * u)⁻¹ +
      Nat.card 𝓀[F] * ((Nat.card 𝓀[F] : ℝ)⁻¹ * ν.real 𝒪[F] * (2 * u)⁻¹ -
        ν.real 𝒪[F] * ((Nat.card 𝓀[F] + 1) * u)⁻¹)) / (Nat.card 𝓀[F] + 1) = 0 := by
    simp only [mul_inv]
    field_simp
    ring
  rw [integral_ite_valuation_lt_one, hzero, mul_zero, RCLike.ofReal_zero, mul_zero]

end ConstantTerm

end TauCeti.GL2
