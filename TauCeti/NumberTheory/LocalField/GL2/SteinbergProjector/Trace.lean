/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.NumberTheory.LocalField.GL2.SteinbergProjector
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterIdempotent
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.GroupTheory.Index.DomRestrict
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.GeneralLinear
import TauCeti.RepresentationTheory.Smooth.Iwahori.GL2.Steinberg

/-!
# The traces of the Steinberg projector difference

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, let `Z` be the centre of
`GL₂(F)`, and let `χ` be a continuous character of `Fˣ` with values in `ℝ` or `ℂ`. The Steinberg
projector difference (`TauCeti.GL2.steinbergProjectorDifference`) is the function

`ζ_χ = e_H^{ξ ∘ det} - e_{Z GL₂(𝒪)}^{χ ∘ det}`

on `GL₂(F)`, where `H` is the extended Iwahori subgroup and `ξ` is the product of `χ` and the
unramified character with value `-1` at the uniformizers. This file computes its trace on the
irreducible smooth representations `ρ` of `GL₂(F)` with finite-dimensional invariants on which `Z`
acts through `χ ∘ det`. It is

* `1` if `ρ` is the twist `St ⊗ (χ ∘ det)` of the Steinberg representation,
* `-1` if `ρ` is the character `χ ∘ det`,
* `0` otherwise.

Jacquet and Langlands use `ζ_χ` as a test function in the comparison of the trace formulas of `GL₂`
and of a quaternion algebra, at the places where the algebra ramifies. On the representations that
are not one-dimensional, it selects the one which corresponds to the character `χ ∘ Nrd` of the
multiplicative group of the quaternion algebra.

The two idempotents act by projections, so the trace of `ζ_χ` is the dimension of the space of
vectors on which `H` acts through `ξ ∘ det`, minus the dimension of the space of those on which
`Z GL₂(𝒪)` acts through `χ ∘ det`. For the twist `ρ'` of `ρ` by `χ⁻¹ ∘ det`, these are the
`-1`-eigenspace of an Atkin–Lehner element on the Iwahori-fixed vectors, and the space of
`GL₂(𝒪)`-fixed vectors. The difference of their dimensions is computed in
`TauCeti.RepresentationTheory.Smooth.Iwahori.GL2.Steinberg`.

## Main definitions

* `TauCeti.GL2.steinbergProjectorDifferenceMod`: the function `ζ_χ` as an element of the space
  `LocallyConstant.compactlySupportedMod` of test functions with a central character.

## Main results

* `TauCeti.GL2.charEigenspace_extendedIwahori`: the vectors on which `H` acts through `ξ ∘ det`, in
  terms of the twist.
* `TauCeti.GL2.traceDistributionMod_steinbergProjectorDifferenceMod_eq_sub`: the trace of `ζ_χ` as
  a difference of dimensions, for `ρ` not necessarily irreducible.
* `TauCeti.GL2.traceDistributionMod_steinbergProjectorDifferenceMod`: the trace of `ζ_χ` on an
  irreducible representation.
* `TauCeti.GL2.traceDistributionMod_steinbergProjectorDifferenceMod_eq_zero`,
  `TauCeti.GL2.traceDistributionMod_steinbergProjectorDifferenceMod_eq_one`,
  `TauCeti.GL2.traceDistributionMod_steinbergProjectorDifferenceMod_ofLinearCharacter`: its values
  on the other infinite-dimensional representations, on `St ⊗ (χ ∘ det)`, and on the characters
  `η ∘ det`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
-/

public section

noncomputable section

open HeckeRing.GLn LocallyConstant Matrix MeasureTheory Representation Subgroup TauCeti
  TauCeti.HaarMeasureWithValues ValuativeRel

namespace TauCeti.GL2

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "𝓩" => center (GL (Fin 2) F)

/-- The Iwahori subgroup of `GL₂(F)`. -/
local notation "𝓘" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori (Fin 2) 𝒪[F])

/-- The maximal compact subgroup `GL₂(𝒪[F])` of `GL₂(F)`. -/
local notation "𝓚" => integralGL 𝒪[F] F (Fin 2)

section Eigenspace

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL (Fin 2) F) V} {η : GL (Fin 2) F →* kˣ}

/-- Let `ε` be a character of `GL₂(F)` which is trivial on the Iwahori subgroup `I` and is `-1` at
the Atkin–Lehner element `w_ϖ` of a uniformizer. Then, for every character `η` of `GL₂(F)`, the
vectors on which the extended Iwahori subgroup acts through `ε η` are the vectors of the twist
`ρ ⊗ η⁻¹` which are fixed by `I` and on which `w_ϖ` acts by `-1`. -/
theorem charEigenspace_extendedIwahori {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {ε : GL (Fin 2) F →* kˣ} (hε : 𝓘 ≤ ε.ker) (hw : ε (atkinLehnerUnitGL ϖ) = -1) :
    charEigenspace (ρ.comp (extendedIwahori F).subtype) ((ε * η).domRestrict (extendedIwahori F)) =
      Module.End.eigenspace (charTwist η⁻¹ ρ (atkinLehnerUnitGL ϖ)) (-1) ⊓
        invariants ((charTwist η⁻¹ ρ).comp (𝓘).subtype) := by
  ext v
  set σ := charTwist η⁻¹ ρ with hσ
  -- On `H` the two characters differ by `ε`.
  have h (g : GL (Fin 2) F) : ρ g v = ((ε * η) g : k) • v ↔ σ g v = (ε g : k) • v := by
    rw [hσ, charTwist_inv_apply_eq_iff, smul_smul, ← Units.val_mul, mul_comm, _root_.mul_apply]
  have hεZ : 𝓩 ≤ ε.ker := center_le_of_map_iwahori_le hϖ hε <| by
    rw [MonoidHom.mem_ker, map_mul, hw, neg_one_mul, neg_neg]
  have hZI (g) (hg : g ∈ 𝓩 ⊔ 𝓘) : ((ε g : kˣ) : k) = 1 := by
    rw [MonoidHom.mem_ker.1 (sup_le hεZ hε hg), Units.val_one]
  simp only [mem_charEigenspace_iff, Subtype.forall, Submodule.mem_inf, MonoidHom.comp_apply,
    Subgroup.subtype_apply, MonoidHom.domRestrict_apply, h, Module.End.mem_eigenspace_iff,
    mem_invariants]
  refine ⟨fun H ↦ ⟨?_, fun g hg ↦ ?_⟩, fun ⟨Hw, HI⟩ ↦ ?_⟩
  · simpa [hw] using H _ (atkinLehnerUnitGL_mem_extendedIwahori hϖ)
  · simpa [hZI g (mem_sup_right hg)] using H g (map_iwahori_le_extendedIwahori hg)
  · have hst (g) (hg : g ∈ 𝓩 ⊔ 𝓘) : σ g v = v := by
      have hI : 𝓘 ≤ σ.stabilizer v := fun i hi ↦ mem_stabilizer.2 (HI i hi)
      have hww : atkinLehnerUnitGL ϖ * atkinLehnerUnitGL ϖ ∈ σ.stabilizer v :=
        mem_stabilizer.2 (by simp [-atkinLehnerUnitGL_mul_self, mul_apply_eq_comp, Hw])
      exact mem_stabilizer.1 (sup_le (center_le_of_map_iwahori_le hϖ hI hww) hI hg)
    intro g hg
    rcases (mem_extendedIwahori_iff hϖ).1 hg with hg | hg
    · rw [hst g hg, hZI g hg, one_smul]
    · have h1 := hst _ hg
      have h2 := hZI _ hg
      rw [map_mul, mul_apply_eq_comp, Hw, map_smul, neg_one_smul, neg_eq_iff_eq_neg] at h1
      rw [map_mul, hw, mul_neg_one, Units.val_neg, neg_eq_iff_eq_neg] at h2
      rw [h1, h2, neg_one_smul]

end Eigenspace

section Trace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The product of a character `χ` of `Fˣ` and the unramified character with value `-1` at the
uniformizers. -/
local notation "ξ[" χ "]" => (unramifiedCharacter F (-1 : 𝕜ˣ) * χ : Fˣ →ₜ* 𝕜ˣ)

/-- The restriction to a subgroup `H` of the character `χ ∘ det` of `GL₂(F)`. -/
local notation "detChar[" χ ", " H "]" =>
  MonoidHom.domRestrict (MonoidHom.comp ((χ : Fˣ →ₜ* 𝕜ˣ) : Fˣ →* 𝕜ˣ) GeneralLinearGroup.det) H

/-- The Steinberg representation of `GL₂(F)`. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) 𝕜 𝕜 ∅

private theorem isSmoothCharacter_domRestrict_comp_det (χ : Fˣ →ₜ* 𝕜ˣ)
    (H : Subgroup (GL (Fin 2) F)) : IsSmoothCharacter detChar[χ, H] :=
  (χ.isSmoothCharacter.comp GeneralLinearGroup.continuous_det).comp continuous_subtypeVal

private theorem domRestrict_center_eq_unramifiedCharacter_mul (χ : Fˣ →ₜ* 𝕜ˣ) (z : 𝓩) :
    detChar[χ, 𝓩] z = detChar[ξ[χ], extendedIwahori F]
      ⟨z, center_le_extendedIwahori z.property⟩ := by
  have h := MonoidHom.mem_ker.1
    (center_sup_map_iwahori_le_ker_unramifiedCharacter_comp_det (neg_one_sq (R := 𝕜ˣ))
      (mem_sup_left z.property))
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass] at h
  simp [h, -unramifiedCharacter_apply]

omit [IsNonarchimedeanLocalField F] in
private theorem domRestrict_center_eq (χ : Fˣ →ₜ* 𝕜ˣ) (z : 𝓩) :
    detChar[χ, 𝓩] z =
      detChar[χ, 𝓩 ⊔ 𝓚] ⟨z, (le_sup_left : 𝓩 ≤ 𝓩 ⊔ 𝓚) z.property⟩ := by
  simp

variable [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))]
  (μ : Measure (GL (Fin 2) F ⧸ center (GL (Fin 2) F))) (χ : Fˣ →ₜ* 𝕜ˣ)

/-- **The Steinberg projector difference as a test function.** The function `ζ_χ`
(`TauCeti.GL2.steinbergProjectorDifference`) is locally constant, has compact support modulo the
centre, and transforms under the centre by the inverse of `χ ∘ det`. -/
def steinbergProjectorDifferenceMod : compactlySupportedMod (detChar[χ, 𝓩])⁻¹ :=
  characterIdempotentMod (extendedIwahori F) μ isOpen_extendedIwahori
      isCompact_image_extendedIwahori
      (ψ := detChar[ξ[χ], extendedIwahori F])
      (isSmoothCharacter_domRestrict_comp_det _ _) center_le_extendedIwahori
      (domRestrict_center_eq_unramifiedCharacter_mul χ) -
    characterIdempotentMod (𝓩 ⊔ 𝓚) μ (isOpen_center_sup_integralGL_integer F (Fin 2))
      (isCompact_image_center_sup_integralGL_integer F (Fin 2))
      (ψ := detChar[χ, 𝓩 ⊔ 𝓚])
      (isSmoothCharacter_domRestrict_comp_det _ _) le_sup_left
      (domRestrict_center_eq χ)

@[simp]
theorem coe_steinbergProjectorDifferenceMod :
    ⇑(steinbergProjectorDifferenceMod μ χ : LocallyConstant (GL (Fin 2) F) 𝕜) =
      steinbergProjectorDifference μ χ :=
  funext fun g ↦ by
    simp [steinbergProjectorDifferenceMod, steinbergProjectorDifference_apply]

variable [BorelSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))] [μ.IsHaarMeasure] {χ}
  (hG : HasCofinalUnitProOrder 𝕜 (GL (Fin 2) F))

section Representation

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 (GL (Fin 2) F) V}
  [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]

/-- **The trace of the Steinberg projector difference as a difference of dimensions**: of the space
of vectors on which the extended Iwahori subgroup acts through `ξ ∘ det`, where `ξ` is the product
of `χ` and the unramified character with value `-1` at the uniformizers, and of the space of vectors
on which `Z GL₂(𝒪)` acts through `χ ∘ det`. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod_eq_sub
    (hρ : ∀ (z : 𝓩) v, ρ z v = detChar[χ, 𝓩] z • v) :
    ρ.traceDistributionMod hρ hG (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) =
      Module.finrank 𝕜 (charEigenspace (ρ.comp (extendedIwahori F).subtype)
        detChar[ξ[χ], extendedIwahori F]) -
      Module.finrank 𝕜 (charEigenspace (ρ.comp (𝓩 ⊔ 𝓚).subtype) detChar[χ, 𝓩 ⊔ 𝓚]) := by
  rw [steinbergProjectorDifferenceMod, map_sub, LinearMap.sub_apply,
    traceDistributionMod_characterIdempotentMod, traceDistributionMod_characterIdempotentMod]

open scoped Classical in
/-- **The trace of the Steinberg projector difference `ζ_χ` on an irreducible representation** on
which the centre acts through `χ ∘ det`: it is `1` on the twist `St ⊗ (χ ∘ det)` of the Steinberg
representation, `-1` on the character `χ ∘ det`, and `0` otherwise. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod [ρ.IsIrreducible]
    (hρ : ∀ (z : 𝓩) v, ρ z v = detChar[χ, 𝓩] z • v) :
    ρ.traceDistributionMod hρ hG (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) =
      (if Nonempty (ρ.Equiv
        (charTwist ((χ : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2))) 𝓢t)) then 1 else 0) -
      if Nonempty (ρ.Equiv
        (ofLinearCharacter ((χ : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2)))))
      then 1 else 0 := by
  set δ : GL (Fin 2) F →* 𝕜ˣ := (χ : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det with hδ
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have : CompactSpace 𝓚 := isCompact_iff_compactSpace.1 (isCompact_integralGL_integer F (Fin 2))
  have h := open IsIrreducible in
    finrank_eigenspace_neg_one_inf_invariants_iwahori_fin_two_add_eq_finrank_spherical_add
      (ρ := charTwist δ⁻¹ ρ) hϖ (hasUnitProOrder_of_algebra 𝕜)
      (LinearMap.ext fun v ↦ charTwist_inv_apply_eq_iff.2 (hρ ⟨_, scalar_mem_center ϖ⟩ v))
  have hdet : (ξ[χ] : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2)) =
      (unramifiedCharacter F (-1 : 𝕜ˣ) : Fˣ →* 𝕜ˣ).comp GeneralLinearGroup.det * δ :=
    MonoidHom.ext fun g ↦ by simp [hδ]
  rw [traceDistributionMod_steinbergProjectorDifferenceMod_eq_sub, hdet,
    charEigenspace_extendedIwahori hϖ
      (le_sup_right.trans (center_sup_map_iwahori_le_ker_unramifiedCharacter_comp_det neg_one_sq))
      (unramifiedCharacter_det_atkinLehnerUnitGL (-1) hϖ), MonoidHom.domRestrict_eq_comp_subtype,
    charEigenspace_comp_subtype_sup_eq_invariants_charTwist hρ]
  have h1 : (charTwist δ⁻¹ ρ).IsTrivial ↔ Nonempty (ρ.Equiv (ofLinearCharacter δ)) := by
    rw [IsIrreducible.nonempty_equiv_ofLinearCharacter_iff ‹_›]
    refine ⟨fun h g ↦ LinearMap.ext fun v ↦ ?_, fun h ↦ ⟨fun g ↦ LinearMap.ext fun v ↦ ?_⟩⟩
    · simpa using charTwist_inv_apply_eq_iff.1 (isTrivial_apply (charTwist δ⁻¹ ρ) g v)
    · exact charTwist_inv_apply_eq_iff.2 (by simp [h g])
  have h2 : Nonempty ((charTwist δ⁻¹ ρ).Equiv 𝓢t) ↔
      Nonempty (ρ.Equiv (charTwist δ 𝓢t)) := by
    refine ⟨fun ⟨e⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨?_⟩⟩
    · simpa using e.charTwist δ
    · simpa using e.charTwist δ⁻¹
  simp only [h1, h2] at h
  rw [sub_eq_sub_iff_add_eq_add, add_comm (ite _ _ _)]
  exact_mod_cast h

/-- **`ζ_χ` has trace `0` on the infinite-dimensional irreducible representations** other than
`St ⊗ (χ ∘ det)` on which the centre acts through `χ ∘ det`. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod_eq_zero [ρ.IsIrreducible]
    (hρ : ∀ (z : 𝓩) v, ρ z v = detChar[χ, 𝓩] z • v) (hV : ¬ FiniteDimensional 𝕜 V)
    (hSt : IsEmpty (ρ.Equiv
      (charTwist ((χ : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2))) 𝓢t))) :
    ρ.traceDistributionMod hρ hG (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) =
      0 := by
  rw [traceDistributionMod_steinbergProjectorDifferenceMod, ite_eq_right (not_nonempty_iff.2 hSt),
    ite_eq_right fun ⟨e⟩ ↦ hV e.toLinearEquiv.symm.finiteDimensional, sub_zero]

/-- **`ζ_χ` has trace `1` on the twist `St ⊗ (χ ∘ det)`** of the Steinberg representation, that is,
on every representation `ρ` equivalent to it. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod_eq_one
    (hρ : ∀ (z : 𝓩) v, ρ z v = detChar[χ, 𝓩] z • v)
    (e : ρ.Equiv (charTwist ((χ : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2))) 𝓢t)) :
    ρ.traceDistributionMod hρ hG (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) =
      1 := by
  have : CompactSpace 𝓚 := isCompact_iff_compactSpace.1 (isCompact_integralGL_integer F (Fin 2))
  have hK : HasUnitProOrder 𝕜 𝓚 := hasUnitProOrder_of_algebra 𝕜
  have hSt := isIrreducible_generalizedSteinberg_empty (F := F) hK
  have := hSt.nontrivial
  have : ρ.IsIrreducible := e.symm.isIrreducible inferInstance
  rw [traceDistributionMod_steinbergProjectorDifferenceMod, ite_eq_left ⟨e⟩, ite_eq_right ?_,
    sub_zero]
  -- Otherwise `St` would be trivial, but it has no nonzero vector fixed by `GL₂(𝒪)`.
  rintro ⟨e'⟩
  have h := (IsIrreducible.nonempty_equiv_ofLinearCharacter_iff inferInstance _).1
    ⟨e.symm.trans e'⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : LocallyConstant
    (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) 𝕜 ⧸
      (glTitsSystem F 1).steinbergRelations 𝕜 𝕜 ∅)
  refine hv ((Submodule.eq_bot_iff _).1
    (invariants_integralGL_generalizedSteinberg_eq_bot Set.empty_ne_univ hK) v fun g ↦ ?_)
  have hg := congr($(h g) v)
  rw [charTwist_apply_apply] at hg
  exact smul_right_injective _ (Units.ne_zero _) hg

end Representation

open scoped Classical in
/-- **The trace of `ζ_χ` on the one-dimensional representations** `η ∘ det` with the same central
character as `χ ∘ det`: it is `-1` for `η = χ`, and `0` otherwise. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod_ofLinearCharacter {η : Fˣ →ₜ* 𝕜ˣ}
    (hη : ∀ (z : 𝓩) a,
      ofLinearCharacter ((η : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2))) z a =
        detChar[χ, 𝓩] z • a) :
    haveI : (ofLinearCharacter
        ((η : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2)))).IsSmooth :=
      isSmooth_ofLinearCharacter_iff.2 <| η.isSmoothCharacter.comp GeneralLinearGroup.continuous_det
    (ofLinearCharacter
      ((η : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2)))).traceDistributionMod hη hG
      (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) = if η = χ then -1 else 0 := by
  have h0 : IsSmoothCharacter ((η : Fˣ →* 𝕜ˣ).comp (GeneralLinearGroup.det (n := Fin 2))) :=
    η.isSmoothCharacter.comp GeneralLinearGroup.continuous_det
  have := isSmooth_ofLinearCharacter_iff.2 h0
  rw [traceDistributionMod_ofLinearCharacter hG h0 (fun z ↦ by
    have h := hη z 1
    rw [ofLinearCharacter_apply, mul_one, Units.smul_def, smul_eq_mul, mul_one] at h
    exact Units.ext h), integral_ofMeasureRCLike]
  split_ifs with h
  · subst h
    exact integral_steinbergProjectorDifference_mul_eq_neg_one (χ := η) fun g ↦ by simp
  · exact integral_steinbergProjectorDifference_mul_eq_zero h fun g ↦ by simp

end Trace

end TauCeti.GL2
