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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.FinTwo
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

* `TauCeti.GL2.charEigenspace_center_sup_integralGL`, `TauCeti.GL2.charEigenspace_extendedIwahori`:
  the vectors on which `Z GL₂(𝒪)` and `H` act through the two characters, in terms of the twist.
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

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem charTwist_inv_apply_of_mem_center (hρ : ∀ (z : 𝓩) v, ρ z v = η z • v)
    {z : GL (Fin 2) F} (hz : z ∈ 𝓩) (v : V) : charTwist η⁻¹ ρ z v = v := by
  rw [charTwist_apply_apply, hρ ⟨z, hz⟩]
  simp [Units.smul_def, smul_smul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If the centre acts on `ρ` through `η`, the vectors on which `Z GL₂(𝒪)` acts through `η` are the
vectors of the twist `ρ ⊗ η⁻¹` which are fixed by `GL₂(𝒪)`. -/
theorem charEigenspace_center_sup_integralGL (hρ : ∀ (z : 𝓩) v, ρ z v = η z • v) :
    charEigenspace (ρ.comp (𝓩 ⊔ 𝓚).subtype) (η.domRestrict (𝓩 ⊔ 𝓚)) =
      invariants ((charTwist η⁻¹ ρ).comp (𝓚).subtype) := by
  ext v
  have h : η.domRestrict (𝓩 ⊔ 𝓚) = η.comp (𝓩 ⊔ 𝓚).subtype := MonoidHom.ext fun _ ↦ rfl
  rw [h, charEigenspace_comp_eq_invariants_charTwist, mem_invariants_comp_subtype_iff,
    mem_invariants_comp_subtype_iff, sup_le_iff, and_iff_right]
  exact fun z hz ↦ mem_stabilizer.2 (charTwist_inv_apply_of_mem_center hρ hz v)

/-- A subgroup of `GL₂(F)` which contains the Iwahori subgroup and the square of the Atkin–Lehner
element of a uniformizer contains the centre. -/
private theorem center_le_of_map_iwahori_le {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {S : Subgroup (GL (Fin 2) F)} (hI : 𝓘 ≤ S)
    (hw : atkinLehnerUnitGL ϖ * atkinLehnerUnitGL ϖ ∈ S) : 𝓩 ≤ S := by
  rw [atkinLehnerUnitGL_mul_self] at hw
  rw [GeneralLinearGroup.center_eq_range_scalar]
  rintro _ ⟨c, rfl⟩
  obtain ⟨π, hπ, hπϖ⟩ := (isUniformizer_iff_exists_irreducible F ϖ).1 hϖ
  obtain ⟨u, n, hu, rfl⟩ := exists_eq_mul_zpow_of_irreducible hπ c
  have hϖ' : Units.mk0 (π : F) (fun h ↦ hπ.ne_zero (Subtype.ext h)) = ϖ := Units.ext hπϖ
  rw [hϖ', map_mul, map_zpow]
  refine S.mul_mem (hI ?_) (S.zpow_mem hw n)
  rw [Valuation.mem_map_iwahori_integer_fin_two_iff]
  simp [hu]

/-- Let `ε` be a character of `GL₂(F)` which is trivial on the centre and on the Iwahori subgroup
`I` and is `-1` at the Atkin–Lehner element `w_ϖ` of a uniformizer. Then, for every character `η`
of `GL₂(F)`, the vectors on which the extended Iwahori subgroup acts through `ε η` are the vectors
of the twist `ρ ⊗ η⁻¹` which are fixed by `I` and on which `w_ϖ` acts by `-1`. -/
theorem charEigenspace_extendedIwahori {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {ε : GL (Fin 2) F →* kˣ} (hε : 𝓩 ⊔ 𝓘 ≤ ε.ker) (hw : ε (atkinLehnerUnitGL ϖ) = -1) :
    charEigenspace (ρ.comp (extendedIwahori F).subtype) ((ε * η).domRestrict (extendedIwahori F)) =
      Module.End.eigenspace (charTwist η⁻¹ ρ (atkinLehnerUnitGL ϖ)) (-1) ⊓
        invariants ((charTwist η⁻¹ ρ).comp (𝓘).subtype) := by
  ext v
  set σ := charTwist η⁻¹ ρ with hσ
  -- On `H` the two characters differ by `ε`.
  have h (g : GL (Fin 2) F) : ρ g v = ((ε * η) g : k) • v ↔ σ g v = (ε g : k) • v := by
    rw [hσ, charTwist_apply_apply, ← Units.smul_def, ← Units.smul_def, ← Units.smul_def, inv_apply,
      inv_smul_eq_iff, smul_smul, mul_comm, _root_.mul_apply]
  have hZI (g) (hg : g ∈ 𝓩 ⊔ 𝓘) : ((ε g : kˣ) : k) = 1 := by
    rw [MonoidHom.mem_ker.1 (hε hg), Units.val_one]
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

/-- The character `χ ∘ det` of `GL₂(F)`. -/
local notation "det[" χ "]" =>
  MonoidHom.comp ((χ : Fˣ →ₜ* 𝕜ˣ) : Fˣ →* 𝕜ˣ) (GeneralLinearGroup.det (n := Fin 2) (R := F))

/-- The unramified character of `Fˣ` with value `-1` at the uniformizers. -/
local notation "μ₋₁" => (unramifiedCharacter F (-1 : 𝕜ˣ) : Fˣ →ₜ* 𝕜ˣ)

/-- The Steinberg representation of `GL₂(F)`. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) 𝕜 𝕜 ∅

private theorem isSmoothCharacter_domRestrict_comp_det (χ : Fˣ →ₜ* 𝕜ˣ)
    (H : Subgroup (GL (Fin 2) F)) : IsSmoothCharacter ((det[χ]).domRestrict H) :=
  (χ.isSmoothCharacter.comp GeneralLinearGroup.continuous_det).comp continuous_subtypeVal

/-- The character `μ₋₁ ∘ det` is trivial on `Z I`. -/
private theorem center_sup_map_iwahori_le_ker : 𝓩 ⊔ 𝓘 ≤ (det[μ₋₁]).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_ofClass, unramifiedCharacter_apply]
  exact (even_normalizedValuation_det_of_mem_center_sup_map_iwahori hg).neg_one_zpow

private theorem domRestrict_center_eq_unramifiedCharacter_mul (χ : Fˣ →ₜ* 𝕜ˣ) (z : 𝓩) :
    (det[χ]).domRestrict 𝓩 z = (det[μ₋₁ * χ]).domRestrict (extendedIwahori F)
      ⟨z, center_le_extendedIwahori z.property⟩ := by
  have h := MonoidHom.mem_ker.1 (center_sup_map_iwahori_le_ker (𝕜 := 𝕜) (mem_sup_left z.property))
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass] at h
  simp [h, -unramifiedCharacter_apply]

omit [IsNonarchimedeanLocalField F] in
private theorem domRestrict_center_eq (χ : Fˣ →ₜ* 𝕜ˣ) (z : 𝓩) :
    (det[χ]).domRestrict 𝓩 z =
      (det[χ]).domRestrict (𝓩 ⊔ 𝓚) ⟨z, (le_sup_left : 𝓩 ≤ 𝓩 ⊔ 𝓚) z.property⟩ := by
  simp

/-- The character `μ₋₁ ∘ det` is `-1` at the Atkin–Lehner elements. -/
private theorem unramifiedCharacter_det_atkinLehnerUnitGL {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    det[μ₋₁] (atkinLehnerUnitGL ϖ) = -1 := by
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, det_atkinLehnerUnitGL, unramifiedCharacter_apply,
    normalizedValuation_neg, (isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd, zpow_one]

variable [MeasurableSpace (GL (Fin 2) F ⧸ center (GL (Fin 2) F))]
  (μ : Measure (GL (Fin 2) F ⧸ center (GL (Fin 2) F))) (χ : Fˣ →ₜ* 𝕜ˣ)

/-- **The Steinberg projector difference as a test function.** The function `ζ_χ`
(`TauCeti.GL2.steinbergProjectorDifference`) is locally constant, has compact support modulo the
centre, and transforms under the centre by the inverse of `χ ∘ det`. -/
def steinbergProjectorDifferenceMod : compactlySupportedMod ((det[χ]).domRestrict 𝓩)⁻¹ :=
  characterIdempotentMod μ isOpen_extendedIwahori isCompact_image_extendedIwahori
      (ψ := (det[μ₋₁ * χ]).domRestrict (extendedIwahori F))
      (isSmoothCharacter_domRestrict_comp_det _ _) center_le_extendedIwahori
      (domRestrict_center_eq_unramifiedCharacter_mul χ) -
    characterIdempotentMod μ (isOpen_center_sup_integralGL_integer F (Fin 2))
      (isCompact_image_center_sup_integralGL_integer F (Fin 2))
      (ψ := (det[χ]).domRestrict (𝓩 ⊔ 𝓚))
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
    (hρ : ∀ (z : 𝓩) v, ρ z v = (det[χ]).domRestrict 𝓩 z • v) :
    ρ.traceDistributionMod hρ hG (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) =
      Module.finrank 𝕜 (charEigenspace (ρ.comp (extendedIwahori F).subtype)
        ((det[μ₋₁ * χ]).domRestrict (extendedIwahori F))) -
      Module.finrank 𝕜 (charEigenspace (ρ.comp (𝓩 ⊔ 𝓚).subtype)
        ((det[χ]).domRestrict (𝓩 ⊔ 𝓚))) := by
  rw [steinbergProjectorDifferenceMod, map_sub, LinearMap.sub_apply,
    traceDistributionMod_characterIdempotentMod, traceDistributionMod_characterIdempotentMod]

open scoped Classical in
/-- **The trace of the Steinberg projector difference `ζ_χ` on an irreducible representation** on
which the centre acts through `χ ∘ det`: it is `1` on the twist `St ⊗ (χ ∘ det)` of the Steinberg
representation, `-1` on the character `χ ∘ det`, and `0` otherwise. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod [ρ.IsIrreducible]
    (hρ : ∀ (z : 𝓩) v, ρ z v = (det[χ]).domRestrict 𝓩 z • v) :
    ρ.traceDistributionMod hρ hG (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) =
      (if Nonempty (ρ.Equiv (charTwist det[χ] 𝓢t)) then 1 else 0) -
        if Nonempty (ρ.Equiv (ofLinearCharacter det[χ])) then 1 else 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have : CompactSpace 𝓚 := isCompact_iff_compactSpace.1 (isCompact_integralGL_integer F (Fin 2))
  have h := open IsIrreducible in
    finrank_eigenspace_neg_one_inf_invariants_iwahori_fin_two_add_eq_finrank_spherical_add
      (ρ := charTwist (det[χ])⁻¹ ρ) hϖ (hasUnitProOrder_of_algebra 𝕜)
      (LinearMap.ext (charTwist_inv_apply_of_mem_center hρ (scalar_mem_center ϖ)))
  have hdet : det[μ₋₁ * χ] = det[μ₋₁] * det[χ] := rfl
  rw [traceDistributionMod_steinbergProjectorDifferenceMod_eq_sub, hdet,
    charEigenspace_extendedIwahori hϖ center_sup_map_iwahori_le_ker
      (unramifiedCharacter_det_atkinLehnerUnitGL hϖ), charEigenspace_center_sup_integralGL hρ]
  have h1 : (charTwist (det[χ])⁻¹ ρ).IsTrivial ↔ Nonempty (ρ.Equiv (ofLinearCharacter det[χ])) := by
    rw [IsIrreducible.nonempty_equiv_ofLinearCharacter_iff ‹_›]
    refine ⟨fun h g ↦ LinearMap.ext fun v ↦ ?_, fun h ↦ ⟨fun g ↦ LinearMap.ext fun v ↦ ?_⟩⟩
    · have := isTrivial_apply (charTwist (det[χ])⁻¹ ρ) g v
      rw [charTwist_apply_apply, ← Units.smul_def, inv_apply, inv_smul_eq_iff] at this
      simpa [Units.smul_def] using this
    · rw [charTwist_apply_apply, ← Units.smul_def, inv_apply, inv_smul_eq_iff]
      simp [h g, Units.smul_def]
  have h2 : Nonempty ((charTwist (det[χ])⁻¹ ρ).Equiv 𝓢t) ↔
      Nonempty (ρ.Equiv (charTwist det[χ] 𝓢t)) := by
    refine ⟨fun ⟨e⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨?_⟩⟩
    · simpa using e.charTwist det[χ]
    · simpa using e.charTwist (det[χ])⁻¹
  simp only [h1, h2] at h
  rw [sub_eq_sub_iff_add_eq_add, add_comm (ite _ _ _)]
  exact_mod_cast h

/-- **`ζ_χ` has trace `0` on the infinite-dimensional irreducible representations** other than
`St ⊗ (χ ∘ det)` on which the centre acts through `χ ∘ det`. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod_eq_zero [ρ.IsIrreducible]
    (hρ : ∀ (z : 𝓩) v, ρ z v = (det[χ]).domRestrict 𝓩 z • v) (hV : ¬ FiniteDimensional 𝕜 V)
    (hSt : IsEmpty (ρ.Equiv (charTwist det[χ] 𝓢t))) :
    ρ.traceDistributionMod hρ hG (steinbergProjectorDifferenceMod μ χ) (ofMeasureRCLike 𝕜 μ) =
      0 := by
  rw [traceDistributionMod_steinbergProjectorDifferenceMod, ite_eq_right (not_nonempty_iff.2 hSt),
    ite_eq_right fun ⟨e⟩ ↦ hV e.toLinearEquiv.symm.finiteDimensional, sub_zero]

/-- **`ζ_χ` has trace `1` on the twist `St ⊗ (χ ∘ det)`** of the Steinberg representation, that is,
on every representation `ρ` equivalent to it. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod_eq_one
    (hρ : ∀ (z : 𝓩) v, ρ z v = (det[χ]).domRestrict 𝓩 z • v)
    (e : ρ.Equiv (charTwist det[χ] 𝓢t)) :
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
  exact smul_right_injective _ (Units.ne_zero (det[χ] g)) hg

end Representation

open scoped Classical in
/-- **The trace of `ζ_χ` on the one-dimensional representations** `η ∘ det` with the same central
character as `χ ∘ det`: it is `-1` for `η = χ`, and `0` otherwise. -/
theorem traceDistributionMod_steinbergProjectorDifferenceMod_ofLinearCharacter {η : Fˣ →ₜ* 𝕜ˣ}
    (hη : ∀ (z : 𝓩) a, ofLinearCharacter det[η] z a = (det[χ]).domRestrict 𝓩 z • a) :
    haveI : (ofLinearCharacter det[η]).IsSmooth := isSmooth_ofLinearCharacter_iff.2 <|
      η.isSmoothCharacter.comp GeneralLinearGroup.continuous_det
    (ofLinearCharacter det[η]).traceDistributionMod hη hG (steinbergProjectorDifferenceMod μ χ)
      (ofMeasureRCLike 𝕜 μ) = if η = χ then -1 else 0 := by
  have h0 : IsSmoothCharacter det[η] :=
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
