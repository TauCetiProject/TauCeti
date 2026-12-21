/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap

/-!
# The local Artin map at a place, read in `G_K^ab`

Let `K` be a number field, `Ω / K` an algebraically closed normal extension, `e : Ω →+* ℚ_pᵃˡᵍ`
an embedding, `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` it induces and `v` the place of `K` below
`A`. Write `Art_A : K_vˣ → D_A^ab` for the local Artin map at `A`
(`TauCeti.PadicAlgCl.geometricArtinMapAt`) and `Art_v : K_vˣ → G_K^ab` for the global Artin map
on the finite ideles concentrated at `v`, `x ↦ finiteIdeleArtinMap K (ι_v(x))`. The latter
depends only on `v`.

Identify `Ω` with the algebraic closure of `K` through any `K`-isomorphism `ψ`. If `g ∈ D_A`
represents `Art_A(x)`, then the class of `ψ g ψ⁻¹` in `G_K^ab` is `Art_v(x)`. In particular the
image of `Art_A(x)` in `G_K^ab` does not depend on the place `A` above `v`, nor on `ψ`; and for a
continuous character `χ` of `G_K`, the value of `χ` at `Art_v(x)` is the value of `χ|_{D_A}` at
`Art_A(x)`.

Both sides are compared on every finite abelian layer `L/K`
(`TauCeti.ClassFieldTheory.eq_of_forall_decompositionRestrict_eq`): on `L` the class of `ψ g ψ⁻¹`
is the restriction of `g` along an embedding `j₀ : L → Ω`, while `Art_v(x)` is the inverse of the
local Artin symbol of `x`, computed along `ι⁻¹ ∘ e ∘ j₀` with `ι = algebraicClosureEquiv K e`.

## Main results

* `TauCeti.PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq`:
  `Art_v(x)` is the class of `ψ g ψ⁻¹` for every representative `g ∈ D_A` of `Art_A(x)`.
* `TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_unitsOfAdicCompletion`: a continuous character
  `χ` of `G_K` takes at `Art_v(x)` the value of `χ|_{D_A}` at `Art_A(x)`.

## Provenance

This is the counterpart of `New.IsPlaceOver.artinAt_eq_of_localArtin_eq` and
`New.IsPlaceOver.abelianLift_artinAt` in `grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the image in `G_K^ab` is identified with the
global Artin map on finite ideles, which gives the independence of the place directly; the proof
is new.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl TauCeti.ClassFieldTheory

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- The `K`-embedding `ι⁻¹ ∘ e : Ω → K_vᵃˡᵍ`, where `ι = algebraicClosureEquiv K e`. -/
private noncomputable def toAlgebraicClosureAdicCompletion : Ω →ₐ[K] AlgebraicClosure Kᵥ where
  toRingHom := (algebraicClosureEquiv K e).symm.toRingEquiv.toRingHom.comp e
  commutes' k := by
    apply (algebraicClosureEquiv K e).injective
    change algebraicClosureEquiv K e ((algebraicClosureEquiv K e).symm (e (algebraMap K Ω k))) =
      algebraicClosureEquiv K e (algebraMap K (AlgebraicClosure Kᵥ) k)
    rw [AlgEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply K Kᵥ (AlgebraicClosure Kᵥ),
      algebraicClosureEquiv_algebraMap, RingHom.adicCompletionAlgHom_algebraMap, RingHom.comp_apply]

/-- **`Art_A` read in `G_K^ab` is `Art_v`.** Let `ψ : Ω ≃ₐ[K] Kᵃˡᵍ` and let `g ∈ D_A` represent
`Art_A(x)`. Then the global Artin symbol of the finite idele concentrated at `v` with component
`x` is the class of `ψ g ψ⁻¹` in `G_K^ab`. Since the left side depends only on `v` and `x`, the
image of `Art_A(x)` in `G_K^ab` does not depend on the place `A` above `v`. -/
theorem finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq
    (ψ : Ω ≃ₐ[K] AlgebraicClosure K) {x : (Kᵥ)ˣ}
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hg : geometricArtinMapAt K e x = (g : TopologicalAbelianization _)) :
    finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K _ x) =
      (QuotientGroup.mk (ψ.autCongr (g : Ω ≃ₐ[K] Ω)) :
        Field.absoluteGaloisGroupAbelianization K) := by
  obtain ⟨τ, rfl⟩ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).surjective g
  have hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) = artinMap Kᵥ x⁻¹ := by
    apply (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr
      |>.injective
    rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk, map_inv, ← geometricArtinMap_apply,
      ← geometricArtinMapAt_apply, hg]
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have := NumberField.of_module_finite K L
  let j₀ : L →ₐ[K] Ω := IsAlgClosed.lift
  set σ := j₀.restrictNormalHom (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω)
  rw [decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion, ← map_inv,
    localArtinAt_eq_of_mk_eq_artinMap _ τ hτ ((toAlgebraicClosureAdicCompletion K e).comp j₀) σ
      fun y ↦ ?_]
  · refine (decompositionRestrict_mk ((ψ : Ω →ₐ[K] AlgebraicClosure K).comp j₀) _ σ
      fun y ↦ ?_).symm
    simp [σ, AlgEquiv.autCongr_apply, j₀.restrictNormalHom_commutes]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, j₀.restrictNormalHom_commutes]
    -- `toAlgebraicClosureAdicCompletion K e` is `ι⁻¹ ∘ e` by definition
    exact (AlgEquiv.symm_apply_eq _).mpr
      (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τ (j₀ y))

/-- **Characters.** For a continuous character `χ` of `G_K` with values in a commutative `T1`
group, the value of `χ` at `Art_v(x)` is the value at `Art_A(x)` of the restriction of `χ` to
`D_A`, read in `G_K` through the identification `ψ : Ω ≃ₐ[K] Kᵃˡᵍ`. -/
theorem lift_finiteIdeleArtinMap_unitsOfAdicCompletion
    {M : Type*} [CommGroup M] [TopologicalSpace M] [T1Space M]
    (χ : Field.absoluteGaloisGroup K →ₜ* M) (ψ : Ω ≃ₐ[K] AlgebraicClosure K) (x : (Kᵥ)ˣ) :
    TopologicalAbelianization.lift χ
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K _ x)) =
      TopologicalAbelianization.lift (χ.comp
        ⟨(ψ.autCongr.toMonoidHom : (Ω ≃ₐ[K] Ω) →* Field.absoluteGaloisGroup K).comp
          (((integerValuationSubring p).comap e).decompositionSubgroup K).subtype,
          ψ.continuous_autCongr.comp continuous_subtypeVal⟩) (geometricArtinMapAt K e x) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (geometricArtinMapAt K e x)
  rw [finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq K e ψ hg.symm, ← hg]
  refine (TopologicalAbelianization.lift_mk χ _).trans ?_
  rw [TopologicalAbelianization.lift_mk]
  -- the composite continuous hom evaluates at `g` to `χ (ψ.autCongr g)` by definition
  rfl

end TauCeti.PadicAlgCl
