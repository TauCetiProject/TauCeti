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

The proof embeds `Kᵃˡᵍ` in `K_vᵃˡᵍ` by `ι⁻¹ ∘ e ∘ ψ⁻¹`, with `ι = algebraicClosureEquiv K e`
(`TauCeti.PadicAlgCl.toAlgebraicClosureAdicCompletion`). Along this embedding, the global Artin
symbol at `v` is represented by the image in `G_K` of any representative of the local Artin symbol
(`TauCeti.ClassFieldTheory.absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap`), and
that image is `ψ g ψ⁻¹`.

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
  -- `Kᵃˡᵍ → K_vᵃˡᵍ` as `ι⁻¹ ∘ e ∘ ψ⁻¹`, and the global symbol at `v` along it
  let f := (toAlgebraicClosureAdicCompletion K e).comp (ψ.symm : AlgebraicClosure K →ₐ[K] Ω)
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure Kᵥ) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  have h := absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap _ x⁻¹ hτ
  rw [IdeleClassGroup.ofAdicCompletion_apply, HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele,
    map_inv, map_inv, QuotientGroup.mk_inv, map_inv, inv_eq_iff_eq_inv] at h
  rw [finiteIdeleArtinMap_apply, h, inv_inv]
  -- the two representatives agree after the injective embedding `f`
  refine congrArg _ (AlgEquiv.ext fun y ↦ f.injective ?_)
  refine (absoluteGaloisGroup_mapOfAlgebra_commutes K Kᵥ τ y).trans ?_
  simpa [f, AlgEquiv.autCongr_apply, RingHom.algebraMap_toAlgebra] using
    ((AlgEquiv.symm_apply_eq _).mpr
      (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τ (ψ.symm y))).symm

/-- **Characters.** For a continuous character `χ` of `G_K` with values in a commutative `T1`
group, the value of `χ` at `Art_v(x)` is the value at `Art_A(x)` of the restriction of `χ` to
`D_A`, read in `G_K` through the identification `ψ : Ω ≃ₐ[K] Kᵃˡᵍ`. -/
theorem lift_finiteIdeleArtinMap_unitsOfAdicCompletion
    {M : Type*} [CommGroup M] [TopologicalSpace M] [T1Space M]
    (χ : Field.absoluteGaloisGroup K →ₜ* M) (ψ : Ω ≃ₐ[K] AlgebraicClosure K) (x : (Kᵥ)ˣ) :
    TopologicalAbelianization.lift χ
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K _ x)) =
      TopologicalAbelianization.lift (χ.comp
        (ψ.autCongrContinuousMulEquiv.toContinuousMonoidHom.comp
          (ContinuousMonoidHom.subgroupSubtype
            (((integerValuationSubring p).comap e).decompositionSubgroup K))))
        (geometricArtinMapAt K e x) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (geometricArtinMapAt K e x)
  rw [finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq K e ψ hg.symm, ← hg]
  refine (TopologicalAbelianization.lift_mk χ _).trans ?_
  rw [TopologicalAbelianization.lift_mk]
  exact congrArg χ (AlgEquiv.autCongrContinuousMulEquiv_apply ψ (g : Ω ≃ₐ[K] Ω)).symm

end TauCeti.PadicAlgCl
