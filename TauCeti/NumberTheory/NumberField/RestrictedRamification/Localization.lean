/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Profinite
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Localisation maps of `G_{K,S}` at finite places

Let `K` be a number field, `S` a set of finite places of `K` and `G_{K,S}` the Galois group of the
maximal extension of `K` unramified outside `S`. For a finite place `v` of `K` and an embedding
`τ : Kˢ →ₐ[K] K_vˢ` of separable closures, the decomposition map
`G_{K_v} → G_{K,S}` (`TauCeti.RestrictedRamification.localToGaloisGroupS`) induces on continuous
cohomology, in every degree `n` and for every topological `G_{K,S}`-representation `X`, the
**localisation map**

`loc_v : Hⁿ(G_{K,S}, X) → Hⁿ(K_v, X)`

(`TauCeti.RestrictedRamification.localization`), where `X` is a `G_{K_v}`-representation by
restriction. These are the coordinates of the map from global cohomology to the restricted product
of local cohomology groups in Poitou–Tate duality, whose kernel is the Tate–Shafarevich group
`Shaⁿ_S`.

This file proves:

* `loc_v` is natural in the coefficients;
* **independence of the embedding**: replacing `τ` by `τ ∘ g` for `g ∈ G_K` conjugates the
  decomposition map by the image `g_S` of `g` in `G_{K,S}`, and the two localisation maps agree
  after the action of `g_S` on coefficients (`TauCeti.ContinuousCohomology.resConjHom`), because
  inner automorphisms act trivially on the cohomology of `G_{K,S}`. In particular the kernel of
  `loc_v` does not depend on `τ`;
* **classes of `G_{K,S}` are unramified outside `S`**: for `v ∉ S`, the decomposition map kills the
  inertia subgroup `I_v`, so every localisation is inflated from `Hⁿ(G_{K_v} ⧸ I_v, X^{I_v})`, in
  every degree. This is what makes the localisations of a class land in the unramified subgroups
  at all places outside `S`. In degree one with discrete coefficients the explicit-cocycle form is
  `TauCeti.RestrictedRamification.explicitMap1_localToGaloisGroupS_mem_unramifiedH1`.

The archimedean places, at which the local groups are Tate-modified, are not treated here.

## Main definitions

* `TauCeti.RestrictedRamification.localization`: the localisation map
  `Hⁿ(G_{K,S}, X) → Hⁿ(K_v, X)` at a finite place.

## Main results

* `TauCeti.RestrictedRamification.localization_comp_coeffMap`: naturality in the coefficients.
* `TauCeti.RestrictedRamification.localization_comp_coeffMap_resConjHom`: changing the embedding
  by `g ∈ G_K` changes the localisation map by the action of `g` on coefficients.
* `TauCeti.RestrictedRamification.localization_hom_apply_eq_zero_iff`: the kernel of the
  localisation map does not depend on the embedding.
* `TauCeti.RestrictedRamification.localization_hom_apply_mem_range_infl`: for `v ∉ S`, every
  localisation is inflated from the unramified quotient `G_{K_v} ⧸ I_v`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5,
  and Chapter VIII, §6.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain TauCeti.ContinuousCohomology
open scoped NumberField

namespace TauCeti.RestrictedRamification

variable {K : Type*} [Field K] [NumberField K] {k : Type*} [Ring k] [TopologicalSpace k]
  (S : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K))
  (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- **The localisation map at a finite place.** For a finite place `v` of `K` and an embedding
`τ : Kˢ →ₐ[K] K_vˢ`, the map `Hⁿ(G_{K,S}, X) → Hⁿ(G_{K_v}, X)` induced by the decomposition map
`G_{K_v} → G_{K,S}`, where `X` is a `G_{K_v}`-representation by restriction. -/
def localization (X : TopRep k (galoisGroupS K (SeparableClosure K) S)) (n : ℕ) :
    continuousCohomology n X ⟶
      continuousCohomology n (TopRep.res (localToGaloisGroupS K S v τ :
        AbsoluteGaloisGroup (v.adicCompletion K) →* galoisGroupS K (SeparableClosure K) S) X) :=
  ContinuousCohomology.resMap (localToGaloisGroupS K S v τ) (𝟙 _) n

-- Not `@[simp]`: `localization` is the intended normal form, and this lemma unfolds it.
/-- The defining equation of `localization`: it is `ContinuousCohomology.resMap` for the compatible
pair consisting of the decomposition map and the identity of the coefficients. -/
theorem localization_def (X : TopRep k (galoisGroupS K (SeparableClosure K) S)) (n : ℕ) :
    localization S v τ X n =
      ContinuousCohomology.resMap (localToGaloisGroupS K S v τ) (𝟙 _) n :=
  (rfl)

/-- **The localisation map is natural in the coefficients.** -/
theorem localization_comp_coeffMap {X Y : TopRep k (galoisGroupS K (SeparableClosure K) S)}
    (f : X ⟶ Y) (n : ℕ) :
    localization S v τ X n ≫ (continuousCohomologyFunctor _ _ n).map
        ((TopRep.resFunctor
            (localToGaloisGroupS K S v τ : AbsoluteGaloisGroup (v.adicCompletion K) →* galoisGroupS
                K (SeparableClosure K) S)).map f) =
      (continuousCohomologyFunctor _ _ n).map f ≫ localization S v τ Y n :=
  map_comp_coeffMap _ (𝟙 _) (𝟙 _) f _ (by simp) n

/-- Reassociated form of `localization_comp_coeffMap`, stated by hand since `@[reassoc]` would
unfold the coefficient maps. -/
theorem localization_comp_coeffMap_assoc {X Y : TopRep k (galoisGroupS K (SeparableClosure K) S)}
    (f : X ⟶ Y) (n : ℕ) {Z} (h : _ ⟶ Z) :
    localization S v τ X n ≫ (continuousCohomologyFunctor _ _ n).map
        ((TopRep.resFunctor
            (localToGaloisGroupS K S v τ : AbsoluteGaloisGroup (v.adicCompletion K) →* galoisGroupS
                K (SeparableClosure K) S)).map f) ≫ h =
      (continuousCohomologyFunctor _ _ n).map f ≫ localization S v τ Y n ≫ h := by
  rw [← Category.assoc, localization_comp_coeffMap, Category.assoc]

/-- **Changing the embedding.** Replacing `τ` by `τ ∘ g` for `g ∈ G_K` conjugates the
decomposition map by the image `g_S` of `g` in `G_{K,S}` (`localToGaloisGroupS_comp`); the
localisation map along `τ ∘ g`, followed by the action of `g_S` on coefficients, is the localisation
map along `τ`. -/
theorem localization_comp_coeffMap_resConjHom
    (X : TopRep k (galoisGroupS K (SeparableClosure K) S)) (g : AbsoluteGaloisGroup K) (n : ℕ) :
    localization S v (τ.comp (g : SeparableClosure K →ₐ[K] SeparableClosure K)) X n ≫
        (continuousCohomologyFunctor _ _ n).map
            (resConjHom X (restrictionS K (SeparableClosure K) S g)
                (localToGaloisGroupS_comp K S v τ g)) =
      localization S v τ X n :=
  map_comp_coeffMap_resConjHom X _ _ _ _ n

/-- Reassociated form of `localization_comp_coeffMap_resConjHom`, stated by hand since `@[reassoc]`
would unfold the coefficient maps. -/
theorem localization_comp_coeffMap_resConjHom_assoc
    (X : TopRep k (galoisGroupS K (SeparableClosure K) S)) (g : AbsoluteGaloisGroup K) (n : ℕ)
    {Z} (h : _ ⟶ Z) :
    localization S v (τ.comp (g : SeparableClosure K →ₐ[K] SeparableClosure K)) X n ≫
        (continuousCohomologyFunctor _ _ n).map
            (resConjHom X (restrictionS K (SeparableClosure K) S g)
                (localToGaloisGroupS_comp K S v τ g)) ≫ h =
      localization S v τ X n ≫ h := by
  rw [← Category.assoc, localization_comp_coeffMap_resConjHom]

/-- **The kernel of the localisation map does not depend on the embedding**: a class of
`Hⁿ(G_{K,S}, X)` localises to zero along `τ'` exactly when it does along `τ`. -/
theorem localization_hom_apply_eq_zero_iff
    (τ' : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (X : TopRep k (galoisGroupS K (SeparableClosure K) S)) {n : ℕ}
    (x : continuousCohomology n X) :
    (localization S v τ' X n).hom x = 0 ↔ (localization S v τ X n).hom x = 0 := by
  obtain ⟨g, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  exact map_hom_apply_eq_zero_iff_of_conj X _ _ _ (localToGaloisGroupS_comp K S v τ g) x

variable {S v} in
/-- **Classes of `G_{K,S}` are unramified outside `S`.** For a finite place `v ∉ S`, the
localisation at `v` of every class of `Hⁿ(G_{K,S}, X)` is inflated from the cohomology
`Hⁿ(G_{K_v} ⧸ I_v, X^{I_v})` of the unramified quotient, since the decomposition map kills the
inertia subgroup `I_v`. -/
theorem localization_hom_apply_mem_range_infl (hv : v ∉ S)
    (X : TopRep k (galoisGroupS K (SeparableClosure K) S)) {n : ℕ}
    (x : continuousCohomology n X) :
    (localization S v τ X n).hom x ∈
      LinearMap.range (infl (separableClosureInertiaSubgroup (v.adicCompletion K))
        (TopRep.res (localToGaloisGroupS K S v τ :
          AbsoluteGaloisGroup (v.adicCompletion K) →* galoisGroupS K (SeparableClosure K) S) X)
          n).hom.toLinearMap :=
  range_map_le_range_infl _ _ (fun _ hg ↦ localToGaloisGroupS_eq_one_of_mem_inertia K hv τ hg) X n
    ⟨x, rfl⟩

end TauCeti.RestrictedRamification
