/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.RingTheory.Flat.Fiber.QuasiFinite

/-!
# Locally quasi-finite slices of flat morphisms locally of finite presentation

Let `f : X ⟶ S` be flat and locally of finite presentation. Over every point `s` of its image,
`f` has a *locally quasi-finite slice*: a morphism `g : Z ⟶ X` such that `g ≫ f` is flat, locally
of finite presentation and locally quasi-finite, with `s` in its image
(`AlgebraicGeometry.Scheme.Hom.exists_locallyQuasiFinite_comp`, Stacks, Lemma 37.23.6 (0571)).
Consequently every fppf covering is refined by an fppf covering with locally quasi-finite members
(`AlgebraicGeometry.Scheme.Cover.exists_locallyQuasiFinite_refinement`, Stacks, Lemma 37.23.7
(0572)).

On affine opens `x ∈ Spec B ⊆ f⁻¹(Spec A)` the slice is `Spec C ⟶ Spec B` for the flat finitely
presented `A`-algebra `C` of `Ideal.exists_algHom_quasiFiniteAt_under_eq`, which cuts `B` down at a
Cohen–Macaulay closed point of the fibre over `f x` (Stacks, Lemma 37.23.5 (0570)); the composite
`Spec C ⟶ Spec A` is quasi-finite at a point over `f x`
(`AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_spec_iff`). Restricting to the open locus where it is
quasi-finite (`AlgebraicGeometry.Scheme.Hom.quasiFiniteLocus`) makes it locally quasi-finite.

Combined with the quasi-finite case of Stacks, Lemma 37.48.1 (0DET), this gives the étale-local
refinement of every fppf covering by surjective finite locally free morphisms,
`AlgebraicGeometry.Scheme.exists_etaleCover_isFinite_flat_surjective`, in
`TauCeti/AlgebraicGeometry/Morphisms/ElementaryEtale/FiniteLocallyFree.lean`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_locallyQuasiFinite_comp`: locally quasi-finite slices,
  Stacks 0571.
* `AlgebraicGeometry.Scheme.Cover.exists_locallyQuasiFinite_refinement`: fppf coverings are
  refined by locally quasi-finite fppf coverings, Stacks 0572.

## References

* [Stacks Project, Lemma 37.23.5](https://stacks.math.columbia.edu/tag/0570)
* [Stacks Project, Lemma 37.23.6](https://stacks.math.columbia.edu/tag/0571)
* [Stacks Project, Lemma 37.23.7](https://stacks.math.columbia.edu/tag/0572)
* [Stacks Project, Lemma 37.48.1](https://stacks.math.columbia.edu/tag/0DET)
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A flat morphism `f : X ⟶ S` locally of finite presentation has, over every point `f x` of its
image, a morphism `g : Z ⟶ X` such that `g ≫ f` is flat, locally of finite presentation and
quasi-finite at a point `z` over `f x`. On affine opens `x ∈ V ⊆ f⁻¹ U` this is
`Ideal.exists_algHom_quasiFiniteAt_under_eq`, with `Z = Spec C`. -/
private theorem Scheme.Hom.exists_quasiFiniteAt_comp (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (x : X) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ X) (z : Z), Flat (g ≫ f) ∧ LocallyOfFinitePresentation (g ≫ f) ∧
      (g ≫ f).QuasiFiniteAt z ∧ f (g z) = f x := by
  obtain ⟨_, ⟨U : S.Opens, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVU'⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have hVU : V ≤ f ⁻¹ᵁ U := hVU'
  have hU' : IsAffineOpen U := hU
  have hV' : IsAffineOpen V := hV
  have hflat := HasRingHomProperty.appLE @Flat f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  have hfp := HasRingHomProperty.appLE @LocallyOfFinitePresentation f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  algebraize [(f.appLE U V hVU).hom]
  obtain ⟨C, _, _, φ, Q, _, hQ, _, _, hqf⟩ :=
    Ideal.exists_algHom_quasiFiniteAt_under_eq (A := Γ(S, U)) (hV'.primeIdealOf ⟨x, hxV⟩).asIdeal
  let ψ : Γ(S, U) ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap Γ(S, U) C)
  have hψ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (f.appLE U V hVU) = Spec.map ψ := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact φ.commutes a
  have hgf : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV'.fromSpec) ≫ f =
      Spec.map ψ ≫ hU'.fromSpec := by
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU' hV' hVU, ← Category.assoc, hψ]
  have : Flat (Spec.map ψ) := HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  have : LocallyOfFinitePresentation (Spec.map ψ) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr ‹_›)
  let z : Spec (.of C) := ⟨Q, ‹_›⟩
  refine ⟨Spec (.of C), Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV'.fromSpec, z,
    hgf ▸ inferInstance, hgf ▸ inferInstance, ?_, ?_⟩
  · rw [hgf, Scheme.Hom.quasiFiniteAt_comp_iff]
    exact (Scheme.Hom.quasiFiniteAt_spec_iff z).mpr hqf
  · let y : Spec Γ(X, V) := hV'.primeIdealOf ⟨x, hxV⟩
    have hy : Spec.map ψ z = Spec.map (f.appLE U V hVU) y := PrimeSpectrum.ext hQ
    have h₁ : f ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hV'.fromSpec) z) =
        hU'.fromSpec (Spec.map ψ z) := by
      rw [← Scheme.Hom.comp_apply, hgf, Scheme.Hom.comp_apply]
    have h₂ : f x = hU'.fromSpec (Spec.map (f.appLE U V hVU) y) := by
      rw [← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec f hU' hV' hVU,
        Scheme.Hom.comp_apply]
      exact congrArg f (hV'.fromSpec_primeIdealOf ⟨x, hxV⟩).symm
    rw [h₁, h₂, hy]

/-- **A locally quasi-finite slice over every point of the image** (Stacks, Lemma 37.23.6 (0571)).
Let `f : X ⟶ S` be flat and locally of finite presentation, and `x ∈ X`. Then there is a morphism
`g : Z ⟶ X` such that `g ≫ f` is flat, locally of finite presentation and locally quasi-finite,
and `f x` is in the image of `g ≫ f`. On an affine chart `g` slices `X` at a closed point of the
fibre over `f x` at which the fibre is Cohen–Macaulay
(`Ideal.exists_algHom_quasiFiniteAt_under_eq`); restricting to the open locus where the slice is
quasi-finite (`AlgebraicGeometry.Scheme.Hom.quasiFiniteLocus`) makes it locally quasi-finite. -/
@[stacks 0571]
theorem Scheme.Hom.exists_locallyQuasiFinite_comp (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (x : X) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ X) (z : Z), Flat (g ≫ f) ∧ LocallyOfFinitePresentation (g ≫ f) ∧
      LocallyQuasiFinite (g ≫ f) ∧ f (g z) = f x := by
  obtain ⟨Z, g, z, _, _, hz, hgz⟩ := f.exists_quasiFiniteAt_comp x
  let W := (g ≫ f).quasiFiniteLocus
  refine ⟨W, W.ι ≫ g, ⟨z, hz⟩, ?_, ?_, ?_, hgz⟩ <;> rw [Category.assoc] <;> infer_instance

/-- **Fppf coverings are refined by locally quasi-finite ones** (Stacks, Lemma 37.23.7 (0572)).
Every fppf covering `𝒰` of a scheme `S` is refined by an fppf covering `𝒱` whose members are
locally quasi-finite: over each point `s ∈ S`, slice a member of `𝒰` whose image contains `s`
(`AlgebraicGeometry.Scheme.Hom.exists_locallyQuasiFinite_comp`). -/
@[stacks 0572]
theorem Scheme.Cover.exists_locallyQuasiFinite_refinement (𝒰 : S.Cover fppfPrecoverage) :
    ∃ 𝒱 : S.Cover.{u} fppfPrecoverage, ∀ j : 𝒱.I₀, LocallyQuasiFinite (𝒱.f j) ∧
      ∃ (i : 𝒰.I₀) (h : 𝒱.X j ⟶ 𝒰.X i), h ≫ 𝒰.f i = 𝒱.f j := by
  -- Instance search does not see `Scheme.fppfPrecoverage` as the precoverage of flat morphisms
  -- locally of finite presentation, so the type of `𝒰'` says it.
  let 𝒰' : S.Cover (precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) := 𝒰
  have (i : 𝒰.I₀) : Flat (𝒰.f i) ∧ LocallyOfFinitePresentation (𝒰.f i) := 𝒰'.map_prop i
  choose _ _ using this
  choose Z g z hflat hfp hqf hgz using fun s : S ↦ (𝒰.f (𝒰'.idx s)).exists_locallyQuasiFinite_comp
    (𝒰'.covers s).choose
  exact ⟨.mkOfCovers S Z (fun s ↦ g s ≫ 𝒰.f (𝒰'.idx s))
    (fun s ↦ ⟨s, z s,
      (Scheme.Hom.comp_apply _ _ _).trans ((hgz s).trans (𝒰'.covers s).choose_spec)⟩)
    (fun s ↦ ⟨hflat s, hfp s⟩), fun s ↦ ⟨hqf s, 𝒰'.idx s, g s, rfl⟩⟩

end AlgebraicGeometry
