/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.EffectiveEpi.Basic

import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Factorization of scheme morphisms after flat base change

A morphism out of the source of an effective epimorphism of schemes descends uniquely
if it factors through the new base after a flat surjective base change. The base-changed
factorization gives the compatibility for effective descent because flat surjections
are epimorphisms.

The base change of a surjective, flat, quasi-compact morphism is an effective epimorphism
(`AlgebraicGeometry.Scheme.effectiveEpi_of_isPullback_of_flat`), by Mathlib's fpqc
effective-epimorphism instance in `Mathlib.AlgebraicGeometry.Sites.Fpqc`.

Let `P` and `Q` be schemes over `U`, lying over schemes `X` and `Y` over `M`, compatibly with a
morphism `U ⟶ M`, and let `P ⟶ X` be an epimorphism. A morphism `P ⟶ Q` over `U` whose composite to
`Y` factors through `X` comes from a unique morphism `X ⟶ Y` over `M`
(`AlgebraicGeometry.Scheme.existsUnique_comp_eq_and_comp_eq_comp`). If `P` and `Q` are the base
changes of `X` and `Y` along a surjective, flat, quasi-compact morphism, an isomorphism `P ≅ Q`
comes in this way from a unique isomorphism `X ≅ Y`
(`AlgebraicGeometry.Scheme.existsUnique_iso_comp_eq_and_comp_eq_comp`).

Whether every morphism of a given kind out of the source of `q : X ⟶ Y` factors uniquely through `q`
can also be tested on a basis of opens of `Y`
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isBasis`); here `q` is arbitrary.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u w

namespace AlgebraicGeometry.Scheme

/-- The base change `π : P ⟶ X` of a surjective, flat, quasi-compact morphism `q : U ⟶ M` is an
effective epimorphism. -/
theorem effectiveEpi_of_isPullback_of_flat {U M X P : Scheme.{u}} {q : U ⟶ M} {f : X ⟶ M}
    {π : P ⟶ X} {s : P ⟶ U} [Flat q] [Surjective q] [QuasiCompact q]
    (hP : IsPullback π s f q) : EffectiveEpi π := by
  have : Flat π := MorphismProperty.of_isPullback hP.flip ‹_›
  have : Surjective π := MorphismProperty.of_isPullback hP.flip ‹_›
  have : QuasiCompact π := MorphismProperty.of_isPullback hP.flip ‹_›
  infer_instance

/-- Let `P` and `Q` be schemes over `U`, lying over schemes `X` and `Y` over `M`, compatibly with
`q : U ⟶ M`, and let `π : P ⟶ X` be an epimorphism. Let `φ : P ⟶ Q` be a morphism over `U` whose
composite with `πY : Q ⟶ Y` factors through `π`. Then it factors through a unique morphism `X ⟶ Y`
over `M`. -/
theorem existsUnique_comp_eq_and_comp_eq_comp {U M X Y P Q : Scheme.{u}} {q : U ⟶ M} {f : X ⟶ M}
    {π : P ⟶ X} {s : P ⟶ U} {fY : Y ⟶ M} {πY : Q ⟶ Y} {sY : Q ⟶ U} [Epi π] (hP : π ≫ f = s ≫ q)
    (hQ : πY ≫ fY = sY ≫ q) {φ : P ⟶ Q} (hφs : φ ≫ sY = s)
    (h : ∃ φ₀ : X ⟶ Y, π ≫ φ₀ = φ ≫ πY) :
    ∃! φ₀ : X ⟶ Y, φ₀ ≫ fY = f ∧ π ≫ φ₀ = φ ≫ πY := by
  obtain ⟨φ₀, hφ₀⟩ := h
  refine ⟨φ₀, ⟨?_, hφ₀⟩, fun φ₁ hφ₁ ↦ (cancel_epi π).mp (hφ₁.2.trans hφ₀.symm)⟩
  rw [← cancel_epi π, reassoc_of% hφ₀, hQ, reassoc_of% hφs, hP]

/-- Let `P` and `Q` be the base changes of schemes `X` and `Y` over `M` along a surjective, flat,
quasi-compact morphism `q : U ⟶ M`, and let `e : P ≅ Q` be an isomorphism over `U` whose composite
with `Q ⟶ Y` factors through `P ⟶ X`. Then `e` is the base change of a unique isomorphism `X ≅ Y`
over `M`. -/
theorem existsUnique_iso_comp_eq_and_comp_eq_comp {U M X Y P Q : Scheme.{u}} {q : U ⟶ M}
    [Flat q] [Surjective q] [QuasiCompact q] {f : X ⟶ M} {π : P ⟶ X} {s : P ⟶ U} {fY : Y ⟶ M}
    {πY : Q ⟶ Y} {sY : Q ⟶ U} (hP : IsPullback π s f q) (hQ : IsPullback πY sY fY q) (e : P ≅ Q)
    (hes : e.hom ≫ sY = s) (h : ∃ φ₀ : X ⟶ Y, π ≫ φ₀ = e.hom ≫ πY) :
    ∃! e₀ : X ≅ Y, e₀.hom ≫ fY = f ∧ π ≫ e₀.hom = e.hom ≫ πY := by
  have := effectiveEpi_of_isPullback_of_flat hP
  obtain ⟨φ, ⟨rfl, hφ⟩, huniq⟩ := existsUnique_comp_eq_and_comp_eq_comp hP.w hQ.w hes h
  subst hes
  -- `e` is the base change of `φ` along `πY`, and isomorphisms descend along `πY`.
  have hπY : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) πY :=
    ⟨⟨MorphismProperty.of_isPullback hQ.flip ‹_›, MorphismProperty.of_isPullback hQ.flip ‹_›⟩,
      MorphismProperty.of_isPullback hQ.flip ‹_›⟩
  have : IsIso φ := MorphismProperty.of_isPullback_of_descendsAlong
    (P := .isomorphisms Scheme) (.of_right hP.flip hφ.symm hQ.flip) hπY (.infer_property e.hom)
  exact ⟨asIso φ, ⟨rfl, hφ⟩, fun e₁ he₁ ↦ Iso.ext (huniq _ he₁)⟩

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism factors uniquely through an effective epimorphism if its pullback along a
flat surjection factors through the new base. -/
theorem existsUnique_comp_eq_of_pullback_fst_comp_eq_snd_comp
    {S X Y S' : Scheme.{u}} (p : X ⟶ S) (e : S' ⟶ S) (f : X ⟶ Y)
    [EffectiveEpi p] [Flat e] [Surjective e] (c : S' ⟶ Y)
    (h : pullback.fst p e ≫ f = pullback.snd p e ≫ c) :
    ∃! d : S ⟶ Y, p ≫ d = f := by
  have he : ∀ {Z : Scheme.{u}} (a b : Z ⟶ X), a ≫ p = b ≫ p → a ≫ f = b ≫ f := by
    intro Z a b hab
    let s : Z ⟶ S := a ≫ p
    let k : pullback s e ⟶ Z := pullback.fst s e
    let t : pullback s e ⟶ S' := pullback.snd s e
    have ha : (k ≫ a) ≫ p = t ≫ e := by
      rw [Category.assoc]
      exact pullback.condition
    have hb : (k ≫ b) ≫ p = t ≫ e := by
      rw [Category.assoc, ← hab]
      exact pullback.condition
    have eq (g : Z ⟶ X) (hg : (k ≫ g) ≫ p = t ≫ e) : k ≫ g ≫ f = t ≫ c := by
      calc
        _ = pullback.lift (k ≫ g) t hg ≫ (pullback.fst p e ≫ f) := by simp
        _ = _ := by rw [h]; simp
    have : Epi k := Flat.epi_of_flat_of_surjective (pullback.fst s e)
    exact (cancel_epi k).mp ((eq a ha).trans (eq b hb).symm)
  exact ⟨EffectiveEpi.desc p f he, EffectiveEpi.fac p f he,
    fun d hd ↦ EffectiveEpi.uniq p f he d hd⟩

/-- **Unique factorisation through a morphism is local on the target.** Let `q : X ⟶ Y` and
`h : X ⟶ Z` be morphisms of schemes, and let `j i : U i ⟶ Y` be open immersions whose images form a
basis of the topology of `Y`. If the restriction of `h` to the inverse image of each `U i` factors
uniquely through `U i`, then `h` factors uniquely through `q`. -/
theorem existsUnique_comp_eq_of_isBasis {X Y Z : Scheme.{u}} (q : X ⟶ Y) (h : X ⟶ Z)
    {ι : Type w} {U : ι → Scheme.{u}} (j : ∀ i, U i ⟶ Y) [∀ i, IsOpenImmersion (j i)]
    (hj : Opens.IsBasis (Set.range fun i ↦ (j i).opensRange))
    (hU : ∀ i, ∃! φ : U i ⟶ Z, pullback.snd q (j i) ≫ φ = pullback.fst q (j i) ≫ h) :
    ∃! φ : Y ⟶ Z, q ≫ φ = h := by
  choose φ hφ hφu using hU
  let 𝒰 : Y.OpenCover := .mkOfCovers ι U j (fun y ↦ by
    obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ := Opens.isBasis_iff_nbhd.mp hj (Opens.mem_top y)
    exact ⟨i, hi⟩) inferInstance
  let : Preorder 𝒰.I₀ := .lift fun i ↦ (𝒰.f i).opensRange
  let : 𝒰.LocallyDirected := .ofIsBasisOpensRange Iff.rfl hj
  -- the local factorisations are compatible with inclusions between members of the basis
  have hres {i k : 𝒰.I₀} (l : i ⟶ k) : 𝒰.trans l ≫ φ k = φ i := by
    refine hφu i _ ?_
    let t : U i ⟶ U k := 𝒰.trans l
    have ht : t ≫ j k = j i := 𝒰.trans_map l
    let a : pullback q (j i) ⟶ pullback q (j k) := pullback.lift (pullback.fst q (j i))
      (pullback.snd q (j i) ≫ t) (by rw [Category.assoc, ht, pullback.condition])
    have h₁ : a ≫ pullback.fst q (j k) = pullback.fst q (j i) := pullback.lift_fst _ _ _
    have h₂ : a ≫ pullback.snd q (j k) = pullback.snd q (j i) ≫ t := pullback.lift_snd _ _ _
    calc
      pullback.snd q (j i) ≫ t ≫ φ k = a ≫ pullback.snd q (j k) ≫ φ k := by
        rw [reassoc_of% h₂]
      _ = pullback.fst q (j i) ≫ h := by rw [hφ k, reassoc_of% h₁]
  have hglue (i : ι) : j i ≫ 𝒰.glueMorphismsOfLocallyDirected φ hres = φ i :=
    𝒰.map_glueMorphismsOfLocallyDirected φ hres i
  refine ⟨𝒰.glueMorphismsOfLocallyDirected φ hres,
    Scheme.Cover.hom_ext (𝒰.pullback₁ q) _ _ fun (i : ι) ↦ ?_,
    fun ψ hψ ↦ 𝒰.hom_ext _ _ fun (i : ι) ↦ (hφu i (j i ≫ ψ) ?_).trans (hglue i).symm⟩
  · calc
      pullback.fst q (j i) ≫ q ≫ 𝒰.glueMorphismsOfLocallyDirected φ hres =
          pullback.snd q (j i) ≫ φ i := by rw [pullback.condition_assoc, hglue]
      _ = pullback.fst q (j i) ≫ h := hφ i
  · dsimp only at hψ ⊢
    rw [← pullback.condition_assoc, hψ]

end AlgebraicGeometry.Scheme.Hom
