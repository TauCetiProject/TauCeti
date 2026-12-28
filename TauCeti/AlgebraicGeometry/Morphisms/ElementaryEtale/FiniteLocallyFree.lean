/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Morphisms.ElementaryEtale.Basic

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Étale-local finite locally free refinements of quasi-finite flat covers

Let `f : X ⟶ S` be flat and locally of finite presentation, and quasi-finite at `x`. After an
elementary étale neighbourhood `(U, u)` of `f x`, a neighbourhood of `x` in `X ×[S] U` becomes
finite over `U` (`AlgebraicGeometry.Scheme.Hom.exists_elementaryEtale_finite_of_isolated`, Stacks,
Lemma 37.41.1 (02LK)). That neighbourhood is also flat and locally of finite presentation over
`U`, so it is finite locally free over `U`; in particular its image is open, and shrinking `U` to
this image makes it surjective. Hence an fppf covering whose members are locally quasi-finite is
refined by a family `V_a ⟶ U_a ⟶ S` of surjective finite locally free morphisms over the members
of an étale covering of `S` (Stacks, Lemma 37.48.1 (0DET), for coverings with locally
quasi-finite members).

The general case of Stacks 0DET first refines an arbitrary fppf covering by one with locally
quasi-finite members (Stacks, Lemma 37.23.7 (0572)), which is not proved here. Together they
reduce fppf cohomology vanishing, étale locally, to the Čech complexes of finite locally free
surjections, as in the comparison of étale and fppf cohomology of Stacks, Lemma 59.100.5
(0F0H), property (5).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_elementaryEtale_isFinite_flat_surjective`: the local
  statement at a quasi-finite point.
* `AlgebraicGeometry.Scheme.exists_etaleCover_isFinite_flat_surjective`: a flat, locally finitely
  presented family that is quasi-finite at some point over each point of the base, for instance an
  fppf covering with locally quasi-finite members, is refined, étale locally on the base, by
  surjective finite locally free morphisms.

## References

* [Stacks Project, Lemma 37.41.1](https://stacks.math.columbia.edu/tag/02LK)
* [Stacks Project, Lemma 37.48.1](https://stacks.math.columbia.edu/tag/0DET)
* [Stacks Project, Lemma 59.100.5](https://stacks.math.columbia.edu/tag/0F0H)
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- **Finite locally free models of a quasi-finite point of a flat morphism.** Let `f : X ⟶ S` be
flat and locally of finite presentation, and quasi-finite at `x`. Then there are an elementary
étale neighbourhood `(U, u)` of `f x` (`φ : U ⟶ S` étale, `φ u = f x`, `κ(f x) ≅ κ(u)`) and a
surjective finite locally free morphism `p : V ⟶ U` (finite, flat and locally of finite
presentation) such that `p ≫ φ` factors through `f` by a morphism `g : V ⟶ X`, and some `v : V`
satisfies `p v = u` and `g v = x`. This is the local step of Stacks, Lemma 37.48.1 (0DET). -/
theorem Scheme.Hom.exists_elementaryEtale_isFinite_flat_surjective {X S : Scheme.{u}}
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] {x : X} (hx : f.QuasiFiniteAt x) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ S) (u : U), Etale φ ∧ φ u = f x ∧ IsIso (φ.residueFieldMap u) ∧
      ∃ (V : Scheme.{u}) (p : V ⟶ U) (g : V ⟶ X), IsFinite p ∧ Flat p ∧
        LocallyOfFinitePresentation p ∧ Surjective p ∧ g ≫ f = p ≫ φ ∧
        ∃ v : V, p v = u ∧ g v = x := by
  obtain ⟨U, φ, u, hφ, hφu, hres, V, v, hfin, hvx, hvu, -, -⟩ :=
    f.exists_elementaryEtale_finite_of_isolated hx
  -- The open `V` of `X ×[S] U` is finite, flat and locally of finite presentation over `U`.
  let q : (V : Scheme.{u}) ⟶ U := V.ι ≫ pullback.snd f φ
  have : IsFinite q := hfin
  -- Its image `W` is open, as `q` is flat and locally of finite presentation.
  let W : U.Opens := ⟨Set.range q, q.isOpenMap.isOpen_range⟩
  have hqv : q v = u :=
    (Scheme.Hom.comp_apply V.ι _ v).trans ((congrArg (pullback.snd f φ) (V.ι_apply v)).trans hvu)
  have huW : u ∈ W := ⟨v, hqv⟩
  -- Membership in the preimage of `W` is membership of the image in `W`, the range of `q`.
  have hvW : v ∈ q ⁻¹ᵁ W := ⟨v, rfl⟩
  let u' : (W : Scheme.{u}) := ⟨u, huW⟩
  refine ⟨W, W.ι ≫ φ, u', inferInstance, hφu, ?_, q ⁻¹ᵁ W, q ∣_ W,
    (q ⁻¹ᵁ W).ι ≫ V.ι ≫ pullback.fst f φ, inferInstance, inferInstance, inferInstance, ⟨?_⟩,
    ?_, ⟨v, hvW⟩, Subtype.ext ((morphismRestrict_base_coe q W _).trans hqv), ?_⟩
  · -- The inclusion `W.ι` sends `u'` to `u`, so `hres` applies to its image.
    rw [Scheme.residueFieldMap_comp]
    have : IsIso (φ.residueFieldMap (W.ι u')) := by
      rwa [Scheme.Opens.ι_apply]
    exact IsIso.comp_isIso' this inferInstance
  · rintro ⟨_, y, rfl⟩
    exact ⟨⟨y, ⟨y, rfl⟩⟩, Subtype.ext (morphismRestrict_base_coe q W _)⟩
  · rw [morphismRestrict_ι_assoc]
    simp [q, pullback.condition]
  · refine (Scheme.Hom.comp_apply _ _ _).trans <| (Scheme.Hom.comp_apply _ _ _).trans ?_
    rw [Scheme.Opens.ι_apply, Scheme.Opens.ι_apply]
    exact hvx

/-- **Étale-local finite locally free refinement of a quasi-finite fppf covering** (Stacks,
Lemma 37.48.1 (0DET), for coverings with locally quasi-finite members). Let `f i : X i ⟶ S` be a
family of flat, locally finitely presented morphisms such that every point of `S` is the image of
a point at which some `f i` is quasi-finite; for instance, a jointly surjective family of locally
quasi-finite morphisms (`AlgebraicGeometry.Scheme.Hom.quasiFiniteAt`). Then there is an étale
cover `𝒰` of `S` such that over each member `𝒰.X j` there are a surjective finite locally free
morphism `p : V ⟶ 𝒰.X j` and an index `i` for which `p ≫ 𝒰.f j` factors through `f i`. Thus the
fppf covering `{V ⟶ S}` refines `{f i}`. -/
@[stacks 0DET "for fppf coverings with locally quasi-finite members"]
theorem Scheme.exists_etaleCover_isFinite_flat_surjective {S : Scheme.{u}} {ι : Type*}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, Flat (f i)]
    [∀ i, LocallyOfFinitePresentation (f i)]
    (hf : ∀ s : S, ∃ (i : ι) (x : X i), f i x = s ∧ (f i).QuasiFiniteAt x) :
    ∃ 𝒰 : S.Cover.{u} (precoverage @Etale), ∀ j : 𝒰.I₀,
      ∃ (V : Scheme.{u}) (p : V ⟶ 𝒰.X j) (i : ι) (g : V ⟶ X i), IsFinite p ∧ Flat p ∧
        LocallyOfFinitePresentation p ∧ Surjective p ∧ g ≫ f i = p ≫ 𝒰.f j := by
  choose i x hx hqf using hf
  choose U φ u hφ hφu _ V p g hp₁ hp₂ hp₃ hp₄ hgp _
    using fun s : S ↦ (f (i s)).exists_elementaryEtale_isFinite_flat_surjective (hqf s)
  exact ⟨.mkOfCovers S U φ (fun s ↦ ⟨s, u s, (hφu s).trans (hx s)⟩) hφ,
    fun s ↦ ⟨V s, p s, i s, g s, hp₁ s, hp₂ s, hp₃ s, hp₄ s, hgp s⟩⟩

end AlgebraicGeometry
