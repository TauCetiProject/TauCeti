/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.CategoryTheory.EffectiveEpi.ModObj
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Effective fpqc descent of actions and torsors

Let `p : S' ⟶ S` be an fpqc cover (`TauCeti.AlgebraicGeometry.IsFpqcCover`), for instance a
surjective flat morphism which is quasi-compact or locally of finite presentation, and let `G` be
a monoid scheme over `S`, with base change `G' = G ×_S S'`. Let `X` be a scheme over `S'` with an
action of `G'` and a descent datum `D` relative to `p`. The action is *compatible* with `D` when
the action morphism `G' ×_{S'} X ⟶ X` is a morphism of descent data from the fibre product
`(baseChange p G).tensor D` of the canonical descent datum on `G'` with `D`
(`TauCeti.DescentDatum.tensor`): on points, `s · (g • x) = (s · g) • (s · x)`.

If `X` is affine over `S'`, then `X` descends to a scheme `X₀` affine over `S`, and the action
descends to an action of `G` on `X₀` for which the comparison `X₀ ×_S S' ≅ X` is equivariant
(`TauCeti.DescentDatum.exists_modObj_baseChange_hom_isIso_isModHom`). The descended action is the
only one with this property, and the isomorphism between two descents of `X` is equivariant
(`CategoryTheory.Functor.modObj_eq_of_isModHom`, which holds along any faithful monoidal functor,
and `TauCeti.DescentDatum.Hom.isModHom_descendIso_hom`, which holds along any morphism all of whose
base changes are effective epimorphisms).

For a group scheme `G` affine over `S`, every fppf `G'`-torsor is affine over `S'`
(`TauCeti.GroupScheme.isAffineHom_of_isTorsor`), so a `G'`-torsor with a compatible descent datum
descends to a scheme over `S` with an action of `G`. This is a `G`-torsor when `G` is moreover flat
and locally of finite presentation, for instance a finite locally free group scheme or a finite
constant group (`TauCeti.DescentDatum.exists_isTorsor_baseChange_hom_isIso`), and also when `p` is
an fppf cover, for any affine `G`
(`TauCeti.DescentDatum.exists_isTorsor_baseChange_hom_isIso_of_locallyOfFinitePresentation`).

The proof combines effective descent for schemes affine over the cover
(`TauCeti.DescentDatum.exists_isAffineHom_baseChange_hom_isIso`, Stacks 0245) with descent of an
action compatible with an effective descent datum
(`TauCeti.DescentDatum.Hom.exists_modObj_isModHom`). For torsors, the morphism
`(g, x) ↦ (g • x, x)` is an isomorphism after base change, hence before
(`CategoryTheory.Functor.isIso_lift_smul_snd_modObjObj_iff`). Flatness, surjectivity and local
finite presentation of the structure morphism descend along fpqc covers; for an fppf cover `p`, a
section of `X` over an fppf cover of `S'` is one of `X₀` over an fppf cover of `S`.

## Main results

* `TauCeti.DescentDatum.exists_modObj_baseChange_hom_isIso_isModHom`: **effective descent of
  actions** on schemes affine over the cover.
* `TauCeti.DescentDatum.exists_isTorsor_baseChange_hom_isIso`: **effective fpqc descent of
  torsors** under a group scheme affine, flat and locally of finite presentation.
* `TauCeti.DescentDatum.exists_isTorsor_baseChange_hom_isIso_of_locallyOfFinitePresentation`:
  **effective fppf descent of torsors** under an affine group scheme.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §§1–2.
* The Stacks Project, [Tag 0245](https://stacks.math.columbia.edu/tag/0245) (effective descent for
  affine morphisms) and [Tag 04TY](https://stacks.math.columbia.edu/tag/04TY) (torsors).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped Obj

universe u

namespace TauCeti.DescentDatum

open TauCeti.AlgebraicGeometry

variable {S S' : Scheme.{u}} {p : S' ⟶ S} [IsFpqcCover p]

section Action

variable {G : Over S} [MonObj G] {X : Over S'} [ModObj ((Over.pullback p).obj G) X]
  {D : DescentDatum p X}

/-- **Effective fpqc descent of actions.** Let `p : S' ⟶ S` be an fpqc cover, `G` a monoid scheme
over `S`, and `X` a scheme affine over `S'` with an action of `G ×_S S'` and a descent datum `D`
relative to `p` with which the action is compatible: the action morphism is a morphism of descent
data `a` from the fibre product of the canonical descent datum on `G ×_S S'` with `D`. Then `X`
descends to a scheme `X₀` affine over `S` with an action of `G`, through an isomorphism of descent
data `f : X₀ ×_S S' ≅ X` which is equivariant for the base-changed action on `X₀ ×_S S'`. -/
theorem exists_modObj_baseChange_hom_isIso_isModHom [IsAffineHom X.hom]
    (a : Hom ((baseChange p G).tensor D) D) (ha : a.hom = γ[(Over.pullback p).obj G,X]) :
    ∃ (X₀ : Over S) (_ : ModObj G X₀) (f : Hom (baseChange p X₀) D),
      IsAffineHom X₀.hom ∧ IsIso f.hom ∧
        letI := (Over.pullback p).modObjObj G X₀
        IsModHom ((Over.pullback p).obj G) f.hom := by
  obtain ⟨X₀, hX₀, f, hf⟩ := D.exists_isAffineHom_baseChange_hom_isIso
  obtain ⟨m, hm⟩ := f.exists_modObj_isModHom a ha
  exact ⟨X₀, m, f, hX₀, hf, hm⟩

end Action

section Torsor

variable {G : Grp (Over S)} {X : Over S'} [ModObj ((Over.pullback p).mapGrp.obj G).X X]
  {D : DescentDatum p X}

/-- The common part of the descent of torsors: the descended scheme with its action, on which
`(g, x) ↦ (g • x, x)` is an isomorphism. -/
private theorem exists_isIso_leftSMul [IsAffineHom G.X.hom]
    (h : (Scheme.fppfTopology.over S').IsTorsor ((Over.pullback p).mapGrp.obj G) X)
    (a : Hom ((baseChange p G.X).tensor D) D)
    (ha : a.hom = γ[((Over.pullback p).mapGrp.obj G).X,X]) :
    ∃ (X₀ : Over S) (_ : ModObj G.X X₀) (f : Hom (baseChange p X₀) D), IsIso f.hom ∧
      IsIso (ModObj.leftSMul G.X X₀) ∧
        letI : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X₀) :=
          (Over.pullback p).modObjObj G.X X₀
        IsModHom ((Over.pullback p).mapGrp.obj G).X f.hom := by
  -- The structure morphism of `G ×_S S'` is the base change of that of `G`.
  have : IsAffineHom ((Over.pullback p).mapGrp.obj G).X.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.X.hom p) ‹_›
  have : IsAffineHom X.hom := GroupScheme.isAffineHom_of_isTorsor h
  -- `((Over.pullback p).mapGrp.obj G).X` is `(Over.pullback p).obj G.X` by definition
  -- (`Functor.mapGrp_obj_X`), so the action on `X`, `ha` and the conclusion `hmod` are used
  -- unchanged for the monoid object `(Over.pullback p).obj G.X` of the general statement.
  let : ModObj ((Over.pullback p).obj G.X) X :=
    inferInstanceAs (ModObj ((Over.pullback p).mapGrp.obj G).X X)
  obtain ⟨X₀, _, f, -, hf, hmod⟩ :=
    exists_modObj_baseChange_hom_isIso_isModHom (G := G.X) (D := D) a ha
  let : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X₀) :=
    (Over.pullback p).modObjObj G.X X₀
  have hmod' : IsModHom ((Over.pullback p).mapGrp.obj G).X f.hom := hmod
  refine ⟨X₀, inferInstance, f, hf, ?_, hmod'⟩
  -- `(g, x) ↦ (g • x, x)` is an isomorphism on `X`, hence on `X₀ ×_S S' ≅ X`, hence on `X₀`.
  have : IsIso (ModObj.leftSMul ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X₀)) :=
    (isIso_leftSMul_iff_of_tensorHom_comp_smul (Iso.refl _) (asIso f.hom)
      (by rw [Iso.refl_hom, asIso_hom, id_tensorHom]; exact hmod'.smul_hom.symm)).2
        h.isIso_leftSMul
  exact ((Over.pullback p).isIso_lift_smul_snd_modObjObj_iff G.X X₀).1 this

/-- **Effective fpqc descent of torsors.** Let `p : S' ⟶ S` be an fpqc cover and `G` a group
scheme affine, flat and locally of finite presentation over `S`, for instance finite locally free.
A torsor `X` over `S'` under `G ×_S S'`, with a descent datum `D` relative to `p` with which the
action is compatible, descends to a `G`-torsor `X₀` over `S`, through an isomorphism of descent
data `f : X₀ ×_S S' ≅ X` which is equivariant. For an fppf cover `p` no flatness of `G` is needed
(`TauCeti.DescentDatum.exists_isTorsor_baseChange_hom_isIso_of_locallyOfFinitePresentation`). -/
theorem exists_isTorsor_baseChange_hom_isIso [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]
    (h : (Scheme.fppfTopology.over S').IsTorsor ((Over.pullback p).mapGrp.obj G) X)
    (a : Hom ((baseChange p G.X).tensor D) D)
    (ha : a.hom = γ[((Over.pullback p).mapGrp.obj G).X,X]) :
    ∃ (X₀ : Over S) (_ : ModObj G.X X₀), (Scheme.fppfTopology.over S).IsTorsor G X₀ ∧
      ∃ f : Hom (baseChange p X₀) D, IsIso f.hom ∧
        letI : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X₀) :=
          (Over.pullback p).modObjObj G.X X₀
        IsModHom ((Over.pullback p).mapGrp.obj G).X f.hom := by
  obtain ⟨X₀, _, f, hf, hX₀, hmod⟩ := exists_isIso_leftSMul h a ha
  refine ⟨X₀, inferInstance, ?_, f, hf, hmod⟩
  -- The structure morphism of `G ×_S S'` is the base change of that of `G`.
  have : Flat ((Over.pullback p).mapGrp.obj G).X.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.X.hom p) ‹_›
  have : LocallyOfFinitePresentation ((Over.pullback p).mapGrp.obj G).X.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.X.hom p) ‹_›
  -- The structure morphism of `X₀` is flat, surjective and locally of finite presentation, as
  -- that of `X` is. Instance search does not apply Mathlib's locality of these two properties.
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
      (Q := @RingHom.FinitePresentation)
  have : Flat X₀.hom := f.mem_of_descendsAlong (GroupScheme.flat_of_isTorsor h)
  have : Surjective X₀.hom := f.mem_of_descendsAlong (GroupScheme.surjective_of_isTorsor h)
  have : LocallyOfFinitePresentation X₀.hom :=
    f.mem_of_descendsAlong (GroupScheme.locallyOfFinitePresentation_of_isTorsor h)
  exact GroupScheme.isTorsor_of_isIso_leftSMul hX₀

/-- **Effective fppf descent of torsors.** Let `p : S' ⟶ S` be flat, surjective and locally of
finite presentation and `G` a group scheme affine over `S`. A torsor `X` over `S'` under
`G ×_S S'`, with a descent datum `D` relative to `p` with which the action is compatible, descends
to a `G`-torsor `X₀` over `S`, through an isomorphism of descent data `f : X₀ ×_S S' ≅ X` which is
equivariant. -/
theorem exists_isTorsor_baseChange_hom_isIso_of_locallyOfFinitePresentation
    [LocallyOfFinitePresentation p] [IsAffineHom G.X.hom]
    (h : (Scheme.fppfTopology.over S').IsTorsor ((Over.pullback p).mapGrp.obj G) X)
    (a : Hom ((baseChange p G.X).tensor D) D)
    (ha : a.hom = γ[((Over.pullback p).mapGrp.obj G).X,X]) :
    ∃ (X₀ : Over S) (_ : ModObj G.X X₀), (Scheme.fppfTopology.over S).IsTorsor G X₀ ∧
      ∃ f : Hom (baseChange p X₀) D, IsIso f.hom ∧
        letI : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X₀) :=
          (Over.pullback p).modObjObj G.X X₀
        IsModHom ((Over.pullback p).mapGrp.obj G).X f.hom := by
  obtain ⟨X₀, _, f, hf, hX₀, hmod⟩ := exists_isIso_leftSMul h a ha
  refine ⟨X₀, inferInstance, ⟨hX₀, ?_⟩, f, hf, hmod⟩
  obtain ⟨Z, q, x, _, _, _, hx⟩ := GroupScheme.exists_comp_hom_eq_of_isTorsor h
  rw [Scheme.fppfTopology.coversTop_over_iff]
  refine Scheme.fppfTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck (q ≫ p).singleton_mem_fppfPrecoverage)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  -- The section `x` of `X` over `Z` gives a section of `X₀` over `Z ⟶ S'⟶ S`.
  refine ⟨_, x ≫ (CategoryTheory.inv f.hom).left ≫ pullback.fst X₀.hom p, X₀.hom,
    Presieve.singleton.mk, ?_⟩
  have hw : (CategoryTheory.inv f.hom).left ≫ pullback.snd X₀.hom p = X.hom :=
    Over.w (CategoryTheory.inv f.hom)
  rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hw, reassoc_of% hx]

end Torsor

end TauCeti.DescentDatum
