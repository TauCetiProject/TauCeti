/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Conj

/-!
# Isomorphisms and automorphisms in a categorical pullback

An object of the categorical pullback `F ⊡ G` of `F : A ⥤ B` and `G : C ⥤ B` is a triple `x = (a,
c, α : F a ≅ G c)`. This file describes the isomorphisms and automorphisms of such triples through
one of the two components. A morphism `g` out of `c` comes from a morphism of triples exactly when
its transport along the structural isomorphisms lies in the image of `F`. When `F` is faithful,
the automorphism group of `x` is therefore the group of those automorphisms `g` of `c` for which
`α⁻¹ ∘ G g ∘ α` is the image under `F` of an automorphism of `a`. Symmetrically, for `G` faithful
it is a group of automorphisms of `a`.

If `F = G` restricts bundles to the complement of a divisor, a triple is a modification of bundles,
and the automorphisms of a modification are the automorphisms of its target which extend, after
transport to the source, over the divisor.

## Main declarations

* `CategoryTheory.Limits.CategoricalPullback.nonempty_iso_iff`: two objects are isomorphic exactly
  when their components are isomorphic compatibly with the structural isomorphisms.
* `CategoryTheory.Limits.CategoricalPullback.mem_range_π₂_map_iff`,
  `CategoryTheory.Limits.CategoricalPullback.mem_range_π₁_map_iff`: the morphisms of one component
  that come from morphisms of `F ⊡ G`.
* `CategoryTheory.Limits.CategoricalPullback.range_mapAut_π₂`,
  `CategoryTheory.Limits.CategoricalPullback.range_mapAut_π₁`: the automorphisms of one component
  that come from automorphisms of an object of `F ⊡ G`, as a subgroup.
* `CategoryTheory.Limits.CategoricalPullback.autEquivOfFaithfulLeft`,
  `CategoryTheory.Limits.CategoricalPullback.autEquivOfFaithfulRight`: for `F`, respectively `G`,
  faithful, the automorphism group of an object is this subgroup.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] {F : A ⥤ B} {G : C ⥤ B}

/-- Two objects of `F ⊡ G` are isomorphic exactly when there are isomorphisms between their first
and between their second components which are compatible with the structural isomorphisms. -/
theorem nonempty_iso_iff {x y : F ⊡ G} :
    Nonempty (x ≅ y) ↔ ∃ (f : x.fst ≅ y.fst) (g : x.snd ≅ y.snd),
      F.map f.hom ≫ y.iso.hom = x.iso.hom ≫ G.map g.hom :=
  ⟨fun ⟨e⟩ ↦ ⟨(π₁ F G).mapIso e, (π₂ F G).mapIso e, e.hom.w⟩, fun ⟨f, g, w⟩ ↦ ⟨mkIso f g w⟩⟩

/-- A morphism between the second components of two objects of `F ⊡ G` comes from a morphism of
`F ⊡ G` exactly when its transport along the structural isomorphisms is in the image of `F`. -/
theorem mem_range_π₂_map_iff {x y : F ⊡ G} {g : x.snd ⟶ y.snd} :
    g ∈ Set.range (fun m : x ⟶ y ↦ (π₂ F G).map m) ↔
      x.iso.hom ≫ G.map g ≫ y.iso.inv ∈ Set.range (fun f : x.fst ⟶ y.fst ↦ F.map f) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m.fst, by simp⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, g, by simp [hf]⟩, rfl⟩

/-- A morphism between the first components of two objects of `F ⊡ G` comes from a morphism of
`F ⊡ G` exactly when its transport along the structural isomorphisms is in the image of `G`. -/
theorem mem_range_π₁_map_iff {x y : F ⊡ G} {f : x.fst ⟶ y.fst} :
    f ∈ Set.range (fun m : x ⟶ y ↦ (π₁ F G).map m) ↔
      x.iso.inv ≫ F.map f ≫ y.iso.hom ∈ Set.range (fun g : x.snd ⟶ y.snd ↦ G.map g) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m.snd, by simp⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨f, g, by simp [hg]⟩, rfl⟩

/-- The automorphisms of the second component of `x : F ⊡ G` which come from automorphisms of `x`
are those whose transport to `F.obj x.fst` is the image under `F` of an automorphism of `x.fst`. -/
theorem range_mapAut_π₂ (x : F ⊡ G) :
    ((π₂ F G).mapAut x).range =
      (F.mapAut x.fst).range.comap
      ((x.iso.symm.conjAut : Aut (G.obj x.snd) →* Aut (F.obj x.fst)).comp (G.mapAut x.snd)) := by
  ext g
  constructor
  · rintro ⟨e, rfl⟩
    have h : F.map e.asIso.hom.fst = x.iso.hom ≫ G.map e.asIso.hom.snd ≫ x.iso.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e.asIso.hom.w
    exact ⟨(π₁ F G).mapAut x e, Aut.ext (Iso.ext h)⟩
  · rintro ⟨f, hf⟩
    have h : F.map f.asIso.hom = x.iso.hom ≫ G.map g.asIso.hom ≫ x.iso.inv :=
      congr(($hf).asIso.hom)
    exact ⟨.of (mkIso f.asIso g.asIso <|
      (Iso.eq_comp_inv _).1 (h.trans (Category.assoc _ _ _).symm)), Aut.ext (Iso.ext rfl)⟩

/-- The automorphisms of the first component of `x : F ⊡ G` which come from automorphisms of `x`
are those whose transport to `G.obj x.snd` is the image under `G` of an automorphism of `x.snd`. -/
theorem range_mapAut_π₁ (x : F ⊡ G) :
    ((π₁ F G).mapAut x).range =
      (G.mapAut x.snd).range.comap
      ((x.iso.conjAut : Aut (F.obj x.fst) →* Aut (G.obj x.snd)).comp (F.mapAut x.fst)) := by
  ext f
  constructor
  · rintro ⟨e, rfl⟩
    have h : G.map e.asIso.hom.snd = x.iso.inv ≫ F.map e.asIso.hom.fst ≫ x.iso.hom := by
      rw [Iso.eq_inv_comp]
      exact e.asIso.hom.w.symm
    exact ⟨(π₂ F G).mapAut x e, Aut.ext (Iso.ext h)⟩
  · rintro ⟨g, hg⟩
    have h : G.map g.asIso.hom = x.iso.inv ≫ F.map f.asIso.hom ≫ x.iso.hom :=
      congr(($hg).asIso.hom)
    exact ⟨.of (mkIso f.asIso g.asIso ((Iso.eq_inv_comp _).1 h).symm), Aut.ext (Iso.ext rfl)⟩

/-- For `F` faithful, the automorphism group of `x : F ⊡ G` is the group of the automorphisms of
its second component whose transport to `F.obj x.fst` is the image under `F` of an automorphism of
`x.fst`. -/
noncomputable def autEquivOfFaithfulLeft [F.Faithful] (x : F ⊡ G) :
    Aut x ≃* (F.mapAut x.fst).range.comap
      ((x.iso.symm.conjAut : Aut (G.obj x.snd) →* Aut (F.obj x.fst)).comp (G.mapAut x.snd)) :=
  (MonoidHom.ofInjective ((π₂ F G).mapAut_injective x)).trans
    (MulEquiv.subgroupCongr (range_mapAut_π₂ x))

@[simp]
theorem coe_autEquivOfFaithfulLeft_apply [F.Faithful] (x : F ⊡ G) (e : Aut x) :
    (autEquivOfFaithfulLeft x e : Aut x.snd) = (π₂ F G).mapAut x e :=
  (rfl)

@[simp]
theorem mapAut_π₂_autEquivOfFaithfulLeft_symm_apply [F.Faithful] (x : F ⊡ G)
    (g : (F.mapAut x.fst).range.comap
      ((x.iso.symm.conjAut : Aut (G.obj x.snd) →* Aut (F.obj x.fst)).comp (G.mapAut x.snd))) :
    (π₂ F G).mapAut x ((autEquivOfFaithfulLeft x).symm g) = (g : Aut x.snd) :=
  congrArg Subtype.val ((autEquivOfFaithfulLeft x).apply_symm_apply g)

/-- For `G` faithful, the automorphism group of `x : F ⊡ G` is the group of the automorphisms of
its first component whose transport to `G.obj x.snd` is the image under `G` of an automorphism of
`x.snd`. -/
noncomputable def autEquivOfFaithfulRight [G.Faithful] (x : F ⊡ G) :
    Aut x ≃* (G.mapAut x.snd).range.comap
      ((x.iso.conjAut : Aut (F.obj x.fst) →* Aut (G.obj x.snd)).comp (F.mapAut x.fst)) :=
  (MonoidHom.ofInjective ((π₁ F G).mapAut_injective x)).trans
    (MulEquiv.subgroupCongr (range_mapAut_π₁ x))

@[simp]
theorem coe_autEquivOfFaithfulRight_apply [G.Faithful] (x : F ⊡ G) (e : Aut x) :
    (autEquivOfFaithfulRight x e : Aut x.fst) = (π₁ F G).mapAut x e :=
  (rfl)

@[simp]
theorem mapAut_π₁_autEquivOfFaithfulRight_symm_apply [G.Faithful] (x : F ⊡ G)
    (f : (G.mapAut x.snd).range.comap
      ((x.iso.conjAut : Aut (F.obj x.fst) →* Aut (G.obj x.snd)).comp (F.mapAut x.fst))) :
    (π₁ F G).mapAut x ((autEquivOfFaithfulRight x).symm f) = (f : Aut x.fst) :=
  congrArg Subtype.val ((autEquivOfFaithfulRight x).apply_symm_apply f)

end CategoryTheory.Limits.CategoricalPullback
