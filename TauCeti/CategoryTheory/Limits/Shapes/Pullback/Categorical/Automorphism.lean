/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

/-!
# Automorphisms in a categorical pullback

An object of the categorical pullback `F ⊡ G` of `F : A ⥤ B` and `G : C ⥤ B` is a triple `x = (a,
c, α : F a ≅ G c)`. This file describes the automorphisms of such a triple through one of the two
components. When `F` is faithful, the automorphism group of `x` is the group of those automorphisms
`g` of `c` for which `α⁻¹ ∘ G g ∘ α` is the image under `F` of an automorphism of `a`.
Symmetrically, for `G` faithful it is a group of automorphisms of `a`. The corresponding statements
for morphisms are `CategoryTheory.Limits.CategoricalPullback.mem_range_π₂_map_iff` and
`CategoryTheory.Limits.CategoricalPullback.mem_range_π₁_map_iff`.

If `F = G` restricts bundles to the complement of a divisor, a triple is a pair of bundles with an
isomorphism between their restrictions. The modifications of bundles are those triples whose
isomorphism is meromorphic along the divisor. An isomorphism of modifications is an isomorphism of
triples, so the automorphisms of a modification are the automorphisms of its target which extend,
after transport to the source, over the divisor.

## Main declarations

* `CategoryTheory.Limits.CategoricalPullback.range_mapAut_π₂`,
  `CategoryTheory.Limits.CategoricalPullback.range_mapAut_π₁`: the automorphisms of one component
  that come from automorphisms of an object of `F ⊡ G`, as a subgroup.
* `CategoryTheory.Limits.CategoricalPullback.autEquivOfFaithfulLeft`,
  `CategoryTheory.Limits.CategoricalPullback.autEquivOfFaithfulRight`: for `F`, respectively `G`,
  faithful, the automorphism group of an object is this subgroup. Membership in it is described by
  `CategoryTheory.Functor.mem_comap_range_mapAut_iff`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §III.3, for the definition of a modification of bundles, which is the example
  above. The results of this file are general category theory and are not taken from there.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] {F : A ⥤ B} {G : C ⥤ B}

/-- The automorphisms of the second component of `x : F ⊡ G` which come from automorphisms of `x`
are those whose transport to `F.obj x.fst` is the image under `F` of an automorphism of `x.fst`. -/
theorem range_mapAut_π₂ (x : F ⊡ G) :
    ((π₂ F G).mapAut x).range =
      (F.mapAut x.fst).range.comap
      ((x.iso.symm.conjAut : Aut (G.obj x.snd) →* Aut (F.obj x.fst)).comp (G.mapAut x.snd)) := by
  ext (g : Aut x.snd)
  refine (Functor.mem_range_mapAut_iff (π₂ F G)).trans
    (Iff.trans ?_ (Functor.mem_comap_range_mapAut_iff F x.iso.symm).symm)
  constructor
  · rintro ⟨e, (he : e.asIso.hom.snd = g.asIso.hom)⟩
    have h : F.map e.asIso.hom.fst = x.iso.hom ≫ G.map e.asIso.hom.snd ≫ x.iso.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact e.asIso.hom.w
    rw [he] at h
    exact ⟨.of ((π₁ F G).mapIso e.asIso), h⟩
  · rintro ⟨f, (hf : F.map f.asIso.hom = x.iso.hom ≫ G.map g.asIso.hom ≫ x.iso.inv)⟩
    rw [← Category.assoc, Iso.eq_comp_inv] at hf
    exact ⟨.of (mkIso f.asIso g.asIso hf), rfl⟩

/-- The automorphisms of the first component of `x : F ⊡ G` which come from automorphisms of `x`
are those whose transport to `G.obj x.snd` is the image under `G` of an automorphism of `x.snd`. -/
theorem range_mapAut_π₁ (x : F ⊡ G) :
    ((π₁ F G).mapAut x).range =
      (G.mapAut x.snd).range.comap
      ((x.iso.conjAut : Aut (F.obj x.fst) →* Aut (G.obj x.snd)).comp (F.mapAut x.fst)) := by
  ext (f : Aut x.fst)
  refine (Functor.mem_range_mapAut_iff (π₁ F G)).trans
    (Iff.trans ?_ (Functor.mem_comap_range_mapAut_iff G x.iso).symm)
  constructor
  · rintro ⟨e, (he : e.asIso.hom.fst = f.asIso.hom)⟩
    have h : G.map e.asIso.hom.snd = x.iso.inv ≫ F.map e.asIso.hom.fst ≫ x.iso.hom := by
      rw [Iso.eq_inv_comp]
      exact e.asIso.hom.w.symm
    rw [he] at h
    exact ⟨.of ((π₂ F G).mapIso e.asIso), h⟩
  · rintro ⟨g, hg⟩
    rw [Iso.eq_inv_comp] at hg
    exact ⟨.of (mkIso f.asIso g.asIso hg.symm), rfl⟩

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
    (autEquivOfFaithfulLeft x e : Aut x.snd) = (π₂ F G).mapAut x e := by
  rw [autEquivOfFaithfulLeft]
  exact (congrArg Subtype.val (MulEquiv.trans_apply _ _ e)).trans
    ((MulEquiv.subgroupCongr_apply _ _).trans (MonoidHom.ofInjective_apply _))

@[simp]
theorem mapAut_π₂_autEquivOfFaithfulLeft_symm_apply [F.Faithful] (x : F ⊡ G)
    (g : (F.mapAut x.fst).range.comap
      ((x.iso.symm.conjAut : Aut (G.obj x.snd) →* Aut (F.obj x.fst)).comp (G.mapAut x.snd))) :
    (π₂ F G).mapAut x ((autEquivOfFaithfulLeft x).symm g) = (g : Aut x.snd) := by
  rw [← coe_autEquivOfFaithfulLeft_apply, MulEquiv.apply_symm_apply]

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
    (autEquivOfFaithfulRight x e : Aut x.fst) = (π₁ F G).mapAut x e := by
  rw [autEquivOfFaithfulRight]
  exact (congrArg Subtype.val (MulEquiv.trans_apply _ _ e)).trans
    ((MulEquiv.subgroupCongr_apply _ _).trans (MonoidHom.ofInjective_apply _))

@[simp]
theorem mapAut_π₁_autEquivOfFaithfulRight_symm_apply [G.Faithful] (x : F ⊡ G)
    (f : (G.mapAut x.snd).range.comap
      ((x.iso.conjAut : Aut (F.obj x.fst) →* Aut (G.obj x.snd)).comp (F.mapAut x.fst))) :
    (π₁ F G).mapAut x ((autEquivOfFaithfulRight x).symm f) = (f : Aut x.fst) := by
  rw [← coe_autEquivOfFaithfulRight_apply, MulEquiv.apply_symm_apply]

end CategoryTheory.Limits.CategoricalPullback
