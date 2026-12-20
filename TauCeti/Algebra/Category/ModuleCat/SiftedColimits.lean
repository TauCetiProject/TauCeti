/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.CategoryTheory.ConcreteCategory.Elementwise
import Mathlib.CategoryTheory.IsConnected
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.CategoryTheory.Limits.Sifted

/-!
# Sifted colimits of modules

In a colimit of modules over a sifted category, each element comes from one stage, and two elements
come from one common stage, also for two diagrams over different rings. This needs only that each
two objects of the index category have maps to a common object. The category of two parallel arrows
has this property, but it is not sifted.

Over a sifted category, a family of bilinear maps on the stages with values in one module,
compatible with the transition maps, induces a bilinear map on the colimits: the value does not
depend on the common stage, because the common stages of two objects form a connected category.

## Main results

* `ModuleCat.exists_ι_apply_eq_of_cocone_objs`, `ModuleCat.exists_ι_apply_eq_pair_of_cocone_objs`:
  the elements of a colimit come from one stage, if each two objects of the index category have maps
  to a common object. The sifted cases are `ModuleCat.exists_ι_apply_eq_of_isSifted` and
  `ModuleCat.exists_ι_apply_eq_pair_of_isSifted`.
* `ModuleCat.bilinearOfIsSifted`: the bilinear map on sifted colimits that is induced by compatible
  bilinear maps on the stages, with its values `ModuleCat.bilinearOfIsSifted_ι_apply`.
* `ModuleCat.bilinear_ext_of_cocone_objs`, `ModuleCat.bilinear_ext_of_isSifted`: a bilinear map on
  colimits is determined by its values on pairs of elements from a common stage.
-/

public section

open CategoryTheory Limits

universe w w₁ w₂

namespace ModuleCat

variable {J : Type*} [Category* J]

section Ring

variable {R : Type*} [Ring R] {F : J ⥤ ModuleCat.{w} R}

/-- The leg of a cocone at the stage `i`, as a linear map to the vertex. -/
private abbrev leg (c : Cocone F) (i : J) : F.obj i →ₗ[R] c.pt := (c.ι.app i).hom

/-- Suppose that each two objects of the nonempty category `J` have maps to a common object. Then
every element of a colimit of modules of shape `J` comes from one stage. -/
theorem exists_ι_apply_eq_of_cocone_objs [Nonempty J]
    (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True) {c : Cocone F} (hc : IsColimit c)
    (a : c.pt) : ∃ (i : J) (x : F.obj i), (c.ι.app i).hom x = a := by
  -- The ranges of the legs span the colimit, and they are directed.
  have ha : a ∈ ⨆ i, LinearMap.range (leg c i) :=
    (TauCeti.ModuleCat.iSup_range_eq_top_of_isColimit hc).ge Submodule.mem_top
  have hd : Directed (· ≤ ·) fun i ↦ LinearMap.range (leg c i) := fun i j ↦ by
    obtain ⟨t, u, v, -⟩ := hJ i j
    refine ⟨t, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨F.map u x, c.w_apply u x⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨F.map v y, c.w_apply v y⟩
  exact (Submodule.mem_iSup_of_directed _ hd).1 ha

/-- Every element of a sifted colimit of modules comes from one stage. -/
theorem exists_ι_apply_eq_of_isSifted [IsSifted J] {c : Cocone F} (hc : IsColimit c) (a : c.pt) :
    ∃ (i : J) (x : F.obj i), (c.ι.app i).hom x = a :=
  have : Nonempty J := IsSifted.nonempty
  exists_ι_apply_eq_of_cocone_objs IsSiftedOrEmpty.cocone_objs hc a

end Ring

/-- Suppose that each two objects of the nonempty category `J` have maps to a common object. Then
two elements of colimits of modules, for two diagrams of shape `J`, come from one common stage. The
two diagrams can have different base rings. -/
theorem exists_ι_apply_eq_pair_of_cocone_objs [Nonempty J]
    (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True) {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {F : J ⥤ ModuleCat.{w₁} R₁} {G : J ⥤ ModuleCat.{w₂} R₂} {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (a : cF.pt) (b : cG.pt) :
    ∃ (i : J) (x : F.obj i) (y : G.obj i), (cF.ι.app i).hom x = a ∧ (cG.ι.app i).hom y = b := by
  obtain ⟨i, x, rfl⟩ := exists_ι_apply_eq_of_cocone_objs hJ hF a
  obtain ⟨j, y, rfl⟩ := exists_ι_apply_eq_of_cocone_objs hJ hG b
  obtain ⟨t, u, v, -⟩ := hJ i j
  exact ⟨t, F.map u x, G.map v y, cF.w_apply u x, cG.w_apply v y⟩

/-- Two elements of sifted colimits of modules, for two diagrams of the same shape, come from one
common stage. The two diagrams can have different base rings. -/
theorem exists_ι_apply_eq_pair_of_isSifted [IsSifted J] {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {F : J ⥤ ModuleCat.{w₁} R₁} {G : J ⥤ ModuleCat.{w₂} R₂} {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (a : cF.pt) (b : cG.pt) :
    ∃ (i : J) (x : F.obj i) (y : G.obj i), (cF.ι.app i).hom x = a ∧ (cG.ι.app i).hom y = b :=
  have : Nonempty J := IsSifted.nonempty
  exists_ι_apply_eq_pair_of_cocone_objs IsSiftedOrEmpty.cocone_objs hF hG a b

section Bilinear

variable {R : Type*} [CommRing R]

/-- Suppose that each two objects of `J` have maps to a common object. Then two bilinear maps on
colimits of shape `J` are equal if they agree on the pairs of elements that come from a common
stage. -/
theorem bilinear_ext_of_cocone_objs
    (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True) {F : J ⥤ ModuleCat.{w₁} R}
    {G : J ⥤ ModuleCat.{w₂} R} {cF : Cocone F} (hF : IsColimit cF) {cG : Cocone G}
    (hG : IsColimit cG) {P : Type*} [AddCommMonoid P] [Module R P]
    {m m' : cF.pt →ₗ[R] cG.pt →ₗ[R] P}
    (h : ∀ (i : J) (x : F.obj i) (y : G.obj i),
      m ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) =
        m' ((cF.ι.app i).hom x) ((cG.ι.app i).hom y)) : m = m' := by
  refine LinearMap.ext₂ fun a b ↦ ?_
  cases isEmpty_or_nonempty J
  · -- The colimit of the empty diagram is zero.
    have h0 : 𝟙 cF.pt = 0 := hF.hom_ext isEmptyElim
    have ha : a = 0 := by simpa using congr($h0 a)
    rw [ha, map_zero, map_zero]
  · obtain ⟨i, x, y, rfl, rfl⟩ := exists_ι_apply_eq_pair_of_cocone_objs hJ hF hG a b
    exact h i x y

/-- Two bilinear maps on sifted colimits are equal if they agree on the pairs of elements that come
from a common stage. -/
theorem bilinear_ext_of_isSifted [IsSiftedOrEmpty J] {F : J ⥤ ModuleCat.{w₁} R}
    {G : J ⥤ ModuleCat.{w₂} R} {cF : Cocone F} (hF : IsColimit cF) {cG : Cocone G}
    (hG : IsColimit cG) {P : Type*} [AddCommMonoid P] [Module R P]
    {m m' : cF.pt →ₗ[R] cG.pt →ₗ[R] P}
    (h : ∀ (i : J) (x : F.obj i) (y : G.obj i),
      m ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) =
        m' ((cF.ι.app i).hom x) ((cG.ι.app i).hom y)) : m = m' :=
  bilinear_ext_of_cocone_objs IsSiftedOrEmpty.cocone_objs hF hG h

variable {F G : J ⥤ ModuleCat.{w} R} {P : Type w} [AddCommGroup P] [Module R P]

/-- The value `β (u x) (v y)` does not depend on the common stage that is used. -/
private lemma bilinear_map_eq [IsSiftedOrEmpty J] (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] P)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      β t' (F.map w x) (G.map w y) = β t x y)
    {i j t t' : J} (u : i ⟶ t) (v : j ⟶ t) (u' : i ⟶ t') (v' : j ⟶ t')
    (x : F.obj i) (y : G.obj j) :
    β t (F.map u x) (G.map v y) = β t' (F.map u' x) (G.map v' y) := by
  -- The common stages of `i` and `j` are the objects of a connected category.
  refine constant_of_preserves_morphisms
    (fun Z : StructuredArrow (i, j) (Functor.diag J) ↦
      β Z.right (F.map (Y := Z.right) Z.hom.1 x) (G.map (Y := Z.right) Z.hom.2 y))
    (fun Z Z' w ↦ ?_) (StructuredArrow.mk (u, v)) (StructuredArrow.mk (u', v'))
  have h₁ : Z.hom.1 ≫ w.right = Z'.hom.1 := congrArg _root_.Prod.fst (StructuredArrow.w w)
  have h₂ : Z.hom.2 ≫ w.right = Z'.hom.2 := congrArg _root_.Prod.snd (StructuredArrow.w w)
  rw [← hβ w.right, ← h₁, ← h₂]
  simp

/-- An element `x` of one stage of `F` gives a linear map on the colimit of `G`. -/
private lemma exists_linearMap_leg [IsSiftedOrEmpty J] {cG : Cocone G} (hG : IsColimit cG)
    (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] P)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      β t' (F.map w x) (G.map w y) = β t x y) (i : J) (x : F.obj i) :
    ∃ f : cG.pt →ₗ[R] P, ∀ (j t : J) (u : i ⟶ t) (v : j ⟶ t) (y : G.obj j),
      f (leg cG j y) = β t (F.map u x) (G.map v y) := by
  choose t u v _ using IsSiftedOrEmpty.cocone_objs i
  let f (j : J) : G.obj j →ₗ[R] P := β (t j) (F.map (u j) x) ∘ₗ (G.map (v j)).hom
  have hf (j j' : J) (g : j ⟶ j') (y : G.obj j) : f j' (G.map g y) = f j y := by
    have h := bilinear_map_eq β hβ (u j') (g ≫ v j') (u j) (v j) x y
    simpa [f] using h
  let s : Cocone G :=
    { pt := ModuleCat.of R P
      ι := { app j := ModuleCat.ofHom (f j)
             naturality j j' g := ModuleCat.hom_ext (LinearMap.ext (hf j j' g)) } }
  exact ⟨(hG.desc s).hom, fun j t' u' v' y ↦ congr($(hG.fac s j) y).trans
    (bilinear_map_eq β hβ (u j) (v j) u' v' x y)⟩

/-- Compatible bilinear maps on the stages induce a bilinear map on the colimits. -/
private lemma exists_bilinear_of_isSifted [IsSiftedOrEmpty J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] P)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      β t' (F.map w x) (G.map w y) = β t x y) :
    ∃ m : cF.pt →ₗ[R] cG.pt →ₗ[R] P, ∀ (i : J) (x : F.obj i) (y : G.obj i),
      m ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) = β i x y := by
  cases isEmpty_or_nonempty J
  · exact ⟨0, isEmptyElim⟩
  have : IsSifted J := {}
  choose L hL using exists_linearMap_leg hG β hβ
  choose R' hR using exists_linearMap_leg hF (fun t ↦ (β t).flip) fun w x y ↦ hβ w y x
  -- `L i x` and `R' j y` are the two partial maps of the bilinear map.
  have hLR (i j : J) (x : F.obj i) (y : G.obj j) : L i x (leg cG j y) = R' j y (leg cF i x) := by
    obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i j
    rw [hL i x j t u v y, hR j y i t v u x, LinearMap.flip_apply]
  have hex (a : cF.pt) : ∃ f : cG.pt →ₗ[R] P, ∀ j y, f (leg cG j y) = R' j y a := by
    obtain ⟨i, x, rfl⟩ := exists_ι_apply_eq_of_isSifted hF a
    exact ⟨L i x, fun j y ↦ hLR i j x y⟩
  choose m hm using hex
  have hext {f g : cG.pt →ₗ[R] P} (h : ∀ j y, f (leg cG j y) = g (leg cG j y)) : f = g := by
    refine LinearMap.ext fun b ↦ ?_
    obtain ⟨j, y, rfl⟩ := exists_ι_apply_eq_of_isSifted hG b
    exact h j y
  refine ⟨{ toFun := m
            map_add' a b := hext fun j y ↦ by simp only [hm, LinearMap.add_apply, map_add]
            map_smul' r a := hext fun j y ↦ by
              simp only [hm, LinearMap.smul_apply, map_smul, RingHom.id_apply] },
    fun i x y ↦ ?_⟩
  have h := (hm (leg cF i x) i y).trans (hR i y i i (𝟙 i) (𝟙 i) x)
  simpa using h

/-- **Bilinear maps on sifted colimits.** Let `β t : F t → G t → P` be bilinear maps that are
compatible with the transition maps of two diagrams of modules over a category that is sifted or
empty. This is the bilinear map that they induce on the colimits of `F` and `G`.
It is characterized by `bilinearOfIsSifted_ι_apply`. -/
noncomputable def bilinearOfIsSifted [IsSiftedOrEmpty J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] P)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      β t' (F.map w x) (G.map w y) = β t x y) :
    cF.pt →ₗ[R] cG.pt →ₗ[R] P :=
  (exists_bilinear_of_isSifted hF hG β hβ).choose

/-- The value of the induced bilinear map on two elements that come from the stage `i`. This
is not a simp lemma: `simp` rewrites the constant functor in the types of its left side. -/
theorem bilinearOfIsSifted_ι_apply [IsSiftedOrEmpty J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] P)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      β t' (F.map w x) (G.map w y) = β t x y) (i : J) (x : F.obj i) (y : G.obj i) :
    bilinearOfIsSifted hF hG β hβ ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) = β i x y :=
  (exists_bilinear_of_isSifted hF hG β hβ).choose_spec i x y

end Bilinear

end ModuleCat
