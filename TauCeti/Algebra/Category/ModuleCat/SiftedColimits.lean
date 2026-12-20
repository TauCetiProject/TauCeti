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
come from one common stage, also for two diagrams over different rings. This needs only that the
index category is nonempty and that each two of its objects have maps to a common object. The
category of two parallel arrows has these properties, but it is not sifted.

Over a sifted category, a family of bilinear maps on the stages with values in one module,
compatible with the transition maps, induces a bilinear map on the colimits: the value does not
depend on the common stage, because the common stages of two objects form a connected category. In
particular, a family of bilinear maps `M j × N j → P j` natural in `j` induces a bilinear map of the
colimits. This is how products on the members of a directed system, such as cup products on the Čech
cohomologies of the covers of a space, pass to the colimit.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_ι_apply_eq_of_cocone_objs` and
  `CategoryTheory.Limits.IsColimit.exists_ι_apply_eq_pair_of_cocone_objs`: the elements of a colimit
  come from one stage, if the index category is nonempty and each two of its objects have maps to a
  common object. The sifted cases are
  `CategoryTheory.Limits.IsColimit.exists_ι_apply_eq_of_isSifted` and
  `CategoryTheory.Limits.IsColimit.exists_ι_apply_eq_pair_of_isSifted`.
* `CategoryTheory.Limits.IsColimit.bilinearOfIsSifted`: the bilinear map on sifted colimits that is
  induced by compatible bilinear maps on the stages, with its values
  `CategoryTheory.Limits.IsColimit.bilinearOfIsSifted_ι_apply`.
* `CategoryTheory.Limits.IsColimit.bilinear_ext_of_cocone_objs`: a bilinear map on colimits is
  determined by its values on pairs of elements from a common stage.
* `TauCeti.ModuleCat.colimitMap₂`: the bilinear map of colimits that is induced by a natural family
  of bilinear maps. It is computed on the images of two elements at any common later member of the
  diagram (`TauCeti.ModuleCat.colimitMap₂_ι_ι`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Limits.IsColimit

universe w w₁ w₂

variable {J : Type*} [Category* J]

section Ring

variable {R : Type*} [Ring R] {F : J ⥤ ModuleCat.{w} R}

/-- The leg of a cocone at the stage `i`, as a linear map to the vertex. -/
private abbrev leg (c : Cocone F) (i : J) : F.obj i →ₗ[R] c.pt := (c.ι.app i).hom

/-- Suppose that each two objects of the nonempty category `J` have maps to a common object. Then
every element of a colimit of modules of shape `J` comes from one stage. -/
theorem exists_ι_apply_eq_of_cocone_objs [Nonempty J]
    {c : Cocone F} (hc : IsColimit c) (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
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
  hc.exists_ι_apply_eq_of_cocone_objs IsSiftedOrEmpty.cocone_objs a

end Ring

/-- Suppose that each two objects of the nonempty category `J` have maps to a common object. Then
two elements of colimits of modules, for two diagrams of shape `J`, come from one common stage. The
two diagrams can have different base rings. -/
theorem exists_ι_apply_eq_pair_of_cocone_objs [Nonempty J] {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {F : J ⥤ ModuleCat.{w₁} R₁} {G : J ⥤ ModuleCat.{w₂} R₂} {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (a : cF.pt) (b : cG.pt) :
    ∃ (i : J) (x : F.obj i) (y : G.obj i), (cF.ι.app i).hom x = a ∧ (cG.ι.app i).hom y = b := by
  obtain ⟨i, x, rfl⟩ := hF.exists_ι_apply_eq_of_cocone_objs hJ a
  obtain ⟨j, y, rfl⟩ := hG.exists_ι_apply_eq_of_cocone_objs hJ b
  obtain ⟨t, u, v, -⟩ := hJ i j
  exact ⟨t, F.map u x, G.map v y, cF.w_apply u x, cG.w_apply v y⟩

/-- Two elements of sifted colimits of modules, for two diagrams of the same shape, come from one
common stage. The two diagrams can have different base rings. -/
theorem exists_ι_apply_eq_pair_of_isSifted [IsSifted J] {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {F : J ⥤ ModuleCat.{w₁} R₁} {G : J ⥤ ModuleCat.{w₂} R₂} {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (a : cF.pt) (b : cG.pt) :
    ∃ (i : J) (x : F.obj i) (y : G.obj i), (cF.ι.app i).hom x = a ∧ (cG.ι.app i).hom y = b :=
  have : Nonempty J := IsSifted.nonempty
  hF.exists_ι_apply_eq_pair_of_cocone_objs hG IsSiftedOrEmpty.cocone_objs a b

section Bilinear

variable {R : Type*} [CommRing R]

/-- Suppose that each two objects of `J` have maps to a common object. Then two bilinear maps on
colimits of shape `J` are equal if they agree on the pairs of elements that come from a common
stage. -/
theorem bilinear_ext_of_cocone_objs {F : J ⥤ ModuleCat.{w₁} R} {G : J ⥤ ModuleCat.{w₂} R}
    {cF : Cocone F} (hF : IsColimit cF) {cG : Cocone G} (hG : IsColimit cG)
    (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True) {P : Type*} [AddCommMonoid P]
    [Module R P]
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
  · obtain ⟨i, x, y, rfl, rfl⟩ := hF.exists_ι_apply_eq_pair_of_cocone_objs hG hJ a b
    exact h i x y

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
    obtain ⟨i, x, rfl⟩ := hF.exists_ι_apply_eq_of_isSifted a
    exact ⟨L i x, fun j y ↦ hLR i j x y⟩
  choose m hm using hex
  have hext {f g : cG.pt →ₗ[R] P} (h : ∀ j y, f (leg cG j y) = g (leg cG j y)) : f = g := by
    refine LinearMap.ext fun b ↦ ?_
    obtain ⟨j, y, rfl⟩ := hG.exists_ι_apply_eq_of_isSifted b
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

/-- The value of the induced bilinear map on two elements that come from the stage `i`. The vertices
are given as the codomains of the legs, so that `simp` can use this lemma. -/
@[simp]
theorem bilinearOfIsSifted_ι_apply [IsSiftedOrEmpty J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] P)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      β t' (F.map w x) (G.map w y) = β t x y) (i : J) (x : F.obj i) (y : G.obj i) :
    hF.bilinearOfIsSifted hG β hβ (ModuleCat.Hom.hom (B := cF.pt) (cF.ι.app i) x)
      (ModuleCat.Hom.hom (B := cG.pt) (cG.ι.app i) y) = β i x y :=
  (exists_bilinear_of_isSifted hF hG β hβ).choose_spec i x y

end Bilinear

end CategoryTheory.Limits.IsColimit

namespace TauCeti.ModuleCat

section Bilinear

universe u v w

variable {R : Type*} [CommRing R] {J : Type u} [Category.{w} J] [IsSiftedOrEmpty J]
  {M N P : J ⥤ _root_.ModuleCat.{v} R} (μ : ∀ j, M.obj j →ₗ[R] N.obj j →ₗ[R] P.obj j)
  (hμ : ∀ ⦃j k : J⦄ (f : j ⟶ k) (x : M.obj j) (y : N.obj j),
    μ k ((M.map f).hom x) ((N.map f).hom y) = (P.map f).hom (μ j x y))

omit [IsSiftedOrEmpty J] in
include hμ in
/-- The products with values in the colimit of `P` are compatible with the transition maps. -/
private lemma compr₂_colimit_ι_map [HasColimit P] {j k : J} (f : j ⟶ k) (x : M.obj j)
    (y : N.obj j) :
    (μ k).compr₂ (colimit.ι P k).hom ((M.map f).hom x) ((N.map f).hom y) =
      (μ j).compr₂ (colimit.ι P j).hom x y := by
  rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, hμ, ← ConcreteCategory.comp_apply, colimit.w]

include hμ in
/-- **Bilinear maps of sifted colimits of modules.** A family of bilinear maps
`μ j : M j × N j → P j`, natural in `j`, induces a bilinear map `colim M × colim N → colim P` of
the colimits over an index category that is sifted or empty, for example a filtered one. It sends
the images of `x : M j` and `y : N k` to the image of the product of `x` and `y` computed at any
common later member of the diagram (`TauCeti.ModuleCat.colimitMap₂_ι_ι`). -/
noncomputable def colimitMap₂ [HasColimit M] [HasColimit N] [HasColimit P] :
    ↑(colimit M) →ₗ[R] ↑(colimit N) →ₗ[R] ↑(colimit P) :=
  (colimit.isColimit M).bilinearOfIsSifted (colimit.isColimit N)
    (fun j ↦ (μ j).compr₂ (colimit.ι P j).hom) (compr₂_colimit_ι_map μ hμ)

include hμ in
/-- `colimitMap₂ μ hμ` sends the images of `x : M j` and `y : N j` to the image of `μ j x y`. -/
@[simp]
theorem colimitMap₂_ι [HasColimit M] [HasColimit N] [HasColimit P] (j : J) (x : M.obj j)
    (y : N.obj j) :
    colimitMap₂ μ hμ ((colimit.ι M j).hom x) ((colimit.ι N j).hom y) =
      (colimit.ι P j).hom (μ j x y) :=
  (colimit.isColimit M).bilinearOfIsSifted_ι_apply (colimit.isColimit N) _
    (compr₂_colimit_ι_map μ hμ) j x y

include hμ in
/-- **The bilinear map of colimits on images.** `colimitMap₂ μ hμ` sends the images of `x : M j`
and `y : N k` to the image of `μ l x y`, after moving `x` and `y` to any common later member `l`
of the diagram. -/
theorem colimitMap₂_ι_ι [HasColimit M] [HasColimit N] [HasColimit P] {j k l : J} (f : j ⟶ l)
    (g : k ⟶ l) (x : M.obj j) (y : N.obj k) :
    colimitMap₂ μ hμ ((colimit.ι M j).hom x) ((colimit.ι N k).hom y) =
      (colimit.ι P l).hom (μ l ((M.map f).hom x) ((N.map g).hom y)) := by
  rw [← colimitMap₂_ι μ hμ l, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    colimit.w, colimit.w]

end Bilinear

end TauCeti.ModuleCat
