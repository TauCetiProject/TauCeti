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
import Mathlib.LinearAlgebra.Quotient.Defs
import TauCeti.CategoryTheory.Limits.Sifted

/-!
# Sifted colimits of modules

In a colimit of modules over a sifted category, each element comes from one stage, and two elements
come from one common stage. Hence a family of bilinear maps on the stages, compatible with the
transition maps, induces a bilinear map on the colimits: the value does not depend on the common
stage, because the common stages of two objects form a connected category.

## Main results

* `ModuleCat.ι_app_hom_map_apply`: the legs of a cocone are compatible with the transition maps.
* `ModuleCat.exists_ι_apply_eq_of_isSifted`, `ModuleCat.exists_ι_apply_eq_pair_of_isSifted`: the
  elements of a sifted colimit come from one stage.
* `ModuleCat.bilinearOfIsSifted`: the bilinear map on sifted colimits that is induced by compatible
  bilinear maps on the stages, with its values `ModuleCat.bilinearOfIsSifted_ι_apply`.
* `ModuleCat.bilinear_ext_of_isSifted`: a bilinear map on sifted colimits is determined by its
  values on pairs of elements from a common stage.
-/

public section

open CategoryTheory Limits

universe w

namespace ModuleCat

variable {J : Type*} [Category* J]

section Ring

variable {R : Type*} [Ring R] {F : J ⥤ ModuleCat.{w} R}

/-- The leg of a cocone at the stage `i`, as a linear map to the vertex. -/
private abbrev leg (c : Cocone F) (i : J) : F.obj i →ₗ[R] c.pt := (c.ι.app i).hom

/-- The legs of a cocone are compatible with the transition maps, on elements. -/
theorem ι_app_hom_map_apply (c : Cocone F) {i j : J} (u : i ⟶ j) (x : F.obj i) :
    (c.ι.app j).hom (F.map u x) = (c.ι.app i).hom x :=
  congr($(c.w u) x)

/-- Every element of a sifted colimit of modules comes from one stage. -/
theorem exists_ι_apply_eq_of_isSifted [IsSifted J] {c : Cocone F} (hc : IsColimit c) (a : c.pt) :
    ∃ (i : J) (x : F.obj i), (c.ι.app i).hom x = a := by
  -- The elements that come from one stage form a submodule `S`, and the projection to the quotient
  -- by `S` is zero on each stage.
  let S : Submodule R c.pt :=
    { carrier := {b | ∃ (i : J) (x : F.obj i), leg c i x = b}
      zero_mem' := ⟨(IsSifted.nonempty : Nonempty J).some, 0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨i, x, rfl⟩ ⟨j, y, rfl⟩
        obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i j
        exact ⟨t, F.map u x + F.map v y, by
          rw [map_add, ι_app_hom_map_apply, ι_app_hom_map_apply]⟩
      smul_mem' := by
        rintro r _ ⟨i, x, rfl⟩
        exact ⟨i, r • x, map_smul _ _ _⟩ }
  have e : ModuleCat.ofHom S.mkQ = 0 := hc.hom_ext fun i ↦ by
    ext x
    exact (Submodule.Quotient.mk_eq_zero S (x := leg c i x)).mpr ⟨i, x, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero S).mp congr($e a)

/-- Two elements of a sifted colimit of modules come from one common stage. -/
theorem exists_ι_apply_eq_pair_of_isSifted [IsSifted J] {c : Cocone F} (hc : IsColimit c)
    (a b : c.pt) :
    ∃ (i : J) (x y : F.obj i), (c.ι.app i).hom x = a ∧ (c.ι.app i).hom y = b := by
  obtain ⟨i, x, rfl⟩ := exists_ι_apply_eq_of_isSifted hc a
  obtain ⟨j, y, rfl⟩ := exists_ι_apply_eq_of_isSifted hc b
  obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i j
  exact ⟨t, F.map u x, F.map v y, ι_app_hom_map_apply c u x, ι_app_hom_map_apply c v y⟩

end Ring

section Bilinear

variable {R : Type*} [CommRing R] {F G H : J ⥤ ModuleCat.{w} R}

/-- The class of `β (u x) (v y)` does not depend on the common stage that is used. -/
private lemma leg_bilinear_eq [IsSifted J] (cH : Cocone H)
    (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] H.obj t)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      H.map w (β t x y) = β t' (F.map w x) (G.map w y))
    {i j t t' : J} (u : i ⟶ t) (v : j ⟶ t) (u' : i ⟶ t') (v' : j ⟶ t')
    (x : F.obj i) (y : G.obj j) :
    leg cH t (β t (F.map u x) (G.map v y)) = leg cH t' (β t' (F.map u' x) (G.map v' y)) := by
  -- The common stages of `i` and `j` are the objects of a connected category.
  refine constant_of_preserves_morphisms
    (fun Z : StructuredArrow (i, j) (Functor.diag J) ↦
      leg cH Z.right (β Z.right (F.map (Y := Z.right) Z.hom.1 x) (G.map (Y := Z.right) Z.hom.2 y)))
    (fun Z Z' w ↦ ?_) (StructuredArrow.mk (u, v)) (StructuredArrow.mk (u', v'))
  have h₁ : Z.hom.1 ≫ w.right = Z'.hom.1 := congrArg _root_.Prod.fst (StructuredArrow.w w)
  have h₂ : Z.hom.2 ≫ w.right = Z'.hom.2 := congrArg _root_.Prod.snd (StructuredArrow.w w)
  rw [← ι_app_hom_map_apply cH w.right, hβ, ← h₁, ← h₂]
  simp

/-- An element `x` of one stage of `F` gives a linear map between the colimits of `G` and `H`. -/
private lemma exists_linearMap_leg [IsSifted J] {cG : Cocone G} (hG : IsColimit cG) (cH : Cocone H)
    (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] H.obj t)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      H.map w (β t x y) = β t' (F.map w x) (G.map w y)) (i : J) (x : F.obj i) :
    ∃ f : cG.pt →ₗ[R] cH.pt, ∀ (j t : J) (u : i ⟶ t) (v : j ⟶ t) (y : G.obj j),
      f (leg cG j y) = leg cH t (β t (F.map u x) (G.map v y)) := by
  choose t u v _ using IsSiftedOrEmpty.cocone_objs i
  let f (j : J) : G.obj j →ₗ[R] cH.pt :=
    leg cH (t j) ∘ₗ β (t j) (F.map (u j) x) ∘ₗ (G.map (v j)).hom
  have hf (j j' : J) (g : j ⟶ j') (y : G.obj j) : f j' (G.map g y) = f j y := by
    have h := leg_bilinear_eq cH β hβ (u j') (g ≫ v j') (u j) (v j) x y
    simpa [f] using h
  let s : Cocone G :=
    { pt := cH.pt
      ι := { app j := ModuleCat.ofHom (f j)
             naturality j j' g := ModuleCat.hom_ext (LinearMap.ext (hf j j' g)) } }
  exact ⟨(hG.desc s).hom, fun j t' u' v' y ↦ congr($(hG.fac s j) y).trans
    (leg_bilinear_eq cH β hβ (u j) (v j) u' v' x y)⟩

/-- Compatible bilinear maps on the stages induce a bilinear map on the colimits. -/
private lemma exists_bilinear_of_isSifted [IsSifted J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (cH : Cocone H)
    (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] H.obj t)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      H.map w (β t x y) = β t' (F.map w x) (G.map w y)) :
    ∃ m : cF.pt →ₗ[R] cG.pt →ₗ[R] cH.pt, ∀ (i : J) (x : F.obj i) (y : G.obj i),
      m ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) = (cH.ι.app i).hom (β i x y) := by
  choose L hL using exists_linearMap_leg hG cH β hβ
  choose R' hR using exists_linearMap_leg hF cH (fun t ↦ (β t).flip) fun w x y ↦ hβ w y x
  -- `L i x` and `R' j y` are the two partial maps of the bilinear map.
  have hLR (i j : J) (x : F.obj i) (y : G.obj j) : L i x (leg cG j y) = R' j y (leg cF i x) := by
    obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i j
    rw [hL i x j t u v y, hR j y i t v u x, LinearMap.flip_apply]
  have hex (a : cF.pt) : ∃ f : cG.pt →ₗ[R] cH.pt, ∀ j y, f (leg cG j y) = R' j y a := by
    obtain ⟨i, x, rfl⟩ := exists_ι_apply_eq_of_isSifted hF a
    exact ⟨L i x, fun j y ↦ hLR i j x y⟩
  choose m hm using hex
  have hext {f g : cG.pt →ₗ[R] cH.pt} (h : ∀ j y, f (leg cG j y) = g (leg cG j y)) : f = g := by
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

/-- Two bilinear maps on sifted colimits are equal if they agree on the pairs of elements that come
from a common stage. -/
theorem bilinear_ext_of_isSifted [IsSifted J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) {P : Type*} [AddCommGroup P] [Module R P]
    {m m' : cF.pt →ₗ[R] cG.pt →ₗ[R] P}
    (h : ∀ (i : J) (x : F.obj i) (y : G.obj i),
      m ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) =
        m' ((cF.ι.app i).hom x) ((cG.ι.app i).hom y)) : m = m' := by
  refine LinearMap.ext₂ fun a b ↦ ?_
  obtain ⟨i, x, rfl⟩ := exists_ι_apply_eq_of_isSifted hF a
  obtain ⟨j, y, rfl⟩ := exists_ι_apply_eq_of_isSifted hG b
  obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i j
  rw [← ι_app_hom_map_apply cF u x, ← ι_app_hom_map_apply cG v y, h]

/-- **Bilinear maps on sifted colimits.** Let `β t : F t → G t → H t` be bilinear maps that are
compatible with the transition maps of three diagrams of modules over a sifted category. This is the
bilinear map that they induce from the colimits of `F` and `G` to the vertex of a cocone over `H`.
It is characterized by `bilinearOfIsSifted_ι_apply`. -/
noncomputable def bilinearOfIsSifted [IsSifted J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (cH : Cocone H)
    (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] H.obj t)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      H.map w (β t x y) = β t' (F.map w x) (G.map w y)) :
    cF.pt →ₗ[R] cG.pt →ₗ[R] cH.pt :=
  (exists_bilinear_of_isSifted hF hG cH β hβ).choose

/-- The value of the induced bilinear map on two elements that come from the stage `i`. This
is not a simp lemma: `simp` rewrites the constant functor in the types of its left side. -/
theorem bilinearOfIsSifted_ι_apply [IsSifted J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (cH : Cocone H)
    (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] H.obj t)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      H.map w (β t x y) = β t' (F.map w x) (G.map w y)) (i : J) (x : F.obj i) (y : G.obj i) :
    bilinearOfIsSifted hF hG cH β hβ ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) =
      (cH.ι.app i).hom (β i x y) :=
  (exists_bilinear_of_isSifted hF hG cH β hβ).choose_spec i x y

end Bilinear

end ModuleCat
