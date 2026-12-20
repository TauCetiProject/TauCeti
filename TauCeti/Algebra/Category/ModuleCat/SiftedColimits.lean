/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.CategoryTheory.Limits.Sifted

/-!
# Sifted colimits of modules

In a colimit of modules over a sifted category, each element comes from one stage, and two elements
come from one common stage, also for two diagrams over different rings. These are cases of the
theorems for more general index categories in `TauCeti.Algebra.Category.ModuleCat.Colimits`.

Over a sifted category, a family of bilinear maps on the stages with values in one module,
compatible with the transition maps, induces a bilinear map on the colimits by extending the cocone
of maps on tensor products along the final diagonal and descending in each variable. In
particular, a family of bilinear maps `M j × N j → P j` natural in `j` induces a bilinear map of the
colimits. This is how products on the members of a directed system, such as cup products on the Čech
cohomologies of the covers of a space, pass to the colimit.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_ι_apply_eq_of_isSifted` and
  `CategoryTheory.Limits.IsColimit.exists_ι_apply_eq_pair_of_isSifted`: the elements of a sifted
  colimit come from one stage.
* `CategoryTheory.Limits.IsColimit.bilinearOfIsSifted`: the bilinear map on sifted colimits that is
  induced by compatible bilinear maps on the stages, with its values
  `CategoryTheory.Limits.IsColimit.bilinearOfIsSifted_ι_apply`.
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

/-- Every element of a sifted colimit of modules comes from one stage. -/
theorem exists_ι_apply_eq_of_isSifted [IsSifted J] {c : Cocone F} (hc : IsColimit c) (a : c.pt) :
    ∃ (i : J) (x : F.obj i), (c.ι.app i).hom x = a :=
  have : Nonempty J := IsSifted.nonempty
  hc.exists_ι_apply_eq_of_cocone_objs TauCeti.CategoryTheory.IsSiftedOrEmpty.cocone_objs a

end Ring

/-- Two elements of sifted colimits of modules, for two diagrams of the same shape, come from one
common stage. The two diagrams can have different base rings. -/
theorem exists_ι_apply_eq_pair_of_isSifted [IsSifted J] {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {F : J ⥤ ModuleCat.{w₁} R₁} {G : J ⥤ ModuleCat.{w₂} R₂} {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (a : cF.pt) (b : cG.pt) :
    ∃ (i : J) (x : F.obj i) (y : G.obj i), (cF.ι.app i).hom x = a ∧ (cG.ι.app i).hom y = b :=
  have : Nonempty J := IsSifted.nonempty
  hF.exists_ι_apply_eq_pair_of_cocone_objs hG TauCeti.CategoryTheory.IsSiftedOrEmpty.cocone_objs a b

section Bilinear

variable {R : Type*} [CommRing R]

variable {F G : J ⥤ ModuleCat.{w} R} {P : Type w} [AddCommGroup P] [Module R P]

/-- Extend across the final diagonal before descending in each variable. The monoidal instance
used by `IsColimit.tensor` requires the ring and modules to live in the same universe. -/
private lemma exists_bilinear_of_isSifted [IsSiftedOrEmpty J] {cF : Cocone F} (hF : IsColimit cF)
    {cG : Cocone G} (hG : IsColimit cG) (β : ∀ t, F.obj t →ₗ[R] G.obj t →ₗ[R] P)
    (hβ : ∀ {t t' : J} (w : t ⟶ t') (x : F.obj t) (y : G.obj t),
      β t' (F.map w x) (G.map w y) = β t x y) :
    ∃ m : cF.pt →ₗ[R] cG.pt →ₗ[R] P, ∀ (i : J) (x : F.obj i) (y : G.obj i),
      m ((cF.ι.app i).hom x) ((cG.ι.app i).hom y) = β i x y := by
  let T : J × J ⥤ ModuleCat.{w} R :=
    { obj z := ModuleCat.of R (TensorProduct R (F.obj z.1) (G.obj z.2))
      map f := ModuleCat.ofHom (TensorProduct.map (F.map f.1).hom (G.map f.2).hom)
      map_id i := by ext x; simp
      map_comp f g := by
        apply ModuleCat.hom_ext
        simp [TensorProduct.map_comp] }
  let s : Cocone (Functor.diag J ⋙ T) :=
    { pt := ModuleCat.of R P
      ι := { app i := ModuleCat.ofHom (TensorProduct.lift (β i))
             naturality i j f := by
               apply ModuleCat.hom_ext
               apply TensorProduct.ext'
               intro x y
               simp [T, hβ] } }
  let t : Cocone T := Functor.Final.extendCocone.obj s
  let b (i j : J) : F.obj i →ₗ[R] G.obj j →ₗ[R] P :=
    TensorProduct.curry (t.ι.app (i, j)).hom
  have hb {i j k l : J} (f : i ⟶ k) (g : j ⟶ l) (x : F.obj i) (y : G.obj j) :
      b k l (F.map f x) (G.map g y) = b i j x y := by
    -- The product morphism needs its source and target to determine the category.
    simpa [b, T] using congr($(t.w (show (i, j) ⟶ (k, l) from (f, g))) (TensorProduct.tmul R x y))
  let u (i : J) : Cocone G :=
    { pt := ModuleCat.of R (F.obj i →ₗ[R] P)
      ι := { app j := ModuleCat.ofHom (b i j).flip
             naturality j k g := by
               refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_)
               simpa using hb (𝟙 i) g x y } }
  let v : Cocone F :=
    { pt := ModuleCat.of R (cG.pt →ₗ[R] P)
      ι := { app i := ModuleCat.ofHom (hG.desc (u i)).hom.flip
             naturality i k f := by
               refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
               have : Nonempty J := ⟨i⟩
               have : IsSifted J := {}
               obtain ⟨j, z, rfl⟩ := hG.exists_ι_apply_eq_of_isSifted y
               simpa [u, ← ConcreteCategory.comp_apply] using hb f (𝟙 j) x z } }
  refine ⟨(hF.desc v).hom, fun i x y ↦ ?_⟩
  have eq := Functor.Final.extendCocone_obj_ι_app' s (𝟙 ((Functor.diag J).obj i))
  simp only [Functor.map_id, Category.id_comp] at eq
  rw [← ConcreteCategory.comp_apply, hF.fac]
  simp only [v, ModuleCat.hom_ofHom, LinearMap.flip_apply]
  rw [← ConcreteCategory.comp_apply, hG.fac]
  simp only [u, b, ModuleCat.hom_ofHom, LinearMap.flip_apply, TensorProduct.curry_apply]
  have hl : TensorProduct.lift (β i) (TensorProduct.tmul R x y) = β i x y := by
    rw [TensorProduct.lift.tmul]
  exact (congr($(eq) (TensorProduct.tmul R x y))).trans hl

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
