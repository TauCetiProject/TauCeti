/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Functoriality of the extension of a pseudofunctor from a slice

A strong transformation `η : F ⟶ F'` between `Cat`-valued pseudofunctors on
`LocallyDiscrete (Over S)ᵒᵖ` induces a strong transformation
`CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTrans η : sigmaOver F ⟶ sigmaOver F'` between their
extensions to `C`, which sends a pair `(a, x)` of a morphism `a : T ⟶ S` and an object `x` of `F`
over `Over.mk a` to `(a, η x)`. It is fully faithful, respectively an equivalence, on fibres if `η`
is.

## Main declarations

* `CategoryTheory.Pseudofunctor.sigmaOver.mapFiber η T`: the functor on fibres over `T`.
* `CategoryTheory.Pseudofunctor.sigmaOver.mapStrongTrans η`: the strong transformation.
* `CategoryTheory.Pseudofunctor.sigmaOver.fullyFaithfulMapFiber`: it is fully faithful on the fibre
  over `T` if `η` is fully faithful on the fibres over all morphisms `T ⟶ S`.
* `CategoryTheory.Pseudofunctor.sigmaOver.isEquivalence_mapStrongTrans_app`: it is an equivalence on
  fibres if `η` is.
-/

public noncomputable section

universe v' u' v u

open CategoryTheory

namespace CategoryTheory.Pseudofunctor.sigmaOver

open Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {S : C}
  {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}} (η : F ⟶ F')

/-- The functor of `η` on the fibres over `X`. -/
abbrev appFunctor (X : Over S) : F.obj (.mk (op X)) ⥤ F'.obj (.mk (op X)) :=
  (η.app (.mk (op X))).toFunctor

/-- The comparison `η (φ^* x) ≅ φ^* (η x)`. -/
abbrev natIso {X Y : Over S} (φ : X ⟶ Y) (y : F.obj (.mk (op Y))) :
    (appFunctor η X).obj ((pull F φ).obj y) ≅ (pull F' φ).obj ((appFunctor η Y).obj y) :=
  StrongTrans.naturalityObjIso η φ.op.toLoc y

/-- The comparison `natIso` is natural in the object. -/
@[reassoc]
lemma natIso_hom_naturality {X Y : Over S} (φ : X ⟶ Y) {y y' : F.obj (.mk (op Y))} (f : y ⟶ y') :
    (appFunctor η X).map ((pull F φ).map f) ≫ (natIso η φ y').hom =
      (natIso η φ y).hom ≫ (pull F' φ).map ((appFunctor η Y).map f) :=
  StrongTrans.naturalityObjIso_hom_naturality η φ.op.toLoc f

/-- The comparison `natIso` along a composite, in terms of the comparisons `pullComp`. -/
@[reassoc]
lemma natIso_hom_comp_pullComp_hom {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (z : F.obj (.mk (op Z))) :
    (natIso η χ z).hom ≫ (pullComp F' φ ψ χ h ((appFunctor η Z).obj z)).hom =
      (appFunctor η X).map (pullComp F φ ψ χ h z).hom ≫ (natIso η φ ((pull F ψ).obj z)).hom ≫
        (pull F' φ).map (natIso η ψ z).hom := by
  rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc, pullComp_hom, pullComp_inv]
  exact StrongTrans.naturalityObjIso_hom_comp' η ψ.op.toLoc φ.op.toLoc χ.op.toLoc
    (by subst h; rfl) z

/-- The comparison `natIso` along a morphism equal to an identity, in terms of the comparisons
`pullId`. -/
@[reassoc]
lemma natIso_hom_comp_pullId_hom {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X) (x : F.obj (.mk (op X))) :
    (natIso η e x).hom ≫ (pullId F' e h ((appFunctor η X).obj x)).hom =
      (appFunctor η X).map (pullId F e h x).hom := by
  rw [pullId_hom, pullId_hom, StrongTrans.naturalityObjIso_hom]
  exact StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app η e.op.toLoc (by subst h; rfl) x

/-- The comparison `natIso` along a morphism equal to an identity, in terms of the inverses of the
comparisons `pullId`. -/
@[reassoc]
lemma map_pullId_inv_comp_natIso_hom {X : Over S} (e : X ⟶ X) (h : e = 𝟙 X)
    (x : F.obj (.mk (op X))) :
    (appFunctor η X).map (pullId F e h x).inv ≫ (natIso η e x).hom =
      (pullId F' e h ((appFunctor η X).obj x)).inv := by
  rw [← cancel_mono (pullId F' e h _).hom, Category.assoc, natIso_hom_comp_pullId_hom,
    ← Functor.map_comp, Iso.inv_hom_id, Iso.inv_hom_id, Functor.map_id]

/-- The comparison `natIso` along a composite, in terms of the inverses of the comparisons
`pullComp`. -/
@[reassoc]
lemma map_pullComp_inv_comp_natIso_hom {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (χ : X ⟶ Z)
    (h : φ ≫ ψ = χ) (z : F.obj (.mk (op Z))) :
    (appFunctor η X).map (pullComp F φ ψ χ h z).inv ≫ (natIso η χ z).hom =
      (natIso η φ ((pull F ψ).obj z)).hom ≫ (pull F' φ).map (natIso η ψ z).hom ≫
        (pullComp F' φ ψ χ h ((appFunctor η Z).obj z)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, natIso_hom_comp_pullComp_hom,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp]

/-- The functor induced by `η` on the fibres over `T`: it sends `(a, x)` to `(a, η x)`. -/
@[expose, simps]
def mapFiber (T : C) : Obj F T ⥤ Obj F' T where
  obj X := ⟨X.base, (appFunctor η _).obj X.fiber⟩
  map {X Y} f := ⟨Hom.base_eq (X := X) (Y := Y) f, (appFunctor η _).map (Hom.fiber f) ≫
    (natIso η (vert (Hom.base_eq (X := X) (Y := Y) f)) Y.fiber).hom⟩
  map_id X := by
    ext
    exact map_pullId_inv_comp_natIso_hom η _ _ _
  map_comp {X Y Z} f g := by
    ext
    simp only [comp_fiber, Functor.map_comp, Category.assoc, map_pullComp_inv_comp_natIso_hom,
      natIso_hom_naturality_assoc]

/-- Precomposing with the image under `ι` of a morphism of `F` precomposes the morphism of `F`. -/
lemma ι_map_comp_fiber {T : C} {a : T ⟶ S} {x y : F.obj (.mk (op (Over.mk a)))} (m : x ⟶ y)
    {Z : Obj F T} (φ : (ι F a).obj y ⟶ Z) :
    Hom.fiber ((ι F a).map m ≫ φ) = m ≫ Hom.fiber φ := by
  have key {b : T ⟶ S} (h : a = b) {z : F.obj (.mk (op (Over.mk b)))}
      (p : y ⟶ (pull F (vert h)).obj z) :
      (m ≫ (pullId F (vert rfl) (vert_rfl a) y).inv) ≫ (pull F (vert rfl)).map p ≫
        (pullComp F (vert rfl) (vert h) (vert h) (by simp) z).inv = m ≫ p := by
    rw [pullComp_vert_rfl_left, Category.assoc, pullId_inv_naturality_assoc, Iso.symm_inv,
      Iso.inv_hom_id, Category.comp_id]
  exact key (Hom.base_eq φ) (Hom.fiber φ)

/-- Postcomposing with the image under `ι` of a morphism of `F` postcomposes the morphism of `F`
with its pullback along the vertical morphism. -/
lemma comp_ι_map_fiber {T : C} {a : T ⟶ S} {x y : F.obj (.mk (op (Over.mk a)))} (m : x ⟶ y)
    {Z : Obj F T} (φ : Z ⟶ (ι F a).obj x) :
    Hom.fiber (φ ≫ (ι F a).map m) = Hom.fiber φ ≫ (pull F (vert (Hom.base_eq φ))).map m := by
  have key {b : T ⟶ S} (h : b = a) {z : F.obj (.mk (op (Over.mk b)))}
      (p : z ⟶ (pull F (vert h)).obj x) :
      p ≫ (pull F (vert h)).map (m ≫ (pullId F (vert rfl) (vert_rfl a) y).inv) ≫
        (pullComp F (vert h) (vert rfl) (vert h) (by simp) y).inv =
          p ≫ (pull F (vert h)).map m := by
    rw [pullComp_vert_rfl_right, Functor.mapIso_inv, Iso.symm_inv, ← Functor.map_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact key (Hom.base_eq φ) (Hom.fiber φ)

/-- Pulling back the image under `ι` of a morphism of `F` gives the image of its pullback. -/
lemma map_map_ι_map {T T' : C} (g : T' ⟶ T) {a : T ⟶ S} {x y : F.obj (.mk (op (Over.mk a)))}
    (m : x ⟶ y) :
    (map F g).map ((ι F a).map m) = (ι F (g ≫ a)).map ((pull F (lift g a)).map m) := by
  have key : (pull F (lift g a)).map (m ≫ (pullId F (vert rfl) (vert_rfl a) y).inv) ≫
      (pullComp F (lift g a) (vert rfl) (lift g a) (by ext; simp) y).inv ≫
        (pullComp F (vert rfl) (lift g a) (lift g a) (by ext; simp) y).hom =
      (pull F (lift g a)).map m ≫ (pullId F (vert rfl) (vert_rfl (g ≫ a)) _).inv := by
    rw [pullComp_vert_rfl_right, pullComp_vert_rfl_left, Functor.mapIso_inv, Iso.symm_inv,
      Iso.symm_hom, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hom_ext key

/-- The naturality of the isomorphisms of `mapFiberNatIso`, in the fibres of `F'`. -/
private lemma natIso_hom_naturality_aux {T T' : C} (g : T' ⟶ T) {a b : T ⟶ S} (h : a = b)
    {x : F.obj (.mk (op (Over.mk a)))} {y : F.obj (.mk (op (Over.mk b)))}
    (f : x ⟶ (pull F (vert h)).obj y) (χ : Over.mk (g ≫ a) ⟶ Over.mk b)
    (h₁ : lift g a ≫ vert h = χ) (h₂ : vert (congrArg (g ≫ ·) h) ≫ lift g b = χ) :
    ((appFunctor η _).map ((pull F (lift g a)).map f ≫
          (pullComp F (lift g a) (vert h) χ h₁ y).inv ≫
            (pullComp F (vert (congrArg (g ≫ ·) h)) (lift g b) χ h₂ y).hom) ≫
        (natIso η (vert (congrArg (g ≫ ·) h)) ((pull F (lift g b)).obj y)).hom) ≫
          (pull F' (vert (congrArg (g ≫ ·) h))).map (natIso η (lift g b) y).hom =
      (natIso η (lift g a) x).hom ≫
        (pull F' (lift g a)).map ((appFunctor η _).map f ≫ (natIso η (vert h) y).hom) ≫
          (pullComp F' (lift g a) (vert h) χ h₁ ((appFunctor η _).obj y)).inv ≫
            (pullComp F' (vert (congrArg (g ≫ ·) h)) (lift g b) χ h₂
              ((appFunctor η _).obj y)).hom := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← natIso_hom_comp_pullComp_hom, map_pullComp_inv_comp_natIso_hom_assoc,
    natIso_hom_naturality_assoc]

/-- The composition coherence of `mapStrongTrans`, in the fibres of `F'`. -/
private lemma natIso_hom_comp_aux {W X Y Z : Over S} (φ : W ⟶ X) (ψ : X ⟶ Y) (θ : Y ⟶ Z)
    (φψ : W ⟶ Y) (χ : W ⟶ Z) (h₁ : φ ≫ ψ = φψ) (h₂ : φψ ≫ θ = χ) (z : F.obj (.mk (op Z))) :
    (natIso η χ z).hom ≫ (pullComp F' φψ θ χ h₂ ((appFunctor η Z).obj z)).hom ≫
        (pullComp F' φ ψ φψ h₁ ((pull F' θ).obj ((appFunctor η Z).obj z))).hom =
      ((appFunctor η W).map ((pullComp F φψ θ χ h₂ z).hom ≫
            (pullComp F φ ψ φψ h₁ ((pull F θ).obj z)).hom) ≫
          (natIso η φ ((pull F ψ).obj ((pull F θ).obj z))).hom) ≫
        (pull F' φ).map ((natIso η ψ ((pull F θ).obj z)).hom ≫
          (pull F' ψ).map (natIso η θ z).hom) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← natIso_hom_comp_pullComp_hom_assoc, ← pullComp_hom_naturality,
    natIso_hom_comp_pullComp_hom_assoc]

/-- The naturality isomorphisms of `mapStrongTrans`. -/
def mapFiberNatIso {T T' : C} (g : T' ⟶ T) :
    map F g ⋙ mapFiber η T' ≅ mapFiber η T ⋙ map F' g :=
  NatIso.ofComponents (fun X ↦ (ι F' (g ≫ X.base)).mapIso (natIso η (lift g X.base) X.fiber))
    fun {X Y} f ↦ hom_ext ((comp_ι_map_fiber (natIso η (lift g Y.base) Y.fiber).hom
      ((mapFiber η T').map ((map F g).map f))).trans
        ((natIso_hom_naturality_aux η g (Hom.base_eq f) (Hom.fiber f) _ _ _).trans
          (ι_map_comp_fiber (natIso η (lift g X.base) X.fiber).hom
            ((map F' g).map ((mapFiber η T).map f))).symm))

/-- The naturality isomorphisms of `mapStrongTrans` are given by the comparisons `natIso`. -/
@[simp]
lemma mapFiberNatIso_hom_app {T T' : C} (g : T' ⟶ T) (X : Obj F T) :
    (mapFiberNatIso η g).hom.app X =
      (ι F' (g ≫ X.base)).map (natIso η (lift g X.base) X.fiber).hom :=
  (rfl)

/-- The unit coherence of `mapStrongTrans`. -/
private lemma mapFiberNatIso_id {T : C} (X : Obj F T) :
    (ι F' (𝟙 T ≫ X.base)).map (natIso η (lift (𝟙 T) X.base) X.fiber).hom ≫
        (mapId F' T).hom.app ((mapFiber η T).obj X) =
      (mapFiber η T).map ((mapId F T).hom.app X) := by
  refine hom_ext ((ι_map_comp_fiber (natIso η (lift (𝟙 T) X.base) X.fiber).hom
    ((mapId F' T).hom.app ((mapFiber η T).obj X))).trans ?_)
  rw [mapId_hom_app_fiber, mapFiber_map_fiber, mapId_hom_app_fiber, Functor.map_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The composition coherence of `mapStrongTrans`. -/
private lemma mapFiberNatIso_comp {T T' T'' : C} (f : T' ⟶ T) (g : T'' ⟶ T') (fg : T'' ⟶ T)
    (h : g ≫ f = fg) (X : Obj F T) :
    (ι F' (fg ≫ X.base)).map (natIso η (lift fg X.base) X.fiber).hom ≫
        (mapComp F' f g fg h).hom.app ((mapFiber η T).obj X) =
      (mapFiber η T'').map ((mapComp F f g fg h).hom.app X) ≫
        (ι F' (g ≫ f ≫ X.base)).map
          (natIso η (lift g (f ≫ X.base)) ((pull F (lift f X.base)).obj X.fiber)).hom ≫
          (map F' g).map ((ι F' (f ≫ X.base)).map (natIso η (lift f X.base) X.fiber).hom) := by
  let n₁ := (natIso η (lift g (f ≫ X.base)) ((pull F (lift f X.base)).obj X.fiber)).hom
  let n₂ := (pull F' (lift g (f ≫ X.base))).map (natIso η (lift f X.base) X.fiber).hom
  let m := (mapFiber η T'').map ((mapComp F f g fg h).hom.app X)
  have h₁ : (ι F' (g ≫ f ≫ X.base)).map n₁ ≫ (ι F' (g ≫ f ≫ X.base)).map n₂ =
      (ι F' (g ≫ f ≫ X.base)).map (n₁ ≫ n₂) := ((ι F' _).map_comp n₁ n₂).symm
  refine Eq.trans ?_ (congrArg (m ≫ ·) ((congrArg ((ι F' (g ≫ f ≫ X.base)).map n₁ ≫ ·)
    (map_map_ι_map g (natIso η (lift f X.base) X.fiber).hom)).trans h₁)).symm
  let v : Over.mk (fg ≫ X.base) ⟶ Over.mk (g ≫ f ≫ X.base) := vert (by simp [← h])
  have hm : Hom.fiber m = (appFunctor η (Over.mk (fg ≫ X.base))).map
      ((pullComp F (v ≫ lift g (f ≫ X.base)) (lift f X.base) (lift fg X.base)
          (by ext; simp [v, ← h]) X.fiber).hom ≫
        (pullComp F v (lift g (f ≫ X.base)) (v ≫ lift g (f ≫ X.base)) rfl
          ((pull F (lift f X.base)).obj X.fiber)).hom) ≫
      (natIso η v ((pull F (lift g (f ≫ X.base))).obj
        ((pull F (lift f X.base)).obj X.fiber))).hom := by
    refine (mapFiber_map_fiber η T'' _).trans ?_
    rw [mapComp_hom_app_fiber]
    rfl
  exact hom_ext ((ι_map_comp_fiber (natIso η (lift fg X.base) X.fiber).hom
    ((mapComp F' f g fg h).hom.app ((mapFiber η T).obj X))).trans
      (((congrArg ((natIso η (lift fg X.base) X.fiber).hom ≫ ·)
          (mapComp_hom_app_fiber f g fg h ((mapFiber η T).obj X))).trans
        (natIso_hom_comp_aux η v (lift g (f ≫ X.base)) (lift f X.base) _ _ rfl _ X.fiber)).trans
        ((congrArg (· ≫ (pull F' v).map (n₁ ≫ n₂)) hm.symm).trans
          (comp_ι_map_fiber (n₁ ≫ n₂) m).symm)))

/-- **Functoriality of the extension from a slice.** The strong transformation
`sigmaOver F ⟶ sigmaOver F'` induced by a strong transformation `η : F ⟶ F'`: it sends `(a, x)` to
`(a, η x)`. -/
@[expose]
def mapStrongTrans : sigmaOver F ⟶ sigmaOver F' :=
  StrongTrans.ofComponents (fun T ↦ mapFiber η T.as.unop) (fun g ↦ mapFiberNatIso η g.as.unop)
    (fun _ X ↦ by exact mapFiberNatIso_id η X)
    (fun f g X ↦ by exact mapFiberNatIso_comp η f.as.unop g.as.unop (f ≫ g).as.unop rfl X)

/-- The components of `mapStrongTrans η` are the functors `mapFiber η`. -/
@[simp]
lemma mapStrongTrans_app_toFunctor (T : LocallyDiscrete Cᵒᵖ) :
    ((mapStrongTrans η).app T).toFunctor = mapFiber η T.as.unop :=
  rfl

/-- If `η` is fully faithful on the fibres over all morphisms `T ⟶ S`, then the functor induced on
the fibres over `T` is fully faithful. -/
def fullyFaithfulMapFiber {T : C} (hη : ∀ a : T ⟶ S, (appFunctor η (Over.mk a)).FullyFaithful) :
    (mapFiber η T).FullyFaithful where
  preimage {X Y} f := ⟨Hom.base_eq (X := (mapFiber η T).obj X) (Y := (mapFiber η T).obj Y) f,
    (hη X.base).preimage (Hom.fiber f ≫ (natIso η (vert (Hom.base_eq f)) Y.fiber).inv)⟩
  map_preimage {X Y} f := by
    refine hom_ext ?_
    rw [mapFiber_map_fiber, Functor.FullyFaithful.map_preimage]
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))
  preimage_map {X Y} f := by
    refine hom_ext ((hη X.base).map_injective (((hη X.base).map_preimage _).trans ?_))
    rw [mapFiber_map_fiber]
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _))

/-- If `η` is an equivalence on the fibres over all morphisms `T ⟶ S`, then the functor induced on
the fibres over `T` is an equivalence. -/
instance isEquivalence_mapFiber (T : C)
    [∀ a : T ⟶ S, (appFunctor η (Over.mk a)).IsEquivalence] : (mapFiber η T).IsEquivalence :=
  have h := fullyFaithfulMapFiber η (T := T) fun _ ↦ .ofFullyFaithful _
  { faithful := h.faithful
    full := h.full
    essSurj := ⟨fun Y ↦ ⟨⟨Y.base, (appFunctor η (Over.mk Y.base)).objPreimage Y.fiber⟩,
      ⟨(ι F' Y.base).mapIso ((appFunctor η (Over.mk Y.base)).objObjPreimageIso Y.fiber)⟩⟩⟩ }

/-- If `η` is an equivalence on fibres, then so is `mapStrongTrans η`. -/
instance isEquivalence_mapStrongTrans_app
    [h : ∀ a : LocallyDiscrete (Over S)ᵒᵖ, (η.app a).toFunctor.IsEquivalence]
    (T : LocallyDiscrete Cᵒᵖ) : ((mapStrongTrans η).app T).toFunctor.IsEquivalence := by
  rw [mapStrongTrans_app_toFunctor]
  have (a : T.as.unop ⟶ S) : (appFunctor η (Over.mk a)).IsEquivalence := h (.mk (op (Over.mk a)))
  exact isEquivalence_mapFiber η T.as.unop

end CategoryTheory.Pseudofunctor.sigmaOver
