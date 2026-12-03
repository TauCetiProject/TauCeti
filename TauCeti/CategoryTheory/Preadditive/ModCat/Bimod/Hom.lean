/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor
public import TauCeti.CategoryTheory.Functor.LocallySmall
public import TauCeti.CategoryTheory.Preadditive.ShrinkYoneda

/-!
# Hom functors of bimodules over preadditive categories

For a `(D, C)`-bimodule `M`, maps into or out of the slices of `M` define three functors:

* `TauCeti.ModCat.Bimod.homLeft M : (ModCat D)ᵒᵖ ⥤ ModCat Cᵒᵖ`, sending a left `D`-module `P`
  to the right `C`-module `c ↦ Hom(P, M(-, c))`;
* `TauCeti.ModCat.Bimod.homRight M : (ModCat Cᵒᵖ)ᵒᵖ ⥤ ModCat D`, sending a right `C`-module `G`
  to the left `D`-module `d ↦ Hom(G, M(d, -))`;
* `TauCeti.ModCat.Bimod.homCovLeft M : ModCat D ⥤ ModCat C`, sending a left `D`-module `Q` to
  the left `C`-module `c ↦ Hom(M(-, c), Q)`.

The Hom groups between modules over an essentially small category are small, so these values
are taken in the module universe through `TauCeti.shrinkPreadditiveCoyoneda`. The main result is
the tensor–Hom adjunction `TauCeti.ModCat.Bimod.tensorLeftHomAdjunction : tensorLeft M ⊣
homCovLeft M`: a map `ψ : M ⊗_C F ⟶ Q` of left `D`-modules corresponds to the map
`F ⟶ Hom(M, Q)` sending `y ∈ F(c)` to `m ↦ ψ (m ⊗ y)`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, isomorphism (2),
  p. 26: for a small additive category `V` and a cocomplete additive category `𝒜`, maps
  `F ⊗_V G ⟶ A` correspond to maps from `G` to the functor `p ↦ 𝒜(F(p), A)`. Here `V = C`,
  `𝒜` is the category of left `D`-modules and `F` is `c ↦ M(-, c)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite

namespace TauCeti.ModCat.Bimod

universe w u₁ u₂ v₁ v₂

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]

section HomLeft

variable [EssentiallySmall.{w} D]

/-- Maps from a left `D`-module `P` into the left slices of a `(D, C)`-bimodule `M` form the
right `C`-module `c ↦ Hom(P, M(-, c))`, contravariant in `P`. -/
def homLeft (M : Bimod.{w} D C) : (ModCat.{w} D)ᵒᵖ ⥤ ModCat.{w} Cᵒᵖ :=
  ObjectProperty.lift _ (shrinkPreadditiveCoyoneda.{w} ⋙ (whiskeringLeft _ _ _).obj (leftSlices M))
    (fun P ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (leftSlices M ⋙ shrinkPreadditiveCoyoneda.{w}.obj P).Additive))

/-- The value of `homLeft M` at `P` and `c` is the group of maps from `P` to the left slice of
`M` at `c`. -/
def homLeftObjObjEquiv (M : Bimod.{w} D C) (P : (ModCat.{w} D)ᵒᵖ) (c : Cᵒᵖᵒᵖ) :
    ((homLeft M).obj P).obj.obj c ≃+ (P.unop ⟶ M.sliceLeft c.unop.unop) :=
  shrinkPreadditiveCoyonedaObjObjEquiv

/-- A morphism of `C` acts on `homLeft M` by postcomposition with the induced map of slices. -/
@[simp]
theorem homLeftObjObjEquiv_obj_map (M : Bimod.{w} D C) (P : (ModCat.{w} D)ᵒᵖ) {c c' : Cᵒᵖᵒᵖ}
    (g : c ⟶ c') (x : ((homLeft M).obj P).obj.obj c) :
    homLeftObjObjEquiv M P c' (((homLeft M).obj P).obj.map g x) =
      homLeftObjObjEquiv M P c x ≫ (leftSlices M).map g :=
  shrinkPreadditiveCoyonedaObjObjEquiv_obj_map _ _ _

/-- A morphism of left `D`-modules acts on `homLeft M` by precomposition. -/
@[simp]
theorem homLeftObjObjEquiv_map_app (M : Bimod.{w} D C) {P P' : (ModCat.{w} D)ᵒᵖ}
    (f : P ⟶ P') (c : Cᵒᵖᵒᵖ) (x : ((homLeft M).obj P).obj.obj c) :
    homLeftObjObjEquiv M P' c (((homLeft M).map f).hom.app c x) =
      f.unop ≫ homLeftObjObjEquiv M P c x :=
  shrinkPreadditiveCoyonedaObjObjEquiv_map_app _ _ _

instance (M : Bimod.{w} D C) : (homLeft M).Additive := by
  unfold homLeft
  infer_instance

end HomLeft

section HomRight

variable [EssentiallySmall.{w} C]

/-- Maps from a right `C`-module `G` into the right slices of a `(D, C)`-bimodule `M` form the
left `D`-module `d ↦ Hom(G, M(d, -))`, contravariant in `G`. -/
def homRight (M : Bimod.{w} D C) : (ModCat.{w} Cᵒᵖ)ᵒᵖ ⥤ ModCat.{w} D :=
  let slices := ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).obj M).obj
  ObjectProperty.lift _ (shrinkPreadditiveCoyoneda.{w} ⋙ (whiskeringLeft _ _ _).obj slices)
    (fun G ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (slices ⋙ shrinkPreadditiveCoyoneda.{w}.obj G).Additive))

/-- The value of `homRight M` at `G` and `d` is the group of maps from `G` to the right slice of
`M` at `d`. -/
def homRightObjObjEquiv (M : Bimod.{w} D C) (G : (ModCat.{w} Cᵒᵖ)ᵒᵖ) (d : Dᵒᵖ) :
    ((homRight M).obj G).obj.obj d ≃+ (G.unop ⟶ M.sliceRight d.unop) :=
  shrinkPreadditiveCoyonedaObjObjEquiv

/-- A morphism of `D` acts on `homRight M` by postcomposition with the induced map of slices. -/
@[simp]
theorem homRightObjObjEquiv_obj_map (M : Bimod.{w} D C) (G : (ModCat.{w} Cᵒᵖ)ᵒᵖ) {d d' : Dᵒᵖ}
    (f : d ⟶ d') (x : ((homRight M).obj G).obj.obj d) :
    homRightObjObjEquiv M G d' (((homRight M).obj G).obj.map f x) =
      homRightObjObjEquiv M G d x ≫
        ((LinearTensor.curryLeft D Cᵒᵖ AddCommGrpCat).obj M).obj.map f :=
  shrinkPreadditiveCoyonedaObjObjEquiv_obj_map _ _ _

/-- A morphism of right `C`-modules acts on `homRight M` by precomposition. -/
@[simp]
theorem homRightObjObjEquiv_map_app (M : Bimod.{w} D C) {G G' : (ModCat.{w} Cᵒᵖ)ᵒᵖ}
    (f : G ⟶ G') (d : Dᵒᵖ) (x : ((homRight M).obj G).obj.obj d) :
    homRightObjObjEquiv M G' d (((homRight M).map f).hom.app d x) =
      f.unop ≫ homRightObjObjEquiv M G d x :=
  shrinkPreadditiveCoyonedaObjObjEquiv_map_app _ _ _

instance (M : Bimod.{w} D C) : (homRight M).Additive := by
  unfold homRight
  infer_instance

end HomRight

section HomCovLeft

variable [EssentiallySmall.{w} D]

/-- Maps from the left slices of a `(D, C)`-bimodule `M` to a left `D`-module `Q` form the left
`C`-module `c ↦ Hom(M(-, c), Q)`, covariant in `Q`. -/
def homCovLeft (M : Bimod.{w} D C) : ModCat.{w} D ⥤ ModCat.{w} C :=
  ObjectProperty.lift _
    (shrinkPreadditiveCoyoneda.{w}.flip ⋙ (whiskeringLeft _ _ _).obj (leftSlices M).rightOp)
    (fun Q ↦ (additiveFunctor_iff _).2
      (inferInstanceAs
        ((leftSlices M).rightOp ⋙ shrinkPreadditiveCoyoneda.{w}.flip.obj Q).Additive))

/-- The value of `homCovLeft M` at `Q` and `c` is the group of maps from the left slice of `M`
at `c` to `Q`. -/
def homCovLeftObjObjEquiv (M : Bimod.{w} D C) (Q : ModCat.{w} D) (c : Cᵒᵖ) :
    ((homCovLeft M).obj Q).obj.obj c ≃+ (M.sliceLeft c.unop ⟶ Q) :=
  shrinkPreadditiveCoyonedaObjObjEquiv

/-- A morphism of `C` acts on `homCovLeft M` by precomposition with the induced map of slices. -/
@[simp]
theorem homCovLeftObjObjEquiv_obj_map (M : Bimod.{w} D C) (Q : ModCat.{w} D) {c c' : Cᵒᵖ}
    (g : c ⟶ c') (x : ((homCovLeft M).obj Q).obj.obj c) :
    homCovLeftObjObjEquiv M Q c' (((homCovLeft M).obj Q).obj.map g x) =
      (leftSlices M).map g.op ≫ homCovLeftObjObjEquiv M Q c x :=
  shrinkPreadditiveCoyonedaObjObjEquiv_map_app _ _ _

/-- A morphism of left `D`-modules acts on `homCovLeft M` by postcomposition. -/
@[simp]
theorem homCovLeftObjObjEquiv_map_app (M : Bimod.{w} D C) {Q Q' : ModCat.{w} D}
    (f : Q ⟶ Q') (c : Cᵒᵖ) (x : ((homCovLeft M).obj Q).obj.obj c) :
    homCovLeftObjObjEquiv M Q' c (((homCovLeft M).map f).hom.app c x) =
      homCovLeftObjObjEquiv M Q c x ≫ f :=
  shrinkPreadditiveCoyonedaObjObjEquiv_obj_map _ _ _

instance (M : Bimod.{w} D C) : (homCovLeft M).Additive := by
  unfold homCovLeft
  infer_instance

end HomCovLeft

section Adjunction

variable [EssentiallySmall.{w} C] {M : Bimod.{w} D C} {F : ModCat.{w} C} {Q : ModCat.{w} D}

/-- The map `M(-, c) ⟶ Q` sending `m` to `ψ (m ⊗ y)`, for `y ∈ F(c)`. -/
private def curryHom (ψ : (tensorLeft M).obj F ⟶ Q) (c : C) (y : F.obj.obj (op c)) :
    M.sliceLeft c ⟶ Q :=
  ObjectProperty.homMk
    { app d := AddCommGrpCat.ofHom ((ψ.hom.app d).hom.comp
        ((ModCat.tmulLinear (G := M.sliceRight d.unop) (F := F) c).flip y).toAddMonoidHom)
      naturality d d' f := by
        ext m
        exact (congrArg (ψ.hom.app d') (tensorLeft_obj_obj_map_tmul M F f c m y)).symm.trans
          (ConcreteCategory.congr_hom (ψ.hom.naturality f) _) }

/-- `curryHom` as an additive map in the element of `F`. -/
private def curryAddHom (ψ : (tensorLeft M).obj F ⟶ Q) (c : C) :
    F.obj.obj (op c) →+ (M.sliceLeft c ⟶ Q) :=
  AddMonoidHom.mk' (curryHom ψ c) fun y y' ↦ by
    ext d m
    -- Sums of maps of modules are evaluated componentwise, and `curryHom` evaluates `ψ` on
    -- pure tensors; Mathlib has no lemma for sums of maps in a full subcategory.
    change ψ.hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c m (y + y')) =
      ψ.hom.app d (ModCat.tmul c m y) + ψ.hom.app d (ModCat.tmul c m y')
    exact (congrArg (ψ.hom.app d) (ModCat.tmul_add c m y y')).trans (map_add _ _ _)

/-- Evaluation of a map of left `D`-modules at an element of a left slice. -/
private def evalAddHom (d : Dᵒᵖ) {c : C} (m : M.eval d.unop c) :
    (M.sliceLeft c ⟶ Q) →+ Q.obj.obj d :=
  AddMonoidHom.mk' (fun α ↦ α.hom.app d m) fun _ _ ↦ rfl

variable [EssentiallySmall.{w} D]

/-- The map `F ⟶ Hom(M, Q)` corresponding to `ψ : M ⊗_C F ⟶ Q`. -/
private def curry (ψ : (tensorLeft M).obj F ⟶ Q) : F ⟶ (homCovLeft M).obj Q :=
  ObjectProperty.homMk
    { app c := AddCommGrpCat.ofHom
        ((homCovLeftObjObjEquiv M Q c).symm.toAddMonoidHom.comp (curryAddHom ψ c.unop))
      naturality c c' g := by
        ext y
        apply (homCovLeftObjObjEquiv M Q c').injective
        -- Unfold the components being defined, which are `curryHom` read through the equivalence.
        change homCovLeftObjObjEquiv M Q c' ((homCovLeftObjObjEquiv M Q c').symm
            (curryHom ψ c'.unop (F.obj.map g y))) =
          homCovLeftObjObjEquiv M Q c' (((homCovLeft M).obj Q).obj.map g
            ((homCovLeftObjObjEquiv M Q c).symm (curryHom ψ c.unop y)))
        rw [homCovLeftObjObjEquiv_obj_map, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply]
        ext d m
        -- Both sides evaluate `ψ` on pure tensors; the left slice map is the right slice map.
        change ψ.hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c'.unop m (F.obj.map g y)) =
          ψ.hom.app d (ModCat.tmul c.unop ((M.sliceRight d.unop).obj.map g.unop.op.op m) y)
        exact congrArg (ψ.hom.app d)
          (ModCat.tmul_balance (G := M.sliceRight d.unop) g.unop m y).symm }

private theorem homCovLeftObjObjEquiv_curry_app (ψ : (tensorLeft M).obj F ⟶ Q) (c : Cᵒᵖ)
    (y : F.obj.obj c) :
    homCovLeftObjObjEquiv M Q c ((curry ψ).hom.app c y) = curryHom ψ c.unop y :=
  AddEquiv.apply_symm_apply _ _

omit [EssentiallySmall.{w} C] in
/-- The bilinear map `m, y ↦ φ(y)(m)` on the values of `M(d, -)` and `F` at `c`. -/
private def uncurryLinear (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) (c : C) :
    M.eval d.unop c →ₗ[ℤ] F.obj.obj (op c) →ₗ[ℤ] Q.obj.obj d :=
  let e : F.obj.obj (op c) →+ (M.sliceLeft c ⟶ Q) :=
    (homCovLeftObjObjEquiv M Q (op c)).toAddMonoidHom.comp (φ.hom.app (op c)).hom
  LinearMap.mk₂ ℤ (fun m y ↦ evalAddHom d m (e y))
    (fun m m' y ↦ map_add ((e y).hom.app d).hom m m')
    (fun z m y ↦ map_zsmul ((e y).hom.app d).hom z m)
    (fun m y y' ↦ map_add ((evalAddHom d m).comp e) y y')
    (fun z m y ↦ map_zsmul ((evalAddHom d m).comp e) z y)

/-- The component at `d` of the map `M ⊗_C F ⟶ Q` corresponding to `φ : F ⟶ Hom(M, Q)`. -/
private def uncurryApp (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) :
    tensorObj (M.sliceRight d.unop) F ⟶ Q.obj.obj d :=
  ModCat.tensorDesc (G := M.sliceRight d.unop) (F := F) (uncurryLinear φ d)
    (fun c c' f m y ↦ by
      -- Unfold the bilinear maps; the left slice map is the right slice map at `d`.
      change (homCovLeftObjObjEquiv M Q (op c') (φ.hom.app (op c') y)).hom.app d
          ((M.sliceRight d.unop).obj.map f.op.op m) =
        (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) (F.obj.map f.op y))).hom.app d m
      rw [show φ.hom.app (op c) (F.obj.map f.op y) =
          ((homCovLeft M).obj Q).obj.map f.op (φ.hom.app (op c') y) from
        ConcreteCategory.congr_hom (φ.hom.naturality f.op) y, homCovLeftObjObjEquiv_obj_map]
      rfl)

private theorem uncurryApp_tmul (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) (c : C)
    (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    uncurryApp φ d (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)).hom.app d m :=
  ModCat.tensorDesc_tmul (G := M.sliceRight d.unop) (F := F) _ _ c m y

/-- The map `M ⊗_C F ⟶ Q` corresponding to `φ : F ⟶ Hom(M, Q)`. -/
private def uncurry (φ : F ⟶ (homCovLeft M).obj Q) : (tensorLeft M).obj F ⟶ Q :=
  ObjectProperty.homMk
    { app := uncurryApp φ
      naturality d d' f := by
        apply ModCat.tensorObj_hom_ext
        intro c m y
        let α := homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)
        exact (congrArg (uncurryApp φ d') (tensorLeft_obj_obj_map_tmul M F f c m y)).trans
          ((uncurryApp_tmul φ d' c _ y).trans
            ((ConcreteCategory.congr_hom (α.hom.naturality f) m).trans
              (congrArg (Q.obj.map f) (uncurryApp_tmul φ d c m y).symm))) }

private theorem uncurry_app_tmul (φ : F ⟶ (homCovLeft M).obj Q) (d : Dᵒᵖ) (c : C)
    (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    (uncurry φ).hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)).hom.app d m :=
  uncurryApp_tmul φ d c m y

variable (M F Q) in
/-- Currying identifies maps `M ⊗_C F ⟶ Q` with maps `F ⟶ Hom(M, Q)`. -/
private def curryEquiv : ((tensorLeft M).obj F ⟶ Q) ≃ (F ⟶ (homCovLeft M).obj Q) where
  toFun := curry
  invFun := uncurry
  left_inv ψ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply ModCat.tensorObj_hom_ext
    intro c m y
    exact (uncurry_app_tmul (curry ψ) d c m y).trans
      (congrArg (fun α ↦ α.hom.app d m) (homCovLeftObjObjEquiv_curry_app ψ (op c) y))
  right_inv φ := by
    ext c y
    apply (homCovLeftObjObjEquiv M Q c).injective
    rw [homCovLeftObjObjEquiv_curry_app]
    ext d m
    exact uncurry_app_tmul φ d c.unop m y

/-- Tensoring with a `(D, C)`-bimodule `M` is left adjoint to the functor of maps out of the left
slices of `M`. -/
def tensorLeftHomAdjunction (M : Bimod.{w} D C) : tensorLeft M ⊣ homCovLeft M :=
  Adjunction.mkOfHomEquiv
    { homEquiv F Q := curryEquiv M F Q
      homEquiv_naturality_left_symm {F F' Q} f φ := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext d
        apply ModCat.tensorObj_hom_ext
        intro c m y
        exact (uncurry_app_tmul (f ≫ φ) d c m y).trans
          ((uncurry_app_tmul φ d c m _).symm.trans
            (congrArg ((uncurry φ).hom.app d) (tensorLeft_map_hom_app_tmul M f d c m y).symm))
      homEquiv_naturality_right {F Q Q'} ψ g := by
        ext c y
        apply (homCovLeftObjObjEquiv M Q' c).injective
        -- The equivalence of the adjunction is `curryEquiv`, whose forward map is `curry`.
        change homCovLeftObjObjEquiv M Q' c ((curry (ψ ≫ g)).hom.app c y) =
          homCovLeftObjObjEquiv M Q' c
            (((homCovLeft M).map g).hom.app c ((curry ψ).hom.app c y))
        rw [homCovLeftObjObjEquiv_map_app, homCovLeftObjObjEquiv_curry_app,
          homCovLeftObjObjEquiv_curry_app]
        rfl }

/-- The map `F ⟶ Hom(M, Q)` corresponding to `ψ : M ⊗_C F ⟶ Q` sends `y` to `m ↦ ψ (m ⊗ y)`. -/
@[simp]
theorem tensorLeftHomAdjunction_homEquiv_apply (ψ : (tensorLeft M).obj F ⟶ Q) (c : Cᵒᵖ)
    (y : F.obj.obj c) (d : Dᵒᵖ) (m : M.eval d.unop c.unop) :
    (homCovLeftObjObjEquiv M Q c
        ((((tensorLeftHomAdjunction M).homEquiv F Q ψ).hom.app c) y)).hom.app d m =
      ψ.hom.app d (ModCat.tmul (G := M.sliceRight d.unop) c.unop m y) := by
  simp only [tensorLeftHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact congrArg (fun α ↦ α.hom.app d m) (homCovLeftObjObjEquiv_curry_app ψ c y)

/-- The map `M ⊗_C F ⟶ Q` corresponding to `φ : F ⟶ Hom(M, Q)` sends `m ⊗ y` to `φ(y)(m)`. -/
@[simp]
theorem tensorLeftHomAdjunction_homEquiv_symm_apply_tmul (φ : F ⟶ (homCovLeft M).obj Q)
    (d : Dᵒᵖ) (c : C) (m : M.eval d.unop c) (y : F.obj.obj (op c)) :
    (((tensorLeftHomAdjunction M).homEquiv F Q).symm φ).hom.app d
        (ModCat.tmul (G := M.sliceRight d.unop) c m y) =
      (homCovLeftObjObjEquiv M Q (op c) (φ.hom.app (op c) y)).hom.app d m := by
  simp only [tensorLeftHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact uncurry_app_tmul φ d c m y

instance (M : Bimod.{w} D C) : (tensorLeft M).IsLeftAdjoint :=
  (tensorLeftHomAdjunction M).isLeftAdjoint

instance (M : Bimod.{w} D C) : (homCovLeft M).IsRightAdjoint :=
  (tensorLeftHomAdjunction M).isRightAdjoint

end Adjunction

end TauCeti.ModCat.Bimod
