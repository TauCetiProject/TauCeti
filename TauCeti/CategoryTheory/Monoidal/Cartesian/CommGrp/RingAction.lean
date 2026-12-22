/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
public import TauCeti.CategoryTheory.Preadditive.RingAction

/-!
# Ring actions on commutative group objects and modules of points

Let `G` be a commutative group object of a braided cartesian monoidal category `C`, for instance a
commutative group scheme over a base `S`, with `C = Over S`. An action of a semiring `O` on `G` is
a ring homomorphism `ρ : O →+* End G`. It makes every group of points `T ⟶ G.X` a left `O`-module
by `a • x = x ≫ ρ a`, and precomposition with a morphism `T' ⟶ T` is `O`-linear. This file shows
that nothing is lost: an action of `O` on `G` is the same as a family of `O`-module structures on
the groups of points of `G` for which every restriction map is `O`-linear.

In this description the equivariant homomorphisms are those which are `O`-linear on points, the
diagonal action on a product acts componentwise on pairs of points, and the action induced by a
right adjoint braided functor, such as base change of group schemes, is the original action on
transposed points.

## Main definitions

* `CategoryTheory.CommGrp.PointModules O G`: natural `O`-module structures on the points of `G`.
* `CategoryTheory.CommGrp.ringActionEquivPointModules`: actions of `O` on `G` are the same as
  natural `O`-module structures on its points.
* `CategoryTheory.CommGrp.endProdRingHom`: a pair of endomorphisms of `G` and `H` acts on the
  product `G ⊗ H`; composing with `ρ.prod σ` gives the diagonal action.
* `CategoryTheory.Adjunction.pointsAddEquiv`: for an adjunction `L ⊣ F` with `F` braided, the
  points of `F G` over `T` are the points of `G` over `L T`, as groups.

## Main results

* `CategoryTheory.CommGrp.mem_equivariantHom_iff_forall_points`: a homomorphism is equivariant
  exactly when it is `O`-linear on points.
* `CategoryTheory.Adjunction.pointsAddEquiv_smul`: `pointsAddEquiv` is linear for the action
  induced by `F`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace CategoryTheory

universe w v u v₁ u₁

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

namespace CommGrp

/-! ### Actions and modules of points -/

/-- **Natural module structures on points.** A left `O`-module structure on the group of points
`T ⟶ G.X`, written additively, for every `T`, such that precomposition with every morphism
`T' ⟶ T` is `O`-linear. -/
structure PointModules (O : Type w) [Semiring O] (G : CommGrp C) where
  /-- The module structure on the points of `G` with values in `T`. -/
  module (T : C) : Module O (Additive (T ⟶ G.X))
  /-- Restriction of points along `f : T' ⟶ T` is `O`-linear. -/
  comp_smul {T T' : C} (f : T' ⟶ T) (a : O) (x : Additive (T ⟶ G.X)) :
    Additive.ofMul (f ≫ (a • x).toMul) = a • Additive.ofMul (f ≫ x.toMul)

variable {O : Type w} [Semiring O] {G H : CommGrp C}

namespace PointModules

/-- Two natural module structures on points agree when their scalar multiplications do. -/
@[ext]
theorem ext {M N : PointModules O G}
    (h : ∀ (T : C) (a : O) (x : Additive (T ⟶ G.X)),
      (letI := M.module T; a • x) = (letI := N.module T; a • x)) : M = N := by
  obtain ⟨M, hM⟩ := M
  obtain ⟨N, hN⟩ := N
  obtain rfl : M = N := funext fun T ↦ Module.ext' _ _ (h T)
  rfl

/-- The action of a scalar on points is given by postcomposition with its action on the universal
point `𝟙 G.X`. -/
theorem toMul_smul_eq_comp (M : PointModules O G) {T : C} (a : O) (x : Additive (T ⟶ G.X)) :
    letI := M.module
    (a • x).toMul = x.toMul ≫ (a • Additive.ofMul (𝟙 G.X)).toMul := by
  let := M.module
  simpa using (congrArg Additive.toMul (M.comp_smul x.toMul a (.ofMul (𝟙 G.X)))).symm

/-- The action of a scalar on the universal point is a homomorphism of group objects. -/
private theorem isMonHom_smul_id (M : PointModules O G) (a : O) :
    letI := M.module
    IsMonHom (a • Additive.ofMul (𝟙 G.X)).toMul := by
  let := M.module
  refine (isMonHom_iff_forall_one_comp_mul_comp _).2 fun T ↦ ⟨?_, fun x y ↦ ?_⟩
  · exact (M.toMul_smul_eq_comp a (0 : Additive (T ⟶ G.X))).symm.trans
      (congrArg Additive.toMul (smul_zero a))
  · exact (M.toMul_smul_eq_comp a (Additive.ofMul x + .ofMul y)).symm.trans <|
      (congrArg Additive.toMul (smul_add a (Additive.ofMul x) (.ofMul y))).trans <|
        congrArg₂ (· * ·) (M.toMul_smul_eq_comp a (.ofMul x)) (M.toMul_smul_eq_comp a (.ofMul y))

/-- The endomorphism of `G` by which a scalar acts on points: its action on the universal point. -/
private def smulHom (M : PointModules O G) (a : O) : G ⟶ G :=
  letI := M.module
  haveI := M.isMonHom_smul_id a
  homMk (a • Additive.ofMul (𝟙 G.X)).toMul

private theorem smulHom_hom (M : PointModules O G) (a : O) :
    letI := M.module
    (M.smulHom a).hom.hom.hom = (a • Additive.ofMul (𝟙 G.X)).toMul :=
  letI := M.module
  haveI := M.isMonHom_smul_id a
  homMk_hom_hom_hom _

private theorem comp_smulHom (M : PointModules O G) {T : C} (a : O) (x : T ⟶ G.X) :
    letI := M.module
    x ≫ (M.smulHom a).hom.hom.hom = (a • Additive.ofMul x).toMul := by
  rw [smulHom_hom]
  exact (M.toMul_smul_eq_comp a (.ofMul x)).symm

/-- The action of `O` on `G` defined by a natural module structure on points. -/
noncomputable def toRingHom (M : PointModules O G) : O →+* End G :=
  letI := M.module
  { toFun a := End.of (M.smulHom a)
    map_one' := End.ext <| hom_ext _ _ <| by simp [smulHom_hom]
    map_mul' a b := End.ext <| hom_ext _ _ <| by
      rw [End.mul_asHom, comp_hom, Grp.comp_hom_hom, comp_smulHom,
        smulHom_hom, smulHom_hom, mul_smul, ofMul_toMul]
    map_zero' := End.ext <| hom_ext _ _ <| by simp [smulHom_hom]
    map_add' a b := End.ext <| hom_ext _ _ <| by simp [smulHom_hom, add_smul] }

/-- The action defined by a natural module structure `M` on points acts on points by the scalar
multiplication of `M`. -/
@[simp]
theorem toRingHom_smul (M : PointModules O G) {T : C} (a : O) (x : Additive (T ⟶ G.X)) :
    M.toRingHom a • x = (letI := M.module T; a • x) :=
  Additive.toMul.injective (M.comp_smulHom a x.toMul)

/-- The natural module structure on points defined by an action `ρ` of `O` on `G`, in which `a`
acts on a point by postcomposition with `ρ a`. -/
noncomputable def ofRingHom (ρ : O →+* End G) : PointModules O G where
  module _ := Module.compHom _ ρ
  comp_smul f _ x := Additive.toMul.injective (Category.assoc f x.toMul _).symm

/-- In the module structure defined by `ρ`, a scalar `a` acts through `ρ a`. -/
@[simp]
theorem ofRingHom_smul (ρ : O →+* End G) {T : C} (a : O) (x : Additive (T ⟶ G.X)) :
    (letI := (ofRingHom ρ).module T; a • x) = ρ a • x :=
  (rfl)

end PointModules

/-- **Ring actions are natural module structures on points.** An action of `O` on a commutative
group object `G` is the same as an `O`-module structure on every group of points of `G` for which
the restriction maps are `O`-linear. The action `ρ` gives `a • x = x ≫ ρ a`. -/
noncomputable def ringActionEquivPointModules : (O →+* End G) ≃ PointModules O G where
  toFun := PointModules.ofRingHom
  invFun := PointModules.toRingHom
  left_inv ρ := RingHom.ext fun a ↦ End.ext <| hom_ext _ _ <| by
    have h := congrArg Additive.toMul (((PointModules.ofRingHom ρ).toRingHom_smul a
      (.ofMul (𝟙 G.X))).trans (PointModules.ofRingHom_smul ρ a _))
    simpa only [toMul_end_smul, toMul_ofMul, Category.id_comp] using h
  right_inv M := PointModules.ext fun _ _ _ ↦ by simp

@[simp]
theorem ringActionEquivPointModules_apply (ρ : O →+* End G) :
    ringActionEquivPointModules ρ = PointModules.ofRingHom ρ :=
  (rfl)

@[simp]
theorem ringActionEquivPointModules_symm_apply (M : PointModules O G) :
    ringActionEquivPointModules.symm M = M.toRingHom :=
  (rfl)

/-! ### Equivariant homomorphisms -/

/-- **A homomorphism is equivariant exactly when it is `O`-linear on points.** -/
theorem mem_equivariantHom_iff_forall_points {ρ : O →+* End G} {σ : O →+* End H} {u : G ⟶ H} :
    u ∈ ρ.equivariantHom σ ↔ ∀ (T : C) (a : O) (x : Additive (T ⟶ G.X)),
      Additive.ofMul ((ρ a • x).toMul ≫ u.hom.hom.hom) =
        σ a • Additive.ofMul (x.toMul ≫ u.hom.hom.hom) := by
  refine ⟨fun hu T a x ↦ Additive.toMul.injective ?_, fun h ↦
    RingHom.mem_equivariantHom_iff.2 fun a ↦ hom_ext _ _ ?_⟩
  · simpa using congrArg (fun f : G ⟶ H ↦ x.toMul ≫ f.hom.hom.hom)
      (RingHom.mem_equivariantHom_iff.1 hu a)
  · simpa using congrArg Additive.toMul (h G.X a (.ofMul (𝟙 G.X)))

/-! ### The diagonal action on a product -/

/-- A pair of endomorphisms of `G` and of `H` acts on the product `G ⊗ H` componentwise. For
actions `ρ` of `O` on `G` and `σ` of `O` on `H`, the diagonal action of `O` on `G ⊗ H` is
`(endProdRingHom G H).comp (ρ.prod σ)`. -/
noncomputable def endProdRingHom (G H : CommGrp C) :
    End G × End H →+* End (CommGrp.mk (G.X ⊗ H.X)) where
  toFun e := End.of (homMk (A := .mk (G.X ⊗ H.X)) (B := .mk (G.X ⊗ H.X))
    (e.fst.asHom.hom.hom.hom ⊗ₘ e.snd.asHom.hom.hom.hom))
  map_one' := End.ext <| hom_ext _ _ <| by simp
  map_mul' e f := End.ext <| hom_ext _ _ <| by simp [End.mul_asHom]
  map_zero' := End.ext <| hom_ext _ _ <| by
    apply (homMulEquivToProd _ _ _).injective
    simp [MonObj.comp_one, MonObj.one_comp]
  map_add' e f := End.ext <| hom_ext _ _ <| by
    apply (homMulEquivToProd _ _ _).injective
    simp [MonObj.comp_mul, MonObj.mul_comp]

/-- The pair `e` acts on `G ⊗ H` by the product of its two components, so it sends a point
`lift x y` to `lift (x ≫ e.1) (y ≫ e.2)`. -/
@[simp]
theorem endProdRingHom_apply_asHom_hom_hom_hom (e : End G × End H) :
    (endProdRingHom G H e).asHom.hom.hom.hom =
      e.fst.asHom.hom.hom.hom ⊗ₘ e.snd.asHom.hom.hom.hom :=
  homMk_hom_hom_hom _

end CommGrp

/-! ### Change of base -/

namespace Adjunction

open scoped Obj

variable {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {L : D ⥤ C} {F : C ⥤ D} [F.Braided]

/-- **Points of the image of a group object under a right adjoint.** For `L ⊣ F` with `F` braided,
transposition identifies the group of points of `G` over `L T` with that of `F G` over `T`. For
base change of group schemes along `T' ⟶ S`, this identifies the points over a `T'`-scheme of the
base change of `G` with its points as an `S`-scheme. -/
def pointsAddEquiv (adj : L ⊣ F) (T : D) (G : CommGrp C) :
    Additive (L.obj T ⟶ G.X) ≃+ Additive (T ⟶ (F.mapCommGrp.obj G).X) where
  toEquiv := Additive.toMul.trans ((adj.homEquiv T G.X).trans Additive.ofMul)
  map_add' x y := Additive.toMul.injective <| by
    -- Addition in `Additive` is the product of points, and the carrier of `F.mapCommGrp.obj G` is
    -- `F.obj G.X` with the group law transported by `F`; both hold by definition.
    change adj.homEquiv T G.X (x.toMul * y.toMul) =
      adj.homEquiv T G.X x.toMul * adj.homEquiv T G.X y.toMul
    simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

/-- The points equivalence is transposition along the adjunction. -/
@[simp]
theorem toMul_pointsAddEquiv_apply (adj : L ⊣ F) {T : D} {G : CommGrp C}
    (x : Additive (L.obj T ⟶ G.X)) :
    (adj.pointsAddEquiv T G x).toMul = adj.homEquiv T G.X x.toMul :=
  (rfl)

/-- The inverse of the points equivalence is transposition along the adjunction. -/
@[simp]
theorem toMul_pointsAddEquiv_symm_apply (adj : L ⊣ F) {T : D} {G : CommGrp C}
    (x : Additive (T ⟶ (F.mapCommGrp.obj G).X)) :
    ((adj.pointsAddEquiv T G).symm x).toMul = (adj.homEquiv T G.X).symm x.toMul :=
  (rfl)

/-- **Transposition of points is linear.** An endomorphism of `G` acts on the points of `G` over
`L T` as its image under `F` acts on the points of `F G` over `T`. Applied to the values `ρ a` of
an action, this says that `pointsAddEquiv` is linear for `ρ` and the induced action
`(F.mapCommGrp.mapEndRingHom G).comp ρ`. -/
theorem pointsAddEquiv_smul (adj : L ⊣ F) {T : D} {G : CommGrp C} (e : End G)
    (x : Additive (L.obj T ⟶ G.X)) :
    adj.pointsAddEquiv T G (e • x) =
      F.mapCommGrp.mapEndRingHom G e • adj.pointsAddEquiv T G x :=
  Additive.toMul.injective <| by
    simp only [toMul_pointsAddEquiv_apply, CommGrp.toMul_end_smul,
      Functor.mapEndRingHom_apply_asHom]
    -- The underlying morphism of `F.mapCommGrp.map f` is `F.map` of the underlying morphism of `f`.
    exact adj.homEquiv_naturality_right x.toMul e.asHom.hom.hom.hom

end Adjunction

end CategoryTheory
