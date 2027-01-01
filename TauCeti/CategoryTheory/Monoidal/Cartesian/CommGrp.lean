/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.ModuleCat.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Commutative group objects form a preadditive category

Let `C` be a braided cartesian monoidal category. For commutative group objects `A` and `B` of
`C`, the morphisms `A ⟶ B` of `CommGrp C` form a commutative group under the pointwise group
law of `B`: the sum of `f` and `g` is the composite `lift f g ≫ μ`, the product of `f` and `g` in
the group `A.X ⟶ B.X` of points of `B` with values in `A.X`. Composition is additive on both
sides, since precomposition preserves the group law on points and postcomposition with a
homomorphism of group objects does too. Hence `CommGrp C` is a preadditive category, and the
endomorphisms of a commutative group object form a ring (`CategoryTheory.End.ring`) whose
multiplication is composition.

For commutative group schemes over a base scheme `S`, that is `C = Over S`, this is the abelian
group of homomorphisms `Hom_S(G, H)` and the endomorphism ring `End_S(G)`, in which an integer
`n` acts as multiplication by `n` (`CommGrp.intCast_hom_hom_hom`).

The group law is written additively on morphisms of `CommGrp C`, while the group law on points of
a group object is written multiplicatively (Mathlib's scoped instance `CategoryTheory.Hom.group`),
so `f + g` corresponds to the product of the underlying morphisms (`CommGrp.add_hom_hom_hom`).

## Main definitions

* `CategoryTheory.CommGrp.homMk`: the morphism of commutative group objects given by a homomorphism
  of the underlying group objects.
* `CategoryTheory.CommGrp.instPreadditive`: `CommGrp C` is preadditive.
* `CategoryTheory.CommGrp.prodMapRingHom`: pairs of endomorphisms act componentwise on a product.
* `CategoryTheory.Adjunction.pointsAddEquiv`: transposition along an adjunction with a braided
  right adjoint identifies the groups of points and intertwines the endomorphism actions
  (`pointsAddEquiv_smul` and `pointsAddEquiv_symm_smul`).
* `CategoryTheory.CommGrp.yonedaModule`: the points `T ⟶ G.X` of a commutative group object `G`,
  written additively, as a presheaf of left modules over `End G`, on which an endomorphism acts by
  postcomposition.

## Main results

* `CategoryTheory.GrpObj.isCommMonObj_of_isMonHom_inv` and
  `CategoryTheory.GrpObj.isCommMonObj_iff_isMonHom_inv`: a group object in a braided cartesian
  monoidal category is commutative if and only if its inversion morphism is a monoid homomorphism.
* `CategoryTheory.CommGrp.add_hom_hom_hom`, `CategoryTheory.CommGrp.zero_hom_hom_hom`,
  `CategoryTheory.CommGrp.neg_hom_hom_hom`, `CategoryTheory.CommGrp.sub_hom_hom_hom` and
  `CategoryTheory.CommGrp.zsmul_hom_hom_hom`: the group operations on morphisms of `CommGrp C`
  are the pointwise ones.
* `CategoryTheory.CommGrp.intCast_hom_hom_hom`: the integer `n` in the endomorphism ring of a
  commutative group object `A` is the `n`-th power of the identity of `A.X` for the group law on
  points, that is, multiplication by `n`.
* `CategoryTheory.CommGrp.monoidHom_intCast_hom_hom_hom`: on points, it induces the `n`-th power
  map.
* `CategoryTheory.CommGrp.comp_intCast_hom_eq_zero_iff` and
  `CategoryTheory.CommGrp.comp_natCast_hom_eq_zero_iff`: a homomorphism `g` of group objects into
  `A` followed by multiplication by `n` is trivial exactly when `g`, as a point of `A`, is killed
  by `n`.
* `CategoryTheory.GrpObj.isMonHom_id_zpow`: multiplication by an integer on a commutative group
  object is a monoid homomorphism.
* `CategoryTheory.Functor.map_id_zpow`: a monoidal functor takes the `n`-th power of the identity
  of a group object to the `n`-th power of the identity of its image.
* `CategoryTheory.Functor.mapCommGrp_map_intCast` and
  `CategoryTheory.Functor.mapCommGrp_map_natCast`: a braided functor takes multiplication by `n` to
  multiplication by `n`. For group schemes, this is the compatibility of multiplication by `n` with
  base change.
* `CategoryTheory.Functor.additive_mapCommGrp`: a braided functor induces an additive functor on
  commutative group objects, so it induces ring homomorphisms of endomorphism rings
  (`CategoryTheory.Functor.mapEndRingHom`), which apply `F` to underlying morphisms
  (`CategoryTheory.Functor.mapEndRingHom_mapCommGrp_apply_asHom_hom_hom_hom`). For group schemes,
  this is the base change of endomorphisms, and of ring actions.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace CategoryTheory.GrpObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- A group object in a braided cartesian monoidal category whose inversion morphism is a monoid
homomorphism is commutative. -/
@[to_additive
/-- An additive group object in a braided cartesian monoidal category whose negation morphism is an
additive monoid homomorphism is commutative. -/]
theorem isCommMonObj_of_isMonHom_inv (G : C) [GrpObj G] [IsMonHom ι[G]] : IsCommMonObj G := by
  rw [isCommMonObj_iff_isMulCommutative]
  refine fun X ↦ ⟨⟨fun f g ↦ inv_injective ?_⟩⟩
  rw [_root_.mul_inv_rev g f, Hom.inv_def (f * g), MonObj.mul_comp, ← Hom.inv_def, ← Hom.inv_def]

/-- A group object in a braided cartesian monoidal category is commutative if and only if its
inversion morphism is a monoid homomorphism. -/
@[to_additive
/-- An additive group object in a braided cartesian monoidal category is commutative if and only if
its negation morphism is an additive monoid homomorphism. -/]
theorem isCommMonObj_iff_isMonHom_inv (G : C) [GrpObj G] : IsCommMonObj G ↔ IsMonHom ι[G] :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isCommMonObj_of_isMonHom_inv G⟩

end CategoryTheory.GrpObj

namespace CategoryTheory.CommGrp

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The commutative group of morphisms `A ⟶ B` of commutative group objects, under the pointwise
group law of `B`, written additively. It is transported along `InducedCategory.homEquiv` from the
commutative group of morphisms of group objects into the commutative group object `B` (Mathlib's
`Hom.commGroup` in `Grp C`). -/
noncomputable instance instAddCommGroupHom (A B : CommGrp C) : AddCommGroup (A ⟶ B) :=
  (InducedCategory.homEquiv.trans Additive.ofMul).addCommGroup

/-- The group object underlying a commutative group object is commutative: it has the same carrier
and the same group law. -/
instance isCommMonObj_forget₂Grp_obj_X (A : CommGrp C) : IsCommMonObj ((forget₂Grp C).obj A).X :=
  inferInstanceAs (IsCommMonObj A.X)

variable {A B : CommGrp C}

/-- Construct a morphism `A ⟶ B` of commutative group objects from a homomorphism of group objects
`f : A.X ⟶ B.X`. -/
def homMk (f : A.X ⟶ B.X) [IsMonHom f] : A ⟶ B :=
  InducedCategory.homMk (Grp.homMk f)

/-- The underlying morphism of `homMk f` is `f`. -/
@[simp]
theorem homMk_hom_hom_hom (f : A.X ⟶ B.X) [IsMonHom f] : (homMk f).hom.hom.hom = f :=
  (rfl)

/-- The sum of morphisms of commutative group objects is the product of the underlying morphisms
for the group law on points. -/
@[simp]
theorem add_hom_hom_hom (f g : A ⟶ B) : (f + g).hom.hom.hom = f.hom.hom.hom * g.hom.hom.hom :=
  (rfl)

/-- The zero morphism of commutative group objects is the unit point `toUnit _ ≫ η`. -/
@[simp]
theorem zero_hom_hom_hom : (0 : A ⟶ B).hom.hom.hom = 1 :=
  (rfl)

/-- The negative of a morphism of commutative group objects is its inverse for the group law on
points. -/
@[simp]
theorem neg_hom_hom_hom (f : A ⟶ B) : (-f).hom.hom.hom = f.hom.hom.hom⁻¹ :=
  (rfl)

/-- The difference of morphisms of commutative group objects is the quotient of the underlying
morphisms for the group law on points. -/
@[simp]
theorem sub_hom_hom_hom (f g : A ⟶ B) : (f - g).hom.hom.hom = f.hom.hom.hom / g.hom.hom.hom := by
  rw [sub_eq_add_neg, add_hom_hom_hom, neg_hom_hom_hom, div_eq_mul_inv]

/-- A natural multiple of a morphism of commutative group objects is a power of the underlying
morphism for the group law on points. -/
@[simp]
theorem nsmul_hom_hom_hom (f : A ⟶ B) (n : ℕ) : (n • f).hom.hom.hom = f.hom.hom.hom ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_hom_hom_hom, ih, pow_succ]

/-- An integer multiple of a morphism of commutative group objects is a power of the underlying
morphism for the group law on points. -/
@[simp]
theorem zsmul_hom_hom_hom (f : A ⟶ B) (n : ℤ) : (n • f).hom.hom.hom = f.hom.hom.hom ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [negSucc_zsmul, neg_hom_hom_hom, nsmul_hom_hom_hom, zpow_negSucc]

/-- **Commutative group objects form a preadditive category.** Composition of morphisms of
commutative group objects is additive in each variable. -/
noncomputable instance instPreadditive : Preadditive (CommGrp C) where
  add_comp _ _ _ f g h := hom_ext _ _ <| by simp [MonObj.mul_comp]
  comp_add _ _ _ f g h := hom_ext _ _ <| by simp [MonObj.comp_mul]

/-- The integer `n` in the endomorphism ring of a commutative group object `A` is multiplication
by `n`: the `n`-th power of the identity of `A.X` for the group law on points. -/
@[simp]
theorem intCast_hom_hom_hom (A : CommGrp C) (n : ℤ) :
    (n : End A).asHom.hom.hom.hom = 𝟙 A.X ^ n := by
  rw [← zsmul_one,
    show (n • (1 : End A)).asHom = n • 𝟙 A from map_zsmul (End.addEquiv (X := A)) n 1,
    zsmul_hom_hom_hom, id_hom, Grp.id_hom_hom]

/-- The natural number `n` in the endomorphism ring of a commutative group object `A` is
multiplication by `n`: the `n`-th power of the identity of `A.X` for the group law on points. -/
theorem natCast_hom_hom_hom (A : CommGrp C) (n : ℕ) :
    (n : End A).asHom.hom.hom.hom = 𝟙 A.X ^ n := by
  rw [← Int.cast_natCast, intCast_hom_hom_hom, zpow_natCast]

/-- On the points of a commutative group object `A` with values in `T`, multiplication by the
integer `n` of the endomorphism ring of `A` induces the `n`-th power map. As a `simp` lemma it
applies before the underlying morphism is rewritten by `intCast_hom_hom_hom`. -/
@[simp↓]
theorem monoidHom_intCast_hom_hom_hom (A : CommGrp C) (n : ℤ) (T : C) :
    IsMonHom.monoidHom (n : End A).asHom.hom.hom.hom T = zpowGroupHom n := by
  ext x
  rw [IsMonHom.monoidHom_apply, intCast_hom_hom_hom, GrpObj.comp_zpow, Category.comp_id,
    zpowGroupHom_apply]

/-- A homomorphism `g : K ⟶ A` from a group object to a commutative group object becomes trivial
after multiplication by the integer `n` on `A` if and only if `g` is killed by `n` as a point of `A`
with values in `K`. -/
theorem comp_intCast_hom_eq_zero_iff {K : Grp C} {A : CommGrp C} (g : K ⟶ A.toGrp) (n : ℤ) :
    g ≫ (n : End A).asHom.hom = 0 ↔ g.hom.hom ^ n = 1 := by
  have h : (g ≫ (n : End A).asHom.hom).hom.hom = g.hom.hom ^ n := by
    rw [Grp.comp_hom_hom, intCast_hom_hom_hom, GrpObj.comp_zpow, Category.comp_id]
  have h0 : (0 : K ⟶ A.toGrp).hom.hom = 1 := by simp [Hom.one_def]
  rw [← h, ← h0]
  exact ⟨fun hg ↦ by rw [hg], Grp.hom_ext _ _⟩

/-- A homomorphism `g : K ⟶ A` from a group object to a commutative group object becomes trivial
after multiplication by the natural number `n` on `A` if and only if `g` is killed by `n` as a point
of `A` with values in `K`. -/
theorem comp_natCast_hom_eq_zero_iff {K : Grp C} {A : CommGrp C} (g : K ⟶ A.toGrp) (n : ℕ) :
    g ≫ (n : End A).asHom.hom = 0 ↔ g.hom.hom ^ n = 1 := by
  rw [← Int.cast_natCast, comp_intCast_hom_eq_zero_iff, zpow_natCast]

/-! ### Endomorphisms of a product -/

/-- A pair of endomorphisms of `G` and of `H` acts on the product `G ⊗ H` componentwise. For
actions `ρ` of `O` on `G` and `σ` of `O` on `H`, the diagonal action of `O` on `G ⊗ H` is
`(prodMapRingHom G H).comp (ρ.prod σ)`. -/
noncomputable def prodMapRingHom (G H : CommGrp C) :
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
theorem prodMapRingHom_apply_asHom_hom_hom_hom {G H : CommGrp C} (e : End G × End H) :
    (prodMapRingHom G H e).asHom.hom.hom.hom =
      e.fst.asHom.hom.hom.hom ⊗ₘ e.snd.asHom.hom.hom.hom :=
  homMk_hom_hom_hom _

/-! ### The endomorphism ring acts on points -/

section Points

variable (G : CommGrp C) (T : C)

/-- An endomorphism `e` of a commutative group object `G` acts on a point `x : T ⟶ G.X`, written
additively, by postcomposition: `e • x = x ≫ e`. -/
noncomputable instance instSMulEndAdditiveHom : SMul (End G) (Additive (T ⟶ G.X)) where
  smul e x := .ofMul (x.toMul ≫ e.asHom.hom.hom.hom)

variable {G T} in
/-- An endomorphism acts on a point by postcomposition. -/
@[simp]
theorem toMul_end_smul (e : End G) (x : Additive (T ⟶ G.X)) :
    (e • x).toMul = x.toMul ≫ e.asHom.hom.hom.hom :=
  (rfl)

/-- **The endomorphism ring of a commutative group object acts on its points.** Postcomposition
makes the commutative group of points `T ⟶ G.X`, written additively, a module over `End G`. -/
noncomputable instance instModuleEndAdditiveHom : Module (End G) (Additive (T ⟶ G.X)) where
  one_smul x := Additive.toMul.injective <| by simp
  mul_smul e f x := Additive.toMul.injective <| by simp
  smul_zero e := Additive.toMul.injective <| by simp [MonObj.one_comp]
  smul_add e x y := Additive.toMul.injective <| by simp [MonObj.mul_comp]
  add_smul e f x := Additive.toMul.injective <| by simp [MonObj.comp_mul]
  zero_smul x := Additive.toMul.injective <| by simp [MonObj.comp_one]

/-- **The points of a commutative group object as a presheaf of modules over its endomorphism
ring.** It sends `T` to the points `T ⟶ G.X`, written additively, on which `End G` acts by
postcomposition; a morphism `T' ⟶ T` acts by precomposition, which is `End G`-linear. -/
-- Exposed so that consumers see that the carrier of each value is the group of points.
@[expose] noncomputable def yonedaModule : Cᵒᵖ ⥤ ModuleCat.{v} (End G) where
  obj T := ModuleCat.of (End G) (Additive (T.unop ⟶ G.X))
  map f := ModuleCat.ofHom
    { toFun x := .ofMul (f.unop ≫ x.toMul)
      map_add' x y := Additive.toMul.injective <| by simp [MonObj.comp_mul]
      map_smul' e x := Additive.toMul.injective <| by simp }

variable {G}

/-- The value of `yonedaModule G` at `T` is the group of points `T ⟶ G.X`, written additively. -/
@[simp]
theorem yonedaModule_obj (T : Cᵒᵖ) :
    (yonedaModule G).obj T = ModuleCat.of (End G) (Additive (T.unop ⟶ G.X)) :=
  (rfl)

/-- A morphism acts on the points of `yonedaModule G` by precomposition. -/
@[simp]
theorem toMul_yonedaModule_map_hom_apply {T T' : Cᵒᵖ} (f : T ⟶ T')
    (x : Additive (T.unop ⟶ G.X)) :
    (((yonedaModule G).map f).hom x).toMul = f.unop ≫ x.toMul :=
  (rfl)

end Points

end CategoryTheory.CommGrp

namespace CategoryTheory.GrpObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Multiplication by an integer `n` on a commutative group object, the `n`-th power of the
identity for the group law on points, is a monoid homomorphism. -/
instance isMonHom_id_zpow (X : C) [GrpObj X] [IsCommMonObj X] (n : ℤ) : IsMonHom (𝟙 X ^ n) := by
  rw [← CommGrp.intCast_hom_hom_hom (CommGrp.mk X)]
  infer_instance

end CategoryTheory.GrpObj

namespace CategoryTheory.Functor

open scoped Obj

universe v u v₁ u₁

section Monoidal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor takes the `n`-th power of the identity of a group object `X`, for the group
law on points, to the `n`-th power of the identity of the image of `X`. For a commutative group
object this is multiplication by `n`. -/
@[simp]
theorem map_id_zpow (X : C) [GrpObj X] (n : ℤ) : F.map (𝟙 X ^ n) = 𝟙 (F.obj X) ^ n :=
  (map_zpow F.homMonoidHom (𝟙 X) n).trans (congrArg (· ^ n) (F.map_id X))

end Monoidal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

/-- A braided functor takes multiplication by an integer `n` on a commutative group object `A` to
multiplication by `n` on the image of `A`. -/
@[simp]
theorem mapCommGrp_map_intCast (A : CommGrp C) (n : ℤ) :
    F.mapCommGrp.map (n : End A).asHom = (n : End (F.mapCommGrp.obj A)).asHom := by
  refine CommGrp.hom_ext _ _ ?_
  rw [CommGrp.intCast_hom_hom_hom]
  -- The underlying morphism of `F.mapCommGrp.map g` is `F.map` of the underlying morphism of `g`.
  exact (congrArg F.map (CommGrp.intCast_hom_hom_hom A n)).trans (F.map_id_zpow A.X n)

/-- A braided functor takes multiplication by a natural number `n` on a commutative group object `A`
to multiplication by `n` on the image of `A`. -/
theorem mapCommGrp_map_natCast (A : CommGrp C) (n : ℕ) :
    F.mapCommGrp.map (n : End A).asHom = (n : End (F.mapCommGrp.obj A)).asHom := by
  simpa only [Int.cast_natCast] using F.mapCommGrp_map_intCast A n

/-- A braided functor induces an additive functor on commutative group objects: it takes the
pointwise sum of two homomorphisms to the pointwise sum of their images. -/
instance additive_mapCommGrp : F.mapCommGrp.Additive where
  map_add {_ _ f g} := CommGrp.hom_ext _ _ <| by
    rw [CommGrp.add_hom_hom_hom]
    -- The underlying morphism of `F.mapCommGrp.map h` is `F.map` of the underlying morphism of `h`.
    exact (congrArg F.map (CommGrp.add_hom_hom_hom f g)).trans
      (F.map_mul f.hom.hom.hom g.hom.hom.hom)

/-- The ring homomorphism `End A →+* End (F.mapCommGrp.obj A)` induced by a braided functor `F`
applies `F` to the underlying morphism of an endomorphism of the commutative group object `A`. For
an action `ρ : O →+* End A` of a ring `O`, this describes the induced action
`(F.mapCommGrp.mapEndRingHom A).comp ρ` on the image of `A`; for group schemes and `F` a base
change functor, it is the base change of the action. -/
theorem mapEndRingHom_mapCommGrp_apply_asHom_hom_hom_hom (A : CommGrp C) (f : End A) :
    (F.mapCommGrp.mapEndRingHom A f).asHom.hom.hom.hom = F.map f.asHom.hom.hom.hom := by
  rw [mapEndRingHom_apply_asHom, mapCommGrp_map_hom_hom_hom]

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open scoped Obj

universe v u v₁ u₁

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {L : D ⥤ C} {F : C ⥤ D} [F.Braided]

/-- **Points of the image of a group object under a right adjoint.** For `L ⊣ F` with `F` braided,
transposition identifies the group of points of `G` over `L T` with that of `F G` over `T`. For
base change of group schemes along `T' ⟶ S`, this identifies the points over a `T'`-scheme of the
base change of `G` with its points as an `S`-scheme. -/
noncomputable def pointsAddEquiv (adj : L ⊣ F) (T : D) (G : CommGrp C) :
    Additive (L.obj T ⟶ G.X) ≃+ Additive (T ⟶ (F.mapCommGrp.obj G).X) :=
  -- The carrier of `F.mapCommGrp.obj G` is `F.obj G.X`, with the group law transported by `F`.
  (adj.homMulEquivOfMonObj T G.X).toAdditive

/-- The points equivalence is transposition along the adjunction. -/
@[simp]
theorem toMul_pointsAddEquiv_apply (adj : L ⊣ F) {T : D} {G : CommGrp C}
    (x : Additive (L.obj T ⟶ G.X)) :
    (adj.pointsAddEquiv T G x).toMul = adj.homEquiv T G.X x.toMul :=
  adj.homMulEquivOfMonObj_apply x.toMul

/-- The inverse of the points equivalence is transposition along the adjunction. -/
@[simp]
theorem toMul_pointsAddEquiv_symm_apply (adj : L ⊣ F) {T : D} {G : CommGrp C}
    (x : Additive (T ⟶ (F.mapCommGrp.obj G).X)) :
    ((adj.pointsAddEquiv T G).symm x).toMul = (adj.homEquiv T G.X).symm x.toMul :=
  adj.homMulEquivOfMonObj_symm_apply x.toMul

/-- **Transposition of points is linear.** An endomorphism of `G` acts on the points of `G` over
`L T` as its image under `F` acts on the points of `F G` over `T`. Applied to the values `ρ a` of
an action, this says that `pointsAddEquiv` is linear for `ρ` and the induced action
`(F.mapCommGrp.mapEndRingHom G).comp ρ`. -/
@[simp]
theorem pointsAddEquiv_smul (adj : L ⊣ F) {T : D} {G : CommGrp C} (e : End G)
    (x : Additive (L.obj T ⟶ G.X)) :
    adj.pointsAddEquiv T G (e • x) =
      F.mapCommGrp.mapEndRingHom G e • adj.pointsAddEquiv T G x :=
  Additive.toMul.injective <| by
    simp only [toMul_pointsAddEquiv_apply, CommGrp.toMul_end_smul,
      Functor.mapEndRingHom_mapCommGrp_apply_asHom_hom_hom_hom]
    exact adj.homEquiv_naturality_right x.toMul e.asHom.hom.hom.hom

/-- Inverse transposition carries the induced action back to the original action. -/
@[simp]
theorem pointsAddEquiv_symm_smul (adj : L ⊣ F) {T : D} {G : CommGrp C} (e : End G)
    (x : Additive (T ⟶ (F.mapCommGrp.obj G).X)) :
    (adj.pointsAddEquiv T G).symm (F.mapCommGrp.mapEndRingHom G e • x) =
      e • (adj.pointsAddEquiv T G).symm x := by
  rw [AddEquiv.symm_apply_eq, pointsAddEquiv_smul, AddEquiv.apply_symm_apply]

end CategoryTheory.Adjunction
