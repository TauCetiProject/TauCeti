/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact

import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-!
# The vertex group of Quillen's Q-construction

In the groupoid obtained from `Q(E)` by inverting all its arrows, the vertex group at
zero is the exact Grothendieck group. The positive loop of an object goes out along the
inflation from zero and back along the inverse of the Q-arrow for the deflation to zero.

We use the presentation argument of Weibel, *The K-book*, IV, Proposition 6.2,
with the reversed deflations to zero as the paths to the vertices. In this choice of
paths, the class assigned to a Q-span `X ↞ M ↣ Y` is `[Y] − [M]`.
The bicartesian-square relation follows from invariance of the cokernel under pushout.

The groupoid and its vertex-group operation are Mathlib's `FreeGroupoid` and
`Groupoid.vertexGroup`.
-/

public section

namespace TauCeti.ExactStructure.QConstruction

open _root_.CategoryTheory Limits ZeroObject Multiplicative

universe v v' u u' w w'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

section ToExactK0

variable [EssentiallySmall.{w} C]

private theorem sub_eq_sub_of_isPushout {W X Y Z : C} {p : W ⟶ X} {j : W ⟶ Y}
    {i : X ⟶ Z} {q : Y ⟶ Z} (hj : E.IsInflation j) (sq : IsPushout j p q i) :
    (ExactK0.of Z : ExactK0 E) - ExactK0.of X = ExactK0.of Y - ExactK0.of W := by
  obtain ⟨T, r, hr, h⟩ := (E.isInflation_iff j).1 hj
  let S := ShortComplex.mk j r hr
  have h₁ := ExactK0.of_conflation (S := S) h
  have h₂ := ExactK0.of_conflation (E.conflation_cobaseChange (S := S) h sq)
  simp only [cobaseChange_X₁, cobaseChange_X₂, cobaseChange_X₃] at h₂
  exact (sub_eq_of_eq_add' h₂).trans (sub_eq_of_eq_add' h₁).symm

/-- The class functor on `Q(E)` obtained by choosing the reversed deflations to zero as paths
from the base vertex. It sends a span `X ↞ M ↣ Y` to the class of its inflation's cokernel. -/
noncomputable def toExactK0 : E.QConstruction ⥤ SingleObj (Multiplicative (ExactK0 E)) :=
  lift
    { obj := fun _ ↦ SingleObj.star _
      mapInflation := fun {X Y} _ _ ↦ ofAdd (ExactK0.of Y - ExactK0.of X)
      mapDeflation := fun _ _ ↦ 1
      mapInflation_id := fun _ ↦ by
        rw [sub_self, ofAdd_zero]
        rfl
      mapInflation_comp := fun _ _ _ _ ↦ by
        rw [SingleObj.comp_as_mul, ← ofAdd_add]
        congr 1
        abel
      mapDeflation_id := fun _ ↦ rfl
      mapDeflation_comp := fun _ _ _ _ ↦ (one_mul (1 : Multiplicative (ExactK0 E))).symm
      mapInflation_comp_mapDeflation := fun _ hj _ _ sq ↦ by
        rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul]
        have h := congrArg ofAdd (sub_eq_sub_of_isPushout E hj sq.toIsPushout.flip)
        exact (one_mul _).trans (h.trans (mul_one _).symm) }

/-- The class functor sends an inflation to the difference of its endpoint classes. -/
@[simp]
theorem toExactK0_map_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (toExactK0 E).map (ofInflation i hi) = ofAdd (ExactK0.of Y - ExactK0.of X) :=
  lift_map_ofInflation _ _ _

/-- The class functor sends reversed deflations to the identity. -/
@[simp]
theorem toExactK0_map_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    (toExactK0 E).map (ofDeflation p hp) = (1 : Multiplicative (ExactK0 E)) :=
  lift_map_ofDeflation _ _ _

/-- The class of a Q-span is the difference between the classes of the target and the
middle object. -/
@[simp]
theorem toExactK0_map_homMk {X Y M : C} (p : M ⟶ X) (hp : E.IsDeflation p) (i : M ⟶ Y)
    (hi : E.IsInflation i) :
    (toExactK0 E).map (homMk p hp i hi) = ofAdd (ExactK0.of Y - ExactK0.of M) := by
  rw [← ofDeflation_comp_ofInflation, Functor.map_comp, toExactK0_map_ofDeflation,
    toExactK0_map_ofInflation, SingleObj.comp_as_mul]
  exact mul_one (ofAdd ((ExactK0.of Y : ExactK0 E) - ExactK0.of M))

/-- The class functor sends every Q-object to the unique object of the target. -/
@[simp]
theorem toExactK0_obj (X : E.QConstruction) :
    (toExactK0 E).obj X = SingleObj.star (Multiplicative (ExactK0 E)) := by
  induction X using obj_induction E
  exact lift_obj_mk _ _

/-- Applying an exact functor to a Q-span commutes with its class in the Grothendieck group. -/
theorem map_comp_toExactK0 {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] [EssentiallySmall.{w'} D] {E' : ExactStructure D}
    {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F) :
    map hF ⋙ toExactK0 E' =
      toExactK0 E ⋙ SingleObj.mapHom _ _ (ExactK0.map F hF).toMultiplicative := by
  refine functor_ext (fun _ ↦ ?_) ?_ ?_
  · rfl
  · intro X Y i hi
    simp only [Functor.comp_map, map_map_ofInflation, toExactK0_map_ofInflation,
      eqToHom_refl, Category.id_comp, Category.comp_id, SingleObj.mapHom_apply_map,
      AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd, map_sub, ExactK0.map_of]
    exact toExactK0_map_ofInflation E' (F.map i) (hF.map_isInflation hi)
  · intro X Y p hp
    simp only [Functor.comp_map, map_map_ofDeflation, toExactK0_map_ofDeflation,
      eqToHom_refl, Category.id_comp, Category.comp_id, SingleObj.mapHom_apply_map, map_one]
    exact toExactK0_map_ofDeflation E' (F.map p) (hF.map_isDeflation hp)

end ToExactK0

private noncomputable def zeroDeflation (X : C) : mk E 0 ⟶ mk E X :=
  ofDeflation (0 : X ⟶ 0) (E.isDeflation_zero X)

private noncomputable def zeroInflation (X : C) : mk E 0 ⟶ mk E X :=
  ofInflation (0 : 0 ⟶ X) (E.isInflation_zero X)

private theorem zeroDeflation_comp_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    zeroDeflation E Y ≫ ofDeflation p hp = zeroDeflation E X := by
  simpa [zeroDeflation] using (ofDeflation_comp hp (E.isDeflation_zero Y)).symm

private theorem zeroInflation_comp_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    zeroInflation E X ≫ ofInflation i hi = zeroInflation E Y := by
  simpa [zeroInflation] using (ofInflation_comp (E.isInflation_zero X) hi).symm

private theorem zeroInflation_comp_ofDeflation {S : ShortComplex C} (h : E.Conflation S) :
    zeroInflation E S.X₃ ≫ ofDeflation S.g (E.isDeflation_g h) =
      zeroDeflation E S.X₁ ≫ ofInflation S.f (E.isInflation_f h) := by
  let : HasKernel S.g := ⟨⟨_, (E.isKernelCokernelPair S h).fIsKernel⟩⟩
  let e : kernel S.g ≅ S.X₁ :=
    limit.isoLimitCone ⟨_, (E.isKernelCokernelPair S h).fIsKernel⟩
  have sq : IsPullback (0 : S.X₁ ⟶ 0) S.f (0 : 0 ⟶ S.X₃) S.g :=
    ((IsPullback.kernel_ι S.g).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa [e] using (limit.isoLimitCone_hom_π ⟨_, (E.isKernelCokernelPair S h).fIsKernel⟩
        WalkingParallelPair.zero).symm)
      (by simp) (by simp) (by simp)).flip
  exact ofInflation_comp_ofDeflation (E.isInflation_zero _) (E.isDeflation_g h) sq

/-- The positive loop of `X` in the groupoid completion of `Q(E)`. It follows the
inflation from zero and returns along the inverse of the Q-arrow attached to `X ⟶ 0`. -/
noncomputable def objectLoop (X : C) :
    FreeGroupoid.mk (mk E 0) ⟶ FreeGroupoid.mk (mk E 0) :=
  FreeGroupoid.homMk (zeroInflation E X) ≫ inv (FreeGroupoid.homMk (zeroDeflation E X))

/-- The positive object loop is the composite of the zero-subobject arrow and the inverse
of the whole-subobject arrow. -/
theorem objectLoop_eq_comp_inv (X : C) :
    objectLoop E X =
      FreeGroupoid.homMk (ofInflation (0 : 0 ⟶ X) (E.isInflation_zero X)) ≫
        inv (FreeGroupoid.homMk (ofDeflation (0 : X ⟶ 0) (E.isDeflation_zero X))) :=
  (rfl)

/-- The positive loop of the zero object is the identity. -/
@[simp]
theorem objectLoop_zero : objectLoop E (0 : C) = 1 := by
  have h : zeroInflation E (0 : C) = zeroDeflation E (0 : C) :=
    (ofInflation_zero_eq_ofDeflation_zero_iff (0 : C)).2 (isZero_zero C)
  rw [objectLoop, h, IsIso.hom_inv_id, Groupoid.vertexGroup_one]

private theorem normalized_inflation_of_conflation {S : ShortComplex C} (h : E.Conflation S) :
    FreeGroupoid.homMk (zeroDeflation E S.X₁) ≫
      FreeGroupoid.homMk (ofInflation S.f (E.isInflation_f h)) ≫
      inv (FreeGroupoid.homMk (zeroDeflation E S.X₂)) = objectLoop E S.X₃ := by
  rw [← Category.assoc, ← Functor.map_comp, ← zeroInflation_comp_ofDeflation E h,
    Functor.map_comp, Category.assoc, objectLoop]
  congr 1
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← Category.assoc, ← Functor.map_comp, zeroDeflation_comp_ofDeflation, IsIso.hom_inv_id]

/-- Conflations give the product relation among the positive loops of their three terms. -/
theorem objectLoop_mul_of_conflation {S : ShortComplex C} (h : E.Conflation S) :
    objectLoop E S.X₁ * objectLoop E S.X₃ = objectLoop E S.X₂ := by
  rw [Groupoid.vertexGroup_mul, ← normalized_inflation_of_conflation E h, objectLoop, objectLoop]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Functor.map_comp, zeroInflation_comp_ofInflation]

private abbrev VertexGroup := FreeGroupoid.mk (mk E 0) ⟶ FreeGroupoid.mk (mk E 0)

private noncomputable def anchor (X : FreeGroupoid E.QConstruction) :
    FreeGroupoid.mk (mk E 0) ⟶ X :=
  FreeGroupoid.homMk (zeroDeflation E X.as.as.obj) ≫
    eqToHom ((congrArg FreeGroupoid.mk (mk_obj E X.as.as)).trans (FreeGroupoid.eq_mk X).symm)

@[simp]
private theorem anchor_mk (X : C) :
    anchor E (FreeGroupoid.mk (mk E X)) = FreeGroupoid.homMk (zeroDeflation E X) := by
  exact Category.comp_id _

private theorem anchor_zero : anchor E (FreeGroupoid.mk (mk E 0)) = 𝟙 _ := by
  have h : (0 : (0 : C) ⟶ (0 : C)) = 𝟙 _ := (isZero_zero C).eq_of_src _ _
  simp only [anchor_mk, zeroDeflation, h, ofDeflation_id, FreeGroupoid.homMk]
  exact (FreeGroupoid.of E.QConstruction).map_id _

private noncomputable def basedHom {X Y : FreeGroupoid E.QConstruction}
    (f : X ⟶ Y) : VertexGroup E :=
  anchor E X ≫ f ≫ inv (anchor E Y)

private theorem basedHom_comp {X Y Z : FreeGroupoid E.QConstruction} (f : X ⟶ Y) (g : Y ⟶ Z) :
    basedHom E (f ≫ g) = basedHom E f * basedHom E g := by
  simp [basedHom, Groupoid.vertexGroup_mul, Category.assoc]

private theorem basedHom_inv {X Y : FreeGroupoid E.QConstruction} (f : X ⟶ Y) :
    basedHom E (inv f) = (basedHom E f)⁻¹ := by
  simp [basedHom, Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]

private theorem basedHom_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    basedHom E (FreeGroupoid.homMk (ofDeflation p hp)) = 1 := by
  simp only [basedHom, anchor_mk, Groupoid.vertexGroup_one]
  rw [← Category.assoc, ← Functor.map_comp, zeroDeflation_comp_ofDeflation, IsIso.hom_inv_id]

private theorem basedHom_mem_closure_range_objectLoop {X Y : FreeGroupoid E.QConstruction}
    (f : X ⟶ Y) : basedHom E f ∈ Subgroup.closure (Set.range (objectLoop E)) := by
  -- Closing Q-arrows at the base vertex turns composition into multiplication of loops.
  induction f using FreeGroupoid.hom_rec with
  | homMk f =>
    rename_i X Y
    induction X using obj_induction E
    induction Y using obj_induction E
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
    obtain ⟨Z, q, hzero, h⟩ := (E.isInflation_iff i).1 hi
    simp only [← ofDeflation_comp_ofInflation, FreeGroupoid.homMk, Functor.map_comp]
    rw [basedHom_comp, basedHom_ofDeflation, one_mul]
    simp only [basedHom, anchor_mk]
    exact (normalized_inflation_of_conflation E
      (S := ShortComplex.mk i q hzero) h).symm ▸ Subgroup.subset_closure ⟨Z, rfl⟩
  | inv f hf =>
    rw [basedHom_inv]
    exact Subgroup.inv_mem _ hf
  | comp f g hf hg =>
    rw [basedHom_comp]
    exact Subgroup.mul_mem _ hf hg

private theorem closure_range_objectLoop : Subgroup.closure (Set.range (objectLoop E)) = ⊤ := by
  apply top_unique
  intro f _
  simpa only [basedHom, anchor_zero, IsIso.inv_id, Category.comp_id, Category.id_comp] using
    basedHom_mem_closure_range_objectLoop E f

private theorem commute_objectLoop (X Y : C) : Commute (objectLoop E X) (objectLoop E Y) := by
  have h₁ := objectLoop_mul_of_conflation E (E.conflation_biprodShortComplex X Y)
  have h₂ := objectLoop_mul_of_conflation E
    (E.conflation_of_splitting
      (S := ShortComplex.mk (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst (by simp))
      { r := biprod.snd, s := biprod.inl })
  exact h₁.trans h₂.symm

/-- The vertex group of the groupoid completion of `Q(E)` at zero is commutative. -/
instance : IsMulCommutative (FreeGroupoid.mk (mk E 0) ⟶ FreeGroupoid.mk (mk E 0)) := by
  have h : IsMulCommutative (Subgroup.closure (Set.range (objectLoop E))) :=
    Subgroup.isMulCommutative_closure (by
      rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ _
      exact commute_objectLoop E X Y)
  rw [closure_range_objectLoop] at h
  have := h
  exact (Subgroup.topEquiv (G := VertexGroup E)).surjective.isMulCommutative

section Comparison

variable [EssentiallySmall.{w} C]

open scoped IsMulCommutative in
private noncomputable def exactK0ToVertexGroup : Multiplicative (ExactK0 E) →* VertexGroup E :=
  (ExactK0.lift (G := Additive (VertexGroup E))
    { obj := fun X ↦ Additive.ofMul (objectLoop E X)
      map_conflation := fun _ h ↦
        congrArg Additive.ofMul (objectLoop_mul_of_conflation E h).symm }).toMultiplicativeLeft

open scoped IsMulCommutative in
@[simp]
private theorem exactK0ToVertexGroup_of (X : C) :
    exactK0ToVertexGroup E (ofAdd (ExactK0.of X)) = objectLoop E X :=
  ExactK0.lift_of (G := Additive (VertexGroup E)) _ X

private noncomputable def vertexGroupToExactK0 :
    VertexGroup E →* Multiplicative (ExactK0 E) where
  toFun := (FreeGroupoid.lift (toExactK0 E)).map
  map_one' := (FreeGroupoid.lift (toExactK0 E)).map_id _
  map_mul' f g := by
    rw [Groupoid.vertexGroup_mul, Functor.map_comp, SingleObj.comp_as_mul, mul_comm]

@[simp]
private theorem vertexGroupToExactK0_objectLoop (X : C) :
    vertexGroupToExactK0 E (objectLoop E X) = ofAdd (ExactK0.of X) := by
  simp only [vertexGroupToExactK0, MonoidHom.coe_mk, OneHom.coe_mk, objectLoop, Functor.map_comp,
    Functor.map_inv, FreeGroupoid.lift_map_homMk, zeroInflation, zeroDeflation,
    toExactK0_map_ofInflation, toExactK0_map_ofDeflation, SingleObj.comp_as_mul,
    SingleObj.inv_as_inv, ExactK0.of_zero, sub_zero]
  exact ((inv_one (G := Multiplicative (ExactK0 E))).symm ▸ one_mul _)

/-- The vertex group at zero in the free groupoid on `Q(E)` is the exact Grothendieck group.
The equivalence sends the positive object loop to its Grothendieck class. -/
noncomputable def vertexGroupEquivExactK0 :
    (FreeGroupoid.mk (mk E 0) ⟶ FreeGroupoid.mk (mk E 0)) ≃* Multiplicative (ExactK0 E) where
  __ := vertexGroupToExactK0 E
  invFun := exactK0ToVertexGroup E
  left_inv f := by
    have h : (exactK0ToVertexGroup E).comp (vertexGroupToExactK0 E) = MonoidHom.id _ := by
      apply MonoidHom.eq_of_eqOn_dense (closure_range_objectLoop E)
      rintro _ ⟨X, rfl⟩
      simp
    exact DFunLike.congr_fun h f
  right_inv x := by
    have h : (vertexGroupToExactK0 E).comp (exactK0ToVertexGroup E) = MonoidHom.id _ := by
      apply MonoidHom.toAdditiveRight.injective
      apply ExactK0.hom_ext
      intro X
      simp only [MonoidHom.coe_toAdditiveRight, Function.comp_apply, MonoidHom.comp_apply,
        exactK0ToVertexGroup_of, vertexGroupToExactK0_objectLoop, MonoidHom.id_apply]
    exact DFunLike.congr_fun h x

/-- The positive object loop corresponds to the class of its object. -/
@[simp]
theorem vertexGroupEquivExactK0_objectLoop (X : C) :
    vertexGroupEquivExactK0 E (objectLoop E X) = ofAdd (ExactK0.of X) :=
  vertexGroupToExactK0_objectLoop E X

/-- The inverse comparison takes an object class to its positive loop. -/
@[simp]
theorem vertexGroupEquivExactK0_symm_of (X : C) :
    (vertexGroupEquivExactK0 E).symm (ofAdd (ExactK0.of X)) = objectLoop E X :=
  (MulEquiv.symm_apply_eq _).2 (vertexGroupEquivExactK0_objectLoop E X).symm

/-- The comparison is induced by extending the class functor to the free groupoid. -/
theorem vertexGroupEquivExactK0_apply
    (f : FreeGroupoid.mk (mk E 0) ⟶ FreeGroupoid.mk (mk E 0)) :
    vertexGroupEquivExactK0 E f = (FreeGroupoid.lift (toExactK0 E)).map f :=
  (rfl)

end Comparison

end TauCeti.ExactStructure.QConstruction
