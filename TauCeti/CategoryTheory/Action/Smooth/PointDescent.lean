/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Smooth.Site
public import TauCeti.Topology.Homeomorph.Prod
public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuous descent on a point

The self-overlap of the atlas `* → [*/G]` is `G`. A transition over this overlap with the
cocycle on `G × G` gives descent data for a set on the point. This file does not identify
these descent data with sheaves on the étale site of `[*/G]`.

For a topological group `G`, `Action.PointDescentData G` consists of discrete sets with a
homeomorphism over `G` satisfying the multiplication cocycle. The identity law follows
from injectivity of the homeomorphism. The inverse of the transition at `g` acts by `g⁻¹`.

* `Action.PointDescentData.equivalence` identifies this category with `Action.SmoothSet G`
  over sets by `Action.PointDescentData.equivalenceCompForgetIso`.
* `Action.PointDescentData.ofArrows_toSmooth_map_mem_jointlySurjectivePretopology_iff`
  identifies covering families of smooth sets by their underlying functions.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §V.1,
  for the classifying stack and smooth representations.
-/

public section

-- The object and map projections of the functors compute on the original sets and functions.

open CategoryTheory

universe u

namespace Action

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A discrete set with a transition over the group satisfying the left cocycle law. -/
structure PointDescentData where
  /-- The underlying set, with the discrete topology in the transition. -/
  S : Type u
  /-- The homeomorphism over the group. -/
  transition : letI : TopologicalSpace S := ⊥; G × S ≃ₜ G × S
  fst_eq (g : G) (s : S) : (transition (g, s)).1 = g
  cocycle (g h : G) (s : S) :
    (transition (g * h, s)).2 = (transition (g, (transition (h, s)).2)).2

namespace PointDescentData

variable {G}

/-- The second coordinate of the transition. -/
@[expose] def act (X : PointDescentData G) (g : G) (s : X.S) : X.S := (X.transition (g, s)).2

/-- The transition keeps the group coordinate. -/
@[simp] theorem transition_apply (X : PointDescentData G) (g : G) (s : X.S) :
    X.transition (g, s) = (g, X.act g s) :=
  Prod.ext (X.fst_eq g s) rfl

/-- Multiplication acts by composition in left action order. -/
@[simp] theorem act_mul (X : PointDescentData G) (g h : G) (s : X.S) :
    X.act (g * h) s = X.act g (X.act h s) :=
  X.cocycle g h s

/-- The identity acts trivially. -/
@[simp] theorem act_one (X : PointDescentData G) (s : X.S) : X.act 1 s = s := by
  let _ : TopologicalSpace X.S := ⊥
  have h : X.transition (1, X.act 1 s) = X.transition (1, s) := by
    rw [transition_apply, transition_apply, ← act_mul, one_mul]
  exact congrArg Prod.snd (X.transition.injective h)

/-- The action defined by the second coordinate. -/
@[expose, instance_reducible] def mulAction (X : PointDescentData G) : MulAction G X.S where
  smul := X.act
  one_smul := X.act_one
  mul_smul := X.act_mul

attribute [local instance] mulAction

/-- Morphisms of descent data are equivariant maps for the transition actions. -/
instance : Category (PointDescentData G) where
  Hom X Y := MulActionHom (id : G → G) X.S Y.S
  id X := MulActionHom.id G (X := X.S)
  comp f h := MulActionHom.comp h f

/-- A morphism commutes with the action of each group element. -/
@[simp] theorem hom_comm_apply {X Y : PointDescentData G} (f : X ⟶ Y) (g : G) (s : X.S) :
    f.toFun (X.act g s) = Y.act g (f.toFun s) :=
  f.map_smul' g s

/-- A map of descent data is determined by its values. -/
@[ext] theorem hom_ext {X Y : PointDescentData G} {f h : X ⟶ Y}
    (e : ∀ s, f.toFun s = h.toFun s) : f = h :=
  MulActionHom.ext e

variable (G)

/-- Forget the transition. -/
@[expose] def forgetToType : PointDescentData G ⥤ Type u where
  obj X := X.S
  map f := TypeCat.ofHom f.toFun

variable {G}

/-- The smooth set obtained from the transition. -/
@[expose] def toSmoothSet (X : PointDescentData G) : SmoothSet G := by
  letI : TopologicalSpace X.S := ⊥
  letI : DiscreteTopology X.S := ⟨rfl⟩
  refine ⟨Action.ofMulAction G X.S, (isSmooth_iff _).2 ?_⟩
  let _ : ContinuousSMul G X.S :=
    ⟨continuous_snd.comp X.transition.continuous⟩
  exact stabilizer_isOpen (X := X.S) G

variable (G)

/-- The functor from descent data to smooth sets, the identity on underlying functions. -/
@[expose] def toSmooth : PointDescentData G ⥤ SmoothSet G where
  obj := toSmoothSet
  map {X Y} f := ObjectProperty.homMk
    (Action.Hom.ofMulActionHom (X := X.toSmoothSet.obj) (Y := Y.toSmoothSet.obj) f)
  map_id X := by
    ext s
    exact rfl
  map_comp f h := by
    ext s
    exact rfl

variable {G}

/-- The forgetful functor retains the underlying function. -/
@[simp] theorem forgetToType_map_apply {X Y : PointDescentData G} (f : X ⟶ Y) (s : X.S) :
    (forgetToType G).map f s = f.toFun s := (rfl)

/-- The action of the smooth set associated to a transition. -/
@[simp] theorem toSmoothSet_ρ_apply (X : PointDescentData G) (g : G) (s : X.S) :
    X.toSmoothSet.obj.ρ g s = X.act g s := (rfl)

/-- The inverse transition acts by the inverse group element. -/
@[simp] theorem transition_symm_apply (X : PointDescentData G) (g : G) (s : X.S) :
    (letI : TopologicalSpace X.S := ⊥; X.transition.symm (g, s)) = (g, X.act g⁻¹ s) := by
  let _ : TopologicalSpace X.S := ⊥
  apply X.transition.symm_apply_eq.mpr
  rw [transition_apply, ← act_mul, mul_inv_cancel, act_one]

/-- The identity map acts trivially on the underlying set. -/
@[simp] theorem id_apply (X : PointDescentData G) (s : X.S) :
    (𝟙 X : X ⟶ X).toFun s = s := (rfl)

/-- Composition acts by composition on the underlying sets. -/
@[simp] theorem comp_apply {X Y Z : PointDescentData G} (f : X ⟶ Y) (h : Y ⟶ Z) (s : X.S) :
    (f ≫ h).toFun s = h.toFun (f.toFun s) := (rfl)

/-- The forward functor retains the underlying map. -/
@[simp] theorem toSmooth_map_apply {X Y : PointDescentData G} (f : X ⟶ Y) (s : X.S) :
    ((toSmooth G).map f).hom.hom s = f.toFun s := (rfl)

/-- The induced scalar multiplication is the second coordinate of the transition. -/
@[simp] theorem mulAction_smul (X : PointDescentData G) (g : G) (s : X.S) :
    (letI := X.mulAction; g • s) = X.act g s := (rfl)

/-- Scalar multiplication on the associated smooth set is the transition action. -/
@[simp] theorem toSmoothSet_smul (X : PointDescentData G) (g : G) (s : X.toSmoothSet.obj.V) :
    g • s = X.act g s := (rfl)

/-- The forward functor sends the transition to the action of the smooth set. -/
@[simp] theorem toSmooth_obj_ρ_apply (X : PointDescentData G) (g : G) (s : X.S) :
    ((toSmooth G).obj X).obj.ρ g s = X.act g s := (rfl)

/-- A family of maps of descent data is jointly surjective on underlying sets exactly
when its image under the forward functor covers in the jointly surjective pretopology
of smooth sets. -/
theorem ofArrows_toSmooth_map_mem_jointlySurjectivePretopology_iff
    {ι : Type*} {X : PointDescentData G} {Y : ι → PointDescentData G} (f : ∀ i, Y i ⟶ X) :
    Presieve.ofArrows (fun i ↦ (toSmooth G).obj (Y i)) (fun i ↦ (toSmooth G).map (f i)) ∈
      SmoothSet.jointlySurjectivePretopology G ((toSmooth G).obj X) ↔
      ∀ x : X.S, ∃ i s, (f i).toFun s = x :=
  SmoothSet.ofArrows_mem_jointlySurjectivePretopology_iff
    (Y := fun i ↦ (toSmooth G).obj (Y i)) (f := fun i ↦ (toSmooth G).map (f i))

variable [IsTopologicalGroup G]

/-- The descent datum of a smooth set, with transition `(g, s) ↦ (g, g • s)`. -/
@[expose] def ofSmoothSet (X : SmoothSet G) : PointDescentData G := by
  letI : TopologicalSpace X.obj.V := ⊥
  letI : DiscreteTopology X.obj.V := ⟨rfl⟩
  letI : ContinuousSMul G X.obj.V :=
    continuousSMul_iff_stabilizer_isOpen.mpr ((isSmooth_iff X.obj).mp X.property)
  exact {
    S := X.obj.V
    -- The exposed shear makes the action in the unit and counit compute by reduction.
    transition := Homeomorph.prodShear (.refl G) (fun g ↦ MulAction.toPerm g)
      continuous_smul (continuous_fst.inv.smul continuous_snd)
    fst_eq := fun _ _ ↦ rfl
    cocycle := mul_smul }

/-- The transition of a smooth set acts by the given group action. -/
@[simp] theorem ofSmoothSet_act (X : SmoothSet G) (g : G) (s : X.obj.V) :
    (ofSmoothSet X).act g s = g • s := (rfl)

variable (G)

/-- The functor from smooth sets to descent data, the identity on underlying functions. -/
@[expose] def fromSmooth : SmoothSet G ⥤ PointDescentData G where
  obj := ofSmoothSet
  map f := f.hom.toMulActionHom
  map_id _ := by
    apply MulActionHom.ext
    intro s
    rfl
  map_comp _ _ := by
    apply MulActionHom.ext
    intro s
    rfl

/-- Continuous descent data on a point and smooth sets are equivalent by the identity
on underlying sets and functions. -/
@[expose] def equivalence : PointDescentData G ≌ SmoothSet G where
  functor := toSmooth G
  inverse := fromSmooth G
  unitIso := NatIso.ofComponents (fun X ↦
    let Y := (fromSmooth G).obj (toSmoothSet X)
    { hom := (@MulActionHom.id G X.S X.mulAction.toSMul :
        @MulActionHom G G id X.S X.mulAction.toSMul Y.S Y.mulAction.toSMul)
      inv := (@MulActionHom.id G Y.S Y.mulAction.toSMul :
        @MulActionHom G G id Y.S Y.mulAction.toSMul X.S X.mulAction.toSMul)
      hom_inv_id := by
        apply MulActionHom.ext
        intro s
        rfl
      inv_hom_id := by
        apply MulActionHom.ext
        intro s
        rfl }) (fun _ ↦ by
    apply MulActionHom.ext
    intro s
    rfl)
  counitIso := NatIso.ofComponents (fun _ ↦
    (isSmooth G).isoMk (Action.mkIso (Iso.refl _) fun _ ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)) (fun _ ↦ by
    ext s
    exact rfl)
  functor_unitIso_comp _ := by
    ext s
    exact rfl

/-- The equivalence commutes with the underlying set functors. -/
def equivalenceCompForgetIso :
    (equivalence G).functor ⋙ SmoothSet.forgetToType G ≅ forgetToType G :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

variable {G}

/-- The forward part of the equivalence constructs smooth sets. -/
@[simp] theorem equivalence_functor : (equivalence G).functor = toSmooth G := (rfl)

/-- The inverse part of the equivalence constructs descent data. -/
@[simp] theorem equivalence_inverse : (equivalence G).inverse = fromSmooth G := (rfl)

/-- Forgetting through the equivalence leaves each element unchanged. -/
theorem equivalenceCompForgetIso_hom_app_apply (X : PointDescentData G) (s : X.S) :
    (equivalenceCompForgetIso G).hom.app X s = s := (rfl)

/-- The inverse comparison also leaves each element unchanged. -/
theorem equivalenceCompForgetIso_inv_app_apply (X : PointDescentData G) (s : X.S) :
    (equivalenceCompForgetIso G).inv.app X s = s := (rfl)

/-- The inverse functor uses the action as the transition. -/
@[simp] theorem fromSmooth_obj_act (X : SmoothSet G) (g : G) (s : X.obj.V) :
    ((fromSmooth G).obj X).act g s = g • s := (rfl)

/-- The inverse functor retains the underlying map. -/
@[simp] theorem fromSmooth_map_apply {X Y : SmoothSet G} (f : X ⟶ Y) (s : X.obj.V) :
    ((fromSmooth G).map f).toFun s = f.hom.toMulActionHom s := (rfl)

/-- The unit of the equivalence acts by the identity on the underlying set. -/
@[simp] theorem equivalence_unitIso_hom_app_apply (X : PointDescentData G) (s : X.S) :
    ((equivalence G).unitIso.hom.app X).toFun s = s := (rfl)

/-- The inverse unit acts by the identity on the underlying set. -/
@[simp] theorem equivalence_unitIso_inv_app_apply (X : PointDescentData G) (s : X.S) :
    ((equivalence G).unitIso.inv.app X).toFun s = s := (rfl)

-- The counit formulas are explicit rewrites because `simp` first normalizes the source
-- and target of the component via `Functor.comp_obj` and `Functor.id_obj`.
/-- The counit acts by the identity on the underlying set. -/
theorem equivalence_counitIso_hom_app_apply (X : SmoothSet G) (s : X.obj.V) :
    ((equivalence G).counitIso.hom.app X).hom.hom s = s := (rfl)

/-- The inverse counit acts by the identity on the underlying set. -/
theorem equivalence_counitIso_inv_app_apply (X : SmoothSet G) (s : X.obj.V) :
    ((equivalence G).counitIso.inv.app X).hom.hom s = s := (rfl)

end PointDescentData
end Action
