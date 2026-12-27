/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Smooth.Basic
public import Mathlib.Topology.Algebra.MulAction

/-!
# Continuous descent on a point

For a topological group `G`, `Action.PointDescent G` consists of discrete sets with a
homeomorphism over `G` satisfying the multiplication cocycle. The identity law follows
from injectivity of the homeomorphism. The inverse of the transition at `g` acts by `g⁻¹`.

* `Action.PointDescent.equivalence` identifies this category with `Action.SmoothSet G`
  over sets by `Action.PointDescent.equivalenceForget`.
* `Action.PointDescent.jointlySurjective_iff` compares jointly surjective families.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §V.1,
  for the classifying stack and smooth representations. Here we treat the set-valued
  transition on the point, before introducing coefficients.
-/

public section

-- The object and map projections of the functors compute on the original sets and functions.

open CategoryTheory

universe u

namespace Action

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A discrete set with a transition over the group satisfying the left cocycle law. -/
structure PointDescent where
  /-- The underlying set, with the discrete topology in the transition. -/
  S : Type u
  /-- The homeomorphism over the group. -/
  transition : letI : TopologicalSpace S := ⊥; G × S ≃ₜ G × S
  fst_eq (g : G) (s : S) : (transition (g, s)).1 = g
  cocycle (g h : G) (s : S) :
    (transition (g * h, s)).2 = (transition (g, (transition (h, s)).2)).2

namespace PointDescent

variable {G}

/-- The second coordinate of the transition. -/
@[expose] def d (X : PointDescent G) (g : G) (s : X.S) : X.S := (X.transition (g, s)).2

/-- The transition keeps the group coordinate. -/
@[simp] theorem transition_apply (X : PointDescent G) (g : G) (s : X.S) :
    X.transition (g, s) = (g, X.d g s) :=
  Prod.ext (X.fst_eq g s) rfl

/-- Multiplication acts by composition in left action order. -/
@[simp] theorem d_mul (X : PointDescent G) (g h : G) (s : X.S) :
    X.d (g * h) s = X.d g (X.d h s) :=
  X.cocycle g h s

/-- The identity acts trivially. -/
@[simp] theorem d_one (X : PointDescent G) (s : X.S) : X.d 1 s = s := by
  let _ : TopologicalSpace X.S := ⊥
  have h : X.transition (1, X.d 1 s) = X.transition (1, s) := by
    rw [transition_apply, transition_apply, ← d_mul, one_mul]
  exact congrArg Prod.snd (X.transition.injective h)

/-- A map of sets commuting with the transitions. -/
structure Hom (X Y : PointDescent G) where
  /-- The underlying function. -/
  toFun : X.S → Y.S
  comm (g : G) (s : X.S) : toFun (X.d g s) = Y.d g (toFun s)

/-- The category of transition data with composition of the underlying functions. -/
instance : Category (PointDescent G) where
  Hom := Hom
  id X := ⟨id, fun _ _ ↦ rfl⟩
  comp f h := ⟨h.toFun ∘ f.toFun, fun g s ↦ by
    rw [Function.comp_apply, f.comm, h.comm, Function.comp_apply]⟩

/-- A map of descent data is determined by its values. -/
@[ext] theorem hom_ext {X Y : PointDescent G} {f h : X ⟶ Y}
    (e : ∀ s, f.toFun s = h.toFun s) : f = h := by
  cases f
  cases h
  congr
  exact funext e

variable (G)

/-- Forget the transition. -/
@[expose] def forgetToType : PointDescent G ⥤ Type u where
  obj X := X.S
  map f := TypeCat.ofHom f.toFun

variable {G}
variable [IsTopologicalGroup G]

/-- The action defined by the second coordinate. -/
@[expose, instance_reducible] def mulAction (X : PointDescent G) : MulAction G X.S where
  smul := X.d
  one_smul := X.d_one
  mul_smul := X.d_mul

/-- The smooth set obtained from the transition. -/
@[expose] def toSmoothSet (X : PointDescent G) : SmoothSet G := by
  letI := X.mulAction
  letI : TopologicalSpace X.S := ⊥
  letI : DiscreteTopology X.S := ⟨rfl⟩
  refine ⟨Action.ofMulAction G X.S, (isSmooth_iff _).2 ?_⟩
  exact (continuousSMul_iff_stabilizer_isOpen (M := G) (X := X.S)).mp
    ⟨continuous_snd.comp X.transition.continuous⟩

/-- The transition of a smooth set and its inverse. -/
@[expose] def ofSmoothSet (X : SmoothSet G) : PointDescent G := by
  letI : TopologicalSpace X.obj.V := ⊥
  letI : DiscreteTopology X.obj.V := ⟨rfl⟩
  letI : ContinuousSMul G X.obj.V :=
    continuousSMul_iff_stabilizer_isOpen.mpr ((isSmooth_iff X.obj).mp X.property)
  exact {
    S := X.obj.V
    transition := {
      toFun := fun p ↦ (p.1, p.1 • p.2)
      invFun := fun p ↦ (p.1, p.1⁻¹ • p.2)
      left_inv := fun p ↦ Prod.ext rfl (inv_smul_smul p.1 p.2)
      right_inv := fun p ↦ Prod.ext rfl (smul_inv_smul p.1 p.2)
      continuous_toFun := continuous_fst.prodMk (continuous_fst.smul continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd) }
    fst_eq := fun _ _ ↦ rfl
    cocycle := mul_smul }

/-- The transition of a smooth set acts by the given group action. -/
@[simp] theorem ofSmoothSet_d (X : SmoothSet G) (g : G) (s : X.obj.V) :
    (ofSmoothSet X).d g s = g • s := (rfl)

variable (G)

/-- Apply the action construction to objects and retain each underlying function. -/
@[expose] def toSmooth : PointDescent G ⥤ SmoothSet G where
  obj := toSmoothSet
  map f := ⟨⟨TypeCat.ofHom f.toFun, fun g ↦ ConcreteCategory.hom_ext _ _ (f.comm g)⟩⟩
  map_id X := by
    ext s
    exact rfl
  map_comp f h := by
    ext s
    exact rfl

/-- Apply the transition construction to objects and retain each underlying function. -/
@[expose] def fromSmooth : SmoothSet G ⥤ PointDescent G where
  obj := ofSmoothSet
  map f := ⟨f.hom.toMulActionHom, fun g s ↦ f.hom.toMulActionHom.map_smul' g s⟩
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

/-- Continuous descent data on a point and smooth sets are equivalent by the identity
on underlying sets and functions. -/
@[expose] def equivalence : PointDescent G ≌ SmoothSet G where
  functor := toSmooth G
  inverse := fromSmooth G
  unitIso := NatIso.ofComponents (fun X ↦ {
    hom := ⟨id, fun _ _ ↦ rfl⟩
    inv := ⟨id, fun _ _ ↦ rfl⟩
    hom_inv_id := hom_ext fun _ ↦ rfl
    inv_hom_id := hom_ext fun _ ↦ rfl }) (fun _ ↦ hom_ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun X ↦ {
    hom := ⟨⟨TypeCat.ofHom id, fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩
    inv := ⟨⟨TypeCat.ofHom id, fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩
    hom_inv_id := by
      ext s
      exact rfl
    inv_hom_id := by
      ext s
      exact rfl }) (fun _ ↦ by
    ext s
    exact rfl)
  functor_unitIso_comp _ := by
    ext s
    exact rfl

/-- The equivalence commutes with the underlying set functors. -/
def equivalenceForget :
    (equivalence G).functor ⋙ SmoothSet.forgetToType G ≅ forgetToType G :=
  NatIso.ofComponents (fun _ ↦ {
    hom := TypeCat.ofHom id
    inv := TypeCat.ofHom id
    hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

variable {G}

omit [IsTopologicalGroup G] in
/-- The forgetful functor retains the underlying function. -/
@[simp] theorem forgetToType_map_apply {X Y : PointDescent G} (f : X ⟶ Y) (s : X.S) :
    (forgetToType G).map f s = f.toFun s := (rfl)

/-- The action of the smooth set associated to a transition. -/
@[simp] theorem toSmoothSet_smul (X : PointDescent G) (g : G) (s : X.S) :
    X.toSmoothSet.obj.ρ g s = X.d g s := (rfl)

omit [IsTopologicalGroup G] in
/-- The inverse transition acts by the inverse group element. -/
@[simp] theorem transition_symm_apply (X : PointDescent G) (g : G) (s : X.S) :
    (letI : TopologicalSpace X.S := ⊥; X.transition.symm (g, s)) = (g, X.d g⁻¹ s) := by
  let _ : TopologicalSpace X.S := ⊥
  apply X.transition.symm_apply_eq.mpr
  rw [transition_apply, ← d_mul, mul_inv_cancel, d_one]

omit [IsTopologicalGroup G] in
/-- The identity map acts trivially on the underlying set. -/
@[simp] theorem id_apply (X : PointDescent G) (s : X.S) :
    (𝟙 X : X ⟶ X).toFun s = s := (rfl)

omit [IsTopologicalGroup G] in
/-- Composition acts by composition on the underlying sets. -/
@[simp] theorem comp_apply {X Y Z : PointDescent G} (f : X ⟶ Y) (h : Y ⟶ Z) (s : X.S) :
    (f ≫ h).toFun s = h.toFun (f.toFun s) := (rfl)

/-- The forward functor retains the underlying map. -/
@[simp] theorem toSmooth_map_apply {X Y : PointDescent G} (f : X ⟶ Y) (s : X.S) :
    ((toSmooth G).map f).hom.hom s = f.toFun s := (rfl)

/-- The inverse functor retains the underlying map. -/
@[simp] theorem fromSmooth_map_apply {X Y : SmoothSet G} (f : X ⟶ Y) (s : X.obj.V) :
    ((fromSmooth G).map f).toFun s = f.hom.toMulActionHom s := (rfl)

/-- The unit of the equivalence acts by the identity on the underlying set. -/
@[simp] theorem equivalence_unitIso_hom_apply (X : PointDescent G) (s : X.S) :
    ((equivalence G).unitIso.hom.app X).toFun s = s := (rfl)

/-- The inverse unit acts by the identity on the underlying set. -/
@[simp] theorem equivalence_unitIso_inv_apply (X : PointDescent G) (s : X.S) :
    ((equivalence G).unitIso.inv.app X).toFun s = s := (rfl)

-- The counit formulas are explicit rewrites because `simp` first normalizes the source
-- and target of the component via `Functor.comp_obj` and `Functor.id_obj`.
/-- The counit acts by the identity on the underlying set. -/
theorem equivalence_counitIso_hom_apply (X : SmoothSet G) (s : X.obj.V) :
    ((equivalence G).counitIso.hom.app X).hom.hom s = s := (rfl)

/-- The inverse counit acts by the identity on the underlying set. -/
theorem equivalence_counitIso_inv_apply (X : SmoothSet G) (s : X.obj.V) :
    ((equivalence G).counitIso.inv.app X).hom.hom s = s := (rfl)

/-- A family covers the underlying set precisely when its image does. -/
theorem jointlySurjective_iff {ι : Type*} {X : PointDescent G} {Y : ι → PointDescent G}
    (f : ∀ i, Y i ⟶ X) :
    (∀ x : X.S, ∃ i s, (f i).toFun s = x) ↔
      ∀ x : ((equivalence G).functor.obj X).obj.V,
        ∃ i s, ((equivalence G).functor.map (f i)).hom.hom s = x :=
  Iff.rfl

end PointDescent
end Action
