/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.AdjunctionTriangles
public import TauCeti.CategoryTheory.Monoidal.Action.RegularModuleFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.RegularRightModuleFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The regular finite-dimensional-vector-space consumer

This file checks the pure bimodule-adjunction triangle comparisons on the native regular
`FGModuleCat k` bimodule.  The left functor dual is represented by the existing
`ModuleFunctor.unitValueEquivalence`: an object `V` is sent to `z ↦ z ⊗ V`.  The right functor
dual is its right-handed counterpart `z ↦ V ⊗ z`.

The declarations below deliberately use nonidentity morphisms.  Thus this is an ordinary-import
consumer of the map-level naturality proved in `AdjunctionTriangles`, rather than merely a type
checking example on objects.

Author: jcguu95@gmail.com; aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear

universe u

namespace AdjunctionTrianglesFGModuleCat

variable {k : Type u} [CommRing k]

/-- The native left-dual model `V ↦ (z ↦ z ⊗ V)` supplied by unit evaluation. -/
@[expose] def leftRegularFunctor (V : FGModuleCat.{u} k) :
    ModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k) :=
  (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).functor.obj V

/-- On the regular bimodule, the left-dual pure triangle is the associator lineator. -/
def leftRegularTriangleIso (V W z n : FGModuleCat.{u} k) :
    ((z ⊗ V) ⊗ (n ⊗ W)) ≅ (((z ⊗ V) ⊗ n) ⊗ W) :=
  leftTriangleRankOneIso (leftRegularFunctor V) (leftRegularFunctor W) z n

/-- A concrete nonidentity map `k → k²`, used to test a nonactor variable. -/
def scalarDiagonal : FGModuleCat.of k k ⟶ FGModuleCat.of k (Fin 2 → k) :=
  FGModuleCat.ofHom
    { toFun := fun x _ ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Naturality of the left triangle on the explicit nonidentity `k → k²` map. -/
theorem leftRegularTriangle_naturality_scalarDiagonal (V W n : FGModuleCat.{u} k) :
    ((leftRegularFunctor V).toFunctor.map scalarDiagonal ▷
          (leftRegularFunctor W).toFunctor.obj n) ≫
        (leftRegularTriangleIso V W (FGModuleCat.of k (Fin 2 → k)) n).hom =
      (leftRegularTriangleIso V W (FGModuleCat.of k k) n).hom ≫
        (leftRegularFunctor W).toFunctor.map
          ((leftRegularFunctor V).toFunctor.map scalarDiagonal ⊵ₗ n) :=
  leftTriangleRankOneIso_naturality_evaluated
    (leftRegularFunctor V) (leftRegularFunctor W) scalarDiagonal n

/-- The same concrete map used directly in the actor variable of the left lineator. -/
theorem leftRegularTriangle_naturality_actor_scalarDiagonal (W n : FGModuleCat.{u} k) :
    (scalarDiagonal ▷ (leftRegularFunctor W).toFunctor.obj n) ≫
        (leftTrianglePureIso (leftRegularFunctor W)
          (FGModuleCat.of k (Fin 2 → k)) n).hom =
      (leftTrianglePureIso (leftRegularFunctor W) (FGModuleCat.of k k) n).hom ≫
        (leftRegularFunctor W).toFunctor.map
          (scalarDiagonal ⊵ₗ n) :=
  leftTrianglePureIso_naturality_actor (leftRegularFunctor W) scalarDiagonal n

/-- The right regular functor's lineator is the tensor associator. -/
@[simp]
theorem rightRegularFunctor_μᵣ (V n z : FGModuleCat k) :
    μᵣ (rightRegularFunctor V).toFunctor n z = (α_ V n z).hom :=
  rfl

/-- The right-handed unit-value functor sends `V` to the right-module functor `z ↦ V ⊗ z`. -/
abbrev rightRegularEmbedding :
    CategoryTheory.Functor.{u, u + 1} (FGModuleCat.{u} k)
      (RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k)) where
  obj := rightRegularFunctor
  map {V W} f :=
    { val := (curriedTensor (FGModuleCat k)).map f
      μᵣ_comp_app := fun n z ↦ by
        change (α_ V n z).hom ≫ f ▷ (n ⊗ z) =
          (f ▷ n ▷ z) ≫ (α_ W n z).hom
        exact (associator_naturality_left f n z).symm }
  map_id V := by
    apply RightModuleFunctor.hom_ext
    exact (curriedTensor (FGModuleCat k)).map_id V
  map_comp f g := by
    apply RightModuleFunctor.hom_ext
    exact (curriedTensor (FGModuleCat k)).map_comp f g

/-- Evaluation at the tensor unit is the inverse candidate for the right-handed unit-value
equivalence. -/
abbrev rightRegularEvaluation :
    CategoryTheory.Functor.{u + 1, u}
      (RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k))
      (FGModuleCat.{u} k) where
  obj F := F.toFunctor.obj (𝟙_ (FGModuleCat k))
  map τ := τ.val.app (𝟙_ (FGModuleCat k))
  map_id F := by simp
  map_comp τ σ := by simp

/-- The unit of the right-handed unit-value equivalence is the inverse right unitor. -/
abbrev rightRegularEmbeddingUnitIso :=
  NatIso.ofComponents
    (F := Functor.id (FGModuleCat k))
    (G := rightRegularEmbedding (k := k) ⋙ rightRegularEvaluation (k := k))
    (fun V ↦ by
      change V ≅ V ⊗ 𝟙_ (FGModuleCat k)
      exact (ρ_ V).symm)
    fun f ↦ by
      change f ≫ (ρ_ _).inv = (ρ_ _).inv ≫ f ▷ 𝟙_ (FGModuleCat k)
      exact rightUnitor_inv_naturality f

/-- Lift an isomorphism of underlying functors whose forward map is right-linear to the bundled
right-module-functor category. -/
abbrev RightModuleFunctor.isoMk
    {F G : RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k)}
    (e : F.toFunctor ≅ G.toFunctor)
    (he : ∀ (n z : FGModuleCat k), μᵣ F.toFunctor n z ≫ e.hom.app (n ⊙ᵣ z) =
      (e.hom.app n ⊵ᵣ z) ≫ μᵣ G.toFunctor n z) : F ≅ G where
  hom := { val := e.hom, μᵣ_comp_app := he }
  inv :=
    { val := e.inv
      μᵣ_comp_app := fun n z ↦ by
        rw [← cancel_mono (e.hom.app (n ⊙ᵣ z))]
        simp only [Category.assoc, he]
        slice_rhs 1 2 => rw [← MonoidalRightAction.comp_actionHomLeft]
        simp }
  hom_inv_id := by apply RightModuleFunctor.hom_ext; exact e.hom_inv_id
  inv_hom_id := by apply RightModuleFunctor.hom_ext; exact e.inv_hom_id

/-- The right lineator at the tensor unit identifies `F (𝟙) ⊗ z` with `F z`. -/
abbrev rightRegularCounitUnderlyingIso
    (F : RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k)) :
    (rightRegularFunctor (F.toFunctor.obj (𝟙_ (FGModuleCat k)))).toFunctor ≅ F.toFunctor :=
  NatIso.ofComponents
    (fun z ↦ Functor.RightLinear.μᵣIso F.toFunctor (𝟙_ (FGModuleCat k)) z ≪≫
      F.toFunctor.mapIso (λ_ z))
    (fun {X Y} f ↦ by
      dsimp [rightRegularFunctor]
      simp only [Category.assoc]
      change (F.toFunctor.obj (𝟙_ (FGModuleCat k)) ⊴ᵣ f) ≫
          μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) Y ≫ F.toFunctor.map (λ_ Y).hom =
        μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) X ≫ F.toFunctor.map (λ_ X).hom ≫
          F.toFunctor.map f
      rw [Functor.LaxRightLinear.μᵣ_naturality_right_assoc]
      simp only [← Functor.map_comp]
      congr 1
      exact congrArg F.toFunctor.map (leftUnitor_naturality f))

@[simp]
theorem rightRegularCounitUnderlyingIso_hom_app
    (F : RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k))
    (z : FGModuleCat k) :
    (rightRegularCounitUnderlyingIso F).hom.app z =
      μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) z ≫ F.toFunctor.map (λ_ z).hom :=
  rfl

/-- The counit is right-linear; the proof is the native right-lineator associativity law followed
by the tensor formula for the left unitor. -/
abbrev rightRegularCounitIso
    (F : RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k)) :
    rightRegularFunctor (F.toFunctor.obj (𝟙_ (FGModuleCat k))) ≅ F :=
  RightModuleFunctor.isoMk (rightRegularCounitUnderlyingIso F) (fun n z ↦ by
    change (α_ (F.toFunctor.obj (𝟙_ (FGModuleCat k))) n z).hom ≫
        μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) (n ⊗ z) ≫
          F.toFunctor.map (λ_ (n ⊗ z)).hom =
      ((μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) n ≫ F.toFunctor.map (λ_ n).hom) ▷ z) ≫
        μᵣ F.toFunctor n z
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
    change _ = (μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) n ⊵ᵣ z) ≫
      (F.toFunctor.map (λ_ n).hom ⊵ᵣ z) ≫ μᵣ F.toFunctor n z
    slice_rhs 2 3 => rw [Functor.LaxRightLinear.μᵣ_naturality_left]
    rw [← cancel_epi (α_ (F.toFunctor.obj (𝟙_ (FGModuleCat k))) n z).inv]
    simp only [Iso.inv_hom_id_assoc]
    change _ = (αᵣ (F.toFunctor.obj (𝟙_ (FGModuleCat k))) n z).hom ≫
      (μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) n ⊵ᵣ z) ≫
        μᵣ F.toFunctor ((𝟙_ (FGModuleCat k)) ⊙ᵣ n) z ≫
          F.toFunctor.map ((λ_ n).hom ⊵ᵣ z)
    rw [← Functor.LaxRightLinear.μᵣ_associativity_assoc]
    simp only [← Functor.map_comp, leftUnitor_tensor_hom]
    rfl)

@[simp]
theorem rightRegularCounitIso_hom_val_app
    (F : RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k))
    (z : FGModuleCat k) :
    (rightRegularCounitIso F).hom.val.app z =
      μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) z ≫ F.toFunctor.map (λ_ z).hom :=
  rfl

/-- The right-linear counits are natural in right-module transformations. -/
abbrev rightRegularCounitNatIso :
    rightRegularEvaluation (k := k) ⋙ rightRegularEmbedding (k := k) ≅
      Functor.id (RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k)) :=
  NatIso.ofComponents
    (fun F ↦ by
      change rightRegularFunctor (F.toFunctor.obj (𝟙_ (FGModuleCat k))) ≅ F
      exact rightRegularCounitIso F)
    (fun {F G} τ ↦ by
    apply RightModuleFunctor.hom_ext
    apply NatTrans.ext
    funext z
    change (τ.val.app (𝟙_ (FGModuleCat k)) ⊵ᵣ z) ≫
        μᵣ G.toFunctor (𝟙_ (FGModuleCat k)) z ≫ G.toFunctor.map (λ_ z).hom =
      μᵣ F.toFunctor (𝟙_ (FGModuleCat k)) z ≫ F.toFunctor.map (λ_ z).hom ≫ τ.val.app z
    rw [← τ.μᵣ_comp_app_assoc]
    rw [← τ.val.naturality])

/-- Right-module functors on the regular bimodule are classified by their value at the tensor
unit: `V` corresponds to `z ↦ V ⊗ z`. -/
@[expose] def rightUnitValueEquivalence :
    FGModuleCat k ≌ RightModuleFunctor k (FGModuleCat k) (FGModuleCat k) (FGModuleCat k) where
  functor := rightRegularEmbedding
  inverse := rightRegularEvaluation
  unitIso := rightRegularEmbeddingUnitIso
  counitIso := rightRegularCounitNatIso
  functor_unitIso_comp V := by
    apply RightModuleFunctor.hom_ext
    apply NatTrans.ext
    funext z
    change ((ρ_ V).inv ▷ z) ≫ (α_ V (𝟙_ (FGModuleCat k)) z).hom ≫
        V ◁ (λ_ z).hom = 𝟙 _
    monoidal

/-- On the regular bimodule, the right-dual pure triangle is the mirrored associator lineator. -/
def rightRegularTriangleIso (V W n z : FGModuleCat.{u} k) :
    ((V ⊗ n) ⊗ (W ⊗ z)) ≅ (V ⊗ (n ⊗ (W ⊗ z))) :=
  rightTriangleRankOneIso (rightRegularFunctor V).toFunctor
    (rightRegularFunctor W).toFunctor n z

/-- Naturality of the right triangle on the explicit nonidentity `k → k²` map. -/
theorem rightRegularTriangle_naturality_scalarDiagonal (V W n : FGModuleCat.{u} k) :
    ((rightRegularFunctor V).toFunctor.obj n ◁
          (rightRegularFunctor W).toFunctor.map scalarDiagonal) ≫
        (rightRegularTriangleIso V W n (FGModuleCat.of k (Fin 2 → k))).hom =
      (rightRegularTriangleIso V W n (FGModuleCat.of k k)).hom ≫
        (rightRegularFunctor V).toFunctor.map
          (n ⊴ᵣ (rightRegularFunctor W).toFunctor.map scalarDiagonal) :=
  rightTriangleRankOneIso_naturality_evaluated
    (rightRegularFunctor V).toFunctor (rightRegularFunctor W).toFunctor n scalarDiagonal

/-- The concrete map used directly in the actor variable of the right lineator. -/
theorem rightRegularTriangle_naturality_actor_scalarDiagonal (V n : FGModuleCat.{u} k) :
    ((rightRegularFunctor V).toFunctor.obj n ◁ scalarDiagonal) ≫
        (rightTrianglePureIso (rightRegularFunctor V).toFunctor n
          (FGModuleCat.of k (Fin 2 → k))).hom =
      (rightTrianglePureIso (rightRegularFunctor V).toFunctor n (FGModuleCat.of k k)).hom ≫
        (rightRegularFunctor V).toFunctor.map (n ⊴ᵣ scalarDiagonal) :=
  rightTrianglePureIso_naturality_actor (rightRegularFunctor V).toFunctor n scalarDiagonal

/-! ### The two units in the regular tensor model -/

/-- In the regular model, the first rank-one functor is the native unit-value equivalence.
Applying its inverse to the right-action assignment gives the first adjunction unit. -/
@[expose] def leftRegularUnit : FGModuleCat k ⥤ FGModuleCat k :=
  (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).functor ⋙
    (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).inverse

/-- The first regular unit is canonically the identity by the unit of the unit-value
equivalence. -/
def leftRegularUnitIso : leftRegularUnit (k := k) ≅ 𝟭 (FGModuleCat k) :=
  (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).unitIso.symm

/-- The second regular relative product is represented by the same tensor category. Its unit is
the composite of the right rank-one unit-value equivalence with its inverse. -/
@[expose] def rightRegularUnit : FGModuleCat k ⥤ FGModuleCat k :=
  (rightUnitValueEquivalence (k := k)).functor ⋙
    (rightUnitValueEquivalence (k := k)).inverse

/-- The second regular unit comparison with the identity. -/
def rightRegularUnitIso : rightRegularUnit (k := k) ≅ 𝟭 (FGModuleCat k) :=
  (rightUnitValueEquivalence (k := k)).unitIso.symm

/-- The nonidentity scalar diagonal is carried by the first unit through the actual functor maps. -/
theorem leftRegularUnit_map_scalarDiagonal :
    (leftRegularUnit (k := k)).map scalarDiagonal =
      (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).inverse.map
        ((ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).functor.map
          scalarDiagonal) :=
  rfl

/-- The nonidentity scalar diagonal is carried by the second unit through the actual functor maps. -/
theorem rightRegularUnit_map_scalarDiagonal :
    (rightRegularUnit (k := k)).map scalarDiagonal =
      (rightUnitValueEquivalence (k := k)).inverse.map
        ((rightUnitValueEquivalence (k := k)).functor.map scalarDiagonal) :=
  rfl

/-! ### All four represented triangles for the regular relative product -/

/-- Full faithfulness of the first regular unit, inherited from the unit-value equivalence. -/
def leftRegularUnitFullyFaithful :
    (leftRegularUnit (k := k)).FullyFaithful :=
  (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).fullyFaithfulFunctor.comp
    (ModuleFunctor.unitValueEquivalence k (FGModuleCat k) (FGModuleCat k)).fullyFaithfulInverse

/-- Full faithfulness of the second regular unit, inherited from the right unit-value equivalence. -/
def rightRegularUnitFullyFaithful :
    (rightRegularUnit (k := k)).FullyFaithful :=
  (rightUnitValueEquivalence (k := k)).fullyFaithfulFunctor.comp
    (rightUnitValueEquivalence (k := k)).fullyFaithfulInverse

/-- Whiskering by the first regular unit is canonically identified with the original functor. -/
def leftRegularRepresentationIso {A : Type*} [Category A]
    (F : A ⥤ FGModuleCat k) :
    F ⋙ leftRegularUnit (k := k) ≅ F :=
  Functor.isoWhiskerLeft F (leftRegularUnitIso (k := k)) ≪≫ Functor.rightUnitor F

/-- Whiskering by the second regular unit is canonically identified with the original functor. -/
def rightRegularRepresentationIso {A : Type*} [Category A]
    (F : A ⥤ FGModuleCat k) :
    F ⋙ rightRegularUnit (k := k) ≅ F :=
  Functor.isoWhiskerLeft F (rightRegularUnitIso (k := k)) ≪≫ Functor.rightUnitor F

/-- For the regular bimodule, the represented relative product is `FGModuleCat k` itself.  The
L-side triangle descends along its fully faithful unit-value composite. -/
def leftRegularDualTriangle (z : FGModuleCat.{u} k) :
    leftAdjunctionDualTriangleSource (k := k) (C := FGModuleCat k) z ≅
      leftAdjunctionDualTriangleTarget (k := k) (C := FGModuleCat k) z :=
  leftAdjunctionDualTriangleIso z
    (leftAdjunctionDualTriangleSource (k := k) (C := FGModuleCat k) z)
    (leftAdjunctionDualTriangleTarget (k := k) (C := FGModuleCat k) z)
    (leftRegularUnit (k := k)) (leftRegularUnitFullyFaithful (k := k))
    (leftRegularRepresentationIso _) (leftRegularRepresentationIso _)

/-- The represented M-side triangle for `L ⊣ M` on the regular bimodule. -/
def leftRegularModuleTriangle :
    leftAdjunctionModuleTriangleEvaluation
        (k := k) (C := FGModuleCat k) (M := FGModuleCat k) ≅
      leftAdjunctionModuleTriangleEvaluation
        (k := k) (C := FGModuleCat k) (M := FGModuleCat k) :=
  leftAdjunctionModuleTriangleIso
    (leftAdjunctionModuleTriangleEvaluation
      (k := k) (C := FGModuleCat k) (M := FGModuleCat k))
    (leftAdjunctionModuleTriangleEvaluation
      (k := k) (C := FGModuleCat k) (M := FGModuleCat k))
    (leftRegularUnit (k := k)) (leftRegularUnitFullyFaithful (k := k))
    (leftRegularRepresentationIso _) (leftRegularRepresentationIso _)

/-- The represented R-side triangle for `M ⊣ R` on the regular bimodule. -/
def rightRegularDualTriangle (z : FGModuleCat.{u} k) :
    rightAdjunctionDualTriangleSource (k := k) (D := FGModuleCat k) z ≅
      rightAdjunctionDualTriangleTarget (k := k) (D := FGModuleCat k) z :=
  rightAdjunctionDualTriangleIso z
    (rightAdjunctionDualTriangleSource (k := k) (D := FGModuleCat k) z)
    (rightAdjunctionDualTriangleTarget (k := k) (D := FGModuleCat k) z)
    (rightRegularUnit (k := k)) (rightRegularUnitFullyFaithful (k := k))
    (rightRegularRepresentationIso _) (rightRegularRepresentationIso _)

/-- The represented M-side triangle for `M ⊣ R` on the regular bimodule. -/
def rightRegularModuleTriangle :
    rightAdjunctionModuleTriangleEvaluation
        (k := k) (D := FGModuleCat k) (M := FGModuleCat k) ≅
      rightAdjunctionModuleTriangleEvaluation
        (k := k) (D := FGModuleCat k) (M := FGModuleCat k) :=
  rightAdjunctionModuleTriangleIso
    (rightAdjunctionModuleTriangleEvaluation
      (k := k) (D := FGModuleCat k) (M := FGModuleCat k))
    (rightAdjunctionModuleTriangleEvaluation
      (k := k) (D := FGModuleCat k) (M := FGModuleCat k))
    (rightRegularUnit (k := k)) (rightRegularUnitFullyFaithful (k := k))
    (rightRegularRepresentationIso _) (rightRegularRepresentationIso _)

end AdjunctionTrianglesFGModuleCat

end TauCeti
