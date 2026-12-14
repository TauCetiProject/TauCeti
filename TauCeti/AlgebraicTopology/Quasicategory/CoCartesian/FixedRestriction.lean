/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.FixedRestriction

/-!
# Fixed-restriction functors preserving coCartesian edges

Pulling back `SSet.coCartesianFunctors p q` to `SSet.ihomOver.fixedRestriction i a` gives
its full subquasicategory of functors preserving coCartesian edges. Higher simplices retain
all relative natural transformations between the preserving extensions. Evaluation on a
fibre of the base is the existing `SSet.ihomOver.evalFiber` after the inclusions.

Restriction along the identity leaves a terminal preserving subcategory when the prescribed
functor preserves coCartesian edges.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial

namespace SSet.ihomOver

variable {A X Y B Z : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
  (i : A ⟶ X) (a : {a : A ⟶ Y // a ≫ q = i ≫ p})

namespace fixedRestriction

/-- The full subcomplex of fixed-restriction relative functors preserving coCartesian edges,
obtained by pulling back the preserving functors along the fibre inclusion. -/
noncomputable def coCartesianFunctors : (fixedRestriction i a : SSet).Subcomplex :=
  (SSet.coCartesianFunctors p q).preimage (fixedRestriction i a).ι

/-- Preserving extensions are the preimage of preserving relative functors along the fibre
inclusion. -/
lemma coCartesianFunctors_eq_preimage :
    coCartesianFunctors i a =
      (SSet.coCartesianFunctors p q).preimage (fixedRestriction i a).ι :=
  (rfl)

/-- The pulled-back preserving functors are a full subcategory of the fixed-restriction fibre. -/
lemma coCartesianFunctors_eq_fullEnhancedSubcategory :
    coCartesianFunctors i a = (fixedRestriction i a : SSet).fullEnhancedSubcategory
      (fun v ↦ ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv v.val).val).IsCoCartesian q) := by
  ext n v
  simp only [coCartesianFunctors, Subcomplex.preimage_obj, Set.mem_preimage,
    SSet.coCartesianFunctors_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_iff]
  -- The fibre inclusion sends each simplex to its underlying relative simplex.
  rfl

/-- Membership at a vertex means preservation by its underlying relative functor. -/
@[simp]
lemma mem_coCartesianFunctors_obj_zero_iff (v : (fixedRestriction i a : SSet) _⦋0⦌) :
    v ∈ (coCartesianFunctors i a).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv v.val).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory,
    mem_fullEnhancedSubcategory_obj_zero_iff]

/-- A simplex preserves coCartesian edges exactly when its parameter vertices do. -/
@[simp low]
lemma mem_coCartesianFunctors_obj_iff {n : ℕ} (v : (fixedRestriction i a : SSet) _⦋n⦌) :
    v ∈ (coCartesianFunctors i a).obj (op ⦋n⦌) ↔
      ∀ j : Fin (n + 1), ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv (((fixedRestriction i a : SSet).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op v).val)).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory,
    mem_fullEnhancedSubcategory_obj_iff_forall_fin]

/-- A family in the fixed fibre preserves coCartesian edges exactly when it does so at each
parameter vertex. Transformation edges carry no additional preservation requirement. -/
@[simp]
lemma range_le_coCartesianFunctors_iff (φ : Z ⟶ fixedRestriction i a) :
    Subcomplex.range φ ≤ coCartesianFunctors i a ↔
      ∀ z : Z _⦋0⦌, ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv (φ.app _ z).val).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]

/-- When the whole source is prescribed, every extension preserves coCartesian edges if
`a` does. -/
lemma coCartesianFunctors_id_eq_top
    (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p})
    (ha : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      (e.map a.val).IsCoCartesian q) :
    coCartesianFunctors (𝟙 X) a = ⊤ := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory, ← top_le_iff,
    le_fullEnhancedSubcategory_iff]
  intro v _
  have hv : (ihomOver.obj₀Equiv v.val).val = a.val := by
    simpa using (obj₀Equiv (𝟙 X) a v).property
  intro x y e he
  exact (ha e he).of_edge_eq (congrArg (fun f : X ⟶ Y ↦ f.app _ e.edge) hv.symm)

namespace coCartesianFunctors

/-- Forgetting the prescribed restriction gives a coCartesian-preserving relative functor. -/
noncomputable def toCoCartesianFunctors :
    (coCartesianFunctors i a : SSet) ⟶ SSet.coCartesianFunctors p q :=
  (SSet.coCartesianFunctors p q).fromPreimage (fixedRestriction i a).ι

/-- The two ways to forget preservation and the prescribed restriction agree. -/
@[reassoc (attr := simp)]
lemma toCoCartesianFunctors_ι :
    toCoCartesianFunctors i a ≫ (SSet.coCartesianFunctors p q).ι =
      (coCartesianFunctors i a).ι ≫ (fixedRestriction i a).ι :=
  (rfl)

/-- Forgetting preservation is an inner fibration. -/
instance innerFibration_ι : InnerFibration (coCartesianFunctors i a).ι := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory]
  infer_instance

/-- Forgetting preservation is fully faithful. -/
instance isFullyFaithful_ι : IsFullyFaithful (coCartesianFunctors i a).ι := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory]
  infer_instance

/-- CoCartesian-preserving extensions of a fixed restriction form a quasicategory. -/
instance quasicategory [Mono i] [InnerFibration q] :
    Quasicategory (coCartesianFunctors i a : SSet) :=
  quasicategory_of_innerFibration (coCartesianFunctors i a).ι

/-- Vertices are relative extensions of `a` preserving coCartesian edges. -/
noncomputable def obj₀Equiv :
    (coCartesianFunctors i a : SSet) _⦋0⦌ ≃
      {f : {f : {f : X ⟶ Y // f ≫ q = p} // i ≫ f.val = a.val} //
        ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
          (e.map f.val.val).IsCoCartesian q} :=
  (fixedRestriction.obj₀Equiv i a).subtypeEquiv (fun v ↦ by
    rw [mem_coCartesianFunctors_obj_zero_iff, fixedRestriction.obj₀Equiv_apply_val])

/-- Forgetting preservation in the vertex description gives the fixed-restriction extension. -/
@[simp]
lemma obj₀Equiv_apply_val (v : (coCartesianFunctors i a : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv i a v).val = fixedRestriction.obj₀Equiv i a v.val :=
  (rfl)

/-- An extension preserving coCartesian edges gives the corresponding preserving vertex. -/
@[simp]
lemma obj₀Equiv_symm_apply_val
    (f : {f : {f : {f : X ⟶ Y // f ≫ q = p} // i ≫ f.val = a.val} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map f.val.val).IsCoCartesian q}) :
    dsimp% ((obj₀Equiv i a).symm f).val = (fixedRestriction.obj₀Equiv i a).symm f.val :=
  (rfl)

/-- Preserving extensions along the identity form a terminal simplicial set when `a` preserves
coCartesian edges. This does not require fibrancy. -/
noncomputable def isTerminalId
    (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p})
    (ha : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      (e.map a.val).IsCoCartesian q) :
    IsTerminal (coCartesianFunctors (𝟙 X) a : SSet) :=
  (fixedRestriction.isTerminalId a).ofIso
    ((Subcomplex.topIso (fixedRestriction (𝟙 X) a : SSet)).symm ≪≫
      (Subcomplex.eqToIso (coCartesianFunctors_id_eq_top a ha)).symm)

/-- The unique preserving extension forgets to the unique relative extension. -/
@[reassoc (attr := simp)]
lemma isTerminalId_from_ι
    (a : {a : X ⟶ Y // a ≫ q = (𝟙 X) ≫ p})
    (ha : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      (e.map a.val).IsCoCartesian q) (Z : SSet.{u}) :
    (isTerminalId a ha).from Z ≫ (coCartesianFunctors (𝟙 X) a).ι =
      (fixedRestriction.isTerminalId a).from Z :=
  (fixedRestriction.isTerminalId a).hom_ext _ _

end coCartesianFunctors

end fixedRestriction

end SSet.ihomOver
