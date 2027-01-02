/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark and Codex; Claude also assisted. -/

public import TauCeti.CategoryTheory.Bicategory.Adjunction.IsIso
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Invertibility of Morita evaluation counits

The two functor duals of a finite bimodule category give adjunctions on opposite sides of the
same bimodule.  In the Morita case the two units are equivalences.  The triangle identities first
show that each evaluation counit becomes invertible after whiskering by the bimodule.  The other
unit then cancels that whiskering and recovers the original counit.

This file records that cancellation in an arbitrary bicategory.  Applied to the bicategory of
finite bimodule categories, the two counits are the actual balanced evaluation functors
`(m,l) ↦ l(m)` and `(r,m) ↦ r(m)`.  No invertibility of either evaluation is assumed.

## References

* C. L. Douglas, C. Schommer-Pries and N. Snyder, *Dualizable tensor categories*,
  Proposition 3.2.1.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Theorem 7.12.11.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex; Claude also assisted.
-/

public section

open CategoryTheory Category Bicategory

namespace CategoryTheory.Bicategory.Adjunction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Recover a 2-cell from its right whiskering when the whiskering 1-cell has a specified
right inverse.  This is the rebracketing and regular-unitor calculation used for the first
Morita evaluation. -/
theorem recover_of_whiskerRight {a b c : B} {f g : a ⟶ b} (m : b ⟶ c) (r : c ⟶ b)
    (u : 𝟙 b ≅ m ≫ r) (t : f ⟶ g) :
    (ρ_ f).inv ≫ f ◁ u.hom ≫ (α_ f m r).inv ≫ (t ▷ m) ▷ r ≫
        (α_ g m r).hom ≫ g ◁ u.inv ≫ (ρ_ g).hom = t := by
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  simp [← whiskerLeft_comp_assoc]

/-- Right whiskering by a 1-cell with a specified right inverse is faithful on 2-cells. -/
theorem eq_of_whiskerRight_eq {a b c : B} {f g : a ⟶ b} (m : b ⟶ c) (r : c ⟶ b)
    (u : 𝟙 b ≅ m ≫ r) {t s : f ⟶ g} (h : t ▷ m = s ▷ m) : t = s := by
  rw [← recover_of_whiskerRight m r u t, ← recover_of_whiskerRight m r u s, h]

/-- Recover a 2-cell from its left whiskering when the whiskering 1-cell has a specified
left inverse.  This is the mirrored calculation for the second Morita evaluation. -/
theorem recover_of_whiskerLeft {a b c : B} {f g : b ⟶ c} (l : b ⟶ a) (m : a ⟶ b)
    (u : 𝟙 b ≅ l ≫ m) (t : f ⟶ g) :
    (λ_ f).inv ≫ u.hom ▷ f ≫ (α_ l m f).hom ≫ l ◁ m ◁ t ≫
        (α_ l m g).inv ≫ u.inv ▷ g ≫ (λ_ g).hom = t := by
  rw [← associator_naturality_right_assoc, Iso.hom_inv_id_assoc,
    ← whisker_exchange_assoc]
  simp [← comp_whiskerRight_assoc]

/-- Left whiskering by a 1-cell with a specified left inverse is faithful on 2-cells. -/
theorem eq_of_whiskerLeft_eq {a b c : B} {f g : b ⟶ c} (l : b ⟶ a) (m : a ⟶ b)
    (u : 𝟙 b ≅ l ≫ m) {t s : f ⟶ g} (h : m ◁ t = m ◁ s) : t = s := by
  rw [← recover_of_whiskerLeft l m u t, ← recover_of_whiskerLeft l m u s, h]

section Evaluations

variable {a b : B} {l r : b ⟶ a} {m : a ⟶ b}

/-- The first evaluation is invertible after right-whiskering by the Morita bimodule.  This is
the direct consequence of the original `L ⊣ M` triangle before cancellation by the other unit. -/
theorem leftEvaluation_whisker_isIso (adj : l ⊣ m) [IsIso adj.unit] :
    IsIso (adj.counit ▷ m) := by
  have hzigzag : IsIso (rightZigzag adj.unit adj.counit) := by
    rw [adj.right_triangle]
    infer_instance
  let e : m ≫ (l ≫ m) ≅ (m ≫ l) ≫ m := ⊗𝟙
  have hcomp : IsIso ((m ◁ adj.unit ≫ e.hom) ≫ adj.counit ▷ m) := by
    simpa only [Category.assoc, bicategoricalComp, e] using hzigzag
  exact IsIso.of_isIso_comp_left (m ◁ adj.unit ≫ e.hom) _

/-- The second evaluation is invertible after left-whiskering by the Morita bimodule. -/
theorem rightEvaluation_whisker_isIso (adj : m ⊣ r) [IsIso adj.unit] :
    IsIso (m ◁ adj.counit) := by
  have hzigzag : IsIso (leftZigzag adj.unit adj.counit) := by
    rw [adj.left_triangle]
    infer_instance
  let e : (m ≫ r) ≫ m ≅ m ≫ (r ≫ m) := ⊗𝟙
  have hcomp : IsIso ((adj.unit ▷ m ≫ e.hom) ≫ m ◁ adj.counit) := by
    simpa only [Category.assoc, bicategoricalComp, e] using hzigzag
  exact IsIso.of_isIso_comp_left (adj.unit ▷ m ≫ e.hom) _

/-- The counit of `l ⊣ m` is invertible when its unit and a specified inverse unit on the
other side of `m` are invertible.  In the Morita bicategory this is the evaluation
`M ⊠_D L ⟶ C`. -/
theorem leftEvaluation_isIso (adj : l ⊣ m) (u : 𝟙 a ≅ m ≫ r)
    [IsIso adj.unit] : IsIso adj.counit := by
  let _ := leftEvaluation_whisker_isIso adj
  rw [← recover_of_whiskerRight m r u adj.counit]
  infer_instance

/-- The counit of `m ⊣ r` is invertible when its unit and a specified inverse unit on the
other side of `m` are invertible.  In the Morita bicategory this is the evaluation
`R ⊠_C M ⟶ D`. -/
theorem rightEvaluation_isIso (adj : m ⊣ r) (u : 𝟙 b ≅ l ≫ m)
    [IsIso adj.unit] : IsIso adj.counit := by
  let _ := rightEvaluation_whisker_isIso adj
  rw [← recover_of_whiskerLeft l m u adj.counit]
  infer_instance

/-- The first evaluation equivalence as the full recovery pasting.  Its middle factor is the
first counit right-whiskered by `m` and then by `r`; every other factor is an actual
associator, unitor, or component of the second unit or its inverse. -/
@[expose] noncomputable def leftEvaluationPastingIso (adj : l ⊣ m) (u : 𝟙 a ≅ m ≫ r)
    [IsIso adj.unit] : m ≫ l ≅ 𝟙 a := by
  let _ := leftEvaluation_whisker_isIso adj
  exact (ρ_ (m ≫ l)).symm ≪≫ whiskerLeftIso (m ≫ l) u ≪≫
    (α_ (m ≫ l) m r).symm ≪≫ whiskerRightIso (asIso (adj.counit ▷ m)) r ≪≫
    α_ (𝟙 a) m r ≪≫ whiskerLeftIso (𝟙 a) u.symm ≪≫ ρ_ (𝟙 a)

/-- The second evaluation equivalence as the mirrored recovery pasting.  Its middle factor is the
second counit left-whiskered by `m` and then by `l`; every other factor is an actual
associator, unitor, or component of the first unit or its inverse. -/
@[expose] noncomputable def rightEvaluationPastingIso (adj : m ⊣ r) (u : 𝟙 b ≅ l ≫ m)
    [IsIso adj.unit] : r ≫ m ≅ 𝟙 b := by
  let _ := rightEvaluation_whisker_isIso adj
  exact (λ_ (r ≫ m)).symm ≪≫ whiskerRightIso u (r ≫ m) ≪≫
    α_ l m (r ≫ m) ≪≫ whiskerLeftIso l (asIso (m ◁ adj.counit)) ≪≫
    (α_ l m (𝟙 b)).symm ≪≫ whiskerRightIso u.symm (𝟙 b) ≪≫ λ_ (𝟙 b)

/-- The explicit inverse pasting for the first evaluation: insert the second unit, invert the
twice-whiskered first evaluation, and remove the second unit after rebracketing. -/
@[expose] noncomputable def leftEvaluationInverse (adj : l ⊣ m) (u : 𝟙 a ≅ m ≫ r)
    [IsIso adj.unit] : 𝟙 a ⟶ m ≫ l := by
  exact (leftEvaluationPastingIso adj u).inv

/-- The explicit inverse pasting for the second evaluation. -/
@[expose] noncomputable def rightEvaluationInverse (adj : m ⊣ r) (u : 𝟙 b ≅ l ≫ m)
    [IsIso adj.unit] : 𝟙 b ⟶ r ≫ m := by
  exact (rightEvaluationPastingIso adj u).inv

/-- The first actual evaluation, bundled with the inverse forced by the two original
adjunction triangles. -/
@[expose] noncomputable def leftEvaluationIso (adj : l ⊣ m) (u : 𝟙 a ≅ m ≫ r)
    [IsIso adj.unit] : m ≫ l ≅ 𝟙 a := by
  exact leftEvaluationPastingIso adj u

/-- The second actual evaluation, bundled with the inverse forced by the two original
adjunction triangles. -/
@[expose] noncomputable def rightEvaluationIso (adj : m ⊣ r) (u : 𝟙 b ≅ l ≫ m)
    [IsIso adj.unit] : r ≫ m ≅ 𝟙 b := by
  exact rightEvaluationPastingIso adj u

/-- The explicit first inverse pasting is the categorical inverse of the original evaluation. -/
theorem leftEvaluationInverse_eq_inv (adj : l ⊣ m) (u : 𝟙 a ≅ m ≫ r)
    [IsIso adj.unit] :
    leftEvaluationInverse adj u = (leftEvaluationIso adj u).inv := rfl

/-- The explicit second inverse pasting is the inverse of the returned evaluation isomorphism. -/
theorem rightEvaluationInverse_eq_inv (adj : m ⊣ r) (u : 𝟙 b ≅ l ≫ m)
    [IsIso adj.unit] :
    rightEvaluationInverse adj u = (rightEvaluationIso adj u).inv := rfl

@[simp]
theorem leftEvaluationIso_hom (adj : l ⊣ m) (u : 𝟙 a ≅ m ≫ r)
    [IsIso adj.unit] : (leftEvaluationIso adj u).hom = adj.counit := by
  simpa [leftEvaluationIso, leftEvaluationPastingIso] using
    recover_of_whiskerRight m r u adj.counit

@[simp]
theorem rightEvaluationIso_hom (adj : m ⊣ r) (u : 𝟙 b ≅ l ≫ m)
    [IsIso adj.unit] : (rightEvaluationIso adj u).hom = adj.counit := by
  simpa [rightEvaluationIso, rightEvaluationPastingIso] using
    recover_of_whiskerLeft l m u adj.counit

/-- The two functor-dual 1-cells are canonically isomorphic once both units are equivalences.
The formula inserts the second unit and removes the first unit with its inverse. -/
noncomputable def functorDualComparison (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] : l ≅ r := by
  exact (ρ_ l).symm ≪≫ whiskerLeftIso l (asIso adj₂.unit) ≪≫
    (α_ l m r).symm ≪≫ whiskerRightIso (asIso adj₁.unit).symm r ≪≫ λ_ r

/-- The comparison of the two functor duals obtained from the returned evaluation equivalences:
insert the inverse second evaluation on the left, rebracket, and contract the first evaluation. -/
noncomputable def functorDualComparisonViaEvaluations (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] : l ≅ r :=
  (λ_ l).symm ≪≫
    whiskerRightIso (rightEvaluationIso adj₂ (asIso adj₁.unit)).symm l ≪≫
    α_ r m l ≪≫
    whiskerLeftIso r (leftEvaluationIso adj₁ (asIso adj₂.unit)) ≪≫ ρ_ r

@[simp]
theorem functorDualComparison_hom (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] :
    (functorDualComparison adj₁ adj₂).hom =
      (ρ_ l).inv ≫ l ◁ adj₂.unit ≫ (α_ l m r).inv ≫
        CategoryTheory.inv adj₁.unit ▷ r ≫ (λ_ r).hom := by
  simp [functorDualComparison]

/-- Formula for the comparison built from the two returned evaluations. -/
theorem functorDualComparisonViaEvaluations_hom
    (adj₁ : l ⊣ m) (adj₂ : m ⊣ r) [IsIso adj₁.unit] [IsIso adj₂.unit] :
    (functorDualComparisonViaEvaluations adj₁ adj₂).hom =
      (λ_ l).inv ≫ (rightEvaluationIso adj₂ (asIso adj₁.unit)).inv ▷ l ≫
        (α_ r m l).hom ≫ r ◁ adj₁.counit ≫ (ρ_ r).hom := by
  simp [functorDualComparisonViaEvaluations]

private noncomputable def equivalenceOfAdjunction (adj : l ⊣ m)
    [IsIso adj.unit] [IsIso adj.counit] : b ≌ a where
  hom := l
  inv := m
  unit := asIso adj.unit
  counit := asIso adj.counit
  left_triangle := Iso.ext adj.left_triangle

private noncomputable def reversedAdjunction (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] : m ⊣ l := by
  let _ := leftEvaluation_isIso adj₁ (asIso adj₂.unit)
  exact (equivalenceOfAdjunction adj₁).symm.adj

private theorem rightEvaluationIso_inv_eq (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] [IsIso adj₂.counit] :
    (rightEvaluationIso adj₂ (asIso adj₁.unit)).inv = (asIso adj₂.counit).inv := by
  exact (Iso.inv_eq_inv _ _).2 (rightEvaluationIso_hom adj₂ (asIso adj₁.unit))

private theorem leftEvaluationIso_inv_eq (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] [IsIso adj₁.counit] :
    (leftEvaluationIso adj₁ (asIso adj₂.unit)).inv = (asIso adj₁.counit).inv := by
  exact (Iso.inv_eq_inv _ _).2 (leftEvaluationIso_hom adj₁ (asIso adj₂.unit))

private theorem functorDualComparison_hom_eq_conjugate
    (adj₁ : l ⊣ m) (adj₂ : m ⊣ r) [IsIso adj₁.unit] [IsIso adj₂.unit] :
    (functorDualComparison adj₁ adj₂).hom =
      conjugateEquiv (reversedAdjunction adj₁ adj₂) adj₂ (𝟙 m) := by
  rw [conjugateEquiv_apply']
  simp only [functorDualComparison_hom, reversedAdjunction, equivalenceOfAdjunction,
    Equivalence.adj_counit, Equivalence.symm_counit, Iso.symm_hom]
  bicategory

private theorem functorDualComparisonViaEvaluations_hom_eq_conjugate
    (adj₁ : l ⊣ m) (adj₂ : m ⊣ r) [IsIso adj₁.unit] [IsIso adj₂.unit] :
    (functorDualComparisonViaEvaluations adj₁ adj₂).hom =
      conjugateEquiv (reversedAdjunction adj₁ adj₂) adj₂ (𝟙 m) := by
  let _ := leftEvaluation_isIso adj₁ (asIso adj₂.unit)
  let _ := rightEvaluation_isIso adj₂ (asIso adj₁.unit)
  rw [eq_comm]
  apply (conjugateEquiv_eq_iff_counit
    (reversedAdjunction adj₁ adj₂) adj₂ (𝟙 m)
      (functorDualComparisonViaEvaluations adj₁ adj₂).hom).2
  simp only [functorDualComparisonViaEvaluations_hom, reversedAdjunction,
    equivalenceOfAdjunction, Equivalence.adj_counit, Equivalence.symm_counit, Iso.symm_hom]
  simp only [comp_whiskerRight]
  rw [rightEvaluationIso_inv_eq]
  rw [← cancel_epi adj₁.unit]
  calc
    _ = (ρ_ (𝟙 b)).inv ≫ (𝟙 b) ◁ adj₁.unit ≫
        (asIso adj₂.counit).inv ▷ (l ≫ m) ≫ (α_ r m (l ≫ m)).hom ≫
          r ◁ (α_ m l m).inv ≫ r ◁ (adj₁.counit ▷ m) ≫
            r ◁ (λ_ m).hom ≫ adj₂.counit := by bicategory
    _ = (ρ_ (𝟙 b)).inv ≫ (asIso adj₂.counit).inv ▷ (𝟙 b) ≫
        (r ≫ m) ◁ adj₁.unit ≫ (α_ r m (l ≫ m)).hom ≫
          r ◁ (α_ m l m).inv ≫ r ◁ (adj₁.counit ▷ m) ≫
            r ◁ (λ_ m).hom ≫ adj₂.counit := by
      rw [whisker_exchange_assoc]
    _ = (asIso adj₂.counit).inv ≫
        r ◁ ((ρ_ m).inv ≫ rightZigzag adj₁.unit adj₁.counit ≫ (λ_ m).hom) ≫
          adj₂.counit := by bicategory
    _ = _ := by rw [adj₁.right_triangle]; bicategory; simp

/-- The unit-based comparison of the two functor duals agrees with the comparison obtained by
inserting the inverse second evaluation and contracting the first evaluation. -/
theorem functorDualComparisons_agree (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] :
    functorDualComparison adj₁ adj₂ =
      functorDualComparisonViaEvaluations adj₁ adj₂ := by
  ext
  rw [functorDualComparison_hom_eq_conjugate,
    functorDualComparisonViaEvaluations_hom_eq_conjugate]

/-- The comparison intertwines the second original evaluation with the inverse first unit.
This is the counit characterization of the common right adjoint of `m`. -/
theorem functorDualComparison_rightEvaluation (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] :
    (functorDualComparison adj₁ adj₂).hom ▷ m ≫ adj₂.counit =
      l ◁ (𝟙 m) ≫ (asIso adj₁.unit).inv := by
  have h := (conjugateEquiv_eq_iff_counit (reversedAdjunction adj₁ adj₂) adj₂
    (𝟙 m) (functorDualComparison adj₁ adj₂).hom).1
      (functorDualComparison_hom_eq_conjugate adj₁ adj₂).symm
  simpa only [reversedAdjunction, equivalenceOfAdjunction, Equivalence.adj_counit,
    Equivalence.symm_counit, Iso.symm_hom] using h

/-- The comparison also intertwines the second unit with the inverse first evaluation.  Together
with `functorDualComparison_rightEvaluation`, this records commutation with both original
evaluations and both zigzags. -/
theorem functorDualComparison_leftEvaluation (adj₁ : l ⊣ m) (adj₂ : m ⊣ r)
    [IsIso adj₁.unit] [IsIso adj₂.unit] :
    adj₂.unit ≫ (𝟙 m) ▷ r =
      (leftEvaluationIso adj₁ (asIso adj₂.unit)).inv ≫
        m ◁ (functorDualComparison adj₁ adj₂).hom := by
  let _ := leftEvaluation_isIso adj₁ (asIso adj₂.unit)
  have h := (conjugateEquiv_eq_iff (reversedAdjunction adj₁ adj₂) adj₂
    (𝟙 m) (functorDualComparison adj₁ adj₂).hom).1
      (functorDualComparison_hom_eq_conjugate adj₁ adj₂).symm
  rw [leftEvaluationIso_inv_eq]
  simpa only [reversedAdjunction, equivalenceOfAdjunction, Equivalence.adj_unit,
    Equivalence.symm_unit, Iso.symm_hom] using h

end Evaluations

section MoritaData

variable {a b : B} {l r : b ⟶ a} {m : a ⟶ b}

/-- The part of a Morita bimodule model needed to prove that its actual evaluations are
equivalences.  The adjunction counits remain unconstrained: in the balanced model they are the
two evaluation functors.  Only the two units are identified with the equivalences obtained by
transporting the left and right action equivalences through the rank-one models. -/
structure MoritaEvaluationData (l : b ⟶ a) (m : a ⟶ b) (r : b ⟶ a) where
  /-- The adjunction from the left functor dual to the bimodule. -/
  leftAdjunction : l ⊣ m
  /-- The adjunction from the bimodule to the right functor dual. -/
  rightAdjunction : m ⊣ r
  /-- The first actual unit, obtained from the right action equivalence. -/
  leftUnit : 𝟙 b ≅ l ≫ m
  /-- The second actual unit, obtained from the canonical double-dual action equivalence. -/
  rightUnit : 𝟙 a ≅ m ≫ r
  /-- The first adjunction uses the transported right-action unit. -/
  leftUnit_hom : leftUnit.hom = leftAdjunction.unit
  /-- The second adjunction uses the transported double-dual unit. -/
  rightUnit_hom : rightUnit.hom = rightAdjunction.unit

namespace MoritaEvaluationData

variable (X : MoritaEvaluationData l m r)

private instance leftUnitIsIso : IsIso X.leftAdjunction.unit := by
  rw [← X.leftUnit_hom]
  infer_instance

private instance rightUnitIsIso : IsIso X.rightAdjunction.unit := by
  rw [← X.rightUnit_hom]
  infer_instance

/-- The first balanced evaluation is an equivalence; its forward map is the original
adjunction counit, not a replacement comparison. -/
noncomputable def leftEvaluation : m ≫ l ≅ 𝟙 a :=
  leftEvaluationIso X.leftAdjunction X.rightUnit

/-- The second balanced evaluation is an equivalence; its forward map is the original
adjunction counit. -/
noncomputable def rightEvaluation : r ≫ m ≅ 𝟙 b :=
  rightEvaluationIso X.rightAdjunction X.leftUnit

/-- The two original functor duals agree, using the two actual units. -/
noncomputable def dualComparison : l ≅ r :=
  functorDualComparison X.leftAdjunction X.rightAdjunction

/-- The same dual comparison constructed from the returned evaluations: the inverse second
evaluation, followed by the first evaluation. -/
noncomputable def dualComparisonViaEvaluations : l ≅ r :=
  functorDualComparisonViaEvaluations X.leftAdjunction X.rightAdjunction

/-- The comparison through the returned evaluations is the same chosen dual comparison. -/
theorem dualComparison_eq_viaEvaluations :
    X.dualComparison = X.dualComparisonViaEvaluations := by
  exact functorDualComparisons_agree X.leftAdjunction X.rightAdjunction

/-- The chosen dual comparison commutes with the second original evaluation and first unit. -/
theorem dualComparison_rightEvaluation :
    X.dualComparison.hom ▷ m ≫ X.rightAdjunction.counit =
      l ◁ (𝟙 m) ≫ X.leftUnit.inv := by
  have hunit : asIso X.leftUnit.hom = X.leftUnit := Iso.ext rfl
  simpa only [dualComparison, ← X.leftUnit_hom, hunit] using
    functorDualComparison_rightEvaluation X.leftAdjunction X.rightAdjunction

/-- The chosen dual comparison commutes with the first original evaluation and second unit. -/
theorem dualComparison_leftEvaluation :
    X.rightAdjunction.unit ≫ (𝟙 m) ▷ r =
      X.leftEvaluation.inv ≫ m ◁ X.dualComparison.hom := by
  have hunit : asIso X.rightUnit.hom = X.rightUnit := Iso.ext rfl
  simpa only [dualComparison, leftEvaluation, ← X.rightUnit_hom, hunit] using
    functorDualComparison_leftEvaluation X.leftAdjunction X.rightAdjunction

@[simp]
theorem leftEvaluation_hom : X.leftEvaluation.hom = X.leftAdjunction.counit := by
  simp [leftEvaluation]

@[simp]
theorem rightEvaluation_hom : X.rightEvaluation.hom = X.rightAdjunction.counit := by
  simp [rightEvaluation]

/-- The constructed inverse of the first evaluation satisfies its first triangle law. -/
theorem leftEvaluation_hom_inv_id :
    X.leftAdjunction.counit ≫ X.leftEvaluation.inv = 𝟙 (m ≫ l) := by
  rw [← X.leftEvaluation_hom]
  exact X.leftEvaluation.hom_inv_id

/-- The constructed inverse of the first evaluation satisfies its second triangle law. -/
theorem leftEvaluation_inv_hom_id :
    X.leftEvaluation.inv ≫ X.leftAdjunction.counit = 𝟙 (𝟙 a) := by
  rw [← X.leftEvaluation_hom]
  exact X.leftEvaluation.inv_hom_id

/-- The constructed inverse of the second evaluation satisfies its first triangle law. -/
theorem rightEvaluation_hom_inv_id :
    X.rightAdjunction.counit ≫ X.rightEvaluation.inv = 𝟙 (r ≫ m) := by
  rw [← X.rightEvaluation_hom]
  exact X.rightEvaluation.hom_inv_id

/-- The constructed inverse of the second evaluation satisfies its second triangle law. -/
theorem rightEvaluation_inv_hom_id :
    X.rightEvaluation.inv ≫ X.rightAdjunction.counit = 𝟙 (𝟙 b) := by
  rw [← X.rightEvaluation_hom]
  exact X.rightEvaluation.inv_hom_id

@[simp]
theorem dualComparison_hom :
    X.dualComparison.hom =
      (ρ_ l).inv ≫ l ◁ X.rightAdjunction.unit ≫ (α_ l m r).inv ≫
        X.leftUnit.inv ▷ r ≫ (λ_ r).hom := by
  simp [dualComparison, functorDualComparison, ← X.leftUnit_hom]

end MoritaEvaluationData

end MoritaData

end CategoryTheory.Bicategory.Adjunction
