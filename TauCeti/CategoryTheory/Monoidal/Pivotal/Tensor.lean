/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.PartialTrace
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Pivotal traces and dimensions of tensor products

In a pivotal category, the pivotal pairing `pivotalExactPairing (X ⊗ Y)` is the tensor product of
the pivotal pairings of `Y` and of `X`, transported along the comparison
`rightDualTensorIso X Y : (X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. This is where the monoidality of the pivotal
structure enters. Consequently the trace of a tensor product `f ⊗ₘ g` is computed by two nested
loops.

For the left trace the loop of `f` lies inside the loop of `g`, so the scalar `leftTrace f` acts
on `Y` from the left:
`leftTrace (f ⊗ₘ g) = leftTrace ((λ_ Y).inv ≫ leftTrace f ▷ Y ≫ (λ_ Y).hom ≫ g)`. A scalar acting
on `Y` from the right can be moved out of the left trace, so whenever the left and right actions
of `leftTrace f` on `Y` agree, the left trace is multiplicative:
`leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g`. Symmetrically, the right trace is
multiplicative whenever `rightTrace g` acts on `X` in the same way from both sides.

The two actions of a scalar need not agree in a general monoidal category, so the hypothesis
cannot be dropped in general. The actions do agree in a braided category, where the left and right
traces and dimensions are therefore multiplicative without further hypotheses.

## Main declarations

* `TauCeti.pivotalExactPairing_tensor_evaluation` and
  `TauCeti.pivotalExactPairing_tensor_coevaluation`: the pivotal pairing of `X ⊗ Y` is the tensor
  product of the pivotal pairings, up to `rightDualTensorIso X Y`, which is therefore also a
  comparison of left duals (`TauCeti.rightDualTensorIso_hom_eq_leftMate`);
* `TauCeti.leftTrace_tensorObj`, `TauCeti.leftTrace_leftPartialTrace`,
  `TauCeti.leftPartialTrace_tensorObj`, `TauCeti.rightTrace_tensorObj`,
  `TauCeti.leftTrace_tensorHom` and `TauCeti.rightTrace_tensorHom`: the traces of endomorphisms of
  `X ⊗ Y` via partial trace, iterated left partial trace over `X₁ ⊗ X₂`, and traces of `f ⊗ₘ g` as
  nested loops;
* `TauCeti.leftPartialTraceIterate`: successive single-factor contractions along a tensor power
  with an open boundary;
* `TauCeti.leftTrace_whiskerLeft_comp` and `TauCeti.rightTrace_whiskerRight_comp`: tracing out
  the whiskering factor of `(W ◁ f) ≫ g` or `(f ▷ W) ≫ g`;
* `TauCeti.leftTrace_tensorHom_eq_comp`, `TauCeti.rightTrace_tensorHom_eq_comp`,
  `TauCeti.leftDim_tensor_eq_comp` and `TauCeti.rightDim_tensor_eq_comp`: multiplicativity of the
  traces and dimensions when the relevant scalar acts in the same way from both sides;
* `TauCeti.leftTrace_tensorHom_eq_comp_of_braided` and its companions: multiplicativity in a
  braided pivotal category.

## References

* M. Bärenz, J. Barrett, *Dichromatic State Sum Models for Four-Manifolds from Pivotal Functors*,
  [doi:10.1007/s00220-017-3012-9](https://doi.org/10.1007/s00220-017-3012-9), pp. 667–670

* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937), §2.1
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The evaluation of the pivotal pairing of `X ⊗ Y` is that of the tensor product of the pivotal
pairings of `Y` and of `X`, after the comparison `rightDualTensorIso X Y : (X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem pivotalExactPairing_tensor_evaluation (X Y : C) :
    @evaluation C _ _ (X ⊗ Y)ᘁ (X ⊗ Y) (pivotalExactPairing (X ⊗ Y)) =
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
        @evaluation C _ _ (Yᘁ ⊗ Xᘁ) (X ⊗ Y)
          (@tensor C _ _ Yᘁ Xᘁ Y X (pivotalExactPairing Y) (pivotalExactPairing X)) := by
  -- Monoidality of the pivotal structure, with the tensor comparison of the double right dual
  -- functor unfolded. The two sides differ only in how the target `(X ⊗ Y)ᘁᘁ` is written.
  have hφ : (pivotalIsoApp (X ⊗ Y)).hom = ((pivotalIsoApp X).hom ⊗ₘ (pivotalIsoApp Y).hom) ≫
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ := by
    rw [pivotalIsoApp_tensor_hom, doubleRightDualFunctor_μ]
    rfl
  -- The evaluation of the tensor product of the pivotal pairings, written with the canonical
  -- pairing of `Yᘁ ⊗ Xᘁ`: transporting along `rightDualTensorIso Yᘁ Xᘁ` gives the tensor product
  -- of the canonical pairings, and the rest is coherence plus one interchange.
  have hε : (((pivotalIsoApp X).hom ⊗ₘ (pivotalIsoApp Y).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Yᘁ : C) ⊗ (Xᘁ : C))ᘁ : C) =
      @evaluation C _ _ (Yᘁ ⊗ Xᘁ) (X ⊗ Y)
        (@tensor C _ _ Yᘁ Xᘁ Y X (pivotalExactPairing Y) (pivotalExactPairing X)) := by
    rw [comp_whiskerRight, Category.assoc, rightDualTensorIso_inv_whiskerRight_evaluation,
      tensor_evaluation,
      @tensor_evaluation C _ _ _ _ _ _ (pivotalExactPairing Y) (pivotalExactPairing X),
      pivotalExactPairing_evaluation, pivotalExactPairing_evaluation, tensorHom_def']
    calc _ = 𝟙 _ ⊗≫ X ◁ (pivotalIsoApp Y).hom ▷ (Yᘁ : C) ▷ (Xᘁ : C) ⊗≫
          ((pivotalIsoApp X).hom ▷ (((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ≫
            ((Xᘁ : C)ᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ▷ (Xᘁ : C) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (pivotalIsoApp Y).hom ▷ (Yᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (X ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (pivotalIsoApp X).hom ▷ 𝟙_ C) ▷ (Xᘁ : C) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by rw [whisker_exchange]
      _ = _ := by monoidal
  calc _ = (pivotalIsoApp (X ⊗ Y)).hom ▷ ((X ⊗ Y)ᘁ : C) ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) := pivotalExactPairing_evaluation _
    _ = (((pivotalIsoApp X).hom ⊗ₘ (pivotalIsoApp Y).hom) ≫
          (rightDualTensorIso Yᘁ Xᘁ).inv) ▷ ((X ⊗ Y)ᘁ : C) ≫
        ((rightDualTensorIso X Y).hom)ᘁ ▷ ((X ⊗ Y)ᘁ : C) ≫
        ε_ ((X ⊗ Y)ᘁ : C) (((X ⊗ Y)ᘁ : C)ᘁ : C) := by
      rw [hφ, ← Category.assoc, comp_whiskerRight, Category.assoc]
    _ = (((pivotalIsoApp X).hom ⊗ₘ (pivotalIsoApp Y).hom) ≫
          (rightDualTensorIso Yᘁ Xᘁ).inv) ▷ ((X ⊗ Y)ᘁ : C) ≫
        _ ◁ (rightDualTensorIso X Y).hom ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Yᘁ : C) ⊗ (Xᘁ : C))ᘁ : C) := by
      rw [rightAdjointMate_comp_evaluation]
    _ = (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
        (((pivotalIsoApp X).hom ⊗ₘ (pivotalIsoApp Y).hom) ≫
          (rightDualTensorIso Yᘁ Xᘁ).inv) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Yᘁ : C) ⊗ (Xᘁ : C))ᘁ : C) :=
      (whisker_exchange_assoc _ _ _).symm
    _ = _ := by rw [hε]

/-- The comparison `rightDualTensorIso X Y : (X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` of right duals is also the
comparison of left duals of `X ⊗ Y`, for the pivotal pairing of `X ⊗ Y` and the tensor product of
the pivotal pairings of `Y` and of `X`. -/
theorem rightDualTensorIso_hom_eq_leftMate (X Y : C) :
    (rightDualTensorIso X Y).hom =
      leftMate (@tensor C _ _ Yᘁ Xᘁ Y X (pivotalExactPairing Y) (pivotalExactPairing X))
        (pivotalExactPairing (X ⊗ Y)) (𝟙 (X ⊗ Y)) :=
  @leftDualHom_ext C _ _ _ _ _
    (@tensor C _ _ Yᘁ Xᘁ Y X (pivotalExactPairing Y) (pivotalExactPairing X)) _ _ (by
      rw [leftMate_comp_evaluation, id_whiskerRight, Category.id_comp,
        pivotalExactPairing_tensor_evaluation])

/-- The coevaluation of the pivotal pairing of `X ⊗ Y`, followed by the comparison
`rightDualTensorIso X Y : (X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, is the coevaluation of the tensor product of the
pivotal pairings of `Y` and of `X`. -/
@[reassoc]
theorem pivotalExactPairing_tensor_coevaluation (X Y : C) :
    @coevaluation C _ _ (X ⊗ Y)ᘁ (X ⊗ Y) (pivotalExactPairing (X ⊗ Y)) ≫
        (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      @coevaluation C _ _ (Yᘁ ⊗ Xᘁ) (X ⊗ Y)
        (@tensor C _ _ Yᘁ Xᘁ Y X (pivotalExactPairing Y) (pivotalExactPairing X)) := by
  -- `rightDualTensorIso X Y` is the comparison of the two pairings as left duals of `X ⊗ Y`,
  -- which carries one coevaluation to the other.
  rw [rightDualTensorIso_hom_eq_leftMate, coevaluation_comp_leftMate,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **Partial-trace decomposition of the left trace**: the left trace of `h : X ⊗ Y ⟶ X ⊗ Y` is the
left trace on `Y` of the left partial trace of `h` over `X`. -/
theorem leftTrace_tensorObj {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    leftTrace h = leftTrace (leftPartialTrace h) := by
  rw [leftTrace_def, leftTrace_def, leftPartialTrace_def,
    ← rightDualTensorIso_hom_whiskerRight_evaluation,
    whisker_exchange_assoc, pivotalExactPairing_tensor_coevaluation_assoc,
    @ExactPairing.tensor_coevaluation C _ _ _ _ _ _ (pivotalExactPairing Y)
      (pivotalExactPairing X),
    ExactPairing.tensor_evaluation]
  monoidal

/-- Taking the left trace of the left partial trace recovers the left trace on `X ⊗ Y`. -/
@[simp]
theorem leftTrace_leftPartialTrace {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    leftTrace (leftPartialTrace h) = leftTrace h :=
  (leftTrace_tensorObj h).symm

/-- **Iterated left partial trace**: tracing out a tensor product `X₁ ⊗ X₂` is the same as
tracing out `X₁` first and then `X₂`. -/
theorem leftPartialTrace_tensorObj {X₁ X₂ Y Z : C} (h : (X₁ ⊗ X₂) ⊗ Y ⟶ (X₁ ⊗ X₂) ⊗ Z) :
    leftPartialTrace h =
      leftPartialTrace (X := X₂)
        (leftPartialTrace (X := X₁) ((α_ X₁ X₂ Y).inv ≫ h ≫ (α_ X₁ X₂ Z).hom)) := by
  rw [leftPartialTrace_def, leftPartialTrace_def, leftPartialTrace_def]
  calc
    _ = (λ_ Y).inv ≫
          (@coevaluation C _ _ (X₁ ⊗ X₂)ᘁ (X₁ ⊗ X₂) (pivotalExactPairing (X₁ ⊗ X₂)) ≫
            (rightDualTensorIso X₁ X₂).hom ▷ (X₁ ⊗ X₂)) ▷ Y ≫
          (α_ (X₂ᘁ ⊗ X₁ᘁ) (X₁ ⊗ X₂) Y).hom ≫
            (X₂ᘁ ⊗ X₁ᘁ) ◁ h ≫
          (α_ (X₂ᘁ ⊗ X₁ᘁ) (X₁ ⊗ X₂) Z).inv ≫
          ((rightDualTensorIso X₁ X₂).inv ▷ (X₁ ⊗ X₂) ≫ ε_ (X₁ ⊗ X₂) (X₁ ⊗ X₂)ᘁ) ▷ Z ≫
            (λ_ Z).hom := by
      calc
        _ = (λ_ Y).inv ≫
              @coevaluation C _ _ (X₁ ⊗ X₂)ᘁ (X₁ ⊗ X₂) (pivotalExactPairing (X₁ ⊗ X₂)) ▷ Y ≫
              (α_ (X₁ ⊗ X₂)ᘁ (X₁ ⊗ X₂) Y).hom ≫
              ((X₁ ⊗ X₂)ᘁ ◁ h ≫ (rightDualTensorIso X₁ X₂).hom ▷ ((X₁ ⊗ X₂) ⊗ Z)) ≫
              (rightDualTensorIso X₁ X₂).inv ▷ ((X₁ ⊗ X₂) ⊗ Z) ≫
              (α_ (X₁ ⊗ X₂)ᘁ (X₁ ⊗ X₂) Z).inv ≫ ε_ (X₁ ⊗ X₂) (X₁ ⊗ X₂)ᘁ ▷ Z ≫ (λ_ Z).hom := by
          simp
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    _ = _ := by
      rw [pivotalExactPairing_tensor_coevaluation,
        @ExactPairing.tensor_coevaluation C _ _ _ _ _ _ (pivotalExactPairing X₂)
          (pivotalExactPairing X₁),
        ← rightDualTensorIso_hom_whiskerRight_evaluation, inv_hom_whiskerRight_assoc,
        ExactPairing.tensor_evaluation]
      monoidal

/-- Close the leading `n` copies of `X` one at a time, leaving the boundary open. Each step
reassociates the input and output to expose the first copy of `X`. -/
noncomputable def leftPartialTraceIterate (X : C) {Y Z : C} :
    (n : ℕ) → (tensorPow X n ⊗ Y ⟶ tensorPow X n ⊗ Z) → (Y ⟶ Z)
  | 0, h => (λ_ Y).inv ≫ h ≫ (λ_ Z).hom
  | n + 1, h => leftPartialTraceIterate X n
      (leftPartialTrace (X := X)
        ((α_ X (tensorPow X n) Y).inv ≫ h ≫ (α_ X (tensorPow X n) Z).hom))

/-- A zero-length contraction removes the tensor unit using the boundary unitors. -/
@[simp]
theorem leftPartialTraceIterate_zero (X : C) {Y Z : C} (h : 𝟙_ C ⊗ Y ⟶ 𝟙_ C ⊗ Z) :
    leftPartialTraceIterate X 0 h = (λ_ Y).inv ≫ h ≫ (λ_ Z).hom :=
  (rfl)

/-- A successor-length contraction first closes the exposed copy of `X`. -/
theorem leftPartialTraceIterate_succ (X : C) {Y Z : C} (n : ℕ)
    (h : tensorPow X (n + 1) ⊗ Y ⟶ tensorPow X (n + 1) ⊗ Z) :
    leftPartialTraceIterate X (n + 1) h =
      leftPartialTraceIterate X n
        (leftPartialTrace (X := X)
          ((α_ X (tensorPow X n) Y).inv ≫ h ≫ (α_ X (tensorPow X n) Z).hom)) :=
  (rfl)

/-- Successive single-factor contractions agree with closing the whole tensor power. -/
theorem leftPartialTraceIterate_eq_leftPartialTrace (X : C) {Y Z : C} (n : ℕ)
    (h : tensorPow X n ⊗ Y ⟶ tensorPow X n ⊗ Z) :
    leftPartialTraceIterate X n h = leftPartialTrace h := by
  induction n with
  | zero => rw [leftPartialTraceIterate_zero, leftPartialTrace_unit]
  | succ n ih =>
    rw [leftPartialTraceIterate_succ, ih, leftPartialTrace_tensorObj h]

/-- **Partial-trace decomposition of the right trace**: the right trace of `h : X ⊗ Y ⟶ X ⊗ Y` is
the right trace on `X` of the right partial trace of `h` over `Y`. -/
theorem rightTrace_tensorObj {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    rightTrace h = rightTrace ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
      h ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫ X ◁ @evaluation C _ _ Yᘁ Y (pivotalExactPairing Y) ≫
        (ρ_ X).hom) := by
  rw [rightTrace_def, rightTrace_def, pivotalExactPairing_tensor_evaluation,
    ← whisker_exchange_assoc, coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc,
    ExactPairing.tensor_coevaluation,
    @ExactPairing.tensor_evaluation C _ _ _ _ _ _ (pivotalExactPairing Y)
      (pivotalExactPairing X)]
  monoidal

/-- **Tracing out a left whiskering factor.** The left trace of `(W ◁ f) ≫ g` is the left trace of
`f` followed by the left partial trace of `g` over `W`. -/
theorem leftTrace_whiskerLeft_comp (W : C) {X Y : C} (f : X ⟶ Y) (g : W ⊗ Y ⟶ W ⊗ X) :
    leftTrace ((W ◁ f) ≫ g) = leftTrace (f ≫ leftPartialTrace g) := by
  rw [leftTrace_tensorObj, leftPartialTrace_whiskerLeft_comp]

/-- **Tracing out a right whiskering factor.** The right trace of `(f ▷ W) ≫ g` is the right trace
of `f` followed by the right partial trace of `g` over `W`. -/
theorem rightTrace_whiskerRight_comp (W : C) {X Y : C} (f : X ⟶ Y) (g : Y ⊗ W ⟶ X ⊗ W) :
    rightTrace ((f ▷ W) ≫ g) = rightTrace (f ≫ (ρ_ Y).inv ≫ Y ◁ η_ W Wᘁ ≫ (α_ Y W Wᘁ).inv ≫
      g ▷ Wᘁ ≫ (α_ X W Wᘁ).hom ≫ X ◁ @evaluation C _ _ Wᘁ W (pivotalExactPairing W) ≫
        (ρ_ X).hom) := by
  rw [rightTrace_tensorObj]
  congr 1
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- **The left trace of a tensor product** is a nested loop: the left trace of `f` acts on `Y`
from the left, inside the left trace of `g`. -/
theorem leftTrace_tensorHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (f ⊗ₘ g) = leftTrace ((λ_ Y).inv ≫ leftTrace f ▷ Y ≫ (λ_ Y).hom ≫ g) := by
  -- Replace the dual `(X ⊗ Y)ᘁ` by `Yᘁ ⊗ Xᘁ` with the tensor product pairings.
  rw [leftTrace_def, ← rightDualTensorIso_hom_whiskerRight_evaluation, whisker_exchange_assoc,
    pivotalExactPairing_tensor_coevaluation_assoc]
  refine (@ExactPairing.coevaluation_whiskerLeft_tensorHom_evaluation C _ _ _ _ _ _ _ _
    (pivotalExactPairing X) _ (pivotalExactPairing Y) _ f g).trans ?_
  rw [leftTrace_def, leftTrace_def]

/-- **The right trace of a tensor product** is a nested loop: the right trace of `g` acts on `X`
from the right, inside the right trace of `f`. -/
theorem rightTrace_tensorHom {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    rightTrace (f ⊗ₘ g) = rightTrace (f ≫ (ρ_ X).inv ≫ X ◁ rightTrace g ≫ (ρ_ X).hom) := by
  -- Replace the dual `(X ⊗ Y)ᘁ` by `Yᘁ ⊗ Xᘁ` with the tensor product pairings.
  rw [rightTrace_def, pivotalExactPairing_tensor_evaluation, ← whisker_exchange_assoc,
    coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc]
  refine (@ExactPairing.coevaluation_tensorHom_whiskerRight_evaluation C _ _ _ _ _ _ _ _
    (pivotalExactPairing X) _ (pivotalExactPairing Y) _ f g).trans ?_
  rw [rightTrace_def, rightTrace_def]

/-- **Multiplicativity of the left trace**: if the left trace of `f` acts on `Y` in the same way
from the left and from the right, then `leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g`. -/
theorem leftTrace_tensorHom_eq_comp {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y)
    (h : (λ_ Y).inv ≫ leftTrace f ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).inv ≫ Y ◁ leftTrace f ≫ (ρ_ Y).hom) :
    leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g := by
  rw [leftTrace_tensorHom, ← Category.assoc, ← Category.assoc, Category.assoc (λ_ Y).inv, h,
    leftTrace_comm, leftTrace_comp_whiskerLeft_scalar, scalar_comm]

/-- **Multiplicativity of the right trace**: if the right trace of `g` acts on `X` in the same way
from the left and from the right, then `rightTrace (f ⊗ₘ g) = rightTrace f ≫ rightTrace g`. -/
theorem rightTrace_tensorHom_eq_comp {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y)
    (h : (λ_ X).inv ≫ rightTrace g ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ rightTrace g ≫ (ρ_ X).hom) :
    rightTrace (f ⊗ₘ g) = rightTrace f ≫ rightTrace g := by
  rw [rightTrace_tensorHom, ← h, rightTrace_comm, Category.assoc, Category.assoc,
    rightTrace_scalar_whiskerRight_comp, scalar_comm]

/-- **Multiplicativity of the left dimension**: if the left dimension of `X` acts on `Y` in the
same way from the left and from the right, then `leftDim (X ⊗ Y) = leftDim X ≫ leftDim Y`. -/
theorem leftDim_tensor_eq_comp (X Y : C)
    (h : (λ_ Y).inv ≫ leftDim X ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).inv ≫ Y ◁ leftDim X ≫ (ρ_ Y).hom) :
    leftDim (X ⊗ Y) = leftDim X ≫ leftDim Y := by
  rw [← leftTrace_id, ← leftTrace_id, ← leftTrace_id, ← id_tensorHom_id,
    leftTrace_tensorHom_eq_comp _ _ (by rwa [leftTrace_id])]

/-- **Multiplicativity of the right dimension**: if the right dimension of `Y` acts on `X` in the
same way from the left and from the right, then `rightDim (X ⊗ Y) = rightDim X ≫ rightDim Y`. -/
theorem rightDim_tensor_eq_comp (X Y : C)
    (h : (λ_ X).inv ≫ rightDim Y ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ rightDim Y ≫ (ρ_ X).hom) :
    rightDim (X ⊗ Y) = rightDim X ≫ rightDim Y := by
  rw [← rightTrace_id, ← rightTrace_id, ← rightTrace_id, ← id_tensorHom_id,
    rightTrace_tensorHom_eq_comp _ _ (by rwa [rightTrace_id])]

section Braided

variable [BraidedCategory C]

/-- In a braided pivotal category, the left trace is multiplicative. -/
@[simp]
theorem leftTrace_tensorHom_eq_comp_of_braided {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    leftTrace (f ⊗ₘ g) = leftTrace f ≫ leftTrace g :=
  leftTrace_tensorHom_eq_comp f g (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom _ Y)

/-- In a braided pivotal category, the right trace is multiplicative. -/
@[simp]
theorem rightTrace_tensorHom_eq_comp_of_braided {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) :
    rightTrace (f ⊗ₘ g) = rightTrace f ≫ rightTrace g :=
  rightTrace_tensorHom_eq_comp f g (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom _ X)

/-- In a braided pivotal category, the left dimension is multiplicative. -/
@[simp]
theorem leftDim_tensor_eq_comp_of_braided (X Y : C) :
    leftDim (X ⊗ Y) = leftDim X ≫ leftDim Y :=
  leftDim_tensor_eq_comp X Y (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom _ Y)

/-- In a braided pivotal category, the right dimension is multiplicative. -/
@[simp]
theorem rightDim_tensor_eq_comp_of_braided (X Y : C) :
    rightDim (X ⊗ Y) = rightDim X ≫ rightDim Y :=
  rightDim_tensor_eq_comp X Y (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom _ X)

end Braided

end TauCeti
