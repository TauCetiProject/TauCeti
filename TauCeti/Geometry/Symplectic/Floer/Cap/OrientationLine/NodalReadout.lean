/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.PlaneReadout
import TauCeti.Algebra.Homology.Monoidal.Preadditive

/-!
# The readout of the stationary nodal functional

The comparison between the Floer complex of a closed symplectic manifold of dimension `2n` and the
Morse complex passes through a nodal map `𝒩 : CF ⟶ CF`, which counts pairs of planes, a positive
plane asymptotic to an orbit `x` and a negative plane asymptotic to an orbit `y`, matched at their
marked points. Its external kernel is

`E_𝒩 = C⁺_x ⊗ C⁻_y ⊗ V∨`,

where `C⁺_x = o_x ⊗ λ` and `C⁻_y = λ' ⊗ o_y∨` are the cap lines of
`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic`, `λ` is a fixed line of degree `n`
paired with `λ'` into the complex orientation line `V` of the tangent space at the node, a line of
even degree `2n`, and `V∨` is the dual of `V`. This is the kernel `U ⊗ C⁻_y ⊗ V∨` of the
negative-plane map with `U = C⁺_x`, so the negative-plane readout
(`TauCeti.Floer.negativePlaneReadout`) reads a functional on `E_𝒩` as an operator
`(o_x ⊗ λ) ⊗ λ∨ ⟶ o_y` (`TauCeti.Floer.negativePlaneOperator`). The line `o_x` is identified with
`(o_x ⊗ λ) ⊗ λ∨` by inserting the coevaluation `R[0] ⟶ λ ⊗ λ∨`, which sends `x` to `(x ⊗ e) ⊗ e*`
for a basis vector `e` of `λ`: this identification is positive.

On the **stationary fibre**, where `x = y` and both planes are constant, the unscaled functional
is the cap pairing `γ : C⁺_x ⊗ C⁻_x ⟶ V` (`TauCeti.Floer.capPairing`), contracted with `V∨` by
the right evaluation of `V` (`TauCeti.Floer.stationaryNodalFunctional`). This file computes its
readout.

* **In a symmetric monoidal category.** For an exact pairing of `o` and `o'`, a pairing `P` of `λ`
  and `λ'` twisted by `V`, and any `κ : V ⊗ W ⟶ 𝟙`, the cap pairing followed by `κ` factors as:
  move `o'` past `W`, contract `λ ⊗ (λ' ⊗ W)` by interchanging `λ` and `λ'`, evaluating `P` and
  applying `κ`, and finally take the right evaluation of `o`
  (`TauCeti.Floer.associator_inv_comp_capPairing_evaluation_whiskerRight_comp`). Both sides feed
  the same inputs, in the same order, to the evaluation of `o`, to `P` and to `κ`, and this is how
  the symmetric structure identifies them.
* **The stationary readout.** For cochain complexes of modules, the contraction of
  `λ ⊗ (λ' ⊗ V∨)` is the right evaluation of `λ` after the line readout `λ' ⊗ V∨ ≅ λ∨`
  (`TauCeti.Floer.whiskerLeft_negativePlaneLineReadout_hom_comp_linearHomComplexRightEvaluation`).
  So the operator of the stationary functional is the right evaluation of `λ` on
  `(o ⊗ λ) ⊗ λ∨`, followed by the right unitor
  (`TauCeti.Floer.negativePlaneOperator_stationaryNodalFunctional`): the functional is the
  identity functional of `o` after contracting `λ ⊗ λ∨`.
* **The coefficient `(-1)^n`.** Read through the positive identification of `o` with
  `(o ⊗ λ) ⊗ λ∨`, the operator is the dimension of `λ` times the identity of `o`, the dimension of a
  finite free complex being its Euler characteristic
  (`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional`). For the
  line `λ` of degree `n`, in cochain degree `-n`, this is `(-1)^n` times the identity
  (`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line`),
  so a further factor `(-1)^n` on the nodal family makes its stationary fibre read as the identity.

On positive bases this is the computation of the coefficients: the cap pairing has coefficient
`(-1)^(μ + n)` on `(x ⊗ e) ⊗ (e' ⊗ x*)` (`TauCeti.Floer.ιTensorObj_capPairing_evaluation_f_of_eq`),
the identity functional of `o_x`, in homological degree `μ`, has coefficient `(-1)^μ` on
`x ⊗ x*`, and their ratio is `(-1)^n`.

## Main definitions

* `TauCeti.Floer.stationaryNodalFunctional`: the cap pairing on `C⁺ ⊗ C⁻ ⊗ V∨`, contracted with
  `V∨`.

## Main results

* `TauCeti.Floer.associator_inv_comp_capPairing_evaluation_whiskerRight_comp`: the cap pairing
  followed by a contraction of `V` factors through the right evaluation of `o`.
* `TauCeti.Floer.negativePlaneOperator_stationaryNodalFunctional`: the operator of the stationary
  functional is the right evaluation of `λ`.
* `TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional` and
  `TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line`:
  through the positive identification of `o` with `(o ⊗ λ) ⊗ λ∨`, it is the Euler characteristic
  of `λ` times the identity, `(-1)^n` for a line of degree `n`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, Publ. Newton Inst. 8 (1996), on the PSS maps and their composites.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  AMS Colloquium Publications 52, 2012, on the determinant lines of Fredholm operators.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 2.10 and 4.7, on exact pairings and dimensions in symmetric
  categories.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex

namespace TauCeti.Floer

section Symmetric

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- **The cap pairing followed by a contraction of `V`.** For an exact pairing of `o` and `o'`, a
pairing `P` of `λ` and `λ'` twisted by `V`, and a morphism `κ : V ⊗ W ⟶ 𝟙`, the cap pairing
`C⁺ ⊗ C⁻ ⟶ V` on `C⁺ ⊗ (C⁻ ⊗ W)` followed by `κ` moves `o'` past `W`, contracts
`λ ⊗ (λ' ⊗ W)` by interchanging `λ` and `λ'`, evaluating `P` and applying `κ`, and then takes the
right evaluation `o ⊗ o' ⟶ 𝟙` of `o`. -/
theorem associator_inv_comp_capPairing_evaluation_whiskerRight_comp (O O' : C) [ExactPairing O O']
    {L L' V W : C} (P : TwistedPairing L L' V) (κ : V ⊗ W ⟶ 𝟙_ C) :
    (α_ (O ⊗ L) (L' ⊗ O') W).inv ≫ (capPairing O O' P).evaluation ▷ W ≫ κ =
      (O ⊗ L) ◁ ((α_ L' O' W).hom ≫ L' ◁ (β_ O' W).hom ≫ (α_ L' W O').inv) ≫
        (α_ (O ⊗ L) (L' ⊗ W) O').inv ≫
          ((α_ O L (L' ⊗ W)).hom ≫
            O ◁ ((α_ L L' W).inv ≫ ((β_ L L').hom ≫ P.evaluation) ▷ W ≫ κ) ≫ (ρ_ O).hom) ▷ O' ≫
            (β_ O O').hom ≫ ε_ O O' := by
  -- Contracting `o' ⊗ o` and `λ ⊗ (λ' ⊗ W)` commute, as they act on disjoint factors.
  have hd : ∀ (K : L ⊗ (L' ⊗ W) ⟶ 𝟙_ C), (α_ O' (O ⊗ L) (L' ⊗ W)).hom ≫
      O' ◁ ((α_ O L (L' ⊗ W)).hom ≫ O ◁ K ≫ (ρ_ O).hom) ≫ ε_ O O' =
        ((α_ O' O L).inv ≫ ε_ O O' ▷ L ≫ (λ_ L).hom) ▷ (L' ⊗ W) ≫ K := fun K => by
    calc _ = 𝟙 _ ⊗≫ ((O' ⊗ O) ◁ K ≫ ε_ O O' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (ε_ O O' ▷ (L ⊗ (L' ⊗ W)) ≫ 𝟙_ C ◁ K) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal
  -- Move `o'` past the contraction of the `λ`-lines, split its braiding with
  -- `(o ⊗ λ) ⊗ (λ' ⊗ W)` into crossings and contract `o' ⊗ o` first.
  rw [braiding_naturality_left_assoc, braiding_tensor_left_hom_assoc (O ⊗ L) (L' ⊗ W) O',
    braiding_tensor_left_hom L' W O', hd]
  -- The two crossings of `o'` with `W` cancel.
  have hc : (O ⊗ L) ◁ ((α_ L' O' W).hom ≫ L' ◁ (β_ O' W).hom ≫ (α_ L' W O').inv) ≫
      (α_ (O ⊗ L) (L' ⊗ W) O').inv ≫ (α_ (O ⊗ L) (L' ⊗ W) O').hom ≫
        (O ⊗ L) ◁ ((α_ L' W O').hom ≫ L' ◁ (β_ W O').hom ≫ (α_ L' O' W).inv ≫
          (β_ L' O').hom ▷ W ≫ (α_ O' L' W).hom) =
      (O ⊗ L) ◁ ((β_ L' O').hom ▷ W ≫ (α_ O' L' W).hom) := by
    calc _ = 𝟙 _ ⊗≫ ((O ⊗ L) ◁ (L' ◁ ((β_ O' W).hom ≫ (β_ W O').hom))) ⊗≫
          ((O ⊗ L) ◁ ((β_ L' O').hom ▷ W ≫ (α_ O' L' W).hom)) := by monoidal
      _ = _ := by rw [SymmetricCategory.symmetry]; monoidal
  -- Slide the crossing of `λ` and `λ'` back past the contraction `D` of `o' ⊗ o`, where it
  -- becomes the crossing of `o ⊗ λ` and `λ'`, and cancel the crossings of `λ'` and `o'`.
  set D := (β_ (O ⊗ L) O').hom ≫ (α_ O' O L).inv ≫ ε_ O O' ▷ L ≫ (λ_ L).hom
  have hs : D ▷ L' ≫ (β_ L L').hom = (α_ (O ⊗ L) O' L').hom ≫ (O ⊗ L) ◁ (β_ O' L').hom ≫
      (α_ (O ⊗ L) L' O').inv ≫ (β_ (O ⊗ L) L').hom ▷ O' ≫ (α_ L' (O ⊗ L) O').hom ≫ L' ◁ D := by
    rw [braiding_naturality_left, braiding_tensor_left_hom_assoc]
  rw [capPairing_evaluation, braiding_tensor_right_hom, reassoc_of% hc]
  calc _ = (α_ (O ⊗ L) (L' ⊗ O') W).inv ≫ ((α_ (O ⊗ L) L' O').inv ≫ (β_ (O ⊗ L) L').hom ▷ O' ≫
          (α_ L' (O ⊗ L) O').hom ≫ L' ◁ D) ▷ W ≫ P.evaluation ▷ W ≫ κ := by
        simp only [D]
        monoidal
    _ = (O ⊗ L) ◁ (((β_ L' O').hom ≫ (β_ O' L').hom) ▷ W) ⊗≫ ((α_ (O ⊗ L) L' O').inv ≫
          (β_ (O ⊗ L) L').hom ▷ O' ≫ (α_ L' (O ⊗ L) O').hom ≫ L' ◁ D) ▷ W ⊗≫
            P.evaluation ▷ W ≫ κ := by
        rw [SymmetricCategory.symmetry]
        monoidal
    _ = (O ⊗ L) ◁ ((β_ L' O').hom ▷ W) ⊗≫ (D ▷ L' ≫ (β_ L L').hom) ▷ W ⊗≫
          P.evaluation ▷ W ≫ κ := by
        rw [hs]
        monoidal
    _ = _ := by
        simp only [D, comp_whiskerRight, Category.assoc]
        monoidal

end Symmetric

section Complexes

universe v

variable {R : Type v} [CommRing R] (O : CochainComplex (ModuleCat.{v} R) ℤ)
  [IsIso (linearHomComplexDualTensor R O O)]
  {L L' V : CochainComplex (ModuleCat.{v} R) ℤ} (P : TwistedPairing L L' V)

/-- The **stationary nodal functional** on the nodal kernel `C⁺ ⊗ ((λ' ⊗ o∨) ⊗ V∨)` of a single
orbit: the cap pairing `C⁺ ⊗ C⁻ ⟶ V`, contracted with `V∨` by the right evaluation of `V`. -/
noncomputable def stationaryNodalFunctional :
    (O ⊗ L) ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _ :=
  (α_ (O ⊗ L) (L' ⊗ linearDual R O) (linearDual R V)).inv ≫
    (capPairing O (linearHomComplex R O (𝟙_ _)) P).evaluation ▷ linearDual R V ≫
      linearHomComplexRightEvaluation R V

/-- The stationary nodal functional regroups `C⁺ ⊗ (C⁻ ⊗ V∨)`, applies the cap pairing and takes
the right evaluation of `V`. -/
theorem stationaryNodalFunctional_def :
    stationaryNodalFunctional O P =
      (α_ (O ⊗ L) (L' ⊗ linearDual R O) (linearDual R V)).inv ≫
        (capPairing O (linearHomComplex R O (𝟙_ _)) P).evaluation ▷ linearDual R V ≫
          linearHomComplexRightEvaluation R V :=
  (rfl)

variable [IsIso (linearHomComplexDualTensor R L L)] [IsIso (linearHomComplexDualTensor R V V)]
  (hV : linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _)
  [∀ p, Module.IsReflexive R (O.X p)]

/-- **The readout of the stationary nodal functional.** Read through the negative-plane readout
with `U = o ⊗ λ`, the stationary nodal functional is the operator `(o ⊗ λ) ⊗ λ∨ ⟶ o` that
contracts `λ ⊗ λ∨` by the right evaluation of `λ`. -/
theorem negativePlaneOperator_stationaryNodalFunctional :
    negativePlaneOperator P hV (stationaryNodalFunctional O P) =
      (α_ O L (linearDual R L)).hom ≫ O ◁ linearHomComplexRightEvaluation R L ≫ (ρ_ O).hom := by
  rw [negativePlaneOperator_def, ← Equiv.eq_symm_apply,
    linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp, Iso.inv_comp_eq,
    stationaryNodalFunctional_def]
  refine (associator_inv_comp_capPairing_evaluation_whiskerRight_comp O
    (linearHomComplex R O (𝟙_ _)) P (linearHomComplexRightEvaluation R V)).trans ?_
  rw [negativePlaneReadout_hom, linearHomComplexRightEvaluation_def O,
    ← whiskerLeft_negativePlaneLineReadout_hom_comp_linearHomComplexRightEvaluation P hV,
    exactPairing_evaluation_eq_linearHomComplexEvaluation]
  monoidal

/-- **The stationary nodal operator is the Euler characteristic of `λ`.** If `λ` has a finite basis
`b p` of each term and vanishes outside the finite set of degrees `S`, then the operator of the
stationary nodal functional, precomposed with the insertion
`o ≅ o ⊗ R[0] ⟶ o ⊗ (λ ⊗ λ∨) ≅ (o ⊗ λ) ⊗ λ∨` of the coevaluation of `λ`, is
`∑ₚ (-1)^p rank λᵖ` times the identity of `o`. -/
theorem rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional {ι : ℤ → Type*}
    [∀ p, Fintype (ι p)] (b : ∀ p, Module.Basis (ι p) R (L.X p)) (S : Finset ℤ)
    (hS : ∀ p ∉ S, IsZero (L.X p)) :
    (ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫ (α_ O L (linearDual R L)).inv ≫
        negativePlaneOperator P hV (stationaryNodalFunctional O P) =
      (∑ p ∈ S, (p.negOnePow : ℤ) * Fintype.card (ι p)) • 𝟙 O := by
  rw [negativePlaneOperator_stationaryNodalFunctional, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc,
    linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation b S hS, whiskerLeft_zsmul,
    whiskerLeft_id, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Iso.inv_hom_id]

/-- **The stationary nodal operator is `(-1)^n` times the identity.** If `λ` is a line of degree
`n`, free of rank one in cochain degree `-n` and zero in every other degree, then the operator of
the stationary nodal functional, read on `o` through the positive identification
`o ≅ (o ⊗ λ) ⊗ λ∨` given by the coevaluation of `λ`, is `(-1)^n` times the identity of `o`. -/
theorem rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line
    {ι : ℤ → Type*} [∀ p, Fintype (ι p)] (b : ∀ p, Module.Basis (ι p) R (L.X p)) {n : ℤ}
    (hn : Fintype.card (ι (-n)) = 1) (hL : ∀ p ≠ -n, IsZero (L.X p)) :
    (ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫ (α_ O L (linearDual R L)).inv ≫
        negativePlaneOperator P hV (stationaryNodalFunctional O P) =
      n.negOnePow • 𝟙 O := by
  rw [rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional O P hV b {-n}
    (fun p hp => hL p (Finset.notMem_singleton.mp hp)), Finset.sum_singleton, hn,
    Int.negOnePow_neg, Nat.cast_one, mul_one, Units.smul_def]

end Complexes

end TauCeti.Floer
