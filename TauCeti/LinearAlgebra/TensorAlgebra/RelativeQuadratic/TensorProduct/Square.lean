/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.BinaryProduct
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.External

/-!
# The four components of the quadratic generator square of a product

For bases `A` and `B` with generator bimodules `V` and `W`, the product
generators are `(V ⊗ B) × (A ⊗ W)`. Balancing their square over `A ⊗ B`
gives two pure components and two independently labeled mixed components.
Both outer actions operate componentwise, so the splitting is linear over
the enveloping algebra of `A ⊗ B`.

## Source

The square induction principle, mixed decomposition and action formulas are adapted
from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation by The Tau Ceti
contributors, stages 24, 25 and 28 (final Git tree `6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct

variable (k A B V W : Type*) [CommRing k]

local notation "G" => GeneratorModule k A B V W
local notation "C" => A ⊗[k] B
local notation "U" => BalancedTensorProduct k C G G
local notation "mkG" => GeneratorModule.mk k A B V W

section Induction

variable {k A B V W} [Ring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V]
  [AddCommMonoid W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W]

/-- To check an additive predicate on the balanced generator square, it suffices to
check pairs of generators with pure tensors in all four coordinates. -/
@[elab_as_elim]
theorem GeneratorModule.square_induction_on {p : U → Prop} (z : U)
    (ht : ∀ (v : V) (d : B) (c : A) (w : W) (v' : V) (d' : B) (c' : A) (w' : W),
      p (tmul k C (mkG (v ⊗ₜ[k] d) (c ⊗ₜ[k] w)) (mkG (v' ⊗ₜ[k] d') (c' ⊗ₜ[k] w'))))
    (ha : ∀ x y, p x → p y → p (x + y)) : p z := by
  refine BalancedTensorProduct.induction_on k C z ?_ ha
  intro x y
  induction x using GeneratorModule.inductionOn_tmul with
  | ha x x' hx hx' => rw [add_tmul]; exact ha _ _ hx hx'
  | ht v d c w =>
    induction y using GeneratorModule.inductionOn_tmul with
    | ha y y' hy hy' => rw [tmul_add]; exact ha _ _ hy hy'
    | ht v' d' c' w' => exact ht v d c w v' d' c' w'

end Induction

variable [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W]

local notation "X" => V ⊗[k] B
local notation "Y" => A ⊗[k] W
local notation "VX" => BalancedTensorProduct k A V V
local notation "WY" => BalancedTensorProduct k B W W

/-- The `k`-linear equivalence splitting the balanced square of the combined generator bimodule
into the pure left, forward mixed, reverse mixed, and pure right blocks,
in the order `((LL, LR), (RL, RR))`. -/
def fourBlocks : U ≃ₗ[k]
    ((VX ⊗[k] B) × (V ⊗[k] W)) × ((V ⊗[k] W) × (A ⊗[k] WY)) :=
  (BalancedTensorProduct.congr (generatorEquiv k A B V W) (generatorEquiv k A B V W)
    (fun a ↦ generatorEquiv_op_smul k A B V W (op a)) (generatorEquiv_smul k A B V W)).trans <|
  (prodLeft k C X Y (X × Y)).trans <|
    ((prodRight k C X X Y).prodCongr (prodRight k C Y X Y)).trans <|
      (((External.interchange k A B V B V B).trans
          (TensorProduct.congr (LinearEquiv.refl k VX) (lid k B B))).prodCongr
        (External.mixedForward k A B V W)).prodCongr
      ((External.mixedReverse k A B W V).prodCongr
        ((External.interchange k A B A W A W).trans
          (TensorProduct.congr (lid k A A) (LinearEquiv.refl k WY))))

/-- The two mixed coordinates absorb the base factors according to their word order. -/
@[simp] theorem fourBlocks_tmul (v v' : V) (w w' : W) (a a' : A) (b b' : B) :
    fourBlocks k A B V W (tmul k C (mkG (v ⊗ₜ[k] b) (a ⊗ₜ[k] w))
      (mkG (v' ⊗ₜ[k] b') (a' ⊗ₜ[k] w'))) =
      ((tmul k A v v' ⊗ₜ[k] (b * b'), (op a' • v) ⊗ₜ[k] (b • w')),
        ((a • v') ⊗ₜ[k] (op b' • w), (a * a') ⊗ₜ[k] tmul k B w w')) := by
  simp [fourBlocks]

local notation "F" => fourBlocks k A B V W

variable {k A B V W}

/-- A tensor satisfying the crossing equation splits as its two pure terms and one
element of the mixed crossing graph. -/
theorem sum_fourBlocks_symm_of_mixed_eq (q : k) {z : U}
    (h : (F z).1.2 = -(q • (F z).2.1)) :
    (F).symm (((F z).1.1, 0), (0, 0)) + (F).symm ((0, -(q • (F z).2.1)), ((F z).2.1, 0)) +
      (F).symm ((0, 0), (0, (F z).2.2)) = z := by
  rw [← map_add, ← map_add, LinearEquiv.symm_apply_eq]
  ext <;> simp [h]

attribute [local instance 100] leftModule rightModule leftIsScalarTower rightIsScalarTower
  outerSMulCommClass TensorProduct.Algebra.module

variable [SMulCommClass A Aᵐᵒᵖ V] [SMulCommClass B Bᵐᵒᵖ W]

/-- The left outer action operates componentwise under the four-block decomposition. -/
theorem fourBlocks_smul (c : C) (z : U) : F (c • z) = c • F z := by
  induction c using TensorProduct.inductionOn with
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | tmul a b =>
    induction z using GeneratorModule.square_induction_on with
    | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
    | ht v d c w v' d' c' w' =>
      simp [mul_assoc, mul_smul, smul_comm a (op c') v, smul_comm b (op d') w]

/-- The right outer action operates componentwise under the four-block decomposition. -/
theorem fourBlocks_op_smul (c : C) (z : U) : F (op c • z) = op c • F z := by
  induction c using TensorProduct.inductionOn with
  | add a b ha hb => rw [op_add, add_smul, map_add, ha, hb, add_smul]
  | tmul a b =>
    induction z using GeneratorModule.square_induction_on with
    | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
    | ht v d c w v' d' c' w' =>
      simp [smul_eq_mul_unop, mul_assoc, op_mul, mul_smul, smul_comm d (op b), smul_comm c (op a)]

local notation "E" => C ⊗[k] Cᵐᵒᵖ

/-- The four-block decomposition intertwines the actions of the enveloping algebra. -/
theorem fourBlocks_enveloping_smul (c : E) (z : U) : F (c • z) = c • F z := by
  let f := Algebra.TensorProduct.linearMapOfFactors (A := C) (B := Cᵐᵒᵖ) U (F).toLinearMap
    (fun a z ↦ by ext <;> simp [TensorProduct.Algebra.smul_def, fourBlocks_smul])
    (fun b z ↦ by
      obtain ⟨b, rfl⟩ := op_surjective b
      ext <;> simp [TensorProduct.Algebra.smul_def, fourBlocks_op_smul])
  simpa only [f, Algebra.TensorProduct.linearMapOfFactors_apply, LinearEquiv.coe_toLinearMap]
    using f.map_smul c z

local notation "L" => VX ⊗[k] B
local notation "J" => A ⊗[k] WY
local notation "M" => V ⊗[k] W

variable (k A B V W)

/-- The four-block decomposition as an equivalence over the enveloping algebra. -/
def fourBlocksBimodule : U ≃ₗ[E] (L × M) × (M × J) where
  __ := (F).toAddEquiv
  map_smul' := fourBlocks_enveloping_smul

/-- Forgetting the enveloping action recovers the original four coordinates. -/
@[simp] theorem fourBlocksBimodule_apply (z : U) :
    fourBlocksBimodule k A B V W z = F z := (rfl)

/-- The inverse bimodule equivalence assembles the four coordinates via `fourBlocks`. -/
@[simp] theorem fourBlocksBimodule_symm_apply (x : (L × M) × (M × J)) :
    (fourBlocksBimodule k A B V W).symm x = (F).symm x := (rfl)

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
