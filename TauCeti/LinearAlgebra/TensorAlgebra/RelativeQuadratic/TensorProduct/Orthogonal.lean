/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.DualGenerators
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Generators
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.RelationBlocks
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Dual.Basic

/-!
# The right orthogonal of the product relations

The ordered right-dual pairing exchanges the two mixed components. On the graph
`(-q • x, x)` it evaluates the difference of the forward dual component and `q` times
the reverse one. The pairing and the complementary crossing inclusion need no
projectivity. Injectivity of the external pairing makes vanishing a test for equality,
in particular when both generator modules are finite projective on the right.
Thus `mem_orthogonal_productRelations_iff` separates the two pure restrictions and
changes the crossing parameter from `q` to `-q`, without inverting it.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stages 24, 26 and 27 (final Git tree
`6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.BimoduleRightDual TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct BimoduleRightDual

variable {k A B V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]

attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower Algebra.TensorProduct.External.rightAction
  Algebra.TensorProduct.External.rightTower

local notation "C" => A ⊗[k] B
local notation "G" => GeneratorModule k A B V W
local notation "Vd" => BimoduleRightDual A V
local notation "Wd" => BimoduleRightDual B W
local notation "Gd" => GeneratorModule k A B Vd Wd
local notation "Ud" => BalancedTensorProduct k C Gd Gd
local notation "F" => fourBlocks k A B V W
local notation "Fd" => fourBlocks k A B Vd Wd
local notation "ds" => dualSquareMap k A B V W
local notation "l" => leftGenerator k A B V W
local notation "r" => rightGenerator k A B V W
local notation "pair" => tensorMap k C G G
local notation "tm" => BalancedTensorProduct.tmul k C
local notation "values" => BimoduleRightDual.external k A B V W
local notation "M" => V ⊗[k] W
local notation "Blocks" =>
  ((BalancedTensorProduct k A V V ⊗[k] B) × M) × (M × (A ⊗[k] BalancedTensorProduct k B W W))

section MixedWords

variable [AddCommMonoid W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]

/-- On a reverse mixed word, the pairing reads the forward component of the dual tensor. -/
theorem tensorMap_dualSquareMap_right_left (z : Ud) (v : V) (w : W) :
    pair (ds z) (tm (r w) (l v)) = values (Fd z).1.2 (v ⊗ₜ[k] w) := by
  induction z using GeneratorModule.square_induction_on with
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, hx, hy]
  | ht f b a g f' d c g' =>
    rw [dualSquareMap_tmul, tensorMap_tmul_tmul, rightGenerator_apply, leftGenerator_apply]
    simp [LinearMap.smul_apply]

/-- On a forward mixed word, the pairing reads the reverse component of the dual tensor. -/
theorem tensorMap_dualSquareMap_left_right (z : Ud) (v : V) (w : W) :
    pair (ds z) (tm (l v) (r w)) = values (Fd z).2.1 (v ⊗ₜ[k] w) := by
  induction z using GeneratorModule.square_induction_on with
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, Prod.snd_add, Prod.fst_add, hx, hy]
  | ht f b a g f' d c g' =>
    rw [dualSquareMap_tmul, tensorMap_tmul_tmul, leftGenerator_apply, rightGenerator_apply]
    simp [LinearMap.smul_apply]

end MixedWords

variable [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]

/-- Evaluation on the original crossing graph measures the complementary crossing on dual
coordinates as a functional on the whole mixed component. -/
theorem tensorMap_dualSquareMap_mixed (z : Ud) (q : k) (x : M) :
    pair (ds z) ((F).symm ((0, -(q • x)), (x, 0))) =
      values ((Fd z).1.2 - q • (Fd z).2.1) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    have h : (((0, -(q • (x + y))), (x + y, 0)) : Blocks) =
        ((0, -(q • x)), (x, 0)) + ((0, -(q • y)), (y, 0)) := by
      simp [smul_add, add_comm]
    rw [h, map_add, map_add, hx, hy, map_add]
  | tmul v w =>
    have h : (((0, -(q • (v ⊗ₜ[k] w))), (v ⊗ₜ[k] w, 0)) : Blocks) =
        ((0, 0), (v ⊗ₜ[k] w, 0)) - q • ((0, v ⊗ₜ[k] w), (0, 0)) := by simp
    rw [h, map_sub, map_smul, fourBlocks_symm_right_left, fourBlocks_symm_left_right,
      map_sub, LinearMap.map_smul_of_tower, tensorMap_dualSquareMap_right_left,
      tensorMap_dualSquareMap_left_right, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply]

variable (R : Relations k A V) (P : Relations k B W) (q : k)

local notation "ld" => leftGenerator k A B Vd Wd
local notation "rd" => rightGenerator k A B Vd Wd

/-- The dual left-then-right word evaluates the reverse mixed coordinate. -/
theorem tensorMap_left_right_dual (f : Vd) (g : Wd) (z : BalancedTensorProduct k C G G) :
    pair (ds (tm (ld f) (rd g))) z = values (f ⊗ₜ[k] g) (F z).2.1 := by
  induction z using GeneratorModule.square_induction_on with
  | ha x y hx hy => simp only [map_add, Prod.snd_add, Prod.fst_add, hx, hy]
  | ht v d c w v' d' c' w' =>
    simp [leftGenerator_apply, rightGenerator_apply, smul_eq_mul_unop]

/-- The dual right-then-left word evaluates the forward mixed coordinate. -/
theorem tensorMap_right_left_dual (f : Vd) (g : Wd) (z : BalancedTensorProduct k C G G) :
    pair (ds (tm (rd g) (ld f))) z = values (f ⊗ₜ[k] g) (F z).1.2 := by
  induction z using GeneratorModule.square_induction_on with
  | ha x y hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy]
  | ht v d c w v' d' c' w' =>
    simp [leftGenerator_apply, rightGenerator_apply, smul_eq_mul_unop]

/-- Every complementary crossing is a relation in the actual quadratic dual. For an ordinary
product this makes the two families of dual generators anticommute. -/
theorem mixed_mem_orthogonal_productRelations (f : Vd) (g : Wd) :
    ds (tm (rd g) (ld f) + q • tm (ld f) (rd g)) ∈ orthogonal (productRelations R P q) := by
  rw [mem_orthogonal_iff]
  intro z hz
  rw [tensorBimoduleMap_apply, map_add, map_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, tensorMap_right_left_dual, tensorMap_left_right_dual,
    mixed_components_of_mem R P q hz, map_neg, LinearMap.map_smul_of_tower, neg_add_cancel]

/-- A dual tensor maps into the right orthogonal exactly when the two pure restrictions
and the external functional of the mixed difference all vanish. -/
theorem mem_orthogonal_productRelations_iff_external (z : Ud) :
    ds z ∈ orthogonal (productRelations R P q) ↔
      (∀ x ∈ leftRelationBlock (B := B) R, pair (ds z) ((F).symm ((x, 0), (0, 0))) = 0) ∧
      (∀ y ∈ rightRelationBlock (A := A) P, pair (ds z) ((F).symm ((0, 0), (0, y))) = 0) ∧
      values ((Fd z).1.2 - q • (Fd z).2.1) = 0 := by
  constructor
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [← tensorBimoduleMap_apply]
      exact (mem_orthogonal_iff _ _).1 hz _ (by simp [mem_productRelations_iff, hx])
    · intro y hy
      rw [← tensorBimoduleMap_apply]
      exact (mem_orthogonal_iff _ _).1 hz _ (by simp [mem_productRelations_iff, hy])
    · apply LinearMap.ext
      intro x
      have h := (mem_orthogonal_iff _ _).1 hz _ (mixed_mem_productRelations R P q x)
      simpa only [tensorBimoduleMap_apply, tensorMap_dualSquareMap_mixed, LinearMap.zero_apply]
        using h
  · rintro ⟨hl, hr, hm⟩
    rw [mem_orthogonal_iff]
    intro t ht
    rw [tensorBimoduleMap_apply]
    obtain ⟨hl', hr', hm'⟩ := (mem_productRelations_iff R P q).1 ht
    rw [← sum_fourBlocks_symm_of_mixed_eq q hm', map_add, map_add, hl _ hl', hr _ hr',
      tensorMap_dualSquareMap_mixed, hm, LinearMap.zero_apply, add_zero, add_zero]

/-- When the external pairing is injective, the mixed condition is precisely the
crossing with parameter `-q`. For finite projective right modules the injectivity
hypothesis follows from `BimoduleRightDual.external_bijective`. -/
theorem mem_orthogonal_productRelations_iff
    (hinj : Function.Injective values) (z : Ud) :
    ds z ∈ orthogonal (productRelations R P q) ↔
      (∀ x ∈ leftRelationBlock (B := B) R, pair (ds z) ((F).symm ((x, 0), (0, 0))) = 0) ∧
      (∀ y ∈ rightRelationBlock (A := A) P, pair (ds z) ((F).symm ((0, 0), (0, y))) = 0) ∧
      (Fd z).1.2 = q • (Fd z).2.1 := by
  rw [mem_orthogonal_productRelations_iff_external, map_eq_zero_iff _ hinj, sub_eq_zero]

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
