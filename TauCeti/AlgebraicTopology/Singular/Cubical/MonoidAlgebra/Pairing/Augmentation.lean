/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing

/-!
# The augmentation of a pairing of cubical chains

A map `f : X × Y → Z` pairs the cubical chains of `X` and `Y` into those of `Z`, by the
push-forward of the cross product (`TauCeti.cubicalChainPairing`). The augmentation
`TauCeti.cubicalChainModuleAugmentation`, which counts the points of a `0`-chain with their
coefficients and vanishes in positive dimensions, is multiplicative for these pairings. For the
concatenation of paths this says that the augmentation of a product of path chains is the product of
the augmentations.

## Main results

* `TauCeti.cubicalChainModuleAugmentation_cubicalChainPairing`: `ε(f_*(a × b)) = ε(a) ε(b)`.
* `TauCeti.cubicalChainModuleAugmentation_op_smul`: `ε(m · a) = ε(m) ε(a)` for a right action.
* `TauCeti.cubicalChainModuleAugmentation_sum_smul`,
  `TauCeti.cubicalChainModuleAugmentation_sum_op_smul`: the augmentation of a combination of
  chains whose augmentations form a column or a row of the identity matrix.
* `TauCeti.cubicalChainModuleAugmentation_coefficientPairing`: the augmentation of the pairing of a
  finitely supported coefficient vector with a family of chains.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

namespace TauCeti

open MulOpposite NormalizedCubicalChain

variable {X Y Z H K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type*} [CommRing R]

/-- **The augmentation is multiplicative for the pairings of cubical chains**: for a map
`f : X × Y → Z`, the augmentation of the push-forward of the cross product of two chains is the
product of their augmentations. -/
@[simp]
theorem cubicalChainModuleAugmentation_cubicalChainPairing (f : C(X × Y, Z))
    (a : cubicalChainModule X H R) (b : cubicalChainModule Y K R) :
    cubicalChainModuleAugmentation Z K R (cubicalChainPairing H K R f a b) =
      cubicalChainModuleAugmentation X H R a * cubicalChainModuleAugmentation Y K R b := by
  induction a using cubicalChainModule.induction_on with
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', add_mul]
  | lof p c =>
    induction b using cubicalChainModule.induction_on with
    | add b b' hb hb' => simp only [map_add, hb, hb', mul_add]
    | lof q c' =>
      rw [cubicalChainPairing_lof_lof, cubicalChainModuleAugmentation_lof,
        cubicalChainModuleAugmentation_lof, cubicalChainModuleAugmentation_lof]
      rcases p with _ | p
      · rcases q with _ | q
        · rw [cubicalChainAugmentLof_zero, cubicalChainAugmentLof_zero, cubicalChainAugmentLof_zero,
            ← augment_crossProduct]
          exact LinearMap.congr_fun (augment_map R f) _
        · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero q),
            cubicalChainAugmentLof_of_ne_zero (by omega), mul_zero]
      · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero p),
          cubicalChainAugmentLof_of_ne_zero (by omega), zero_mul]

/-- **The augmentation is linear over the augmentation of the chain algebra**, for the right action
of the chains of `G`: `ε (m · a) = ε(m) ε(a)`. The left action is
`TauCeti.cubicalChainModuleAugmentation_smul`. -/
theorem cubicalChainModuleAugmentation_op_smul {G : Type*} [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y]
    (a : normalizedCubicalChainAlgebra G R) (m : cubicalChainModule Y G R) :
    cubicalChainModuleAugmentation Y G R (op a • m) =
      cubicalChainModuleAugmentation Y G R m * cubicalChainAugmentation G R a := by
  have h := op_cubicalChainModuleEquiv_smul_eq_cubicalChainPairing
    ((cubicalChainModuleEquiv G G R).symm a) m
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, cubicalChainModuleAugmentation_cubicalChainPairing,
    cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv]

/-- If the augmentations of the chains `σ z` form the column `y` of the identity matrix, the
augmentation of `Σ_z u z • σ z`, for the left action of the chains of `G`, is that of `u y`. -/
theorem cubicalChainModuleAugmentation_sum_smul {G : Type*} [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] [MulAction G Y] [ContinuousSMul G Y] {Q : Type*} [Fintype Q] [DecidableEq Q]
    (u : Q → normalizedCubicalChainAlgebra G R) (σ : Q → cubicalChainModule Y H R) (y : Q)
    (hσ : ∀ z, cubicalChainModuleAugmentation Y H R (σ z) = (1 : Matrix Q Q R) z y) :
    cubicalChainModuleAugmentation Y H R (∑ z, u z • σ z) = cubicalChainAugmentation G R (u y) := by
  simp [cubicalChainModuleAugmentation_smul, hσ, Matrix.one_apply]

/-- If the augmentations of the chains `σ z` form the row `x` of the identity matrix, the
augmentation of `Σ_z σ z • u z`, for the right action of the chains of `G`, is that of `u x`. -/
theorem cubicalChainModuleAugmentation_sum_op_smul {G : Type*} [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y] {Q : Type*} [Fintype Q]
    [DecidableEq Q] (u : Q → normalizedCubicalChainAlgebra G R) (σ : Q → cubicalChainModule Y G R)
    (x : Q) (hσ : ∀ z, cubicalChainModuleAugmentation Y G R (σ z) = (1 : Matrix Q Q R) x z) :
    cubicalChainModuleAugmentation Y G R (∑ z, op (u z) • σ z) =
      cubicalChainAugmentation G R (u x) := by
  simp [cubicalChainModuleAugmentation_op_smul, hσ, Matrix.one_apply]

/-- **The augmentation of the pairing of a coefficient vector** `u` with a family of chains `c` is
the sum of the products of the augmentations. -/
theorem cubicalChainModuleAugmentation_coefficientPairing {P : Type*}
    (c : P → cubicalChainModule Y K R) (f : C(X × Y, Z)) (u : P →₀ cubicalChainModule X H R) :
    cubicalChainModuleAugmentation Z K R (coefficientPairing c f u) =
      u.sum fun x σ ↦ cubicalChainModuleAugmentation X H R σ *
        cubicalChainModuleAugmentation Y K R (c x) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, map_add, hu, hu', Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
  | single x σ => simp

end TauCeti
