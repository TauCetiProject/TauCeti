/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors

/-!
# The weighted length index of a subspace at finitely many places

Let `V` be a vector space over a field `K`. For finitely many commutative rings `O j` such that `K`
is an `O j`-algebra, with compatible module structures on `V`, for `O j`-submodules `A j` and `B j`
of `V` and weights `w j`, the *weighted index* of a subspace `W` of `V` is
`∑ j, w j * idx(A j ⊓ W, B j ⊓ W)`. If the `O j` are discrete valuation rings
with fraction field `K`, the `A j` and `B j` are full lattices and the weights are nonnegative, the
elementary divisors of the pairs `(A j, B j)` bound the growth of the weighted index along
subspaces.

The weighted index measures how a modification of vector bundles on a curve with function field `K`
changes the degree of a subbundle. There `A j` and `B j` are the stalks of the two bundles at the
places `j` where they differ, as lattices in the common generic fibre `V`, the weight `w j` is the
degree of the place `j`, and `W` is the generic fibre of the subbundle.

## Main definitions

* `Submodule.weightedLengthIndex`: the weighted index of a subspace.

## Main results

* `Submodule.weightedLengthIndex_add_weightedLengthIndex`, `Submodule.weightedLengthIndex_map`: the
  weighted index is additive in families of commensurable submodules and invariant under injective
  linear maps.
* `Submodule.weightedLengthIndex_sub_weightedLengthIndex_le`,
  `Submodule.le_weightedLengthIndex_sub_weightedLengthIndex`: for nonnegative weights, upper and
  lower bounds for the elementary divisors of `(A j, B j)` bound the growth of the weighted index
  along subspaces.
-/

public section

open Module

variable {K V V' 𝕜 : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {ι : Type*} {s : Finset ι} {O : ι → Type*} [∀ j, CommRing (O j)] [∀ j, Algebra (O j) K]
  [∀ j, Module (O j) V] [∀ j, IsScalarTower (O j) K V]
  {w : ι → 𝕜} {A B : ∀ j, Submodule (O j) V}

namespace Submodule

variable [Ring 𝕜]

/-- The weighted index of a subspace `W` of `V`: the sum over `j ∈ s` of `w j` times the index of
the intersections of `A j` and `B j` with `W`. -/
noncomputable def weightedLengthIndex (W : Submodule K V) (s : Finset ι) (w : ι → 𝕜)
    (A B : ∀ j, Submodule (O j) V) : 𝕜 :=
  ∑ j ∈ s, w j * lengthIndex (A j ⊓ W.restrictScalars (O j)) (B j ⊓ W.restrictScalars (O j))

/-- The defining formula of the weighted index. -/
theorem weightedLengthIndex_def (W : Submodule K V) :
    W.weightedLengthIndex s w A B = ∑ j ∈ s, w j *
      lengthIndex (A j ⊓ W.restrictScalars (O j)) (B j ⊓ W.restrictScalars (O j)) :=
  (rfl)

/-- The weighted index of the zero subspace is `0`. -/
@[simp]
theorem weightedLengthIndex_bot : (⊥ : Submodule K V).weightedLengthIndex s w A B = 0 := by
  simp [weightedLengthIndex_def]

/-- The weighted index of a family of submodules in itself is `0`. -/
@[simp]
theorem weightedLengthIndex_self (W : Submodule K V) : W.weightedLengthIndex s w A A = 0 := by
  simp [weightedLengthIndex_def]

/-- Exchanging the two families negates the weighted index. -/
theorem neg_weightedLengthIndex (W : Submodule K V) :
    -W.weightedLengthIndex s w A B = W.weightedLengthIndex s w B A := by
  simp only [weightedLengthIndex_def, ← Finset.sum_neg_distrib, ← mul_neg, ← Int.cast_neg,
    neg_lengthIndex]

/-- The weighted index is additive in the families: that of `(A, B)` and that of `(B, C)` add up to
that of `(A, C)`, if the submodules at each `j` are commensurable. Full lattices are, by
`Submodule.IsFullLattice.commensurable`. -/
theorem weightedLengthIndex_add_weightedLengthIndex (W : Submodule K V)
    {C : ∀ j, Submodule (O j) V} (hAB : ∀ j ∈ s, (A j).Commensurable (B j))
    (hBC : ∀ j ∈ s, (B j).Commensurable (C j)) :
    W.weightedLengthIndex s w A B + W.weightedLengthIndex s w B C =
      W.weightedLengthIndex s w A C := by
  simp only [weightedLengthIndex_def, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← (hAB j hj).lengthIndex_inf_add_lengthIndex_inf (hBC j hj), Int.cast_add]

/-- An injective linear map preserves the weighted index: the weighted index of the image of `W` for
the images of the two families is that of `W`. -/
theorem weightedLengthIndex_map [∀ j, Module (O j) V'] [∀ j, IsScalarTower (O j) K V']
    (W : Submodule K V) {f : V →ₗ[K] V'} (hf : Function.Injective f) :
    (W.map f).weightedLengthIndex s w (fun j ↦ (A j).map (f.restrictScalars (O j)))
        (fun j ↦ (B j).map (f.restrictScalars (O j))) =
      W.weightedLengthIndex s w A B := by
  simp only [weightedLengthIndex_def, restrictScalars_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hf' : Function.Injective (f.restrictScalars (O j)) := by
    rwa [LinearMap.coe_restrictScalars]
  rw [← map_inf _ hf', ← map_inf _ hf', lengthIndex_map hf']

variable [PartialOrder 𝕜] [IsOrderedRing 𝕜] [∀ j, IsDomain (O j)]
  [∀ j, IsDiscreteValuationRing (O j)] [∀ j, IsFractionRing (O j) K]
  [∀ j, (A j).IsFullLattice K] [∀ j, (B j).IsFullLattice K]

/-- If the weights are nonnegative and all elementary divisors of `(A j, B j)` are at most `n j`,
then for subspaces `P ≤ Q` the weighted index of `Q` exceeds that of `P` by at most
`(∑ j, w j * n j) * (dim Q - dim P)`. -/
theorem weightedLengthIndex_sub_weightedLengthIndex_le (hw : ∀ j ∈ s, 0 ≤ w j) {n : ι → ℤ}
    (hn : ∀ j ∈ s, ∀ a ∈ (A j).latticeElementaryDivisors K (B j), a ≤ n j) {P Q : Submodule K V}
    (hPQ : P ≤ Q) :
    Q.weightedLengthIndex s w A B - P.weightedLengthIndex s w A B ≤
      (∑ j ∈ s, w j * n j) * (finrank K Q - finrank K P) := by
  simp only [weightedLengthIndex_def, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul,
    mul_assoc]
  refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hw j hj)
  have h := lengthIndex_inf_sub_lengthIndex_inf_le_mul (hn j hj) hPQ
  simpa using Int.cast_mono (R := 𝕜) h

/-- If the weights are nonnegative and all elementary divisors of `(A j, B j)` are at least `n j`,
then for subspaces `P ≤ Q` the weighted index of `Q` exceeds that of `P` by at least
`(∑ j, w j * n j) * (dim Q - dim P)`. -/
theorem le_weightedLengthIndex_sub_weightedLengthIndex (hw : ∀ j ∈ s, 0 ≤ w j) {n : ι → ℤ}
    (hn : ∀ j ∈ s, ∀ a ∈ (A j).latticeElementaryDivisors K (B j), n j ≤ a) {P Q : Submodule K V}
    (hPQ : P ≤ Q) :
    (∑ j ∈ s, w j * n j) * (finrank K Q - finrank K P) ≤
      Q.weightedLengthIndex s w A B - P.weightedLengthIndex s w A B := by
  simp only [weightedLengthIndex_def, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul,
    mul_assoc]
  refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hw j hj)
  have h := mul_le_lengthIndex_inf_sub_lengthIndex_inf (hn j hj) hPQ
  simpa using Int.cast_mono (R := 𝕜) h

end Submodule
