/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.Chain
public import TauCeti.Order.HarderNarasimhan.Modification
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Harder–Narasimhan series and modifications of bounded type at finitely many places

Let `V` be a vector space over a field `K`. For finitely many discrete valuation rings `O j` with
fraction field `K`, full lattices `A j` and `B j` in `V` over `O j` and weights `w j`, the
*weighted index* of a subspace `W` of `V` is `∑ j, w j * idx(A j ⊓ W, B j ⊓ W)`. This file bounds
its growth along subspaces by the elementary divisors of the pairs `(A j, B j)`, and applies the
bound to Harder–Narasimhan series.

The weighted index measures how a modification changes the degree. For a vector bundle on a curve
with function field `K`, let `V` be the generic fibre and let the degree of a subspace of `V` be the
degree of the saturated subbundle with this generic fibre. A modification of vector bundles is an
isomorphism away from finitely many places `j`. It is given by an isomorphism `α : V ≃ₗ[K] V'` of
the generic fibres and by two lattices in `V` at each of these places: the stalk `A j` of the first
bundle, and the preimage `B j` under `α` of the stalk of the second one. With `w j` the degree of
the place `j`, the degree of the image of `W` under `α` is the degree of `W` minus the weighted
index of `W`.

The results on Harder–Narasimhan series below are about any two ranks and degrees that are related
in this way. The relation is a hypothesis: it is not proved here for vector bundles. The example at
the end of the file verifies it for a twist at one place.

## Main definitions

* `Submodule.weightedLengthIndex`: the weighted index of a subspace.

## Main results

* `Submodule.weightedLengthIndex_add_weightedLengthIndex`, `Submodule.weightedLengthIndex_map`: the
  weighted index is additive in the lattices and invariant under injective linear maps. These give
  the weighted index of a composite of two modifications.
* `Submodule.weightedLengthIndex_sub_weightedLengthIndex_le`,
  `Submodule.le_weightedLengthIndex_sub_weightedLengthIndex`: upper and lower bounds for the
  elementary divisors of `(A j, B j)` bound the growth of the weighted index along subspaces.
* `TauCeti.RankDegree.slopeGrowthLE_orderIsoMapComap`: if all elementary divisors of `(A j, B j)`
  are at least `-m j`, the slopes grow by at most `∑ j, w j * m j` along `α`.
* `TauCeti.RankDegree.slopeGrowthLE_orderIsoMapComap_symm`: if they are at most `n j`, the slopes
  grow by at most `∑ j, w j * n j` along the inverse of `α`.
* `TauCeti.RankDegree.IsHNSeries.map_succ_eq_of_isTypeLE`: let `V' = V` and `D' = D`. If each pair
  `(A j, B j)` is bounded by a vector with entries at least `-m j`, then `α` preserves the common
  end of two consecutive steps of a Harder–Narasimhan series whose slopes differ by more than
  `∑ j, w j * m j`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem IX.7.2.
* L. Hamann, N. Imai, *Dualizing complexes on the moduli of parabolic bundles*, Proposition 4.4 and
  Lemma 4.7.
-/

public section

open Module
open scoped Pointwise

variable {K V V' 𝕜 : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {ι : Type*} {s : Finset ι} {O : ι → Type*} [∀ j, CommRing (O j)] [∀ j, Algebra (O j) K]
  [∀ j, Module (O j) V] [∀ j, IsScalarTower (O j) K V]
  {w : ι → 𝕜} {A B : ∀ j, Submodule (O j) V}

namespace Submodule

variable [Ring 𝕜]

variable (s w A B) in
/-- The weighted index of a subspace `W` of `V`: the sum over `j ∈ s` of `w j` times the index of
the intersections of `A j` and `B j` with `W`. -/
noncomputable def weightedLengthIndex (W : Submodule K V) : 𝕜 :=
  ∑ j ∈ s, w j * lengthIndex (A j ⊓ W.restrictScalars (O j)) (B j ⊓ W.restrictScalars (O j))

/-- The defining formula of the weighted index. -/
theorem weightedLengthIndex_def (W : Submodule K V) :
    weightedLengthIndex s w A B W = ∑ j ∈ s, w j *
      lengthIndex (A j ⊓ W.restrictScalars (O j)) (B j ⊓ W.restrictScalars (O j)) :=
  (rfl)

/-- The weighted index of the zero subspace is `0`. -/
@[simp]
theorem weightedLengthIndex_bot : weightedLengthIndex s w A B (⊥ : Submodule K V) = 0 := by
  simp [weightedLengthIndex_def]

/-- The weighted index of a family of submodules in itself is `0`. -/
@[simp]
theorem weightedLengthIndex_self (W : Submodule K V) : weightedLengthIndex s w A A W = 0 := by
  simp [weightedLengthIndex_def]

/-- Exchanging the two families negates the weighted index. -/
theorem neg_weightedLengthIndex (W : Submodule K V) :
    -weightedLengthIndex s w A B W = weightedLengthIndex s w B A W := by
  simp only [weightedLengthIndex_def, ← Finset.sum_neg_distrib, ← mul_neg, ← Int.cast_neg,
    neg_lengthIndex]

/-- The weighted index is additive in the families: that of `(A, B)` and that of `(B, C)` add up to
that of `(A, C)`, if the submodules at each `j` are commensurable. Full lattices are, by
`Submodule.IsFullLattice.commensurable`. -/
theorem weightedLengthIndex_add_weightedLengthIndex {C : ∀ j, Submodule (O j) V}
    (hAB : ∀ j ∈ s, (A j).Commensurable (B j)) (hBC : ∀ j ∈ s, (B j).Commensurable (C j))
    (W : Submodule K V) :
    weightedLengthIndex s w A B W + weightedLengthIndex s w B C W =
      weightedLengthIndex s w A C W := by
  simp only [weightedLengthIndex_def, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← (hAB j hj).lengthIndex_inf_add_lengthIndex_inf (hBC j hj), Int.cast_add]

/-- An injective linear map preserves the weighted index: the weighted index of the image of `W` for
the images of the two families is that of `W`. -/
theorem weightedLengthIndex_map [∀ j, Module (O j) V'] [∀ j, IsScalarTower (O j) K V']
    {f : V →ₗ[K] V'} (hf : Function.Injective f) (W : Submodule K V) :
    weightedLengthIndex s w (fun j ↦ (A j).map (f.restrictScalars (O j)))
        (fun j ↦ (B j).map (f.restrictScalars (O j))) (W.map f) =
      weightedLengthIndex s w A B W := by
  simp only [weightedLengthIndex_def, restrictScalars_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hf' : Function.Injective (f.restrictScalars (O j)) := hf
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
    weightedLengthIndex s w A B Q - weightedLengthIndex s w A B P ≤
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
      weightedLengthIndex s w A B Q - weightedLengthIndex s w A B P := by
  simp only [weightedLengthIndex_def, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_mul,
    mul_assoc]
  refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hw j hj)
  have h := mul_le_lengthIndex_inf_sub_lengthIndex_inf (hn j hj) hPQ
  simpa using Int.cast_mono (R := 𝕜) h

end Submodule

namespace TauCeti

namespace RankDegree

open Submodule

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [∀ j, IsDomain (O j)]
  [∀ j, IsDiscreteValuationRing (O j)] [∀ j, IsFractionRing (O j) K]
  [∀ j, (A j).IsFullLattice K] [∀ j, (B j).IsFullLattice K]
  {D : RankDegree (Submodule K V) 𝕜} {D' : RankDegree (Submodule K V') 𝕜}

omit [IsStrictOrderedRing 𝕜] in
/-- If the rank is the dimension, an isomorphism `α` carries `W` to a subspace of rank `dim W`. -/
private theorem rank_orderIsoMapComap (α : V ≃ₗ[K] V') (hD' : ∀ W, D'.rank W = finrank K W)
    (W : Submodule K V) : D'.rank (orderIsoMapComap α W) = finrank K W := by
  rw [hD', orderIsoMapComap_apply]
  exact α.finrank_map_eq W

/-- Let the degree change along `α : V ≃ₗ[K] V'` by the weighted index of the lattices `A j` and
`B j`, with weights `w j ≥ 0`. If all elementary divisors of `(A j, B j)` are at least `-m j`, then
the slopes grow by at most `∑ j, w j * m j` along `α`. -/
theorem slopeGrowthLE_orderIsoMapComap (α : V ≃ₗ[K] V') (hD : ∀ W, D.rank W = finrank K W)
    (hD' : ∀ W, D'.rank W = finrank K W) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hdeg : ∀ W, D'.degree (orderIsoMapComap α W) = D.degree W - weightedLengthIndex s w A B W)
    {m : ι → ℤ} (hm : ∀ j ∈ s, ∀ a ∈ (A j).latticeElementaryDivisors K (B j), -m j ≤ a) :
    D.SlopeGrowthLE D' (orderIsoMapComap α) (∑ j ∈ s, w j * m j) where
  rank_apply W := (rank_orderIsoMapComap α hD' W).trans (hD W).symm
  degree_sub_le {P Q} hPQ := by
    have h := le_weightedLengthIndex_sub_weightedLengthIndex hw hm hPQ
    simp only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_mul] at h
    rw [hdeg, hdeg, hD, hD]
    linarith

/-- Let the degree change along `α : V ≃ₗ[K] V'` by the weighted index of the lattices `A j` and
`B j`, with weights `w j ≥ 0`. If all elementary divisors of `(A j, B j)` are at most `n j`, then
the slopes grow by at most `∑ j, w j * n j` along the inverse of `α`. -/
theorem slopeGrowthLE_orderIsoMapComap_symm (α : V ≃ₗ[K] V') (hD : ∀ W, D.rank W = finrank K W)
    (hD' : ∀ W, D'.rank W = finrank K W) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hdeg : ∀ W, D'.degree (orderIsoMapComap α W) = D.degree W - weightedLengthIndex s w A B W)
    {n : ι → ℤ} (hn : ∀ j ∈ s, ∀ a ∈ (A j).latticeElementaryDivisors K (B j), a ≤ n j) :
    D'.SlopeGrowthLE D (orderIsoMapComap α).symm (∑ j ∈ s, w j * n j) := by
  have hr := rank_orderIsoMapComap α hD'
  refine ⟨(orderIsoMapComap α).surjective.forall.2 fun W ↦ ?_, fun {P Q} hPQ ↦ ?_⟩
  · rw [OrderIso.symm_apply_apply, hr, hD]
  · obtain ⟨P, rfl⟩ := (orderIsoMapComap α).surjective P
    obtain ⟨Q, rfl⟩ := (orderIsoMapComap α).surjective Q
    have h := weightedLengthIndex_sub_weightedLengthIndex_le hw hn
      ((orderIsoMapComap α).le_iff_le.1 hPQ)
    rw [hdeg, hdeg, hr, hr, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    linarith

/-- **Self-modifications of bounded type preserve a sufficiently unstable step.** Let the degree
change along `α : V ≃ₗ[K] V` by the weighted index of the lattices `A j` and `B j`, with weights
`w j ≥ 0`, and let the elementary divisors of `(A j, B j)` be bounded by a vector `μ j` with entries
at least `-m j`. If `α` preserves the ends of a Harder–Narasimhan series `p`, and the slopes of the
consecutive steps `i` and `k` of `p` differ by more than `∑ j, w j * m j`, then `α` preserves their
common end. -/
theorem IsHNSeries.map_succ_eq_of_isTypeLE {p : LTSeries (Submodule K V)} (hp : D.IsHNSeries p)
    (α : V ≃ₗ[K] V) (hD : ∀ W, D.rank W = finrank K W) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hdeg : ∀ W, D.degree (orderIsoMapComap α W) = D.degree W - weightedLengthIndex s w A B W)
    {κ : ι → Type*} [∀ j, Fintype (κ j)] {μ : ∀ j, κ j → ℤ}
    (hAB : ∀ j ∈ s, (A j).IsTypeLE K (B j) (μ j)) {m : ι → ℤ} (hm : ∀ j ∈ s, ∀ l, -m j ≤ μ j l)
    (hhead : orderIsoMapComap α p.head = p.head) (hlast : orderIsoMapComap α p.last = p.last)
    {i k : Fin p.length} (hik : i.succ = k.castSucc)
    (hgap : D.slope (p k.castSucc) (p k.succ) + ∑ j ∈ s, w j * m j <
      D.slope (p i.castSucc) (p i.succ)) :
    orderIsoMapComap α (p i.succ) = p i.succ :=
  (slopeGrowthLE_orderIsoMapComap α hD hD hw hdeg fun j hj ↦
    (hAB j hj).le_latticeElementaryDivisors (hm j hj)).apply_succ_eq_of_slope_add_lt hp hhead hlast
      hik hgap

/-- The relation between the degrees holds for a twist at one place: for a uniformizer `ϖ`, viewed
as a unit `π` of `K`, replacing the lattice `L` by `π⁻¹ • L` raises the degree of every subspace by
`c` times its dimension, that is, it shifts the degree by the constant `-c`. -/
example {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
    [IsFractionRing R K] [Module R V] [IsScalarTower R K V] (L : Submodule R V) [L.IsFullLattice K]
    {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ} (hπ : (π : K) = algebraMap R K ϖ)
    (hD : ∀ W, D.rank W = finrank K W) (c : 𝕜) (W : Submodule K V) :
    (D.shift (fun _ ↦ -c) antitone_const).degree (orderIsoMapComap (LinearEquiv.refl K V) W) =
      D.degree W - weightedLengthIndex (Finset.univ : Finset Unit) (fun _ ↦ c) (fun _ ↦ L)
        (fun _ ↦ π⁻¹ • L) W := by
  rw [weightedLengthIndex_def, ← neg_lengthIndex (π⁻¹ • L ⊓ _), lengthIndex_inv_smul_inf, hπ,
    Ring.ordFrac_irreducible hϖ]
  simp [hD, mul_comm c]

end RankDegree

end TauCeti
