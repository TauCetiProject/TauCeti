/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.Chain
public import TauCeti.Algebra.Module.Lattice.WeightedLengthIndex
public import TauCeti.Order.HarderNarasimhan.Modification
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Harder–Narasimhan series and modifications of bounded type at finitely many places

Let `V` be a vector space over a field `K`. For finitely many discrete valuation rings `O j` with
fraction field `K`, full lattices `A j` and `B j` in `V` over `O j` and weights `w j ≥ 0`, let
`Submodule.weightedLengthIndex` be the weighted index `∑ j, w j * idx(A j ⊓ W, B j ⊓ W)` of a
subspace `W` of `V`. The elementary divisors of the pairs `(A j, B j)` bound its growth along
subspaces. This file applies the bound to Harder–Narasimhan series.

The weighted index measures how a modification changes the degree. For a vector bundle on a curve
with function field `K`, let `V` be the generic fibre and let the degree of a subspace of `V` be the
degree of the saturated subbundle with this generic fibre. A modification of vector bundles is an
isomorphism away from finitely many places `j`. It is given by an isomorphism `α : V ≃ₗ[K] V'` of
the generic fibres and by two lattices in `V` at each of these places: the stalk `A j` of the first
bundle, and the preimage `B j` under `α` of the stalk of the second one. With `w j` the degree of
the place `j`, the degree of the image of `W` under `α` is the degree of `W` minus the weighted
index of `W`.

In the results below, the rank of a subspace is its dimension, and the degrees on the subspaces of
`V` and of `V'` are any two degrees that are related in this way. The relation is a hypothesis: it
is not proved here for vector bundles. The example at the end of the file verifies it for a twist at
one place.

## Main results

* `TauCeti.RankDegree.slopeGrowthLE_orderIsoMapComap`: if all elementary divisors of `(A j, B j)`
  are at least `-m j`, the slopes grow by at most `∑ j, w j * m j` along `α`.
* `TauCeti.RankDegree.slopeGrowthLE_orderIsoMapComap_symm`: if they are at most `n j`, the slopes
  grow by at most `∑ j, w j * n j` along the inverse of `α`.
* `TauCeti.RankDegree.IsHNSeries.orderIsoMapComap_succ_eq_of_isTypeLE_of_slope_add_lt`: let
  `V' = V` and `D' = D`, and let `α` preserve the ends of a Harder–Narasimhan series. If each pair
  `(A j, B j)` is bounded by a vector with entries at least `-m j`, then `α` preserves the common
  end of two consecutive steps of the series whose slopes differ by more than `∑ j, w j * m j`.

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

/-- Let the rank be the dimension, and let the degree change along `α : V ≃ₗ[K] V'` by the weighted
index of the lattices `A j` and `B j`, with weights `w j ≥ 0`. If all elementary divisors of
`(A j, B j)` are at least `-m j`, then the slopes grow by at most `∑ j, w j * m j` along `α`. -/
theorem slopeGrowthLE_orderIsoMapComap (α : V ≃ₗ[K] V') (hD : ∀ W, D.rank W = finrank K W)
    (hD' : ∀ W, D'.rank W = finrank K W) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hdeg : ∀ W, D'.degree (orderIsoMapComap α W) = D.degree W - W.weightedLengthIndex s w A B)
    {m : ι → ℤ} (hm : ∀ j ∈ s, ∀ a ∈ (A j).latticeElementaryDivisors K (B j), -m j ≤ a) :
    D.SlopeGrowthLE D' (orderIsoMapComap α) (∑ j ∈ s, w j * m j) where
  rank_apply W := (rank_orderIsoMapComap α hD' W).trans (hD W).symm
  degree_sub_le {P Q} hPQ := by
    have h := le_weightedLengthIndex_sub_weightedLengthIndex hw hm hPQ
    simp only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_mul] at h
    rw [hdeg, hdeg, hD, hD]
    linarith

/-- Let the rank be the dimension, and let the degree change along `α : V ≃ₗ[K] V'` by the weighted
index of the lattices `A j` and `B j`, with weights `w j ≥ 0`. If all elementary divisors of
`(A j, B j)` are at most `n j`, then the slopes grow by at most `∑ j, w j * n j` along the inverse
of `α`. -/
theorem slopeGrowthLE_orderIsoMapComap_symm (α : V ≃ₗ[K] V') (hD : ∀ W, D.rank W = finrank K W)
    (hD' : ∀ W, D'.rank W = finrank K W) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hdeg : ∀ W, D'.degree (orderIsoMapComap α W) = D.degree W - W.weightedLengthIndex s w A B)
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

/-- **Self-modifications of bounded type preserve a sufficiently unstable step.** Let the rank be
the dimension, let the degree change along `α : V ≃ₗ[K] V` by the weighted index of the lattices
`A j` and `B j`, with weights `w j ≥ 0`, and let the elementary divisors of `(A j, B j)` be bounded
by a vector `μ j` with entries at least `-m j`. If `α` preserves the ends of a Harder–Narasimhan
series `p`, and the slopes of the consecutive steps `i` and `k` of `p` differ by more than
`∑ j, w j * m j`, then `α` preserves their common end. -/
theorem IsHNSeries.orderIsoMapComap_succ_eq_of_isTypeLE_of_slope_add_lt
    {p : LTSeries (Submodule K V)} (hp : D.IsHNSeries p) (α : V ≃ₗ[K] V)
    (hD : ∀ W, D.rank W = finrank K W) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hdeg : ∀ W, D.degree (orderIsoMapComap α W) = D.degree W - W.weightedLengthIndex s w A B)
    {κ : ι → Type*} [∀ j, Fintype (κ j)] {μ : ∀ j, κ j → ℤ}
    (hAB : ∀ j ∈ s, (A j).IsTypeLE K (B j) (μ j)) {m : ι → ℤ} (hm : ∀ j ∈ s, ∀ l, -m j ≤ μ j l)
    (hhead : orderIsoMapComap α p.head = p.head) (hlast : orderIsoMapComap α p.last = p.last)
    {i k : Fin p.length} (hik : i.succ = k.castSucc)
    (hgap : D.slope (p k.castSucc) (p k.succ) + ∑ j ∈ s, w j * m j <
      D.slope (p i.castSucc) (p i.succ)) :
    orderIsoMapComap α (p i.succ) = p i.succ :=
  (slopeGrowthLE_orderIsoMapComap α hD hD hw hdeg fun j hj ↦
    (hAB j hj).forall_le_latticeElementaryDivisors (hm j hj)).apply_succ_eq_of_slope_add_lt
      hp hhead hlast hik hgap

/-- The relation between the degrees holds for a twist at one place: for a uniformizer `ϖ`, viewed
as a unit `π` of `K`, replacing the lattice `L` by `π⁻¹ • L` raises the degree of every subspace by
`c` times its dimension, that is, it shifts the degree by the constant `-c`. -/
example {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
    [IsFractionRing R K] [Module R V] [IsScalarTower R K V] (L : Submodule R V) [L.IsFullLattice K]
    {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ} (hπ : (π : K) = algebraMap R K ϖ)
    (hD : ∀ W, D.rank W = finrank K W) (c : 𝕜) (W : Submodule K V) :
    (D.shift (fun _ ↦ -c) antitone_const).degree (orderIsoMapComap (LinearEquiv.refl K V) W) =
      D.degree W - W.weightedLengthIndex (Finset.univ : Finset Unit) (fun _ ↦ c) (fun _ ↦ L)
        (fun _ ↦ π⁻¹ • L) := by
  rw [weightedLengthIndex_def, ← neg_lengthIndex (π⁻¹ • L ⊓ _), lengthIndex_inv_smul_inf, hπ,
    Ring.ordFrac_irreducible hϖ]
  simp [hD, mul_comm c]

end RankDegree

end TauCeti
