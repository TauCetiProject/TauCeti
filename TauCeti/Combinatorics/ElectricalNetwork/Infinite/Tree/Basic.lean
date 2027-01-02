/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Current
public import TauCeti.Combinatorics.Tree.MaxFlowMinCut

/-!
# Tree flows as unit flows to infinity

Let a network on the vertices of a locally finite plane tree `T` have conductance `c y` on the edge
from the parent of `y` to `y`. A flow on `T` of positive strength that vanishes where `c` does,
divided by its strength, is a unit flow from the root to infinity in the network. Its energy is the
tree energy `∑ θ(x)² / c(x)` over the non-root vertices, divided by the square of the strength.

Such flows are the competitors in Thomson's principle at infinity. For `c x = λ ^ (-|x|)` with
`0 < λ < br T`, `TauCeti.LocallyFiniteTree.exists_isFlow_of_lt_branchingNumber` gives a flow whose
energy `TauCeti.LocallyFiniteTree.IsFlow.tsum_sq_div_le_tsum_mul_strength` bounds, so the network
has a unit flow of finite energy. This is the flow used for the transience half of Lyons's theorem.

## Main results

* `TauCeti.LocallyFiniteTree.IsFlow.exists_isUnitFlowToInfty_and_flowEnergyToInfty_eq`: a flow of
  positive strength that vanishes where the conductance does, divided by its strength, gives a unit
  flow from the root to infinity whose energy is the tree energy divided by the square of the
  strength.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Sections 2.5 and 3.2.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree}

/-- **A tree flow is a unit flow to infinity.** Let `N` be a network on the vertices of `T` with
conductance `c y` between each non-root vertex `y` and its parent, and let `θ` be a flow on `T` of
positive strength that vanishes at the non-root vertices where `c` does. Then `N` has a unit flow
from the root to infinity whose energy is `∑ θ(x)² / c(x)` over the non-root vertices `x`, divided
by the square of the strength of `θ`. The energy is computed in `[0, ∞]`, where `0 / 0 = 0`. -/
theorem IsFlow.exists_isUnitFlowToInfty_and_flowEnergyToInfty_eq {θ c : List ℕ → ℝ≥0}
    (hθ : T.IsFlow θ) (hs : 0 < T.strength θ) {N : ElectricalNetwork {u // T.IsVertex u}}
    (hN : ∀ (x y : {u // T.IsVertex u}) (j : ℕ), y.val = x.val ++ [j] → N.cond x y = c y.val)
    (hc : ∀ x, T.IsVertex x → x ≠ [] → c x = 0 → θ x = 0) :
    ∃ Θ, N.IsUnitFlowToInfty ⟨[], isVertex_nil⟩ Θ ∧ N.flowEnergyToInfty Θ =
      (∑' x : {u // T.IsVertex u ∧ u ≠ []}, (θ x.val : ℝ≥0∞) ^ 2 / c x.val) /
        (T.strength θ : ℝ≥0∞) ^ 2 := by
  classical
  -- `a x y` is `θ y` if `y` is a child of `x`; the unit flow is `(a x y - a y x) / strength θ`
  let a (x y : {u // T.IsVertex u}) : ℝ := if ∃ j, y.val = x.val ++ [j] then (θ y.val : ℝ) else 0
  have hsq (x y) : (N.cond x y = 0 → a x y = 0) ∧ ENNReal.ofReal (a x y ^ 2 / N.cond x y) =
      if ∃ j, y.val = x.val ++ [j] then (θ y.val : ℝ≥0∞) ^ 2 / c y.val else 0 := by
    by_cases h : ∃ j, y.val = x.val ++ [j]
    · have ⟨j, hj⟩ := h
      have h0 := hc y.val y.property (by simp [hj])
      simp only [a, ite_eq_left h, hN x y j hj, NNReal.coe_eq_zero]
      refine ⟨h0, (eq_zero_or_pos (c y.val)).elim (fun hcy ↦ ?_) fun hcy ↦ ?_⟩
      · simp [hcy, h0 hcy]
      · simp [ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 hcy), ENNReal.ofReal_pow]
    · simp [a, h]
  have hmul (x y) : a x y * a y x = 0 := by
    obtain ⟨j, hj⟩ | h := Classical.em (∃ j, y.val = x.val ++ [j])
    · simp [a, hj]
    · simp [a, h]
  have hfin (x) : Function.HasFiniteSupport fun y ↦ a x y :=
    (finite_setOf_exists_eq_append_singleton x).subset fun y hy ↦
      by_contra fun h ↦ hy (ite_eq_right h)
  have hrow (x) : ∑' y, a x y = ∑ j ∈ Finset.Icc 1 (T.val x.val), (θ (x.val ++ [j]) : ℝ) :=
    (tsum_eq_finsum (hfin x)).trans (finsum_ite_exists_eq_append_singleton (fun u ↦ (θ u : ℝ)) x)
  have hsum (x) : Summable fun y ↦ a x y := summable_of_hasFiniteSupport (hfin x)
  have hsum' (x) : Summable fun y ↦ a y x :=
    summable_of_hasFiniteSupport <| (Set.finite_singleton ⟨_, x.property.dropLast⟩).subset
      fun y hy ↦ by_contra fun h ↦ hy <| ite_eq_right fun ⟨j, hj⟩ ↦
        h ((exists_eq_append_singleton_iff (by simp [hj])).1 ⟨j, hj⟩)
  refine ⟨(T.strength θ : ℝ)⁻¹ • fun x y ↦ a x y - a y x, ⟨fun x y ↦ ?_, fun x y h ↦ ?_,
    fun x ↦ ((hsum x).sub (hsum' x)).mul_left _, fun x hx ↦ ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg, neg_sub]
  · simp [(hsq x y).1 h, (hsq y x).1 (N.symm x y ▸ h)]
  · have hx0 : x.val ≠ [] := fun h ↦ hx (Subtype.ext h)
    obtain ⟨p, hp⟩ : ∃ p : {u // T.IsVertex u}, ∀ y : {u // T.IsVertex u},
        (∃ j, x.val = y.val ++ [j]) ↔ y = p := ⟨_, fun _ ↦ exists_eq_append_singleton_iff hx0⟩
    simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left]
    rw [(hsum x).tsum_sub (hsum' x), hrow x, tsum_eq_single p (by simp +contextual [a, hp]),
      ← NNReal.coe_sum, ← hθ.apply_eq_sum x.property hx0]
    simp [a, hp]
  · have h0 (y) : a y ⟨[], isVertex_nil⟩ = 0 := by simp [a]
    simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, h0, sub_zero]
    rw [hrow, ← NNReal.coe_sum, ← rootDegree_eq]
    simp [← strength_eq, hs.ne']
  · have hchild := tsum_tsum_ite_exists_eq_append_singleton (T := T) fun u ↦ (θ u : ℝ≥0∞) ^ 2 / c u
    have hscale : ENNReal.ofReal ((T.strength θ : ℝ)⁻¹ ^ 2) = ((T.strength θ : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hs),
        ENNReal.ofReal_coe_nnreal, ENNReal.inv_pow]
    rw [ElectricalNetwork.flowEnergyToInfty_smul, N.flowEnergyToInfty_sub_swap hmul]
    simp only [(hsq _ _).2]
    rw [hchild, hscale, mul_comm, ← div_eq_mul_inv]

end TauCeti.LocallyFiniteTree
