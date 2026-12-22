/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# Unit flows to infinity and their energy

Defines unit flows from a vertex `a` to infinity (`TauCeti.ElectricalNetwork.IsUnitFlowToInfty`)
and their energy (`TauCeti.ElectricalNetwork.flowEnergyToInfty`), and proves row
finiteness (`IsUnitFlowToInfty.finite_support`), convexity (`IsUnitFlowToInfty.midpoint`),
infinitude of the vertex type (`IsUnitFlowToInfty.infinite`), energy scaling and definiteness
(`flowEnergyToInfty_smul`, `flowEnergyToInfty_eq_zero_iff`), and strict positivity on unit flows
(`IsUnitFlowToInfty.flowEnergyToInfty_pos`).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
-/

public section

open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Unit flows to infinity -/

/-- A unit flow from `a` to infinity: an antisymmetric function on pairs, vanishing where the
conductance vanishes, with net outflow `1` at `a` and `0` at every other vertex. -/
structure IsUnitFlowToInfty (a : V) (θ : V → V → ℝ) : Prop where
  /-- Reversing a pair reverses the flow. -/
  antisymm : ∀ x y, θ x y = -θ y x
  /-- No flow across a pair of zero conductance. -/
  support : ∀ x y, N.cond x y = 0 → θ x y = 0
  /-- No net outflow away from `a`. -/
  node : ∀ x, x ≠ a → ∑ᶠ y, θ x y = 0
  /-- Unit net outflow at `a`. -/
  strength : ∑ᶠ y, θ a y = 1

/-- A unit flow to infinity carries zero flow on diagonal pairs. -/
theorem IsUnitFlowToInfty.diag {N : ElectricalNetwork V} {a : V} {θ : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (x : V) : θ x x = 0 := by
  linarith [hθ.antisymm x x]

/-- In a locally finite network, each row of a unit flow to infinity has finite support. -/
theorem IsUnitFlowToInfty.finite_support {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) (x : V) :
    (Function.support (θ x)).Finite :=
  (N.isLocallyFiniteNetwork_def.1 hlf x).subset fun y hy hc => hy (hθ.support x y hc)

/-- In a locally finite network, the midpoint of two unit flows from `a` to infinity is a unit
flow from `a` to infinity. -/
theorem IsUnitFlowToInfty.midpoint {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    {a : V} {θ η : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    (hη : N.IsUnitFlowToInfty a η) :
    N.IsUnitFlowToInfty a (fun x y => (θ x y + η x y) / 2) where
  antisymm x y := by rw [hθ.antisymm x y, hη.antisymm x y]; ring
  support x y hc := by rw [hθ.support x y hc, hη.support x y hc]; ring
  node x hx := by
    simp_rw [div_eq_mul_inv]
    rw [← finsum_mul, finsum_add_distrib (hθ.finite_support hlf x) (hη.finite_support hlf x),
      hθ.node x hx, hη.node x hx, add_zero, zero_mul]
  strength := by
    simp_rw [div_eq_mul_inv]
    rw [← finsum_mul, finsum_add_distrib (hθ.finite_support hlf a) (hη.finite_support hlf a),
      hθ.strength, hη.strength]
    norm_num

/-- A network supporting a unit flow to infinity has an infinite vertex type. -/
theorem IsUnitFlowToInfty.infinite {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : Infinite V := by
  classical
  by_contra hnot
  have : Finite V := not_infinite_iff_finite.1 hnot
  have : Fintype V := Fintype.ofFinite V
  have h0 : ∑ x : V, ∑ y : V, θ x y = 0 := Finset.univ.sum_sum_eq_zero_of_diag
    (fun x _ => hθ.diag x) (fun x _ y _ _ => by rw [hθ.antisymm x y, neg_add_cancel])
  have h1 : ∑ x : V, ∑ y : V, θ x y = 1 := by
    have hrow : ∀ x : V, ∑ y : V, θ x y = if x = a then 1 else 0 := fun x => by
      rw [← finsum_eq_sum_of_fintype]
      split_ifs with hx
      · exact hx ▸ hθ.strength
      · exact hθ.node x hx
    simp [hrow]
  linarith

/-! ### Flow energy to infinity -/

/-- The energy `(∑' x, ∑' y, θ x y ^ 2 / N.cond x y) / 2 ∈ [0, ∞]` of a flow (pairs of zero
conductance contribute `0`). -/
noncomputable def flowEnergyToInfty (θ : V → V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) / 2

/-- The zero flow has zero energy. -/
@[simp]
theorem flowEnergyToInfty_zero : N.flowEnergyToInfty 0 = 0 := by
  simp [flowEnergyToInfty]

/-- Negating a flow does not change its energy. -/
@[simp]
theorem flowEnergyToInfty_neg (θ : V → V → ℝ) :
    N.flowEnergyToInfty (-θ) = N.flowEnergyToInfty θ := by
  simp only [flowEnergyToInfty, Pi.neg_apply, neg_sq]

/-- Scaling a flow by `c` scales its energy by `ENNReal.ofReal (c ^ 2)`. -/
@[simp]
theorem flowEnergyToInfty_smul (c : ℝ) (θ : V → V → ℝ) :
    N.flowEnergyToInfty (c • θ) = ENNReal.ofReal (c ^ 2) * N.flowEnergyToInfty θ := by
  rw [flowEnergyToInfty, flowEnergyToInfty, mul_comm (ENNReal.ofReal (c ^ 2)),
    ← ENNReal.mul_div_right_comm, mul_comm _ (ENNReal.ofReal (c ^ 2))]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  exact congrArg ENNReal.ofReal (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- A flow vanishing on zero-conductance pairs has zero energy if and only if it is zero. -/
theorem flowEnergyToInfty_eq_zero_iff {N : ElectricalNetwork V} {θ : V → V → ℝ}
    (hs : ∀ x y, N.cond x y = 0 → θ x y = 0) :
    N.flowEnergyToInfty θ = 0 ↔ θ = 0 := by
  rw [flowEnergyToInfty, ENNReal.div_eq_zero_iff]
  simp only [ENNReal.ofNat_ne_top, or_false, tsum_eq_zero_iff, ENNReal.ofReal_eq_zero]
  constructor
  · intro h; ext x y
    rcases (N.nonneg x y).eq_or_lt with hc | hc
    · exact hs x y hc.symm
    · have hsq : θ x y ^ 2 ≤ 0 := (div_nonpos_iff.1 (h x y)).elim
        (fun h' => (not_lt.2 h'.2 hc).elim) (fun h' => h'.1)
      exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
  · rintro rfl x y; simp

/-- Every unit flow to infinity has strictly positive energy. -/
theorem IsUnitFlowToInfty.flowEnergyToInfty_pos {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : 0 < N.flowEnergyToInfty θ := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hθ0 : θ = 0 := (flowEnergyToInfty_eq_zero_iff hθ.support).1 h0
  simpa [hθ0] using hθ.strength

end TauCeti.ElectricalNetwork
