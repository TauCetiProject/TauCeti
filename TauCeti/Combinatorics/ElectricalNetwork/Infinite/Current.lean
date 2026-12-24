/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Combinatorics.ElectricalNetwork.Flow

/-!
# Unit flows to infinity and their energy

Defines unit flows from a vertex `a` to infinity (`TauCeti.ElectricalNetwork.IsUnitFlowToInfty`)
and their energy (`TauCeti.ElectricalNetwork.flowEnergyToInfty`), and proves row
finiteness (`IsUnitFlowToInfty.finite_support`), closure under affine combinations
(`IsUnitFlowToInfty.affineCombination`),
infinitude of the vertex type (`IsUnitFlowToInfty.infinite`), energy scaling and definiteness
(`flowEnergyToInfty_smul`, `flowEnergyToInfty_eq_zero_iff`), the energy of a flow
`a x y - a y x` with `a x y * a y x = 0` (`flowEnergyToInfty_sub_swap`), and strict
positivity on unit flows
(`IsUnitFlowToInfty.flowEnergyToInfty_pos`). Row finiteness and closure under affine
combinations hold on locally finite networks. These objects are the competitors in Thomson's
principle at infinity: on a locally finite connected network with an infinite vertex type, the
resistance to infinity is the infimum of their energies, so they support Thomson's bound and energy
minimization for the resistance to infinity.

Net outflow at a vertex `x` is the finite sum `∑ᶠ y, θ x y` (`finsum`), which takes the junk value
`0` when the row `θ x` has infinite support. Consequently every vertex `x ≠ a` whose row has
infinite support satisfies the `node` condition vacuously, and `IsUnitFlowToInfty` faithfully
encodes the unit flows to infinity of Lyons–Peres §2.5 only on locally finite networks (more
generally, whenever every row of `θ` has finite support).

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
conductance vanishes, with net outflow `1` at `a` and `0` at every other vertex.

Net outflow is the `finsum` `∑ᶠ y, θ x y`, which is the junk value `0` on rows of infinite
support, so this faithfully encodes Lyons–Peres §2.5 unit flows to infinity only on locally finite
networks (or whenever every row of `θ` has finite support). -/
structure IsUnitFlowToInfty (a : V) (θ : V → V → ℝ) : Prop where
  /-- Reversing a pair reverses the flow. -/
  antisymm : ∀ x y, θ x y = -θ y x
  /-- No flow across a pair of zero conductance. -/
  support : ∀ x y, N.cond x y = 0 → θ x y = 0
  /-- No net outflow away from `a`. Since `∑ᶠ` is `0` on rows of infinite support, any vertex
  `x ≠ a` whose row has infinite support satisfies this vacuously. -/
  node : ∀ x, x ≠ a → ∑ᶠ y, θ x y = 0
  /-- Unit net outflow at `a`. -/
  strength : ∑ᶠ y, θ a y = 1

/-- A unit flow to infinity carries zero flow on diagonal pairs. -/
theorem IsUnitFlowToInfty.diag {N : ElectricalNetwork V} {a : V} {θ : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (x : V) : θ x x = 0 :=
  CharZero.eq_neg_self_iff.mp (hθ.antisymm x x)

/-- In a locally finite network, each row of a unit flow to infinity has finite support. -/
theorem IsUnitFlowToInfty.finite_support {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) (x : V) :
    (Function.support (θ x)).Finite :=
  (N.isLocallyFiniteNetwork_def.1 hlf x).subset fun y hy hc => hy (hθ.support x y hc)

/-- In a locally finite network, every affine combination `t • θ + (1 - t) • η` (for any real
`t`) of two unit flows from `a` to infinity is a unit flow from `a` to infinity. -/
theorem IsUnitFlowToInfty.affineCombination {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) {a : V} {θ η : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    (hη : N.IsUnitFlowToInfty a η) (t : ℝ) :
    N.IsUnitFlowToInfty a (t • θ + (1 - t) • η) := by
  have key : ∀ x, ∑ᶠ y, (t • θ + (1 - t) • η) x y =
      t * ∑ᶠ y, θ x y + (1 - t) * ∑ᶠ y, η x y := fun x => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [finsum_add_distrib
      (Function.HasFiniteSupport.fun_mul_right (fun _ => t) (hθ.finite_support hlf x))
      (Function.HasFiniteSupport.fun_mul_right (fun _ => 1 - t) (hη.finite_support hlf x)),
      ← mul_finsum, ← mul_finsum]
  refine ⟨fun x y => ?_, fun x y hc => ?_, fun x hx => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ.antisymm x y, hη.antisymm x y]; ring
  · simp [hθ.support x y hc, hη.support x y hc]
  · rw [key, hθ.node x hx, hη.node x hx]; ring
  · rw [key, hθ.strength, hη.strength]; ring

/-- A network supporting a unit flow to infinity has an infinite vertex type: on a finite vertex
type it would be a unit flow from `a` to `a`, contradicting `IsUnitFlow.ne`. -/
theorem IsUnitFlowToInfty.infinite {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : Infinite V := by
  refine Infinite.of_not_fintype fun _ => ?_
  refine (IsUnitFlow.ne (N := N) (z := a) (θ := θ)
    ⟨hθ.antisymm, hθ.support, fun x hx => ?_, ?_⟩) rfl
  · rw [← finsum_eq_sum_of_fintype]
    exact hθ.node x (by simpa using hx)
  · rw [← finsum_eq_sum_of_fintype]
    exact hθ.strength

/-! ### Flow energy to infinity -/

/-- The energy `(∑' x, ∑' y, θ x y ^ 2 / N.cond x y) / 2 ∈ [0, ∞]` of a flow (pairs of zero
conductance contribute `0`). -/
noncomputable def flowEnergyToInfty (θ : V → V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) / 2

/-- Unfolding lemma for `flowEnergyToInfty`. -/
theorem flowEnergyToInfty_def (θ : V → V → ℝ) :
    N.flowEnergyToInfty θ = (∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) / 2 :=
  (rfl)

/-- The zero flow has zero energy. -/
@[simp]
theorem flowEnergyToInfty_zero : N.flowEnergyToInfty 0 = 0 := by
  simp [flowEnergyToInfty_def]

/-- Negating a flow does not change its energy. -/
@[simp]
theorem flowEnergyToInfty_neg (θ : V → V → ℝ) :
    N.flowEnergyToInfty (-θ) = N.flowEnergyToInfty θ := by
  simp only [flowEnergyToInfty_def, Pi.neg_apply, neg_sq]

/-- Scaling a flow by `c` scales its energy by `ENNReal.ofReal (c ^ 2)`. -/
@[simp]
theorem flowEnergyToInfty_smul (c : ℝ) (θ : V → V → ℝ) :
    N.flowEnergyToInfty (c • θ) = ENNReal.ofReal (c ^ 2) * N.flowEnergyToInfty θ := by
  rw [flowEnergyToInfty_def, flowEnergyToInfty_def, ← mul_div_assoc]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  exact congrArg ENNReal.ofReal (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- If `a x y * a y x = 0` for all `x` and `y`, the energy of the flow `a x y - a y x` is the sum of
`a x y ^ 2 / N.cond x y` over all ordered pairs. -/
theorem flowEnergyToInfty_sub_swap {a : V → V → ℝ} (ha : ∀ x y, a x y * a y x = 0) :
    N.flowEnergyToInfty (fun x y => a x y - a y x) =
      ∑' x, ∑' y, ENNReal.ofReal (a x y ^ 2 / N.cond x y) := by
  have h (x y : V) : ENNReal.ofReal ((a x y - a y x) ^ 2 / N.cond x y) =
      ENNReal.ofReal (a x y ^ 2 / N.cond x y) + ENNReal.ofReal (a y x ^ 2 / N.cond y x) := by
    rw [sub_sq, mul_assoc, ha, mul_zero, sub_zero]
    rw [N.symm y x, add_div, ENNReal.ofReal_add
      (div_nonneg (sq_nonneg _) (N.nonneg _ _)) (div_nonneg (sq_nonneg _) (N.nonneg _ _))]
  have hswap : ∑' x, ∑' y, ENNReal.ofReal (a y x ^ 2 / N.cond y x) =
      ∑' x, ∑' y, ENNReal.ofReal (a x y ^ 2 / N.cond x y) := tsum_comm
  rw [flowEnergyToInfty_def]
  simp only [h, tsum_add]
  rw [hswap, ENNReal.add_div, ENNReal.add_halves]

/-- A flow vanishing on zero-conductance pairs has zero energy if and only if it is zero. -/
theorem flowEnergyToInfty_eq_zero_iff {N : ElectricalNetwork V} {θ : V → V → ℝ}
    (hs : ∀ x y, N.cond x y = 0 → θ x y = 0) :
    N.flowEnergyToInfty θ = 0 ↔ θ = 0 := by
  rw [flowEnergyToInfty_def, ENNReal.div_eq_zero_iff]
  simp only [ENNReal.ofNat_ne_top, or_false, tsum_eq_zero_iff, ENNReal.ofReal_eq_zero]
  constructor
  · intro h; ext x y
    rcases (N.nonneg x y).eq_or_lt with hc | hc
    · exact hs x y hc.symm
    · simpa only [Pi.zero_apply, div_le_iff₀ hc, zero_mul, sq_nonpos_iff] using h x y
  · rintro rfl x y; simp

/-- Every unit flow to infinity has strictly positive energy. -/
theorem IsUnitFlowToInfty.flowEnergyToInfty_pos {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : 0 < N.flowEnergyToInfty θ := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hθ0 : θ = 0 := (flowEnergyToInfty_eq_zero_iff hθ.support).1 h0
  simpa [hθ0] using hθ.strength

end TauCeti.ElectricalNetwork
