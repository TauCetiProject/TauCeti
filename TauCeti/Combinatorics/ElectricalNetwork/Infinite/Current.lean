/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Voltage
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Combinatorics.ElectricalNetwork.Flow
import TauCeti.Topology.Algebra.InfiniteSum.Bergstrom
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.InfiniteSum.Indicator

/-!
# Unit flows to infinity and their energy

Defines unit flows from a vertex `a` to infinity (`TauCeti.ElectricalNetwork.IsUnitFlowToInfty`)
and their energy (`TauCeti.ElectricalNetwork.flowEnergyToInfty`), and proves the node law as a
convergent series (`IsUnitFlowToInfty.hasSum`, `isUnitFlowToInfty_iff`), row finiteness
(`IsUnitFlowToInfty.finite_support`), closure under affine combinations
(`IsUnitFlowToInfty.affineCombination`),
infinitude of the vertex type (`IsUnitFlowToInfty.infinite`), energy scaling, the parallelogram
law and definiteness (`flowEnergyToInfty_smul`, `flowEnergyToInfty_add_add_flowEnergyToInfty_sub`,
`flowEnergyToInfty_eq_zero_iff`), the energy of a flow
`a x y - a y x` with `a x y * a y x = 0` (`flowEnergyToInfty_sub_swap`), and strict
positivity on unit flows
(`IsUnitFlowToInfty.flowEnergyToInfty_pos`). Row finiteness holds at every vertex with finitely many
neighbours, the others on every network.

These objects are the competitors in Thomson's principle at infinity. Let the network have finite
weights: the conductances at every vertex are summable. If it is preconnected and has infinitely
many vertices, the resistance to infinity is the infimum of their energies
(`resistanceToInfty_eq_iInf_flowEnergyToInfty`). The lower bound
`resistanceToInfty_le_flowEnergyToInfty` needs neither connectedness nor infinitely many vertices,
and summable conductances only at the vertices joined to `a`. Under the same assumption, if the
resistance to infinity is finite, at most one unit flow to infinity has energy at most this
resistance (`IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le`). If the network has finite weights and
infinitely many vertices and is preconnected, and the resistance from `a` to infinity is finite,
`exists_currentToInfty` gives this flow, the current to infinity: it is driven by the limit of the
voltages of the wired networks (`isUnitFlowToInfty_iSup_wiredVoltage`), has energy equal to the
resistance to infinity, so the infimum is attained, and the wired currents converge to it along
every increasing exhaustion by finite sets. The wired voltages are bounded by the resistance to
infinity `R`, so the currents out of `x` are dominated by the summable family `c x y * R`, and the
node law passes to the limit at every vertex, also at one with infinitely many neighbours.

If the network induced on a set of vertices has a unit flow to infinity, the whole network has one
of the same energy that vanishes outside this set (`IsUnitFlowToInfty.exists_of_induce`).
Conversely, a unit flow to infinity that never leaves a set of vertices restricts to one in the
induced network (`IsUnitFlowToInfty.induce`), and restriction does not increase the energy
(`flowEnergyToInfty_induce_le`); it preserves the energy of a flow that vanishes at all other pairs
(`flowEnergyToInfty_eq_induce`). A potential has the energy of the current that it drives
(`flowEnergyToInfty_cond_mul_sub`). So restricting a potential does not increase its energy
(`potentialEnergy_induce_le`), and preserves it if both ends of every edge along which the potential
changes belong to the set (`potentialEnergy_eq_induce`).

If no edge leaves the set of vertices, as for a connected component, the induced network has a unit
flow to infinity of energy below a given bound exactly when the whole network has one
(`exists_isUnitFlowToInfty_induce_and_flowEnergyToInfty_lt_iff`), and the energies of the finitely
supported potentials equal to one at a vertex of the set have the same infimum in both networks
(`iInf_potentialEnergy_induce`).

Net outflow at a vertex `x` is the sum `∑' y, θ x y` of a series, which a unit flow is required to
make absolutely convergent (`IsUnitFlowToInfty.summable`), so that the node conditions never hold
through the junk value `0` of a divergent series. The vertex `x` may have infinitely many
neighbours. For a function of finite energy this convergence is automatic at every vertex `x` with
summable conductances, if the function vanishes on the pairs `x`, `y` of zero conductance
(`summable_of_flowEnergyToInfty_ne_top`).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Section 2.5.
* Thomson's bound at infinity was formalized before in PaperLib (google-deepmind/formal-papers,
  `PaperLib/Probability/RandomWalk/ElectricalNetwork/Infinite.lean`,
  `ProbabilityTheory.inv_le_effectiveConductanceInf_of_isUnitFlowToInf`), for conductances
  `V → V → ℝ≥0` and the effective conductance to infinity.
-/

public section

open Filter Function
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Unit flows to infinity -/

/-- A unit flow from `a` to infinity (Lyons–Peres §2.5): an antisymmetric function on pairs,
vanishing where the conductance vanishes, with net outflow `1` at `a` and `0` at every other vertex.
The net outflow `∑' y, θ x y` at every vertex `x` converges absolutely; on a locally finite network
this is automatic, the sum being finite. -/
structure IsUnitFlowToInfty (a : V) (θ : V → V → ℝ) : Prop where
  /-- Reversing a pair reverses the flow. -/
  antisymm : ∀ x y, θ x y = -θ y x
  /-- No flow across a pair of zero conductance. -/
  support : ∀ x y, N.cond x y = 0 → θ x y = 0
  /-- The flow out of each vertex converges absolutely. -/
  summable : ∀ x, Summable (θ x)
  /-- No net outflow away from `a`. -/
  node : ∀ x, x ≠ a → ∑' y, θ x y = 0
  /-- Unit net outflow at `a`. -/
  strength : ∑' y, θ a y = 1

/-- A unit flow to infinity carries zero flow on diagonal pairs. -/
theorem IsUnitFlowToInfty.diag {N : ElectricalNetwork V} {a : V} {θ : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (x : V) : θ x x = 0 :=
  CharZero.eq_neg_self_iff.mp (hθ.antisymm x x)

/-- **The node law.** The flow out of every vertex `x` of a unit flow from `a` to infinity is
summable, with sum `1` if `x = a` and `0` otherwise. -/
theorem IsUnitFlowToInfty.hasSum {N : ElectricalNetwork V} {a : V} {θ : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (x : V) [Decidable (x = a)] :
    HasSum (θ x) (if x = a then 1 else 0) := by
  rw [(hθ.summable x).hasSum_iff]
  split_ifs with h
  · rw [h, hθ.strength]
  · exact hθ.node x h

variable {N} in
/-- A unit flow from `a` to infinity is an antisymmetric function on pairs that vanishes where the
conductance does and whose flow out of every vertex `x` is summable, with sum `1` if `x = a` and `0`
otherwise. -/
theorem isUnitFlowToInfty_iff {a : V} [DecidablePred (· = a)] {θ : V → V → ℝ} :
    N.IsUnitFlowToInfty a θ ↔ (∀ x y, θ x y = -θ y x) ∧ (∀ x y, N.cond x y = 0 → θ x y = 0) ∧
      ∀ x, HasSum (θ x) (if x = a then 1 else 0) :=
  ⟨fun hθ => ⟨hθ.antisymm, hθ.support, fun x => hθ.hasSum x⟩, fun ⟨hanti, hsupp, hsum⟩ =>
    ⟨hanti, hsupp, fun x => (hsum x).summable, fun x hx => by simpa [hx] using (hsum x).tsum_eq,
      by simpa using (hsum a).tsum_eq⟩⟩

/-- At a vertex with finitely many vertices at positive conductance, a unit flow to infinity has
finite support. -/
theorem IsUnitFlowToInfty.finite_support {N : ElectricalNetwork V} {a : V} {θ : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (x : V) (hx : (Function.support (N.cond x)).Finite) :
    (Function.support (θ x)).Finite :=
  hx.subset fun y hy hc => hy (hθ.support x y hc)

/-- Every affine combination `t • θ + (1 - t) • η` (for any real `t`) of two unit flows from `a` to
infinity is a unit flow from `a` to infinity. -/
theorem IsUnitFlowToInfty.affineCombination {N : ElectricalNetwork V} {a : V} {θ η : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (hη : N.IsUnitFlowToInfty a η) (t : ℝ) :
    N.IsUnitFlowToInfty a (t • θ + (1 - t) • η) := by
  classical
  refine isUnitFlowToInfty_iff.2 ⟨fun x y => ?_, fun x y hc => ?_, fun x => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ.antisymm x y, hη.antisymm x y]; ring
  · simp [hθ.support x y hc, hη.support x y hc]
  · convert ((hθ.hasSum x).mul_left t).add ((hη.hasSum x).mul_left (1 - t)) using 1
    ring

/-- A network that has a unit flow from a vertex to infinity has infinitely many vertices. -/
theorem IsUnitFlowToInfty.infinite {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : Infinite V := by
  refine Infinite.of_not_fintype fun _ => ?_
  refine (IsUnitFlow.ne (N := N) (z := a) (θ := θ)
    ⟨hθ.antisymm, hθ.support, fun x hx => ?_, ?_⟩) rfl
  · rw [← tsum_fintype (L := .unconditional _)]
    exact hθ.node x (by simpa using hx)
  · rw [← tsum_fintype (L := .unconditional _)]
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

/-- **Parallelogram law** for the energy (Lyons–Peres (2.16)): for all functions `θ` and `η` on
pairs of vertices, the energies of `θ + η` and `θ - η` add up to twice the sum of the energies of
`θ` and `η`, in `[0, ∞]`. -/
theorem flowEnergyToInfty_add_add_flowEnergyToInfty_sub (θ η : V → V → ℝ) :
    N.flowEnergyToInfty (θ + η) + N.flowEnergyToInfty (θ - η) =
      2 * (N.flowEnergyToInfty θ + N.flowEnergyToInfty η) := by
  simp only [flowEnergyToInfty_def, ← ENNReal.add_div, ← mul_div_assoc, ← tsum_add,
    ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun x => tsum_congr fun y => ?_
  have hE (z : ℝ) : 0 ≤ z ^ 2 / N.cond x y := div_nonneg (sq_nonneg z) (N.nonneg x y)
  rw [← ENNReal.ofReal_add (hE _) (hE _), ← ENNReal.ofReal_add (hE _) (hE _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact congrArg ENNReal.ofReal (by simp only [Pi.add_apply, Pi.sub_apply]; ring)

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

/-- The energy of the current driven by a potential is the energy of the potential. -/
@[simp]
theorem flowEnergyToInfty_cond_mul_sub (f : V → ℝ) :
    N.flowEnergyToInfty (fun x y => N.cond x y * (f x - f y)) = N.potentialEnergy f := by
  rw [flowEnergyToInfty_def, potentialEnergy_def]
  congr 1
  refine tsum_congr fun x => tsum_congr fun y => congrArg ENNReal.ofReal ?_
  rcases eq_or_ne (N.cond x y) 0 with hc | hc
  · simp [hc]
  · field_simp

/-- Let a function `θ` on pairs have finite energy. Then its values out of a vertex `x` with
summable conductances are summable, if they vanish where the conductances do. So on a network with
finite weights the condition `IsUnitFlowToInfty.summable` holds for every function of finite energy
that vanishes where the conductance does. -/
theorem summable_of_flowEnergyToInfty_ne_top {θ : V → V → ℝ} {x : V}
    (hθ : ∀ y, N.cond x y = 0 → θ x y = 0) (hE : N.flowEnergyToInfty θ ≠ ∞)
    (hsum : Summable (N.cond x)) : Summable (θ x) := by
  have h : ∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) ≠ ∞ := fun h => hE <| by
    rw [flowEnergyToInfty_def, h, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
  exact ((ENNReal.tsum_ofReal_ne_top_iff fun y => div_nonneg (sq_nonneg _) (N.nonneg x y)).1
    (ne_top_of_tsum_ne_top h x)).of_sq_div hsum hθ

/-- Restricting a flow to a set `S` of vertices does not increase its energy: the pairs with both
entries in `S` contribute at most the whole sum. -/
theorem flowEnergyToInfty_induce_le (S : Set V) (θ : V → V → ℝ) :
    (N.induce S).flowEnergyToInfty (fun x y => θ x y) ≤ N.flowEnergyToInfty θ := by
  rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
  refine ENNReal.div_le_div_right ?_ 2
  simp only [induce_cond]
  exact (tsum_le_tsum fun x : S => tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun y => ENNReal.ofReal (θ x y ^ 2 / N.cond x y)).trans
    (tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun x => ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y))

variable {N} in
/-- If the flow `θ` vanishes at every pair of vertices that are not both in the set `S`, then it has
the same energy in the induced network `N.induce S` as in `N`. -/
theorem flowEnergyToInfty_eq_induce {S : Set V} {θ : V → V → ℝ}
    (hθ : ∀ x y, θ x y ≠ 0 → x ∈ S ∧ y ∈ S) :
    N.flowEnergyToInfty θ = (N.induce S).flowEnergyToInfty fun x y => θ x y := by
  have h0 (x y : V) (h : ¬(x ∈ S ∧ y ∈ S)) : ENNReal.ofReal (θ x y ^ 2 / N.cond x y) = 0 := by
    simp [not_imp_comm.1 (hθ x y) h]
  rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := S)
    (f := fun x => ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) fun x hx =>
      by_contra fun h => hx (tsum_eq_zero_iff.2 fun y => h0 x y fun h' => h h'.1)]
  refine tsum_congr fun x => ?_
  rw [← tsum_subtype_eq_of_support_subset (s := S)
    (f := fun y => ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) fun y hy =>
      by_contra fun h => hy (h0 x y fun h' => h h'.2)]
  simp only [induce_cond]

/-- Restricting a potential to a set `S` of vertices does not increase its energy. -/
theorem potentialEnergy_induce_le (S : Set V) (f : V → ℝ) :
    (N.induce S).potentialEnergy (fun x => f x) ≤ N.potentialEnergy f := by
  simpa only [← flowEnergyToInfty_cond_mul_sub, induce_cond] using
    N.flowEnergyToInfty_induce_le S fun x y => N.cond x y * (f x - f y)

variable {N} in
/-- If both ends of every edge along which the potential `f` changes lie in the set of vertices `S`,
then `f` has the same energy in the induced network `N.induce S` as in `N`. By symmetry it is enough
to assume this of the first end. -/
theorem potentialEnergy_eq_induce {S : Set V} {f : V → ℝ}
    (hS : ∀ x y, N.graph.Adj x y → f x ≠ f y → x ∈ S) :
    N.potentialEnergy f = (N.induce S).potentialEnergy fun x => f x := by
  simp only [← flowEnergyToInfty_cond_mul_sub, induce_cond]
  refine flowEnergyToInfty_eq_induce fun x y h => ?_
  have hf : f x ≠ f y := sub_ne_zero.1 (right_ne_zero_of_mul h)
  have hxy : N.graph.Adj x y := N.graph_adj.2 ⟨fun e => hf (congrArg f e),
    (N.nonneg x y).lt_of_ne' (left_ne_zero_of_mul h)⟩
  exact ⟨hS x y hxy hf, hS y x hxy.symm hf.symm⟩

variable {N} in
/-- If no edge of positive conductance leaves the set of vertices `S`, then for `a ∈ S` the energies
of the finitely supported potentials with value one at `a` have the same infimum in the induced
network `N.induce S` as in `N`. -/
theorem iInf_potentialEnergy_induce {S : Set V} (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S)
    (a : S) :
    ⨅ (g : S → ℝ) (_ : g a = 1) (_ : (support g).Finite), (N.induce S).potentialEnergy g =
      ⨅ (f : V → ℝ) (_ : f a = 1) (_ : (support f).Finite), N.potentialEnergy f := by
  refine le_antisymm (le_iInf fun f => le_iInf₂ fun ha hf => ?_)
    (le_iInf fun g => le_iInf₂ fun ha hg => ?_)
  · exact iInf_le_of_le (fun x => f x) <| iInf₂_le_of_le ha
      (hf.preimage Subtype.val_injective.injOn) (N.potentialEnergy_induce_le S f)
  · -- Extend `g` by zero.
    let f : V → ℝ := extend Subtype.val g 0
    have hval (x : S) : f x = g x := Subtype.val_injective.extend_apply g 0 x
    have h0 {x : V} (hx : x ∉ S) : f x = 0 :=
      extend_apply' g (0 : V → ℝ) x fun ⟨y, hy⟩ => hx (hy ▸ y.property)
    have hsupp : support f ⊆ Subtype.val '' support g := fun x hx => by
      have hxS : x ∈ S := by_contra fun h => hx (h0 h)
      exact ⟨⟨x, hxS⟩, by simpa [← hval] using hx, rfl⟩
    have hedge (x y : V) (hxy : N.graph.Adj x y) (hne : f x ≠ f y) : x ∈ S := by
      by_contra hx
      exact hne ((h0 hx).trans
        (h0 fun hy => hx (hS y hy x (N.cond_pos_of_adj hxy.symm))).symm)
    refine iInf_le_of_le f <| iInf₂_le_of_le ((hval a).trans ha)
      ((hg.image _).subset hsupp) ?_
    rw [potentialEnergy_eq_induce hedge, funext hval]

/-- Every unit flow to infinity has strictly positive energy. -/
theorem IsUnitFlowToInfty.flowEnergyToInfty_pos {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : 0 < N.flowEnergyToInfty θ := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hθ0 : θ = 0 := (flowEnergyToInfty_eq_zero_iff hθ.support).1 h0
  simpa [hθ0] using hθ.strength

/-- If the induced network `N.induce S` has a unit flow `η` from `a` to infinity, then `N` has a
unit flow from `a` to infinity of the same energy that vanishes outside `S`. -/
theorem IsUnitFlowToInfty.exists_of_induce {N : ElectricalNetwork V} {S : Set V} {a : S}
    {η : S → S → ℝ} (hη : (N.induce S).IsUnitFlowToInfty a η) :
    ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ = (N.induce S).flowEnergyToInfty η ∧
      ∀ x ∉ S, θ x = 0 := by
  classical
  -- Extend `η` by `0`.
  obtain ⟨θ, hθ, hout⟩ : ∃ θ : V → V → ℝ, (∀ x y : S, θ x y = η x y) ∧
      ∀ x y, ¬(x ∈ S ∧ y ∈ S) → θ x y = 0 :=
    ⟨fun x y => if h : x ∈ S ∧ y ∈ S then η ⟨x, h.1⟩ ⟨y, h.2⟩ else 0,
      fun x y => dite_eq_left ⟨x.property, y.property⟩, fun x y h => dite_eq_right h⟩
  have hrow (x : S) : HasSum (θ x) (if x = a then 1 else 0) :=
    (hasSum_subtype_iff_of_support_subset (s := S) fun y hy =>
      by_contra fun h => hy (hout x y fun h' => h h'.2)).1 ((hη.hasSum x).congr_fun (hθ x))
  have hzero (x : V) (h : x ∉ S) : HasSum (θ x) 0 :=
    hasSum_zero.congr_fun fun y => hout x y fun h' => h h'.1
  refine ⟨θ, isUnitFlowToInfty_iff.2 ⟨fun x y => ?_, fun x y hc => ?_, fun x => ?_⟩, ?_,
    fun x hx => funext fun y => hout x y fun h => hx h.1⟩
  · by_cases h : x ∈ S ∧ y ∈ S
    · rw [hθ ⟨x, h.1⟩ ⟨y, h.2⟩, hθ ⟨y, h.2⟩ ⟨x, h.1⟩, hη.antisymm]
    · rw [hout x y h, hout y x (mt And.symm h), neg_zero]
  · by_cases h : x ∈ S ∧ y ∈ S
    · rw [hθ ⟨x, h.1⟩ ⟨y, h.2⟩, hη.support _ _ (by rw [induce_cond, hc])]
    · exact hout x y h
  · by_cases h : x ∈ S
    · simpa only [Subtype.ext_iff] using hrow ⟨x, h⟩
    · rw [ite_eq_right fun h' : x = a => h (h' ▸ a.property)]
      exact hzero x h
  · rw [flowEnergyToInfty_eq_induce fun x y => not_imp_comm.1 (hout x y)]
    simp only [hθ]

/-- If a unit flow from `a ∈ S` to infinity never leaves the set of vertices `S`, its restriction to
`S` is a unit flow from `a` to infinity in the induced network `N.induce S`. -/
theorem IsUnitFlowToInfty.induce {N : ElectricalNetwork V} {S : Set V} {a : S} {θ : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (hS : ∀ x ∈ S, ∀ y, θ x y ≠ 0 → y ∈ S) :
    (N.induce S).IsUnitFlowToInfty a fun x y => θ x y := by
  classical
  have hrow (x : S) : HasSum (fun y : S => θ x y) (if x = a then 1 else 0) := by
    simpa only [Subtype.ext_iff, comp_def] using
      (hasSum_subtype_iff_of_support_subset (s := S) fun y hy => hS x x.property y hy).2
        (hθ.hasSum x)
  refine isUnitFlowToInfty_iff.2 ⟨fun x y => hθ.antisymm x y, fun x y hc => hθ.support x y ?_, hrow⟩
  rwa [induce_cond] at hc

/-- If no edge of positive conductance leaves the set of vertices `S`, then for `a ∈ S` the induced
network `N.induce S` has a unit flow from `a` to infinity of energy less than `E` exactly when `N`
has one. -/
theorem exists_isUnitFlowToInfty_induce_and_flowEnergyToInfty_lt_iff {S : Set V}
    (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S) (a : S) (E : ℝ≥0∞) :
    (∃ η, (N.induce S).IsUnitFlowToInfty a η ∧ (N.induce S).flowEnergyToInfty η < E) ↔
      ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ < E := by
  constructor
  · rintro ⟨η, hη, hE⟩
    obtain ⟨θ, hθ, h, -⟩ := hη.exists_of_induce
    exact ⟨θ, hθ, h.trans_lt hE⟩
  · rintro ⟨θ, hθ, hE⟩
    -- No flow leaves `S`.
    exact ⟨_, hθ.induce fun x hx y h => hS x hx y
      ((N.nonneg x y).lt_of_ne' fun hc => h (hθ.support x y hc)),
      (N.flowEnergyToInfty_induce_le S θ).trans_lt hE⟩

/-! ### Thomson's bound at infinity -/

/-- Let `θ` be antisymmetric on the pairs with one entry in a finite set `S`, and vanish on those of
zero conductance. In its energy these pairs count twice, and at each `x ∈ S` the edges that leave
`S` have at least the energy of a single edge with their total flow and total conductance
(Bergström's inequality). -/
private theorem sum_add_two_mul_le_tsum_tsum {θ : V → V → ℝ} (S : Finset V)
    (hanti : ∀ x ∈ S, ∀ y ∉ S, θ x y = -θ y x)
    (hsupp : ∀ x ∈ S, ∀ y ∉ S, N.cond x y = 0 → θ x y = 0) :
    ∑ x : S, (∑ y : S, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) + 2 * ENNReal.ofReal
      ((∑' y : ↥((↑S : Set V)ᶜ), θ x y) ^ 2 / ∑' y : ↥((↑S : Set V)ᶜ), N.cond x y)) ≤
      ∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) := by
  rw [tsum_tsum_eq_add_of_symm (s := (S : Set V)) fun x hx y hy => by
    simp only [hanti x hx y hy, neg_sq, N.symm x y]]
  simp only [← tsum_fintype (L := .unconditional _), nsmul_eq_mul, Nat.cast_ofNat]
  refine le_add_right (tsum_le_tsum fun x => add_le_add le_rfl ?_)
  gcongr
  exact ENNReal.ofReal_sq_tsum_div_tsum_le_tsum (fun y => N.nonneg x y) fun y =>
    hsupp x x.property y y.property

/-- A unit flow from `a` to infinity can be replaced by one of no greater energy that vanishes
outside the connected component of `a`: restrict it to this component and extend by `0`. -/
private theorem IsUnitFlowToInfty.exists_eq_zero_of_not_reachable {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) :
    ∃ η, N.IsUnitFlowToInfty a η ∧ N.flowEnergyToInfty η ≤ N.flowEnergyToInfty θ ∧
      ∀ x, ¬N.graph.Reachable a x → η x = 0 := by
  let S : Set V := {x | N.graph.Reachable a x}
  have hS : (N.induce S).IsUnitFlowToInfty ⟨a, SimpleGraph.Reachable.refl a⟩ fun x y => θ x y :=
    hθ.induce fun x (hx : N.graph.Reachable a x) y h => hx.trans <| N.reachable_of_cond_pos <|
      (N.nonneg x y).lt_of_ne' fun hc => h (hθ.support x y hc)
  obtain ⟨η, hη, hE, h0⟩ := hS.exists_of_induce
  exact ⟨η, hη, hE.trans_le (N.flowEnergyToInfty_induce_le S θ), h0⟩

/-- Let `a ∈ S`, and let the conductances be summable at every vertex of the finite set `S` at which
the unit flow from `a` to infinity does not vanish. Wiring the complement of `S` turns this flow
into a unit flow from `a` to `none` of no greater energy. -/
private theorem IsUnitFlowToInfty.exists_isUnitFlow_wired {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) {S : Finset V}
    (hsum : ∀ x : S, θ x ≠ 0 → Summable (N.cond x)) (ha : a ∈ S) :
    ∃ φ, (N.wired S).IsUnitFlow (some ⟨a, ha⟩) none φ ∧
      ENNReal.ofReal ((N.wired S).flowEnergy φ) ≤ N.flowEnergyToInfty θ := by
  let b (x : S) : ℝ := ∑' y : ↥((↑S : Set V)ᶜ), θ x y
  let φ : Option S → Option S → ℝ
    | some x, some y => θ x y
    | some x, none => b x
    | none, some y => -b y
    | none, none => 0
  have hb0 (x : S) (hx : (N.wired S).cond (some x) none = 0) : b x = 0 := by
    by_cases h0 : θ x = 0
    · simp [b, h0]
    exact (tsum_congr fun y : ↥((↑S : Set V)ᶜ) => hθ.support x y
      ((wired_cond_some_none_eq_zero_iff x (hsum x h0)).1 hx y y.property)).trans tsum_zero
  have hrow (x : S) : ∑ v, φ (some x) v = ∑' y, θ x y := by
    simp only [Fintype.sum_option, φ, b]
    rw [← (hθ.summable x).sum_add_tsum_compl (s := S), ← Finset.sum_coe_sort S, add_comm]
  refine ⟨φ, ⟨?_, ?_, ?_, (hrow _).trans hθ.strength⟩, ?_⟩
  · rintro (_ | x) (_ | y) <;> simp [φ, ← hθ.antisymm]
  · rintro (_ | x) (_ | y) hc
    · simp [φ]
    · simp [φ, hb0 y ((N.wired S).symm _ _ ▸ hc)]
    · simp [φ, hb0 x hc]
    · simp [φ, hθ.support x y (N.wired_cond_some_some S x y ▸ hc)]
  · rintro (_ | x) hx
    · simp at hx
    · exact (hrow x).trans (hθ.node x fun h => hx (by simp [← h]))
  have hsq : ∑ u, ∑ v, φ u v ^ 2 / (N.wired S).cond u v = ∑ x : S, (∑ y : S,
      θ x y ^ 2 / N.cond x y + 2 * (b x ^ 2 / ∑' y : ↥((↑S : Set V)ᶜ), N.cond x y)) := by
    simp only [Fintype.sum_option, φ, wired_cond_some_some, wired_cond_some_none,
      wired_cond_none_some, neg_sq, Finset.sum_add_distrib, two_mul]
    ring
  have hE (x y : V) : 0 ≤ θ x y ^ 2 / N.cond x y := div_nonneg (sq_nonneg _) (N.nonneg x y)
  have hB (x : S) : 0 ≤ b x ^ 2 / ∑' y : ↥((↑S : Set V)ᶜ), N.cond x y :=
    div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => N.nonneg _ _)
  rw [flowEnergy_def, flowEnergyToInfty_def, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_div_right (le_trans ?_
    (N.sum_add_two_mul_le_tsum_tsum S (fun x _ y _ => hθ.antisymm x y)
      fun x _ y _ => hθ.support x y)) 2
  rw [hsq, ENNReal.ofReal_sum_of_nonneg fun (x : S) _ => add_nonneg
    (Finset.sum_nonneg fun (y : S) _ => hE x y) (mul_nonneg zero_le_two (hB x))]
  refine Finset.sum_le_sum fun x _ => ENNReal.ofReal_add_le.trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun (y : S) _ => hE x y, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]

/-- **Thomson's bound at infinity** (Lyons–Peres, proof of Theorem 2.11): if the conductances at
every vertex joined to `a` are summable, every unit flow from `a` to infinity has energy at least
the resistance from `a` to infinity, in `[0, ∞]`. The network need not be connected and the
resistance may be infinite. -/
theorem resistanceToInfty_le_flowEnergyToInfty {N : ElectricalNetwork V} {a : V}
    (hsum : ∀ x, N.graph.Reachable a x → Summable (N.cond x)) {θ : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) : N.resistanceToInfty a ≤ N.flowEnergyToInfty θ := by
  classical
  -- It suffices to consider a flow that vanishes outside the component of `a`.
  obtain ⟨η, hη, hηθ, h0⟩ := hθ.exists_eq_zero_of_not_reachable
  refine (N.resistanceToInfty_le_iff.2 fun S => ?_).trans hηθ
  by_cases ha : a ∈ S
  · obtain ⟨φ, hφ, hle⟩ := hη.exists_isUnitFlow_wired
      (fun x hx => hsum x (not_imp_comm.1 (h0 x) hx)) ha
    rw [N.wiredResistance_of_mem ha]
    exact (ENNReal.ofReal_le_ofReal ((N.wired S).effResistance_le_flowEnergy hφ)).trans hle
  · simp [ha]

/-- **Uniqueness of the minimal unit flow to infinity** (Lyons–Peres, Proposition 2.12): if the
conductances at every vertex joined to `a` are summable and the resistance from `a` to infinity is
finite, two unit flows from `a` to infinity with energy at most this resistance are equal. The
network need not be connected; the existence of such a flow is not claimed. -/
theorem IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le {N : ElectricalNetwork V} {a : V}
    (hsum : ∀ x, N.graph.Reachable a x → Summable (N.cond x)) (hR : N.resistanceToInfty a ≠ ∞)
    {θ η : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) (hη : N.IsUnitFlowToInfty a η)
    (hEθ : N.flowEnergyToInfty θ ≤ N.resistanceToInfty a)
    (hEη : N.flowEnergyToInfty η ≤ N.resistanceToInfty a) : θ = η := by
  have hadd : 4 * N.resistanceToInfty a ≤ N.flowEnergyToInfty (θ + η) := by
    have hmid : θ + η = (2 : ℝ) • ((1 / 2 : ℝ) • θ + (1 - 1 / 2 : ℝ) • η) := by module
    have hfour : ENNReal.ofReal (2 ^ 2) = 4 := by norm_num
    rw [hmid, flowEnergyToInfty_smul, hfour]
    gcongr
    exact resistanceToInfty_le_flowEnergyToInfty hsum (hθ.affineCombination hη (1 / 2))
  have hle : 4 * N.resistanceToInfty a + N.flowEnergyToInfty (θ - η) ≤
      4 * N.resistanceToInfty a + 0 := calc
    _ ≤ N.flowEnergyToInfty (θ + η) + N.flowEnergyToInfty (θ - η) := by gcongr
    _ = 2 * (N.flowEnergyToInfty θ + N.flowEnergyToInfty η) :=
      N.flowEnergyToInfty_add_add_flowEnergyToInfty_sub θ η
    _ ≤ 2 * (N.resistanceToInfty a + N.resistanceToInfty a) := by gcongr
    _ = 4 * N.resistanceToInfty a + 0 := by ring
  have hzero : N.flowEnergyToInfty (θ - η) = 0 := nonpos_iff_eq_zero.1
    ((ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hR)).1 hle)
  exact sub_eq_zero.1 ((flowEnergyToInfty_eq_zero_iff fun x y hc => by
    simp [hθ.support x y hc, hη.support x y hc]).1 hzero)

/-! ### The current to infinity -/

/-- On a preconnected network with finite weights, infinitely many vertices and finite resistance
from `a` to infinity, the supremum of the wired voltages over all finite sets, which is their limit,
drives a unit flow from `a` to infinity. -/
theorem isUnitFlowToInfty_iSup_wiredVoltage [Infinite V] {N : ElectricalNetwork V}
    (hsum : ∀ x, Summable (N.cond x)) (hconn : N.graph.Preconnected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    N.IsUnitFlowToInfty a fun x y => N.cond x y *
      ((⨆ S : Finset V, N.wiredVoltage S a x) - ⨆ S : Finset V, N.wiredVoltage S a y) := by
  classical
  have hv (y : V) : Tendsto (fun S : Finset V => N.wiredVoltage S a y) atTop
      (𝓝 (⨆ S : Finset V, N.wiredVoltage S a y)) := tendsto_wiredVoltage_atTop hsum hconn hR y
  refine isUnitFlowToInfty_iff.2 ⟨fun x y => by rw [N.symm x y]; ring, fun x y hc => by simp [hc],
    fun x => ?_⟩
  have hlim (y : V) := ((hv x).sub (hv y)).const_mul (N.cond x y)
  -- The currents out of `x` are dominated by `c x y * R`, so the node law passes to the limit.
  have hbound (S : Finset V) (y : V) :
      ‖N.cond x y * (N.wiredVoltage S a x - N.wiredVoltage S a y)‖ ≤
        N.cond x y * (N.resistanceToInfty a).toReal := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (N.nonneg x y)]
    have hv0 := N.wiredVoltage_nonneg S a
    have hvR := N.wiredVoltage_le_toReal_resistanceToInfty hR S
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.2
      ⟨(sub_le_self _ (hv0 y)).trans (hvR x), (sub_le_self _ (hv0 x)).trans (hvR y)⟩) (N.nonneg x y)
  have hdom := (hsum x).mul_right (N.resistanceToInfty a).toReal
  have hs := summable_cond_mul_sub (hsum x) (fun y => le_of_tendsto' (hv y).abs fun S =>
    (abs_of_nonneg (N.wiredVoltage_nonneg S a y)).trans_le
      (N.wiredVoltage_le_toReal_resistanceToInfty hR S y)) (⨆ S : Finset V, N.wiredVoltage S a x)
  refine hs.hasSum_iff.2 <| tendsto_nhds_unique
    (tendsto_tsum_of_dominated_convergence hdom hlim (.of_forall hbound))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop {x}] with S hS
  exact (hasSum_cond_mul_wiredVoltage_sub (connected_wired hconn (fun y => hsum y)
    S.exists_notMem).preconnected a (Finset.singleton_subset_iff.1 hS) (hsum x)).tsum_eq.symm

/-- On a preconnected network with finite weights, infinitely many vertices and finite resistance
from `a` to infinity, the unit flow driven by the supremum of the wired voltages, the limit
voltage, has energy equal to the resistance from `a` to infinity. So the current to infinity is
`i = c · dv` for the limit `v` of the wired voltages. -/
theorem flowEnergyToInfty_iSup_wiredVoltage [Infinite V] {N : ElectricalNetwork V}
    (hsum : ∀ x, Summable (N.cond x)) (hconn : N.graph.Preconnected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    N.flowEnergyToInfty (fun x y => N.cond x y *
      ((⨆ S : Finset V, N.wiredVoltage S a x) - ⨆ S : Finset V, N.wiredVoltage S a y)) =
      N.resistanceToInfty a := by
  refine le_antisymm ?_ <| resistanceToInfty_le_flowEnergyToInfty (fun x _ => hsum x)
    (isUnitFlowToInfty_iSup_wiredVoltage hsum hconn hR)
  rw [N.flowEnergyToInfty_cond_mul_sub fun x => ⨆ S : Finset V, N.wiredVoltage S a x]
  exact N.potentialEnergy_le_of_tendsto (tendsto_wiredVoltage_atTop hsum hconn hR) <|
    .of_forall fun S => (potentialEnergy_wiredVoltage fun x _ => hsum x).trans_le
      (N.ofReal_wiredResistance_le_resistanceToInfty S a)

/-- **Thomson's principle at infinity**: on a preconnected network with finite weights and
infinitely many vertices, the resistance from `a` to infinity is the infimum, in `[0, ∞]`, of the
energies of the unit flows from `a` to infinity. If it is infinite, every such flow has infinite
energy. -/
theorem resistanceToInfty_eq_iInf_flowEnergyToInfty [Infinite V] {N : ElectricalNetwork V}
    (hsum : ∀ x, Summable (N.cond x)) (hconn : N.graph.Preconnected) (a : V) :
    N.resistanceToInfty a =
      ⨅ (θ : V → V → ℝ) (_ : N.IsUnitFlowToInfty a θ), N.flowEnergyToInfty θ := by
  refine le_antisymm (le_iInf₂ fun θ hθ =>
    resistanceToInfty_le_flowEnergyToInfty (fun x _ => hsum x) hθ) ?_
  obtain hR | hR := eq_or_ne (N.resistanceToInfty a) ∞
  · exact le_top.trans_eq hR.symm
  · exact iInf₂_le_of_le _ (isUnitFlowToInfty_iSup_wiredVoltage hsum hconn hR)
      (flowEnergyToInfty_iSup_wiredVoltage hsum hconn hR).le

/-- **The current to infinity** (Lyons–Peres, Proposition 2.12): on a preconnected network with
finite weights, infinitely many vertices and finite resistance from `a` to infinity, there is a unit
flow `i` from `a` to infinity whose energy is this resistance. Every unit flow from `a` to infinity
with energy at most the resistance equals `i`, and along every increasing exhaustion by finite sets
the currents of the wired networks converge to `i` on every pair of vertices. -/
theorem exists_currentToInfty [Infinite V] {N : ElectricalNetwork V}
    (hsum : ∀ x, Summable (N.cond x)) (hconn : N.graph.Preconnected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    ∃ i, N.IsUnitFlowToInfty a i ∧ N.flowEnergyToInfty i = N.resistanceToInfty a ∧
      (∀ θ, N.IsUnitFlowToInfty a θ →
        N.flowEnergyToInfty θ ≤ N.resistanceToInfty a → θ = i) ∧
      ∀ {ι : Type*} [Preorder ι] {S : ι → Finset V},
        Monotone S → (∀ x, ∃ n, x ∈ S n) → ∀ x y,
        Tendsto (fun n => N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y)) atTop
          (𝓝 (i x y)) := by
  have hi := isUnitFlowToInfty_iSup_wiredVoltage hsum hconn hR
  have hE := flowEnergyToInfty_iSup_wiredVoltage hsum hconn hR
  exact ⟨_, hi, hE, fun θ hθ hEθ => hθ.eq_of_flowEnergyToInfty_le (fun x _ => hsum x) hR hi
    hEθ hE.le,
    fun hS hcover x y =>
      ((tendsto_wiredVoltage hsum hconn hR hS hcover x).sub
        (tendsto_wiredVoltage hsum hconn hR hS hcover y)).const_mul _⟩

end TauCeti.ElectricalNetwork
