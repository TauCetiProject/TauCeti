/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Voltage
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.ElectricalNetwork.Flow
import TauCeti.Topology.Algebra.InfiniteSum.Indicator

/-!
# Unit flows to infinity and their energy

Defines unit flows from a vertex `a` to infinity (`TauCeti.ElectricalNetwork.IsUnitFlowToInfty`)
and their energy (`TauCeti.ElectricalNetwork.flowEnergyToInfty`), and proves row
finiteness (`IsUnitFlowToInfty.finite_support`), closure under affine combinations
(`IsUnitFlowToInfty.affineCombination`),
infinitude of the vertex type (`IsUnitFlowToInfty.infinite`), energy scaling, the parallelogram
law and definiteness (`flowEnergyToInfty_smul`, `flowEnergyToInfty_add_add_flowEnergyToInfty_sub`,
`flowEnergyToInfty_eq_zero_iff`), the energy of a flow
`a x y - a y x` with `a x y * a y x = 0` (`flowEnergyToInfty_sub_swap`), and strict
positivity on unit flows
(`IsUnitFlowToInfty.flowEnergyToInfty_pos`). Row finiteness and closure under affine
combinations hold on locally finite networks. These objects are the competitors in Thomson's
principle at infinity: on a locally finite connected network with an infinite vertex type, the
resistance to infinity is the infimum of their energies, so they support Thomson's bound and energy
minimization for the resistance to infinity. `resistanceToInfty_le_flowEnergyToInfty` is the bound,
on every locally finite network. On a locally finite network with finite resistance to infinity, at
most one unit flow to infinity has energy at most this resistance
(`IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le`). If the network is also preconnected and has
infinitely many vertices, `exists_currentToInfty` gives this flow, the current to infinity: it is
driven by the limit of the voltages of the wired networks (`isUnitFlowToInfty_iSup_wiredVoltage`),
has energy equal to the resistance to infinity, so the infimum is attained, and the wired currents
converge to it along every increasing exhaustion by finite sets.

If an induced network has a unit flow to infinity, the whole network has one of the same energy
(`IsUnitFlowToInfty.exists_of_induce`). If no edge leaves the set of vertices, as for a connected
component, the induced network has a unit flow to infinity of energy below a given bound exactly
when the whole network has one
(`exists_isUnitFlowToInfty_induce_and_flowEnergyToInfty_lt_iff`).

Net outflow at a vertex `x` is the finite sum `∑ᶠ y, θ x y` (`finsum`), which takes the junk value
`0` when the row `θ x` has infinite support. Consequently every vertex `x ≠ a` whose row has
infinite support satisfies the `node` condition vacuously, and `IsUnitFlowToInfty` faithfully
encodes the unit flows to infinity of Lyons–Peres §2.5 only on locally finite networks (more
generally, whenever every row of `θ` has finite support).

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

/-- Every unit flow to infinity has strictly positive energy. -/
theorem IsUnitFlowToInfty.flowEnergyToInfty_pos {N : ElectricalNetwork V} {a : V}
    {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) : 0 < N.flowEnergyToInfty θ := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hθ0 : θ = 0 := (flowEnergyToInfty_eq_zero_iff hθ.support).1 h0
  simpa [hθ0] using hθ.strength

/-- If the induced network `N.induce S` has a unit flow `η` from `a` to infinity, then `N` has a
unit flow from `a` to infinity of the same energy. -/
theorem IsUnitFlowToInfty.exists_of_induce {N : ElectricalNetwork V} {S : Set V} {a : S}
    {η : S → S → ℝ} (hη : (N.induce S).IsUnitFlowToInfty a η) :
    ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ = (N.induce S).flowEnergyToInfty η := by
  classical
  -- Extend `η` by `0`.
  obtain ⟨θ, hθ, hout⟩ : ∃ θ : V → V → ℝ, (∀ x y : S, θ x y = η x y) ∧
      ∀ x y, ¬(x ∈ S ∧ y ∈ S) → θ x y = 0 :=
    ⟨fun x y => if h : x ∈ S ∧ y ∈ S then η ⟨x, h.1⟩ ⟨y, h.2⟩ else 0,
      fun x y => dite_eq_left ⟨x.property, y.property⟩, fun x y h => dite_eq_right h⟩
  have hrow (x : S) : ∑ᶠ y, θ x y = ∑ᶠ y, η x y :=
    (TauCeti.finsum_comp_eq_of_injective Subtype.val_injective (θ x) fun y hy =>
      hout x y fun h => hy ⟨⟨y, h.2⟩, rfl⟩).symm.trans (finsum_congr (hθ x))
  have h0 (x y : V) (h : ¬(x ∈ S ∧ y ∈ S)) : ENNReal.ofReal (θ x y ^ 2 / N.cond x y) = 0 := by
    simp [hout x y h]
  refine ⟨θ, ⟨fun x y => ?_, fun x y hc => ?_, fun x hx => ?_, (hrow a).trans hη.strength⟩, ?_⟩
  · by_cases h : x ∈ S ∧ y ∈ S
    · rw [hθ ⟨x, h.1⟩ ⟨y, h.2⟩, hθ ⟨y, h.2⟩ ⟨x, h.1⟩, hη.antisymm]
    · rw [hout x y h, hout y x (mt And.symm h), neg_zero]
  · by_cases h : x ∈ S ∧ y ∈ S
    · rw [hθ ⟨x, h.1⟩ ⟨y, h.2⟩, hη.support _ _ (by rw [induce_cond, hc])]
    · exact hout x y h
  · by_cases h : x ∈ S
    · exact (hrow ⟨x, h⟩).trans (hη.node _ fun h' => hx (congrArg Subtype.val h'))
    · exact finsum_eq_zero_of_forall_eq_zero fun y => hout x y fun h' => h h'.1
  · rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
    congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := S)
      (f := fun x => ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) fun x hx =>
        by_contra fun h => hx (tsum_eq_zero_iff.2 fun y => h0 x y fun h' => h h'.1)]
    refine tsum_congr fun x => ?_
    rw [← tsum_subtype_eq_of_support_subset (s := S)
      (f := fun y => ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) fun y hy =>
        by_contra fun h => hy (h0 x y fun h' => h h'.2)]
    simp only [hθ, induce_cond]

/-- If no edge of positive conductance leaves the set of vertices `S`, then for `a ∈ S` the induced
network `N.induce S` has a unit flow from `a` to infinity of energy less than `E` exactly when `N`
has one. -/
theorem exists_isUnitFlowToInfty_induce_and_flowEnergyToInfty_lt_iff {S : Set V}
    (hS : ∀ x ∈ S, ∀ y, 0 < N.cond x y → y ∈ S) (a : S) (E : ℝ≥0∞) :
    (∃ η, (N.induce S).IsUnitFlowToInfty a η ∧ (N.induce S).flowEnergyToInfty η < E) ↔
      ∃ θ, N.IsUnitFlowToInfty a θ ∧ N.flowEnergyToInfty θ < E := by
  constructor
  · rintro ⟨η, hη, hE⟩
    obtain ⟨θ, hθ, h⟩ := hη.exists_of_induce
    exact ⟨θ, hθ, h.trans_lt hE⟩
  · rintro ⟨θ, hθ, hE⟩
    -- Restrict the flow to `S`: no flow leaves `S`.
    have hrow (x : S) : ∑ᶠ y : S, θ x y = ∑ᶠ y, θ x y :=
      TauCeti.finsum_comp_eq_of_injective Subtype.val_injective (θ x) fun y hy =>
        hθ.support x y <|
          (not_lt.1 fun h => hy ⟨⟨y, hS x x.property y h⟩, rfl⟩).antisymm (N.nonneg x y)
    refine ⟨fun x y => θ x y, ⟨fun x y => hθ.antisymm x y, fun x y hc => hθ.support x y ?_,
      fun x hx => (hrow x).trans (hθ.node x fun h => hx (Subtype.ext h)),
      (hrow a).trans hθ.strength⟩, lt_of_le_of_lt ?_ hE⟩
    · rwa [induce_cond] at hc
    · rw [flowEnergyToInfty_def, flowEnergyToInfty_def]
      refine ENNReal.div_le_div_right ?_ 2
      simp only [induce_cond]
      exact (tsum_le_tsum fun x : S => tsum_comp_le_tsum_of_injective Subtype.val_injective
        fun y => ENNReal.ofReal (θ x y ^ 2 / N.cond x y)).trans
        (tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun x => ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y))

/-! ### Thomson's bound at infinity -/

/-- In the energy of a unit flow to infinity the pairs with one entry in a finite set `S` count
twice, and at each `x ∈ S` the edges that leave `S` have at least the energy of a single edge with
their total flow and total conductance (Bergström's inequality). If infinitely many edges leave `S`
at `x`, their total conductance is the junk value `0`, and so is the energy of the single edge. -/
private theorem IsUnitFlowToInfty.sum_add_two_mul_le_tsum_tsum {N : ElectricalNetwork V}
    {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) (S : Finset V) :
    ∑ x : S, (∑ y : S, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) + 2 * ENNReal.ofReal
      ((∑ᶠ y ∈ (↑S : Set V)ᶜ, θ x y) ^ 2 / ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y)) ≤
      ∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) := by
  rw [tsum_tsum_eq_add_of_symm (s := (S : Set V)) fun x _ y _ => by
    simp only [hθ.antisymm x y, neg_sq, N.symm x y]]
  simp only [← tsum_fintype (L := .unconditional _), nsmul_eq_mul, Nat.cast_ofNat]
  refine le_add_right (tsum_le_tsum fun x => add_le_add le_rfl ?_)
  gcongr
  simp only [← finsum_set_coe_eq_finsum_mem]
  obtain hfin | hfin := (Function.support fun y : ↥((S : Set V)ᶜ) => N.cond x y).finite_or_infinite
  swap
  · simp [finsum_of_infinite_support hfin]
  have hsupp : (Function.support fun y : ↥((S : Set V)ᶜ) => θ x y) ⊆ hfin.toFinset :=
    fun y hy => by simpa using mt (hθ.support x y) hy
  have h := Finset.sq_sum_div_le_sum_sq_div hfin.toFinset (fun y => θ x y)
    (g := fun y => N.cond x y) fun y hy => (N.nonneg x y).lt_of_ne' (by simpa using hy)
  rw [← finsum_eq_sum_of_support_subset _ hsupp,
    ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.ge] at h
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun (y : ↥((S : Set V)ᶜ)) _ =>
    div_nonneg (sq_nonneg (θ x y)) (N.nonneg x y)]
  exact sum_le_tsum hfin.toFinset

/-- Wiring the complement of a finite set `S` that contains `a` turns a unit flow from `a` to
infinity in a locally finite network into a unit flow from `a` to `none` of no greater energy. -/
private theorem IsUnitFlowToInfty.exists_isUnitFlow_wired {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    {S : Finset V} (ha : a ∈ S) :
    ∃ φ, (N.wired S).IsUnitFlow (some ⟨a, ha⟩) none φ ∧
      ENNReal.ofReal ((N.wired S).flowEnergy φ) ≤ N.flowEnergyToInfty θ := by
  let b (x : S) : ℝ := ∑ᶠ y ∈ (↑S : Set V)ᶜ, θ x y
  let φ : Option S → Option S → ℝ
    | some x, some y => θ x y
    | some x, none => b x
    | none, some y => -b y
    | none, none => 0
  have hfin (x : S) : (Function.support fun y : ↥((S : Set V)ᶜ) => N.cond x y).Finite :=
    (N.isLocallyFiniteNetwork_def.1 hlf x).preimage Subtype.val_injective.injOn
  have hb0 (x : S) (hx : ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y = 0) : b x = 0 := by
    simp only [b, ← finsum_set_coe_eq_finsum_mem] at hx ⊢
    refine finsum_eq_zero_of_forall_eq_zero fun y => hθ.support x y (le_antisymm ?_ (N.nonneg x y))
    exact (single_le_finsum y (hfin x) fun _ => N.nonneg _ _).trans_eq hx
  have hrow (x : S) : ∑ v, φ (some x) v = ∑ᶠ y, θ x y := by
    simp only [Fintype.sum_option, φ, b, Set.mem_compl_iff, Finset.mem_coe]
    rw [finsum_eq_sum_add_finsum_compl (hθ.finite_support hlf x) S,
      finsum_subtype_eq_finsum_cond (f := θ x) (fun i => i ∉ S), add_comm]
  refine ⟨φ, ⟨?_, ?_, ?_, (hrow _).trans hθ.strength⟩, ?_⟩
  · rintro (_ | x) (_ | y) <;> simp [φ, ← hθ.antisymm]
  · rintro (_ | x) (_ | y) hc
    · simp [φ]
    · simp [φ, hb0 y (N.wired_cond_none_some S y ▸ hc)]
    · simp [φ, hb0 x (N.wired_cond_some_none S x ▸ hc)]
    · simp [φ, hθ.support x y (N.wired_cond_some_some S x y ▸ hc)]
  · rintro (_ | x) hx
    · simp at hx
    · exact (hrow x).trans (hθ.node x fun h => hx (by simp [← h]))
  have hsum : ∑ u, ∑ v, φ u v ^ 2 / (N.wired S).cond u v = ∑ x : S, (∑ y : S,
      θ x y ^ 2 / N.cond x y + 2 * (b x ^ 2 / ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y)) := by
    simp only [Fintype.sum_option, φ, wired_cond_some_some, wired_cond_some_none,
      wired_cond_none_some, neg_sq, Finset.sum_add_distrib, two_mul]
    ring
  have hE (x y : V) : 0 ≤ θ x y ^ 2 / N.cond x y := div_nonneg (sq_nonneg _) (N.nonneg x y)
  have hB (x : S) : 0 ≤ b x ^ 2 / ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y :=
    div_nonneg (sq_nonneg _) (finsum_nonneg fun _ => finsum_nonneg fun _ => N.nonneg _ _)
  rw [flowEnergy_def, flowEnergyToInfty_def, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_div_right (le_trans ?_ (hθ.sum_add_two_mul_le_tsum_tsum S)) 2
  rw [hsum, ENNReal.ofReal_sum_of_nonneg fun (x : S) _ => add_nonneg
    (Finset.sum_nonneg fun (y : S) _ => hE x y) (mul_nonneg zero_le_two (hB x))]
  refine Finset.sum_le_sum fun x _ => ENNReal.ofReal_add_le.trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun (y : S) _ => hE x y, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]

/-- **Thomson's bound at infinity** (Lyons–Peres, proof of Theorem 2.11): on a locally finite
network, every unit flow from `a` to infinity has energy at least the resistance from `a` to
infinity, in `[0, ∞]`. The network need not be connected and the resistance may be infinite. -/
theorem resistanceToInfty_le_flowEnergyToInfty {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) :
    N.resistanceToInfty a ≤ N.flowEnergyToInfty θ := by
  classical
  refine N.resistanceToInfty_le_iff.2 fun S => ?_
  by_cases ha : a ∈ S
  · obtain ⟨φ, hφ, hle⟩ := hθ.exists_isUnitFlow_wired hlf ha
    rw [N.wiredResistance_of_mem ha]
    exact (ENNReal.ofReal_le_ofReal ((N.wired S).effResistance_le_flowEnergy hφ)).trans hle
  · simp [ha]

/-- **Uniqueness of the minimal unit flow to infinity** (Lyons–Peres, Proposition 2.12): on a
locally finite network in which the resistance from `a` to infinity is finite, two unit flows from
`a` to infinity with energy at most this resistance are equal. The network need not be connected;
the existence of such a flow is not claimed. -/
theorem IsUnitFlowToInfty.eq_of_flowEnergyToInfty_le {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) {a : V} (hR : N.resistanceToInfty a ≠ ∞) {θ η : V → V → ℝ}
    (hθ : N.IsUnitFlowToInfty a θ) (hη : N.IsUnitFlowToInfty a η)
    (hEθ : N.flowEnergyToInfty θ ≤ N.resistanceToInfty a)
    (hEη : N.flowEnergyToInfty η ≤ N.resistanceToInfty a) : θ = η := by
  have hsum : 4 * N.resistanceToInfty a ≤ N.flowEnergyToInfty (θ + η) := by
    have hmid : θ + η = (2 : ℝ) • ((1 / 2 : ℝ) • θ + (1 - 1 / 2 : ℝ) • η) := by module
    have hfour : ENNReal.ofReal (2 ^ 2) = 4 := by norm_num
    rw [hmid, flowEnergyToInfty_smul, hfour]
    gcongr
    exact resistanceToInfty_le_flowEnergyToInfty hlf (hθ.affineCombination hlf hη (1 / 2))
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

/-- On a locally finite preconnected network with infinitely many vertices and finite resistance
from `a` to infinity, the supremum of the wired voltages over all finite sets, which is their limit,
drives a unit flow from `a` to infinity. -/
theorem isUnitFlowToInfty_iSup_wiredVoltage [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hconn : N.graph.Preconnected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    N.IsUnitFlowToInfty a fun x y => N.cond x y *
      ((⨆ S : Finset V, N.wiredVoltage S a x) - ⨆ S : Finset V, N.wiredVoltage S a y) := by
  classical
  have hrow := N.isLocallyFiniteNetwork_def.1 hlf
  have hv := tendsto_wiredVoltage hlf hconn hR monotone_id
    fun y => ⟨{y}, Finset.mem_singleton_self y⟩
  -- The node law of the wired voltages is a finite sum, so it passes to the limit.
  have hnode (x : V) : ∑ᶠ y, N.cond x y * ((⨆ S : Finset V, N.wiredVoltage S a x) -
      ⨆ S : Finset V, N.wiredVoltage S a y) = if x = a then 1 else 0 := by
    rw [finsum_eq_sum_of_support_subset_of_finite _ (support_mul_subset_left _ _) (hrow x)]
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun y _ => ((hv x).sub (hv y)).const_mul _)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop {x}] with S hS
    rw [← finsum_cond_mul_wiredVoltage_sub (connected_wired hconn (fun y => hrow y)
      S.exists_notMem).preconnected a (Finset.singleton_subset_iff.1 hS) (hrow x)]
    exact finsum_eq_sum_of_support_subset_of_finite _ (support_mul_subset_left _ _) (hrow x)
  exact ⟨fun x y => by rw [N.symm x y]; ring, fun x y hc => by simp [hc],
    fun x hx => by simpa [hx] using hnode x, by simpa using hnode a⟩

/-- On a locally finite preconnected network with infinitely many vertices and finite resistance
from `a` to infinity, the unit flow driven by the supremum of the wired voltages, the limit
voltage, has energy equal to the resistance from `a` to infinity. So the current to infinity is
`i = c · dv` for the limit `v` of the wired voltages. -/
theorem flowEnergyToInfty_iSup_wiredVoltage [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hconn : N.graph.Preconnected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    N.flowEnergyToInfty (fun x y => N.cond x y *
      ((⨆ S : Finset V, N.wiredVoltage S a x) - ⨆ S : Finset V, N.wiredVoltage S a y)) =
      N.resistanceToInfty a := by
  refine le_antisymm ?_
    (resistanceToInfty_le_flowEnergyToInfty hlf (isUnitFlowToInfty_iSup_wiredVoltage hlf hconn hR))
  rw [N.flowEnergyToInfty_cond_mul_sub fun x => ⨆ S : Finset V, N.wiredVoltage S a x]
  exact N.potentialEnergy_le_of_tendsto (tendsto_wiredVoltage hlf hconn hR monotone_id
    fun y => ⟨{y}, Finset.mem_singleton_self y⟩) <| .of_forall fun S =>
      (potentialEnergy_wiredVoltage (fun x => N.isLocallyFiniteNetwork_def.1 hlf x) a).trans_le
        (N.ofReal_wiredResistance_le_resistanceToInfty S a)

/-- **The current to infinity** (Lyons–Peres, Proposition 2.12): on a locally finite preconnected
network with infinitely many vertices and finite resistance from `a` to infinity, there is a unit
flow `i` from `a` to infinity whose energy is this resistance. Every unit flow from `a` to infinity
with energy at most the resistance equals `i`, and along every increasing exhaustion by finite sets
the currents of the wired networks converge to `i` on every pair of vertices. -/
theorem exists_currentToInfty [Infinite V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (hconn : N.graph.Preconnected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    ∃ i, N.IsUnitFlowToInfty a i ∧ N.flowEnergyToInfty i = N.resistanceToInfty a ∧
      (∀ θ, N.IsUnitFlowToInfty a θ →
        N.flowEnergyToInfty θ ≤ N.resistanceToInfty a → θ = i) ∧
      ∀ {ι : Type*} [Preorder ι] {S : ι → Finset V},
        Monotone S → (∀ x, ∃ n, x ∈ S n) → ∀ x y,
        Tendsto (fun n => N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y)) atTop
          (𝓝 (i x y)) := by
  have hi := isUnitFlowToInfty_iSup_wiredVoltage hlf hconn hR
  have hE := (flowEnergyToInfty_iSup_wiredVoltage hlf hconn hR).le
  exact ⟨_, hi, hE.antisymm (resistanceToInfty_le_flowEnergyToInfty hlf hi),
    fun θ hθ hEθ => hθ.eq_of_flowEnergyToInfty_le hlf hR hi hEθ hE, fun hS hcover x y =>
      ((tendsto_wiredVoltage hlf hconn hR hS hcover x).sub
        (tendsto_wiredVoltage hlf hconn hR hS hcover y)).const_mul _⟩

end TauCeti.ElectricalNetwork
