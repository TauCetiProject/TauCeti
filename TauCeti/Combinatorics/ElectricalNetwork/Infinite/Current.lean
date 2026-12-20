/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import TauCeti.Combinatorics.ElectricalNetwork.Flow
public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic

/-!
# Unit flows to infinity, Thomson's bound, and the unit current to infinity

For an electrical network `N : ElectricalNetwork V`, we define unit flows from a vertex `a` to
infinity (`N.IsUnitFlowToInfty a θ`) and their Dirichlet energy (`N.flowEnergyToInfty θ`). We
prove Thomson's bound at infinity at full generality (assuming only local finiteness), establish
monotonicity of wired voltages, and construct the unique energy-minimizing unit current to infinity
whenever `N.resistanceToInfty a ≠ ∞`.

## Main definitions

* `TauCeti.ElectricalNetwork.IsUnitFlowToInfty`: an antisymmetric function on pairs, vanishing
  where conductance vanishes, with net outflow `1` at `a` and `0` everywhere else.
* `TauCeti.ElectricalNetwork.flowEnergyToInfty`: the energy
  `(∑' x, ∑' y, θ x y ^ 2 / N.cond x y) / 2 ∈ [0, ∞]` of a flow.

## Main results

* `TauCeti.ElectricalNetwork.flowEnergyToInfty_midpoint_add`: the parallelogram identity for flow
  energy.
* `TauCeti.ElectricalNetwork.resistanceToInfty_le_flowEnergyToInfty`: Thomson's bound at infinity,
  `N.resistanceToInfty a ≤ N.flowEnergyToInfty θ`, assuming only `N.IsLocallyFinite`.
* `TauCeti.ElectricalNetwork.wiredVoltage_mono`: wired voltages increase with the finite set `S`.
* `TauCeti.ElectricalNetwork.exists_currentToInfty`: existence, energy equality, uniqueness, and
  exhaustion-limit convergence of the unit current to infinity when `N.resistanceToInfty a ≠ ∞`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 2.11, Proposition 2.12, and (2.16), pp. 39–41.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Unit flows to infinity and flow energy -/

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

/-- The energy `(∑' x, ∑' y, θ x y ^ 2 / N.cond x y) / 2 ∈ [0, ∞]` of a flow (terms with zero
conductance count `0`). -/
noncomputable def flowEnergyToInfty (θ : V → V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) / 2

/-- Definitional characterization of `flowEnergyToInfty`. -/
theorem flowEnergyToInfty_def (θ : V → V → ℝ) :
    N.flowEnergyToInfty θ = (∑' x, ∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)) / 2 := (rfl)

/-- The zero flow has zero energy. -/
@[simp]
theorem flowEnergyToInfty_zero : N.flowEnergyToInfty 0 = 0 := by
  simp [flowEnergyToInfty_def]

/-- Negating a flow does not change its energy. -/
@[simp]
theorem flowEnergyToInfty_neg (θ : V → V → ℝ) :
    N.flowEnergyToInfty (-θ) = N.flowEnergyToInfty θ := by
  simp only [flowEnergyToInfty_def, Pi.neg_apply, neg_sq]

/-- A flow vanishing on zero-conductance pairs has zero energy if and only if it is zero. -/
theorem flowEnergyToInfty_eq_zero_iff {N : ElectricalNetwork V} {θ : V → V → ℝ}
    (hs : ∀ x y, N.cond x y = 0 → θ x y = 0) :
    N.flowEnergyToInfty θ = 0 ↔ θ = 0 := by
  rw [flowEnergyToInfty_def, ENNReal.div_eq_zero_iff]
  simp only [ENNReal.ofNat_ne_top, or_false, tsum_eq_zero_iff, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    ext x y
    rcases (N.nonneg x y).eq_or_lt with hc | hc
    · exact hs x y hc.symm
    · have hle : θ x y ^ 2 / N.cond x y ≤ 0 := h x y
      have hsq : θ x y ^ 2 ≤ 0 := (div_nonpos_iff.1 hle).elim
        (fun h' => (not_lt.2 h'.2 hc).elim) (fun h' => h'.1)
      exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
  · rintro rfl x y
    simp

/-- **Parallelogram identity** for flow energy to infinity. -/
theorem flowEnergyToInfty_midpoint_add (θ η : V → V → ℝ) :
    N.flowEnergyToInfty (fun x y => (θ x y + η x y) / 2) +
        N.flowEnergyToInfty (fun x y => (θ x y - η x y) / 2) =
      (N.flowEnergyToInfty θ + N.flowEnergyToInfty η) / 2 := by
  simp only [flowEnergyToInfty_def]
  rw [← ENNReal.add_div, ← ENNReal.add_div]
  congr 1
  rw [← tsum_add, ← tsum_add]
  have hterm : ∀ x y : V,
      ENNReal.ofReal (((θ x y + η x y) / 2) ^ 2 / N.cond x y) +
          ENNReal.ofReal (((θ x y - η x y) / 2) ^ 2 / N.cond x y) =
        (ENNReal.ofReal (θ x y ^ 2 / N.cond x y) +
          ENNReal.ofReal (η x y ^ 2 / N.cond x y)) / 2 := by
    intro x y
    have h1 : 0 ≤ ((θ x y + η x y) / 2) ^ 2 / N.cond x y := div_nonneg (sq_nonneg _) (N.nonneg x y)
    have h2 : 0 ≤ ((θ x y - η x y) / 2) ^ 2 / N.cond x y := div_nonneg (sq_nonneg _) (N.nonneg x y)
    have h3 : 0 ≤ θ x y ^ 2 / N.cond x y := div_nonneg (sq_nonneg _) (N.nonneg x y)
    have h4 : 0 ≤ η x y ^ 2 / N.cond x y := div_nonneg (sq_nonneg _) (N.nonneg x y)
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add h3 h4,
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_div_of_pos zero_lt_two]
    congr 1
    ring
  have hsum : ∑' x, (∑' y, ENNReal.ofReal (((θ x y + η x y) / 2) ^ 2 / N.cond x y) +
      ∑' y, ENNReal.ofReal (((θ x y - η x y) / 2) ^ 2 / N.cond x y)) =
      (∑' x, (∑' y, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) +
        ∑' y, ENNReal.ofReal (η x y ^ 2 / N.cond x y))) / 2 := by
    simp only [div_eq_mul_inv]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← tsum_add, ← tsum_add, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun y => by simpa only [div_eq_mul_inv] using hterm x y
  exact hsum

/-- In a locally finite network, each row of a unit flow to infinity has finite support. -/
theorem IsUnitFlowToInfty.finite_support {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) (x : V) :
    (Function.support (θ x)).Finite :=
  (N.isLocallyFinite_def.1 hlf x).subset fun y hy hc => hy (hθ.support x y hc)

/-- The midpoint of two unit flows from `a` to infinity is a unit flow from `a` to infinity. -/
theorem IsUnitFlowToInfty.midpoint {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {a : V} {θ η : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) (hη : N.IsUnitFlowToInfty a η) :
    N.IsUnitFlowToInfty a (fun x y => (θ x y + η x y) / 2) where
  antisymm x y := by rw [hθ.antisymm x y, hη.antisymm x y]; ring
  support x y hc := by rw [hθ.support x y hc, hη.support x y hc]; ring
  node x hx := by
    have hfinθ := hθ.finite_support hlf x
    have hfinη := hη.finite_support hlf x
    have hdiv : (fun y => (θ x y + η x y) / 2) = fun y => (θ x y + η x y) * (2 : ℝ)⁻¹ := by
      ext y; ring
    rw [hdiv, ← finsum_mul, finsum_add_distrib hfinθ hfinη,
      hθ.node x hx, hη.node x hx, add_zero, zero_mul]
  strength := by
    have hfinθ := hθ.finite_support hlf a
    have hfinη := hη.finite_support hlf a
    have hdiv : (fun y => (θ a y + η a y) / 2) = fun y => (θ a y + η a y) * (2 : ℝ)⁻¹ := by
      ext y; ring
    rw [hdiv, ← finsum_mul, finsum_add_distrib hfinθ hfinη, hθ.strength, hη.strength]
    norm_num

/-! ### Thomson's bound at infinity -/

/-- The restriction of a flow `θ` on `V` to the wired network `N.wired S`. -/
private noncomputable def wiredFlow (S : Finset V) (θ : V → V → ℝ) : Option S → Option S → ℝ
  | some x, some y => θ x y
  | some x, none => ∑ᶠ y ∈ (↑S : Set V)ᶜ, θ x y
  | none, some y => -(∑ᶠ x ∈ (↑S : Set V)ᶜ, θ y x)
  | none, none => 0

/-- On a locally finite network, the boundary flow `wiredFlow S θ (some x) none` is a finite sum
over the positive-conductance neighbors of `x` outside `S`. -/
private theorem wiredFlow_some_none_eq_sum [DecidableEq V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    (S : Finset V) (x : S) :
    wiredFlow S θ (some x) none =
      ∑ y ∈ (N.isLocallyFinite_def.1 hlf x).toFinset with y ∉ S, θ x y := by
  simp only [wiredFlow, finsum_mem_def]
  have hsub : Function.support (((↑S : Set V)ᶜ).indicator (θ x)) ⊆
      ((N.isLocallyFinite_def.1 hlf x).toFinset.filter fun y => y ∉ S : Finset V) := by
    intro y hy
    rw [Function.mem_support, Set.indicator_apply_ne_zero] at hy
    have hc : N.cond x y ≠ 0 := fun h0 => hy.2 (hθ.support x y h0)
    exact Finset.mem_coe.2
      (Finset.mem_filter.2 ⟨(N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 hc, hy.1⟩)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Set.indicator_of_mem (Finset.mem_filter.1 hy).2]

/-- Restricting a unit flow from `a` to infinity to `N.wired S` (with `a ∈ S`) yields a finite
unit flow from `some ⟨a, ha⟩` to `none`. -/
private theorem isUnitFlow_wiredFlow {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    {S : Finset V} (ha : a ∈ S) :
    (N.wired S).IsUnitFlow (some ⟨a, ha⟩) none (wiredFlow S θ) := by
  classical
  have hnode : ∀ x : S, ∑ v : Option S, wiredFlow S θ (some x) v = ∑ᶠ y, θ x y := by
    intro x
    set T := S ∪ (N.isLocallyFinite_def.1 hlf x).toFinset
    have hsub : Function.support (θ x) ⊆ (T : Set V) := fun y hy =>
      Finset.mem_coe.2 (Finset.mem_union_right _
        ((N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 fun hc => hy (hθ.support x y hc)))
    rw [finsum_eq_sum_of_support_subset _ hsub, ← Finset.sum_filter_add_sum_filter_not T (· ∈ S),
      Fintype.sum_option, add_comm, wiredFlow_some_none_eq_sum hlf hθ S x]
    simp only [wiredFlow, Finset.sum_coe_sort S (fun y => θ x y)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp only [T, Finset.mem_filter, Finset.mem_union]; tauto
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp only [T, Finset.mem_filter, Finset.mem_union]; tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | x) (_ | y)
    · simp [wiredFlow]
    · simp [wiredFlow]
    · simp [wiredFlow]
    · exact hθ.antisymm x y
  · rintro (_ | x) (_ | y) hc
    · rfl
    · rw [wired_cond_none_some, ← wired_cond_some_none,
        wired_cond_some_none_eq_zero_iff hlf S y] at hc
      have h0 : wiredFlow S θ (some y) none = 0 := by
        rw [wiredFlow_some_none_eq_sum hlf hθ S y]
        exact Finset.sum_eq_zero fun z hz => hθ.support y z (hc z (Finset.mem_filter.1 hz).2)
      simpa [wiredFlow] using h0
    · rw [wired_cond_some_none_eq_zero_iff hlf S x] at hc
      rw [wiredFlow_some_none_eq_sum hlf hθ S x]
      exact Finset.sum_eq_zero fun z hz => hθ.support x z (hc z (Finset.mem_filter.1 hz).2)
    · rw [wired_cond_some_some] at hc
      exact hθ.support x y hc
  · rintro (_ | x) hx
    · exact absurd (Set.mem_insert_of_mem _ rfl) hx
    · rw [hnode x]
      exact hθ.node x.val fun hEq =>
        hx (Set.mem_insert_iff.2 (Or.inl (congrArg some (Subtype.ext hEq))))
  · rw [hnode ⟨a, ha⟩]
    exact hθ.strength

/-- Boundary Cauchy-Schwarz bound: the squared boundary flow divided by wired boundary conductance
at `x ∈ S` is bounded by the sum of `θ x y ^ 2 / N.cond x y` over `y ∉ S`. -/
private theorem wiredFlow_boundary_le [DecidableEq V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    (S : Finset V) (x : S) :
    ENNReal.ofReal (wiredFlow S θ (some x) none ^ 2 / (N.wired S).cond (some x) none) ≤
      ∑' y : V, if y ∉ S then ENNReal.ofReal (θ x y ^ 2 / N.cond x y) else 0 := by
  set T := (N.isLocallyFinite_def.1 hlf x).toFinset.filter fun y => y ∉ S
  have hTsub : Function.support (N.cond x) \ (S : Set V) ⊆
      ((N.isLocallyFinite_def.1 hlf x).toFinset : Set V) :=
    fun y hy => (N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 hy.1
  have hcond : (N.wired S).cond (some x) none = ∑ y ∈ T, N.cond x y :=
    wired_cond_some_none_eq_sum S x hTsub
  have hflow : wiredFlow S θ (some x) none = ∑ y ∈ T, θ x y :=
    wiredFlow_some_none_eq_sum hlf hθ S x
  have hpos : ∀ y ∈ T, 0 < N.cond x y := fun y hy =>
    lt_of_le_of_ne (N.nonneg x y)
      (Ne.symm ((N.isLocallyFinite_def.1 hlf x).mem_toFinset.1 (Finset.mem_filter.1 hy).1))
  have hCS : (∑ y ∈ T, θ x y) ^ 2 / ∑ y ∈ T, N.cond x y ≤ ∑ y ∈ T, θ x y ^ 2 / N.cond x y :=
    Finset.sq_sum_div_le_sum_sq_div T (fun y => θ x y) hpos
  rw [hflow, hcond]
  refine (ENNReal.ofReal_le_ofReal hCS).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => div_nonneg (sq_nonneg _) (N.nonneg x y)]
  calc ∑ y ∈ T, ENNReal.ofReal (θ x y ^ 2 / N.cond x y)
      = ∑ y ∈ T, if y ∉ S then ENNReal.ofReal (θ x y ^ 2 / N.cond x y) else 0 :=
        Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_filter.1 hy).2]
    _ ≤ ∑' y : V, if y ∉ S then ENNReal.ofReal (θ x y ^ 2 / N.cond x y) else 0 :=
        sum_le_tsum T

/-- Splitting an `ℝ≥0∞` `tsum` over `V` into a finite sum over `S` and the complement `tsum`. -/
private theorem tsum_eq_sum_add_tsum_notMem [DecidableEq V] (S : Finset V) (F : V → ℝ≥0∞) :
    ∑' x : V, F x = (∑ x ∈ S, F x) + ∑' x : V, if x ∉ S then F x else 0 := by
  have hite : F = fun x => (if x ∈ S then F x else 0) + (if x ∉ S then F x else 0) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  conv_lhs => rw [hite]
  rw [tsum_add, tsum_eq_sum (s := S) (fun x hx => by simp [hx])]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

/-- The `none`-row contribution to the wired flow energy is bounded by the `x ∉ S` contribution to
the infinite flow energy. -/
private theorem wiredFlow_none_row_le [DecidableEq V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    (S : Finset V) :
    ENNReal.ofReal (∑ v : Option S, wiredFlow S θ none v ^ 2 / (N.wired S).cond none v) ≤
      ∑' x : V, if x ∉ S then ∑' y : V, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) else 0 := by
  rw [ENNReal.ofReal_sum_of_nonneg fun v _ => div_nonneg (sq_nonneg _) ((N.wired S).nonneg _ v),
    Fintype.sum_option]
  simp only [wiredFlow, wired_cond_none_none, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero,
    zero_add, neg_sq]
  have hfin : ∀ (t : Finset S) (F : S → V → ℝ≥0∞),
      ∑ y ∈ t, ∑' x, F y x = ∑' x, ∑ y ∈ t, F y x := fun t F => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp [Finset.sum_insert hat, ih, tsum_add]
  calc ∑ y : S, ENNReal.ofReal ((∑ᶠ x ∈ (↑S : Set V)ᶜ, θ y x) ^ 2 / (N.wired S).cond none (some y))
      ≤ ∑ y : S, ∑' x : V, if x ∉ S then ENNReal.ofReal (θ y x ^ 2 / N.cond y x) else 0 :=
        Finset.sum_le_sum fun y _ => by
          simpa only [wiredFlow, wired_cond_none_some, wired_cond_some_none] using
            wiredFlow_boundary_le hlf hθ S y
    _ = ∑' x : V, if x ∉ S then ∑ y ∈ S, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) else 0 := by
        rw [hfin Finset.univ]
        refine tsum_congr fun x => ?_
        by_cases hx : x ∉ S
        · simp only [hx, not_false_eq_true, ite_true, ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hθ.antisymm x y, neg_sq, N.symm x y]
        · simp [hx]
    _ ≤ ∑' x : V, if x ∉ S then ∑' y : V, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) else 0 :=
        tsum_le_tsum fun x => by
          split_ifs
          · exact le_rfl
          · exact sum_le_tsum S

/-- The finite wired flow energy of `wiredFlow S θ` in `N.wired S` is bounded above by
`N.flowEnergyToInfty θ`. -/
private theorem flowEnergy_wiredFlow_le {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ)
    (S : Finset V) :
    ENNReal.ofReal ((N.wired S).flowEnergy (wiredFlow S θ)) ≤ N.flowEnergyToInfty θ := by
  classical
  rw [flowEnergy_def, flowEnergyToInfty_def, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  refine ENNReal.div_le_div_right ?_ 2
  rw [ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      div_nonneg (sq_nonneg _) ((N.wired S).nonneg u v),
    Fintype.sum_option, add_comm]
  have hmem : ∑ x : S, ENNReal.ofReal (∑ v : Option S,
        wiredFlow S θ (some x) v ^ 2 / (N.wired S).cond (some x) v) ≤
      ∑ x ∈ S, ∑' y : V, ENNReal.ofReal (θ x y ^ 2 / N.cond x y) := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ =>
        div_nonneg (sq_nonneg _) ((N.wired S).nonneg _ v),
      Fintype.sum_option, add_comm, tsum_eq_sum_add_tsum_notMem S, ← Finset.sum_coe_sort S]
    simp only [wiredFlow, wired_cond_some_some]
    exact add_le_add le_rfl (wiredFlow_boundary_le hlf hθ S x)
  exact (add_le_add hmem (wiredFlow_none_row_le hlf hθ S)).trans_eq
    (tsum_eq_sum_add_tsum_notMem S _).symm

/-- **Thomson's bound at infinity**: on a locally finite network, every unit flow from `a` to
infinity has energy at least `N.resistanceToInfty a`, in `[0, ∞]`. Neither connectivity, nor an
infinite vertex type, nor `N.resistanceToInfty a < ∞` is assumed. -/
theorem resistanceToInfty_le_flowEnergyToInfty {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) {a : V} {θ : V → V → ℝ} (hθ : N.IsUnitFlowToInfty a θ) :
    N.resistanceToInfty a ≤ N.flowEnergyToInfty θ := by
  classical
  rw [resistanceToInfty_def]
  refine iSup_le fun S => ?_
  by_cases ha : a ∈ S
  · rw [N.wiredResistance_of_mem ha]
    have hle := (N.wired S).effResistance_le_flowEnergy (isUnitFlow_wiredFlow hlf hθ ha)
    exact (ENNReal.ofReal_le_ofReal hle).trans (flowEnergy_wiredFlow_le hlf hθ S)
  · rw [N.wiredResistance_of_notMem ha, ENNReal.ofReal_zero]
    exact zero_le

/-! ### Monotonicity of wired voltages -/

/-- The induced finite electrical network on a finite set of vertices `W`. -/
private def inducedNetwork (N : ElectricalNetwork V) (W : Finset V) : ElectricalNetwork W where
  cond u v := N.cond u.val v.val
  symm u v := N.symm u.val v.val
  nonneg u v := N.nonneg u.val v.val

/-- On a locally finite connected network on an infinite type, the sum of outflows of
`N.wiredVoltage S a` at `x ∈ S` over any finite set `W` containing `S` and all neighbors of `x`
equals `if x = a then 1 else 0`. -/
private theorem sum_cond_mul_wiredVoltage_sub [DecidableEq V] {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {S W : Finset V} {a x : V}
    (ha : a ∈ S) (hx : x ∈ S) (hSW : S ⊆ W)
    (hNW : (N.isLocallyFinite_def.1 hlf x).toFinset ⊆ W) :
    ∑ w : W, N.cond x w.val * (N.wiredVoltage S a x - N.wiredVoltage S a w.val) =
      if x = a then 1 else 0 := by
  have hWc := N.wired_connected hlf hconn S
  have hlap := (N.wired S).laplacian_mulVec_voltage_apply hWc.preconnected
    (a := some ⟨a, ha⟩) (z := none) (x := some ⟨x, hx⟩) (Option.some_ne_none _)
  rw [laplacian_mulVec_apply, Fintype.sum_option, add_comm] at hlap
  have hsplit : ∑ w : W, N.cond x w.val * (N.wiredVoltage S a x - N.wiredVoltage S a w.val) =
      (∑ w ∈ W with w ∈ S, N.cond x w * (N.wiredVoltage S a x - N.wiredVoltage S a w)) +
        ∑ w ∈ W with w ∉ S, N.cond x w * (N.wiredVoltage S a x - N.wiredVoltage S a w) := by
    rw [Finset.sum_coe_sort W
        (fun w => N.cond x w * (N.wiredVoltage S a x - N.wiredVoltage S a w)),
      ← Finset.sum_filter_add_sum_filter_not W (· ∈ S)]
  rw [hsplit]
  have h1 : ∑ w ∈ W with w ∈ S, N.cond x w * (N.wiredVoltage S a x - N.wiredVoltage S a w) =
      ∑ y : S, (N.wired S).cond (some ⟨x, hx⟩) (some y) *
        ((N.wired S).voltage (some ⟨a, ha⟩) none (some ⟨x, hx⟩) -
          (N.wired S).voltage (some ⟨a, ha⟩) none (some y)) := by
    have hfilt : W.filter (· ∈ S) = S := by
      ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hy => hSW hy
    rw [hfilt, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [wired_cond_some_some, N.wiredVoltage_of_mem ha hx, N.wiredVoltage_of_mem ha y.property]
  have h2 : ∑ w ∈ W with w ∉ S, N.cond x w * (N.wiredVoltage S a x - N.wiredVoltage S a w) =
      (N.wired S).cond (some ⟨x, hx⟩) none *
        ((N.wired S).voltage (some ⟨a, ha⟩) none (some ⟨x, hx⟩) -
          (N.wired S).voltage (some ⟨a, ha⟩) none none) := by
    have hT : Function.support (N.cond x) \ (S : Set V) ⊆ (W : Set V) := fun y hy =>
      Finset.mem_coe.2 (hNW ((N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 hy.1))
    rw [wired_cond_some_none_eq_sum S ⟨x, hx⟩ hT, voltage_apply_right, sub_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [N.wiredVoltage_of_notMem (Finset.mem_filter.1 hy).2, sub_zero, N.wiredVoltage_of_mem ha hx]
  rw [h1, h2, hlap]
  simp

/-- From any vertex in `S`, a walk in `N` to a vertex outside `S` reaches `W \ S` inside
`inducedNetwork N W` when `W` contains `S` and all positive-conductance neighbors of `S`. -/
private theorem reachable_boundary_induced {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {S W : Finset V} (hSW : S ⊆ W)
    (hNW : ∀ s ∈ S, (N.isLocallyFinite_def.1 hlf s).toFinset ⊆ W)
    {u v : V} (p : N.graph.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ b : W, b.val ∉ S ∧ (inducedNetwork N W).graph.Reachable ⟨u, hSW hu⟩ b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih =>
    have hyW : y ∈ W :=
      hNW x hu ((N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 (N.cond_pos_of_adj hxy).ne')
    have hadj : (inducedNetwork N W).graph.Adj ⟨x, hSW hu⟩ ⟨y, hyW⟩ := by
      rw [graph_adj]
      have h := N.graph_adj.1 hxy
      exact ⟨fun hEq => h.1 (congrArg Subtype.val hEq), h.2⟩
    by_cases hy : y ∈ S
    · obtain ⟨b, hbS, hreach⟩ := ih hy hv
      exact ⟨b, hbS, hadj.reachable.trans hreach⟩
    · exact ⟨⟨y, hyW⟩, hy, hadj.reachable⟩

/-- On a locally finite connected network on an infinite vertex type, wired voltages increase with
the finite set `S`. -/
theorem wiredVoltage_mono {N : ElectricalNetwork V} [Infinite V] (hlf : N.IsLocallyFinite)
    (hconn : N.graph.Connected) {S T : Finset V} (hST : S ⊆ T) (a x : V) :
    N.wiredVoltage S a x ≤ N.wiredVoltage T a x := by
  classical
  by_cases ha : a ∈ S
  swap
  · rw [N.wiredVoltage_of_notMem_source ha]; exact N.wiredVoltage_nonneg T a x
  by_cases hx : x ∈ S
  swap
  · rw [N.wiredVoltage_of_notMem hx]; exact N.wiredVoltage_nonneg T a x
  set W : Finset V := S ∪ S.biUnion fun s => (N.isLocallyFinite_def.1 hlf s).toFinset
  have hSW : S ⊆ W := Finset.subset_union_left
  have hNW : ∀ s ∈ S, (N.isLocallyFinite_def.1 hlf s).toFinset ⊆ W := fun s hs =>
    (Finset.subset_biUnion_of_mem (fun t => (N.isLocallyFinite_def.1 hlf t).toFinset) hs).trans
      Finset.subset_union_right
  set NW := inducedNetwork N W
  let f : W → ℝ := fun w => N.wiredVoltage S a w.val - N.wiredVoltage T a w.val
  let B : Set W := {w : W | w.val ∉ S}
  have hB : ∃ b ∈ B, NW.graph.Reachable ⟨x, hSW hx⟩ b :=
    let ⟨y, hy⟩ := Infinite.exists_notMem_finset S
    let ⟨p⟩ := hconn.preconnected x y
    reachable_boundary_induced hlf hSW hNW p hx hy
  have hharm : ∀ w : W, w ∉ B → NW.HarmonicAt f w := by
    intro w hwB
    have hwS : w.val ∈ S := Classical.not_not.1 hwB
    rw [harmonicAt_def]
    have hsumS := sum_cond_mul_wiredVoltage_sub hlf hconn ha hwS hSW (hNW w.val hwS)
    have hsumT :
        ∑ z : W, N.cond w.val z.val * (N.wiredVoltage T a w.val - N.wiredVoltage T a z.val) =
        if w.val = a then 1 else 0 := by
      have hbig := sum_cond_mul_wiredVoltage_sub hlf hconn (hST ha) (hST hwS)
        Finset.subset_union_left ((hNW w.val hwS).trans Finset.subset_union_right)
      let g : V → ℝ := fun z =>
        N.cond w.val z * (N.wiredVoltage T a w.val - N.wiredVoltage T a z)
      rw [← hbig, Finset.sum_coe_sort W g, Finset.sum_coe_sort (T ∪ W) g]
      refine Finset.sum_subset Finset.subset_union_right fun z _ hzW => ?_
      have hc0 : N.cond w.val z = 0 := by
        by_contra hne
        exact hzW (hNW w.val hwS ((N.isLocallyFinite_def.1 hlf w.val).mem_toFinset.2 hne))
      simp [g, hc0]
    have hsub : ∑ z : W, NW.cond w z * (f z - f w) =
        (∑ z : W, N.cond w.val z.val * (N.wiredVoltage T a w.val - N.wiredVoltage T a z.val)) -
          ∑ z : W, N.cond w.val z.val * (N.wiredVoltage S a w.val - N.wiredVoltage S a z.val) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by simp only [NW, inducedNetwork, f]; ring
    rw [hsub, hsumT, hsumS, sub_self]
  obtain ⟨b, hbB, _, hle⟩ := NW.exists_mem_le_of_harmonicAt ⟨x, hSW hx⟩ hB fun w _ => hharm w
  have hfb : f b ≤ 0 := by
    simp only [f, N.wiredVoltage_of_notMem hbB, zero_sub, neg_nonpos]
    exact N.wiredVoltage_nonneg T a b.val
  linarith [hle.trans hfb]

/-! ### Existence, uniqueness, and exhaustion convergence of the unit current to infinity -/

/-- Recursive graph balls of radius `n` around `a`, forming a countable exhaustion of any locally
finite connected network without assuming `[Countable V]`. -/
private noncomputable def graphBall {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) (a : V) :
    ℕ → Finset V
  | 0 => {a}
  | n + 1 => by
      classical
      exact graphBall hlf a n ∪
        (graphBall hlf a n).biUnion fun x => (N.isLocallyFinite_def.1 hlf x).toFinset

/-- `graphBall hlf a` is monotone and covers `V` when `N.graph.Connected`. -/
private theorem graphBall_mono_and_cover {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (hconn : N.graph.Connected) (a : V) :
    Monotone (graphBall hlf a) ∧ ∀ x, ∃ n, x ∈ graphBall hlf a n := by
  classical
  refine ⟨monotone_nat_of_le_succ fun n => by simp [graphBall], fun x => ?_⟩
  obtain ⟨p⟩ := hconn.preconnected x a
  refine ⟨p.length, ?_⟩
  induction p with
  | nil => simp [graphBall]
  | @cons u v _ huv q ih =>
    simp only [SimpleGraph.Walk.length_cons, graphBall, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr
      ⟨v, ih, (N.isLocallyFinite_def.1 hlf v).mem_toFinset.2 (N.cond_pos_of_adj huv.symm).ne'⟩

/-- Every finite subset `T` is contained in `S n` for some `n` along any monotone covering
sequence `S : ℕ → Finset V`. -/
private theorem exists_finset_subset_of_cover {S : ℕ → Finset V} (hmono : Monotone S)
    (hcover : ∀ x, ∃ n, x ∈ S n) (T : Finset V) : ∃ n, T ⊆ S n := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert x T _ ih =>
    obtain ⟨n₁, hn₁⟩ := hcover x
    obtain ⟨n₂, hn₂⟩ := ih
    exact ⟨max n₁ n₂, Finset.insert_subset (hmono (le_max_left _ _) hn₁)
      (hn₂.trans (hmono (le_max_right _ _)))⟩

/-- Along any exhaustion `S : ℕ → Finset V`, the wired voltages `N.wiredVoltage (S n) a x`
converge to the exhaustion-independent limit `⨆ F : Finset V, N.wiredVoltage F a x`. -/
private theorem tendsto_wiredVoltage_of_exhaustion {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) {S : ℕ → Finset V} (hmono : Monotone S)
    (hcover : ∀ x, ∃ n, x ∈ S n) (x : V) :
    Tendsto (fun n => N.wiredVoltage (S n) a x) atTop
      (𝓝 (⨆ F : Finset V, N.wiredVoltage F a x)) := by
  have hbddF : BddAbove (Set.range fun F : Finset V => N.wiredVoltage F a x) := by
    refine ⟨(N.resistanceToInfty a).toReal, ?_⟩
    rintro _ ⟨F, rfl⟩
    have hle := (N.wiredVoltage_le_wiredResistance F a x)
    have hRle : ENNReal.ofReal (N.wiredResistance F a) ≤ N.resistanceToInfty a :=
      N.wiredResistance_le_resistanceToInfty F a
    exact hle.trans ((ENNReal.ofReal_le_iff_le_toReal hR).1 hRle)
  have hVmono : Monotone (fun n => N.wiredVoltage (S n) a x) := fun m n hmn =>
    wiredVoltage_mono hlf hconn (hmono hmn) a x
  have hbddN : BddAbove (Set.range fun n => N.wiredVoltage (S n) a x) :=
    hbddF.mono (by rintro _ ⟨n, rfl⟩; exact ⟨S n, rfl⟩)
  have hsup : (⨆ n, N.wiredVoltage (S n) a x) = ⨆ F : Finset V, N.wiredVoltage F a x := by
    refine le_antisymm (ciSup_le fun n => le_ciSup hbddF (S n)) (ciSup_le fun F => ?_)
    obtain ⟨n, hn⟩ := exists_finset_subset_of_cover hmono hcover F
    exact (wiredVoltage_mono hlf hconn hn a x).trans (le_ciSup hbddN n)
  rw [← hsup]
  exact tendsto_atTop_ciSup hVmono hbddN

/-- The limiting current `i x y = N.cond x y * (v x - v y)` is a unit flow from `a` to infinity. -/
private theorem isUnitFlowToInfty_limitCurrent {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    N.IsUnitFlowToInfty a (fun x y =>
      N.cond x y * ((⨆ F : Finset V, N.wiredVoltage F a x) -
        ⨆ F : Finset V, N.wiredVoltage F a y)) := by
  classical
  set v : V → ℝ := fun x => ⨆ F : Finset V, N.wiredVoltage F a x
  obtain ⟨hSmono, hScover⟩ := graphBall_mono_and_cover hlf hconn a
  set S := graphBall hlf a
  have hnode : ∀ x : V, ∑ᶠ y, N.cond x y * (v x - v y) = if x = a then 1 else 0 := by
    intro x
    set F := (N.isLocallyFinite_def.1 hlf x).toFinset
    have hsub : Function.support (fun y => N.cond x y * (v x - v y)) ⊆ (F : Set V) :=
      fun y hy => (N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 fun hc => hy (by simp [hc])
    rw [finsum_eq_sum_of_support_subset _ hsub]
    have htend : Tendsto (fun n => ∑ y ∈ F,
          N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y))
        atTop (𝓝 (∑ y ∈ F, N.cond x y * (v x - v y))) := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert y s hys ih =>
        simpa only [Finset.sum_insert hys] using
          (((tendsto_wiredVoltage_of_exhaustion hlf hconn hR hSmono hScover x).sub
            (tendsto_wiredVoltage_of_exhaustion hlf hconn hR hSmono hScover y)).const_mul _).add ih
    obtain ⟨N0, hN0⟩ := exists_finset_subset_of_cover hSmono hScover (insert a (insert x F))
    have hev : ∀ n ≥ N0, ∑ y ∈ F,
          N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y) =
        if x = a then 1 else 0 := by
      intro n hn
      have hsubn : insert a (insert x F) ⊆ S n := hN0.trans (hSmono hn)
      have haSn : a ∈ S n := hsubn (Finset.mem_insert_self a _)
      have hxSn : x ∈ S n := hsubn (Finset.mem_insert_of_mem (Finset.mem_insert_self x _))
      have hFSn : F ⊆ S n := fun y hy =>
        hsubn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
      have hbig := sum_cond_mul_wiredVoltage_sub hlf hconn haSn hxSn Subset.rfl hFSn
      rw [← hbig, Finset.sum_coe_sort (S n)
        (fun y => N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y))]
      refine Finset.sum_subset hFSn fun y _ hyF => ?_
      have hc0 : N.cond x y = 0 := by
        by_contra hne; exact hyF ((N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 hne)
      simp [hc0]
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N0, fun n hn => (hev n hn).symm⟩))
  refine ⟨fun x y => by rw [N.symm x y]; ring, fun x y hc => by simp [hc],
    fun x hx => by simpa only [v, hx, ite_false] using hnode x,
    by simpa only [v, ite_true] using hnode a⟩

/-- The potential energy of `N.wiredVoltage S a` is at most `N.resistanceToInfty a`. -/
private theorem potentialEnergy_wiredVoltage_le {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (S : Finset V) (a : V) :
    N.potentialEnergy (N.wiredVoltage S a) ≤ N.resistanceToInfty a := by
  classical
  by_cases ha : a ∈ S
  · have hsupp : Function.support (N.wiredVoltage S a) ⊆ (S : Set V) := fun x hx => by
      by_contra hxS; exact hx (N.wiredVoltage_of_notMem hxS)
    rw [potentialEnergy_eq_wired_dirichletEnergy hlf S hsupp]
    have hEq : (Option.elim' 0 fun x : S => N.wiredVoltage S a x) =
        (N.wired S).voltage (some ⟨a, ha⟩) none := by
      funext u; cases u with
      | none => simp
      | some x => exact N.wiredVoltage_of_mem ha x.property
    rw [hEq, dirichletEnergy_voltage, ← N.wiredResistance_of_mem ha]
    exact N.wiredResistance_le_resistanceToInfty S a
  · have hzero : N.wiredVoltage S a = 0 := funext fun x => N.wiredVoltage_of_notMem_source ha
    simp [hzero, potentialEnergy_def]

/-- The energy of the limiting current is at most `N.resistanceToInfty a`. -/
private theorem flowEnergyToInfty_limitCurrent_le {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) :
    N.flowEnergyToInfty (fun x y =>
      N.cond x y * ((⨆ F : Finset V, N.wiredVoltage F a x) -
        ⨆ F : Finset V, N.wiredVoltage F a y)) ≤ N.resistanceToInfty a := by
  classical
  set v : V → ℝ := fun x => ⨆ F : Finset V, N.wiredVoltage F a x
  set i : V → V → ℝ := fun x y => N.cond x y * (v x - v y)
  obtain ⟨hSmono, hScover⟩ := graphBall_mono_and_cover hlf hconn a
  set S := graphBall hlf a
  have hterm_eq : ∀ (f : V → ℝ) (x y : V),
      (N.cond x y * (f x - f y)) ^ 2 / N.cond x y = N.cond x y * (f x - f y) ^ 2 := by
    intro f x y
    rcases (N.nonneg x y).eq_or_lt with hc | hc
    · simp [← hc]
    · field_simp [hc.ne']
  have hfin_le : ∀ F : Finset (V × V),
      ∑ p ∈ F, ENNReal.ofReal (i p.1 p.2 ^ 2 / N.cond p.1 p.2) ≤ 2 * N.resistanceToInfty a := by
    intro F
    have htend : Tendsto (fun n => ∑ p ∈ F, ENNReal.ofReal
          ((N.cond p.1 p.2 * (N.wiredVoltage (S n) a p.1 - N.wiredVoltage (S n) a p.2)) ^ 2 /
            N.cond p.1 p.2))
        atTop (𝓝 (∑ p ∈ F, ENNReal.ofReal (i p.1 p.2 ^ 2 / N.cond p.1 p.2))) := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        have h1 := tendsto_wiredVoltage_of_exhaustion hlf hconn hR hSmono hScover p.1
        have h2 := tendsto_wiredVoltage_of_exhaustion hlf hconn hR hSmono hScover p.2
        simpa only [Finset.sum_insert hps, i, v, Function.comp_apply] using
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((((h1.sub h2).const_mul _).pow 2).div_const _)).add ih
    refine le_of_tendsto' htend fun n => ?_
    have hpot := potentialEnergy_wiredVoltage_le hlf (S n) a
    have hsum : ∑ p ∈ F, ENNReal.ofReal
          ((N.cond p.1 p.2 * (N.wiredVoltage (S n) a p.1 - N.wiredVoltage (S n) a p.2)) ^ 2 /
            N.cond p.1 p.2) ≤
        ∑' p : V × V, ENNReal.ofReal
          (N.cond p.1 p.2 * (N.wiredVoltage (S n) a p.1 - N.wiredVoltage (S n) a p.2) ^ 2) := by
      simpa only [hterm_eq] using sum_le_tsum F
    rw [tsum_prod'] at hsum
    have h2 : ∑' x, ∑' y, ENNReal.ofReal
          (N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y) ^ 2) =
        2 * N.potentialEnergy (N.wiredVoltage (S n) a) := by
      rw [potentialEnergy_def, mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    exact hsum.trans (h2.trans_le (by gcongr))
  rw [flowEnergyToInfty_def,
    ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  have hprod : ∑' x : V, ∑' y : V, ENNReal.ofReal (i x y ^ 2 / N.cond x y) =
      ∑' p : V × V, ENNReal.ofReal (i p.1 p.2 ^ 2 / N.cond p.1 p.2) :=
    (tsum_prod' (f := fun p : V × V => ENNReal.ofReal (i p.1 p.2 ^ 2 / N.cond p.1 p.2))).symm
  rw [hprod, tsum_eq_iSup_sum]
  exact iSup_le hfin_le

/-- **Existence, uniqueness, and exhaustion convergence of the unit current to infinity**: on a
locally finite connected network on an infinite vertex type with `N.resistanceToInfty a ≠ ∞`, there
is a unit flow `i` from `a` to infinity of energy `N.resistanceToInfty a`; it is the unique unit
flow of energy at most `N.resistanceToInfty a`; and along every exhaustion `S`, the wired currents
converge pointwise to `i`. -/
theorem exists_currentToInfty {N : ElectricalNetwork V} [Infinite V] (hlf : N.IsLocallyFinite)
    (hconn : N.graph.Connected) {a : V} (hR : N.resistanceToInfty a ≠ ∞) :
    ∃ i : V → V → ℝ, N.IsUnitFlowToInfty a i ∧ N.flowEnergyToInfty i = N.resistanceToInfty a ∧
      (∀ θ, N.IsUnitFlowToInfty a θ → N.flowEnergyToInfty θ ≤ N.resistanceToInfty a → θ = i) ∧
      ∀ S : ℕ → Finset V, Monotone S → (∀ x, ∃ n, x ∈ S n) → ∀ x y,
        Tendsto (fun n => N.cond x y * (N.wiredVoltage (S n) a x - N.wiredVoltage (S n) a y))
          atTop (𝓝 (i x y)) := by
  set v : V → ℝ := fun x => ⨆ F : Finset V, N.wiredVoltage F a x
  set i : V → V → ℝ := fun x y => N.cond x y * (v x - v y)
  have hi : N.IsUnitFlowToInfty a i := isUnitFlowToInfty_limitCurrent hlf hconn hR
  have hEi : N.flowEnergyToInfty i = N.resistanceToInfty a :=
    le_antisymm (flowEnergyToInfty_limitCurrent_le hlf hconn hR)
      (resistanceToInfty_le_flowEnergyToInfty hlf hi)
  refine ⟨i, hi, hEi, ?_, fun S hmono hcover x y =>
    ((tendsto_wiredVoltage_of_exhaustion hlf hconn hR hmono hcover x).sub
      (tendsto_wiredVoltage_of_exhaustion hlf hconn hR hmono hcover y)).const_mul _⟩
  intro θ hθ hEθ
  have hmid : N.resistanceToInfty a ≤ N.flowEnergyToInfty (fun x y => (θ x y + i x y) / 2) :=
    resistanceToInfty_le_flowEnergyToInfty hlf (hθ.midpoint hlf hi)
  have hpara := N.flowEnergyToInfty_midpoint_add θ i
  have hrhs : (N.flowEnergyToInfty θ + N.flowEnergyToInfty i) / 2 ≤ N.resistanceToInfty a := by
    rw [hEi]
    calc (N.flowEnergyToInfty θ + N.resistanceToInfty a) / 2
        ≤ (N.resistanceToInfty a + N.resistanceToInfty a) / 2 :=
          ENNReal.div_le_div_right (add_le_add hEθ le_rfl) 2
      _ = N.resistanceToInfty a := by
          rw [← two_mul, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  have hdiff0 : N.flowEnergyToInfty (fun x y => (θ x y - i x y) / 2) = 0 := by
    have hle : N.resistanceToInfty a + N.flowEnergyToInfty (fun x y => (θ x y - i x y) / 2) ≤
        N.resistanceToInfty a + 0 := by
      rw [add_zero]
      exact (add_le_add hmid le_rfl).trans (hpara.trans_le hrhs)
    exact le_antisymm ((ENNReal.add_le_add_iff_left hR).1 hle) (zero_le)
  have hsupp : ∀ x y, N.cond x y = 0 → (θ x y - i x y) / 2 = 0 := fun x y hc => by
    rw [hθ.support x y hc, hi.support x y hc]; ring
  have hzero : (fun x y => (θ x y - i x y) / 2) = 0 :=
    (flowEnergyToInfty_eq_zero_iff hsupp).1 hdiff0
  ext x y
  have hxy : (θ x y - i x y) / 2 = 0 := congrFun (congrFun hzero x) y
  linarith

end TauCeti.ElectricalNetwork
