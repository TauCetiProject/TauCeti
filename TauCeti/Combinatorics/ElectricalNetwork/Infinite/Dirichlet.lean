/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Dirichlet's principle and exhaustion by wired networks

On a locally finite preconnected infinite network, wiring preserves the energy of a
potential vanishing outside the wired set. When the set contains the source, the
reciprocal wired resistance is the least energy with the source held at one and support
in that set. Enlarging the set relaxes the support constraint.

* `TauCeti.ElectricalNetwork.tendsto_wiredResistance`: along any increasing exhaustion,
  wired resistances increase to the resistance to infinity.
* `TauCeti.ElectricalNetwork.inv_resistanceToInfty`: its reciprocal is the infimum of
  energies over finitely supported potentials equal to one at the source.

See R. Lyons and Y. Peres, *Probability on Trees and Networks* (2016), §2.2 and
Exercises 2.4 and 2.93. For prior formulations compare google-deepmind/formal-papers
at `6fbdced1`, `PaperLib/Probability/RandomWalk/Infinite.lean` (the infimum as the
definition of conductance) and `NashWilliams.lean` (finite support constraint).
These are statement references only. Here we start from wired resistances.
-/

public section

open scoped ENNReal Topology
open Filter Function

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- Dirichlet energy of a potential on an arbitrary network, possibly infinite.
The factor of two accounts for both orientations of each edge. -/
noncomputable def potentialEnergy (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) / 2

/-- The ordered-pair formula for potential energy. -/
theorem potentialEnergy_def (f : V → ℝ) :
    N.potentialEnergy f = (∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) / 2 :=
  (rfl)

/-- On a finite network the two notions of Dirichlet energy agree. -/
theorem potentialEnergy_eq_ofReal_dirichletEnergy [Fintype V] (f : V → ℝ) :
    N.potentialEnergy f = ENNReal.ofReal (N.dirichletEnergy f) := by
  have hn (x y : V) := mul_nonneg (N.nonneg x y) (sq_nonneg (f x - f y))
  rw [potentialEnergy_def, dirichletEnergy_def, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn x y]
  simp only [tsum_fintype, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => hn _ _]

variable {N} {S : Finset V}

/-- The conductance to the wired boundary is the total outside conductance,
expressed as an extended nonnegative sum. -/
theorem ofReal_wired_cond_some_none (x : S) (hx : (support (N.cond x)).Finite) :
    ENNReal.ofReal ((N.wired S).cond (some x) none) =
      ∑' y : ↥((↑S : Set V)ᶜ), ENNReal.ofReal (N.cond x y) := by
  have hf : HasFiniteSupport (fun y : ↥((↑S : Set V)ᶜ) => N.cond x y) :=
    hx.preimage Subtype.val_injective.injOn
  rw [wired_cond_some_none, ← finsum_set_coe_eq_finsum_mem,
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) hf,
    ENNReal.ofReal_tsum_of_nonneg (fun y : ↥((↑S : Set V)ᶜ) => N.nonneg x y)
      (summable_of_hasFiniteSupport hf)]

/-- Wiring a proper finite subset of a preconnected network gives a connected network
provided the conductance rows inside the set have finite support. -/
theorem connected_wired (hc : N.graph.Preconnected)
    (hf : ∀ x : S, (support (N.cond x)).Finite) (hs : ∃ y, y ∉ S) :
    (N.wired S).graph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨none, ?_⟩
  rintro (_ | x)
  · exact .rfl
  -- An edge leaving the reachable interior must leave S, hence leads to the boundary.
  let K := {v : V | ∃ hv : v ∈ S, (N.wired S).graph.Reachable (some x) (some ⟨v, hv⟩)}
  obtain ⟨b, hb⟩ := hs
  have hb' : b ∉ K := fun ⟨h, _⟩ => hb h
  obtain ⟨v, ⟨hv, hreach⟩, w, hw, hadj⟩ :=
    hc.exists_adj_of_mem_of_notMem (s := K) (a := x.val) ⟨x.property, .rfl⟩ hb'
  have hp := N.cond_pos_of_adj hadj
  have hout : w ∉ S := by
    intro h
    apply hw
    refine ⟨h, hreach.trans ((N.wired S).reachable_of_cond_pos ?_)⟩
    rwa [wired_cond_some_some]
  apply SimpleGraph.Reachable.symm
  refine hreach.trans ((N.wired S).reachable_of_cond_pos ?_)
  rw [← ENNReal.ofReal_pos, ofReal_wired_cond_some_none _ (hf _)]
  exact (ENNReal.ofReal_pos.mpr hp).trans_le
    (le_tsum (fun y : ↥((↑S : Set V)ᶜ) => ENNReal.ofReal (N.cond v y)) ⟨w, hout⟩)

/-- A potential supported in `S` has the same energy as its restriction with
the wired boundary grounded. No connectivity assumption is needed. -/
theorem potentialEnergy_eq_wired (hf : ∀ x : S, (support (N.cond x)).Finite)
    {f : V → ℝ} (hs : support f ⊆ ↑S) {g : Option S → ℝ}
    (hg : ∀ x : S, g (some x) = f x) (h0 : g none = 0) :
    N.potentialEnergy f = ENNReal.ofReal ((N.wired S).dirichletEnergy g) := by
  let E (x y : V) := ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)
  let W (x y : Option S) := ENNReal.ofReal ((N.wired S).cond x y * (g x - g y) ^ 2)
  have hz (y : ↥((↑S : Set V)ᶜ)) : f y = 0 := notMem_support.mp (mt (@hs y) y.property)
  have cross (x : S) : ∑' y : ↥((↑S : Set V)ᶜ), E x y = W (some x) none := by
    simp only [E, W, hg, hz, h0, sub_zero, ENNReal.ofReal_mul (N.nonneg _ _),
      ENNReal.ofReal_mul ((N.wired S).nonneg _ _), ENNReal.tsum_mul_right,
      ofReal_wired_cond_some_none x (hf x)]
  have row (x : S) : ∑' y, E x y = ∑ y, W (some x) y := by
    rw [← sum_add_tsum_compl S (E x), ← Finset.sum_coe_sort,
      Fintype.sum_option, cross x, add_comm]
    simp only [W, E, hg, wired_cond_some_some]
  -- Transpose the exterior rows to reuse the crossing-edge calculation.
  have exterior : ∑' x : ↥((↑S : Set V)ᶜ), ∑' y, E x y = ∑ y, W none y := by
    rw [tsum_comm,
      ← sum_add_tsum_compl S (fun y => ∑' x : ↥((↑S : Set V)ᶜ), E x y),
      ← Finset.sum_coe_sort, Fintype.sum_option]
    have flip (x y : V) : E x y = E y x := by
      unfold E
      rw [N.symm x y, sub_sq_comm]
    have col (y : S) : ∑' x : ↥((↑S : Set V)ᶜ), E x y = W none (some y) := by
      simp_rw [flip _ y, cross y]
      unfold W
      rw [(N.wired S).symm (some y) none, sub_sq_comm]
    have zero (x y : ↥((↑S : Set V)ᶜ)) : E x y = 0 := by simp [E, hz]
    simp only [col, zero, tsum_zero, add_zero]
    simp [W]
  rw [← potentialEnergy_eq_ofReal_dirichletEnergy, potentialEnergy_def, potentialEnergy_def]
  -- Name the two ordered-pair summands before splitting the outer sum.
  change (∑' x, ∑' y, E x y) / 2 = (∑' x, ∑' y, W x y) / 2
  rw [← sum_add_tsum_compl S (fun x => ∑' y, E x y), ← Finset.sum_coe_sort,
    exterior, add_comm]
  simp only [row, tsum_fintype]
  rw [Fintype.sum_option (fun x => ∑ y, W x y)]

/-- For a connected wiring, the reciprocal resistance is the minimum energy
of a potential supported in the wired set and equal to one at the source. -/
theorem isLeast_potentialEnergy (hf : ∀ x : S, (support (N.cond x)).Finite)
    (hc : (N.wired S).graph.Preconnected) {a : V} (ha : a ∈ S) :
    IsLeast (N.potentialEnergy '' {f | f a = 1 ∧ support f ⊆ ↑S})
      (ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
  have hne : some (⟨a, ha⟩ : S) ≠ none := Option.some_ne_none _
  have hmin := (N.wired S).isLeast_dirichletEnergy hc hne
  rw [wiredResistance_of_mem _ ha, ← ENNReal.ofReal_inv_of_pos
    ((N.wired S).effResistance_pos hc hne)]
  constructor
  · obtain ⟨g, ⟨hga, h0⟩, he⟩ := hmin.1
    let f (x : V) := if hx : x ∈ S then g (some ⟨x, hx⟩) else 0
    have hs : support f ⊆ ↑S := by
      intro x hx
      by_contra h
      exact hx (dite_eq_right h)
    refine ⟨f, ⟨by simpa only [f, dite_eq_left ha] using hga, hs⟩, ?_⟩
    rw [potentialEnergy_eq_wired hf hs (g := g) (fun x => by simp [f]) h0, he]
  · rintro _ ⟨f, ⟨ha', hs⟩, rfl⟩
    let g : Option S → ℝ := fun y => Option.elim y 0 (fun x => f x)
    rw [potentialEnergy_eq_wired hf hs (g := g) (fun _ => rfl) rfl]
    exact ENNReal.ofReal_le_ofReal (hmin.2 ⟨g, ⟨ha', rfl⟩, rfl⟩)

variable [Infinite V]

private theorem leastOnFinset (hf : N.IsLocallyFiniteNetwork)
    (hc : N.graph.Preconnected) (U : Finset V) {a : V} (hu : a ∈ U) :
    IsLeast (N.potentialEnergy '' {f | f a = 1 ∧ support f ⊆ ↑U})
      (ENNReal.ofReal (N.wiredResistance U a))⁻¹ := by
  have hrow (x : U) := N.isLocallyFiniteNetwork_def.mp hf x
  exact isLeast_potentialEnergy hrow (connected_wired hc hrow U.exists_notMem).preconnected hu

/-- Wired resistance increases under inclusion of finite sets, including when
the smaller set omits the source. -/
theorem monotone_wiredResistance (hf : N.IsLocallyFiniteNetwork)
    (hc : N.graph.Preconnected) (a : V) : Monotone fun S => N.wiredResistance S a := by
  intro S T hST
  dsimp only
  by_cases ha : a ∈ S
  · obtain ⟨f, ⟨hfa, hs⟩, he⟩ := (leastOnFinset hf hc S ha).1
    apply (ENNReal.ofReal_le_ofReal_iff (N.wiredResistance_nonneg T a)).mp
    exact ENNReal.inv_le_inv.mp ((leastOnFinset hf hc T (hST ha)).2
      ⟨f, ⟨hfa, hs.trans (Finset.coe_subset.mpr hST)⟩, he⟩)
  · rw [wiredResistance_of_notMem _ ha]
    exact N.wiredResistance_nonneg T a

/-- Along any increasing exhaustion the wired resistances increase to the resistance
to infinity, independently of the exhaustion (Lyons–Peres, Exercise 2.4). -/
theorem tendsto_wiredResistance (hf : N.IsLocallyFiniteNetwork)
    (hc : N.graph.Preconnected) (a : V) {ι : Type*} [Preorder ι] {S : ι → Finset V}
    (hm : Monotone S) (hcover : ∀ x, ∃ n, x ∈ S n) :
    Monotone (fun n => N.wiredResistance (S n) a) ∧
      Tendsto (fun n => ENNReal.ofReal (N.wiredResistance (S n) a)) atTop
        (𝓝 (N.resistanceToInfty a)) := by
  have h := monotone_wiredResistance hf hc a
  refine ⟨h.comp hm, ?_⟩
  rw [resistanceToInfty_def]
  exact (tendsto_atTop_iSup (f := fun s => ENNReal.ofReal (N.wiredResistance s a))
    (fun _ _ hst => ENNReal.ofReal_le_ofReal (h hst))).comp
      (tendsto_atTop_finset_of_monotone hm hcover)

/-- Dirichlet's principle at infinity (Lyons–Peres, Exercise 2.93). The reciprocal
resistance is the infimum of energies of finitely supported potentials taking value
one at the source. In particular this infimum vanishes for infinite resistance. -/
theorem inv_resistanceToInfty (hf : N.IsLocallyFiniteNetwork)
    (hc : N.graph.Preconnected) (a : V) :
    (N.resistanceToInfty a)⁻¹ =
      ⨅ (f : V → ℝ) (_ : f a = 1) (_ : (support f).Finite), N.potentialEnergy f := by
  rw [resistanceToInfty_def, ENNReal.inv_iSup]
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun ha => le_iInf fun hs => ?_
    have hm : a ∈ support f := by simp [ha]
    exact (iInf_le _ hs.toFinset).trans ((leastOnFinset hf hc _ (hs.mem_toFinset.mpr hm)).2
      ⟨f, ⟨ha, hs.coe_toFinset.ge⟩, rfl⟩)
  · refine le_iInf fun S => ?_
    by_cases ha : a ∈ S
    · obtain ⟨f, ⟨hfa, hs⟩, he⟩ := (leastOnFinset hf hc S ha).1
      exact iInf_le_of_le f (iInf_le_of_le hfa
        (iInf_le_of_le (S.finite_toSet.subset hs) he.le))
    · simp [ha]

end TauCeti.ElectricalNetwork
