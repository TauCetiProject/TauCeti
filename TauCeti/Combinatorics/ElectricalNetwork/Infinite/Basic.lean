/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Combinatorics.ElectricalNetwork.Energy

/-!
# Infinite electrical networks, wired exhaustions, and resistance to infinity

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
define local finiteness, the finite wired network `N.wired S` obtained by identifying all vertices
outside a finite set `S` into a single sink vertex `none`, the wired voltage and resistance, the
effective resistance to infinity `N.resistanceToInfty a`, and the Dirichlet energy
`N.potentialEnergy f` of a potential on `V`.

## Main definitions

* `TauCeti.ElectricalNetwork.IsLocallyFinite`: every vertex has finitely many positive-conductance
  neighbors.
* `TauCeti.ElectricalNetwork.wired`: the finite wired network on `Option S` obtained by merging
  `Sᶜ` into `none`.
* `TauCeti.ElectricalNetwork.wiredVoltage`: the unit-current voltage from `a` to `none` in
  `N.wired S`, extended by `0` outside `S`.
* `TauCeti.ElectricalNetwork.wiredResistance`: the effective resistance from `a` to `none` in
  `N.wired S` (and `0` when `a ∉ S`).
* `TauCeti.ElectricalNetwork.resistanceToInfty`: the supremum of `N.wiredResistance S a` over all
  finite sets `S`, in `ℝ≥0∞`.
* `TauCeti.ElectricalNetwork.potentialEnergy`: the Dirichlet energy of a potential on `V`, in
  `ℝ≥0∞`.

## Main results

* `TauCeti.ElectricalNetwork.wired_connected`: on a locally finite connected network on an infinite
  vertex type, every wired network `N.wired S` is connected.
* `TauCeti.ElectricalNetwork.wiredResistance_mono`: wired resistance increases with the finite set
  `S`.
* `TauCeti.ElectricalNetwork.tendsto_wiredResistance`: along any exhaustion of `V` by finite sets,
  the wired resistances increase and converge to `N.resistanceToInfty a`.
* `TauCeti.ElectricalNetwork.inv_resistanceToInfty`: Dirichlet's principle at infinity, identifying
  `(N.resistanceToInfty a)⁻¹` with the infimum of `N.potentialEnergy f` over finitely supported
  potentials `f` with `f a = 1`.
* `TauCeti.ElectricalNetwork.wiredVoltage_mono`: wired voltages increase with the finite set `S`.
* `TauCeti.ElectricalNetwork.tendsto_wiredVoltage`: on a locally finite connected network on an
  infinite vertex type, wired voltages converge pointwise along any monotone exhaustion to their
  supremum over finite sets when `N.resistanceToInfty a ≠ ∞`.
* `TauCeti.ElectricalNetwork.iSup_wiredVoltage_self`: at the source `a`, the supremum of the
  wired voltages equals `(N.resistanceToInfty a).toReal`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §2.2, Exercise 2.4, and Exercise 2.93.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Local finiteness and wired networks -/

/-- A network is locally finite when every vertex has finitely many vertices at positive
conductance. -/
def IsLocallyFinite : Prop :=
  ∀ x, (Function.support (N.cond x)).Finite

/-- Definitional characterization of `IsLocallyFinite`. -/
theorem isLocallyFinite_def :
    N.IsLocallyFinite ↔ ∀ x, (Function.support (N.cond x)).Finite := Iff.rfl

/-- In a locally finite network, every vertex has finitely many graph neighbors. -/
theorem IsLocallyFinite.finite_adj {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite) (x : V) :
    {y | N.graph.Adj x y}.Finite :=
  (hlf x).subset fun _ hy => (N.cond_pos_of_adj hy).ne'

/-- The wired network of a finite set `S`: the vertices of `S` keep their conductances, and all
vertices outside `S` are merged into one vertex `none`, joined to `x ∈ S` with conductance
`∑ᶠ y ∉ S, N.cond x y`. -/
noncomputable def wired (S : Finset V) : ElectricalNetwork (Option S) where
  cond
    | some x, some y => N.cond x y
    | some x, none => ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y
    | none, some y => ∑ᶠ x ∈ (↑S : Set V)ᶜ, N.cond y x
    | none, none => 0
  symm := by
    rintro (_ | x) (_ | y)
    · rfl
    · rfl
    · rfl
    · exact N.symm x y
  nonneg := by
    rintro (_ | x) (_ | y)
    · exact le_rfl
    · exact finsum_nonneg fun z => finsum_nonneg fun _ => N.nonneg y z
    · exact finsum_nonneg fun z => finsum_nonneg fun _ => N.nonneg x z
    · exact N.nonneg x y

/-- Conductance between two vertices of `S` in the wired network. -/
@[simp]
theorem wired_cond_some_some (S : Finset V) (x y : S) :
    (N.wired S).cond (some x) (some y) = N.cond x y := (rfl)

/-- Conductance from a vertex of `S` to the merged vertex `none` in the wired network. -/
@[simp]
theorem wired_cond_some_none (S : Finset V) (x : S) :
    (N.wired S).cond (some x) none = ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y := (rfl)

/-- Conductance from the merged vertex `none` to a vertex of `S` in the wired network. -/
@[simp]
theorem wired_cond_none_some (S : Finset V) (y : S) :
    (N.wired S).cond none (some y) = ∑ᶠ x ∈ (↑S : Set V)ᶜ, N.cond y x := (rfl)

/-- The merged vertex `none` carries no self-loop in the wired network. -/
@[simp]
theorem wired_cond_none_none (S : Finset V) :
    (N.wired S).cond none none = 0 := (rfl)

/-- The conductance from `some x` to `none` in `N.wired S` equals the finite sum over `T \ S`
whenever `T` contains every positive-conductance neighbor of `x` outside `S`. -/
theorem wired_cond_some_none_eq_sum [DecidableEq V] {N : ElectricalNetwork V}
    (S : Finset V) (x : S) {T : Finset V}
    (hT : Function.support (N.cond x) \ (S : Set V) ⊆ (T : Set V)) :
    (N.wired S).cond (some x) none = ∑ y ∈ T with y ∉ S, N.cond x y := by
  rw [wired_cond_some_none]
  exact finsum_mem_eq_sum_of_subset (N.cond x)
    (fun y ⟨hyS, hyn⟩ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hT ⟨hyn, hyS⟩, hyS⟩))
    (fun y hy => (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2)

/-- On a locally finite network, `(N.wired S).cond (some x) none > 0` iff `x` has a positive
conductance to some vertex outside `S`. -/
theorem wired_cond_some_none_pos_iff {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) (x : S) :
    0 < (N.wired S).cond (some x) none ↔ ∃ y ∉ S, 0 < N.cond x y := by
  classical
  set T := (hlf x).toFinset
  have hT : Function.support (N.cond x) \ (S : Set V) ⊆ (T : Set V) := fun y hy =>
    (hlf x).mem_toFinset.2 hy.1
  rw [wired_cond_some_none_eq_sum S x hT]
  constructor
  · intro hpos
    obtain ⟨y, hy, hypos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨y, (Finset.mem_filter.1 hy).2, lt_of_le_of_ne (N.nonneg x y) (Ne.symm hypos)⟩
  · rintro ⟨y, hyS, hypos⟩
    have hyT : y ∈ T.filter (fun z => z ∉ S) :=
      Finset.mem_filter.2 ⟨(hlf x).mem_toFinset.2 hypos.ne', hyS⟩
    exact lt_of_lt_of_le hypos (Finset.single_le_sum (fun z _ => N.nonneg x z) hyT)

/-- On a locally finite network, `(N.wired S).cond (some x) none = 0` iff `N.cond x y = 0` for
every `y ∉ S`. -/
theorem wired_cond_some_none_eq_zero_iff {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) (x : S) :
    (N.wired S).cond (some x) none = 0 ↔ ∀ y ∉ S, N.cond x y = 0 := by
  constructor
  · intro h0 y hyS
    by_contra hne
    have hpos : 0 < N.cond x y := lt_of_le_of_ne (N.nonneg x y) (Ne.symm hne)
    exact (h0 ▸ (wired_cond_some_none_pos_iff hlf S x).2 ⟨y, hyS, hpos⟩).false
  · intro hall
    by_contra hne
    have hpos : 0 < (N.wired S).cond (some x) none :=
      lt_of_le_of_ne ((N.wired S).nonneg _ _) (Ne.symm hne)
    obtain ⟨y, hyS, hypos⟩ := (wired_cond_some_none_pos_iff hlf S x).1 hpos
    exact hypos.ne' (hall y hyS)

/-! ### Wired voltage, wired resistance, and resistance to infinity -/

/-- The voltage at `x` of the unit current from `a` to `none` in `N.wired S`, extended by `0`
outside `S`; it is `0` everywhere when `a ∉ S`. -/
noncomputable def wiredVoltage (S : Finset V) (a x : V) : ℝ := by
  classical
  exact if ha : a ∈ S then
    if hx : x ∈ S then (N.wired S).voltage (some ⟨a, ha⟩) none (some ⟨x, hx⟩) else 0
  else 0

/-- The effective resistance between `a` and `none` in `N.wired S`, and `0` when `a ∉ S`. -/
noncomputable def wiredResistance (S : Finset V) (a : V) : ℝ := by
  classical
  exact if ha : a ∈ S then (N.wired S).effResistance (some ⟨a, ha⟩) none else 0

/-- The effective resistance `R(a ↔ ∞) ∈ [0, ∞]` from `a` to infinity: the supremum of the wired
resistances over all finite sets of vertices. -/
noncomputable def resistanceToInfty (a : V) : ℝ≥0∞ :=
  ⨆ S : Finset V, ENNReal.ofReal (N.wiredResistance S a)

/-- Definitional characterization of `resistanceToInfty`. -/
theorem resistanceToInfty_def (a : V) :
    N.resistanceToInfty a = ⨆ S : Finset V, ENNReal.ofReal (N.wiredResistance S a) := (rfl)

/-- For `a, x ∈ S`, `wiredVoltage` agrees with the voltage in `N.wired S`. -/
theorem wiredVoltage_of_mem [DecidableEq V] {S : Finset V} {a x : V} (ha : a ∈ S) (hx : x ∈ S) :
    N.wiredVoltage S a x = (N.wired S).voltage (some ⟨a, ha⟩) none (some ⟨x, hx⟩) := by
  unfold wiredVoltage
  simp only [ha, hx, ↓reduceDIte]
  -- Reconcile `Classical.decEq V` inside `wiredVoltage` with the caller's `[DecidableEq V]`.
  convert rfl

/-- `wiredVoltage` vanishes outside `S`. -/
@[simp]
theorem wiredVoltage_of_notMem {S : Finset V} {a x : V} (hx : x ∉ S) :
    N.wiredVoltage S a x = 0 := by
  classical
  unfold wiredVoltage
  by_cases ha : a ∈ S <;> simp [ha, hx]

/-- `wiredVoltage` vanishes everywhere when `a ∉ S`. -/
@[simp]
theorem wiredVoltage_of_notMem_source {S : Finset V} {a x : V} (ha : a ∉ S) :
    N.wiredVoltage S a x = 0 := by
  classical
  unfold wiredVoltage
  simp [ha]

/-- For `a ∈ S`, `wiredResistance` agrees with the effective resistance in `N.wired S`. -/
theorem wiredResistance_of_mem [DecidableEq V] {S : Finset V} {a : V} (ha : a ∈ S) :
    N.wiredResistance S a = (N.wired S).effResistance (some ⟨a, ha⟩) none := by
  unfold wiredResistance
  simp only [ha, ↓reduceDIte]
  -- Reconcile `Classical.decEq V` inside `wiredResistance` with the caller's `[DecidableEq V]`.
  convert rfl

/-- `wiredResistance` vanishes when `a ∉ S`. -/
@[simp]
theorem wiredResistance_of_notMem {S : Finset V} {a : V} (ha : a ∉ S) :
    N.wiredResistance S a = 0 := by
  classical
  unfold wiredResistance
  simp [ha]

/-- Wired resistance is nonnegative. -/
theorem wiredResistance_nonneg (S : Finset V) (a : V) : 0 ≤ N.wiredResistance S a := by
  classical
  by_cases ha : a ∈ S
  · rw [N.wiredResistance_of_mem ha]
    exact (N.wired S).effResistance_nonneg _ _
  · rw [N.wiredResistance_of_notMem ha]

/-- Wired voltage is nonnegative. -/
theorem wiredVoltage_nonneg (S : Finset V) (a x : V) : 0 ≤ N.wiredVoltage S a x := by
  classical
  by_cases ha : a ∈ S
  · by_cases hx : x ∈ S
    · rw [N.wiredVoltage_of_mem ha hx]
      exact (N.wired S).voltage_nonneg _ _ _
    · rw [N.wiredVoltage_of_notMem hx]
  · rw [N.wiredVoltage_of_notMem_source ha]

/-- Wired voltage is bounded above by wired resistance. -/
theorem wiredVoltage_le_wiredResistance (S : Finset V) (a x : V) :
    N.wiredVoltage S a x ≤ N.wiredResistance S a := by
  classical
  by_cases ha : a ∈ S
  · by_cases hx : x ∈ S
    · rw [N.wiredVoltage_of_mem ha hx, N.wiredResistance_of_mem ha]
      exact (N.wired S).voltage_le_effResistance _ _ _
    · rw [N.wiredVoltage_of_notMem hx]
      exact N.wiredResistance_nonneg S a
  · rw [N.wiredVoltage_of_notMem_source ha, N.wiredResistance_of_notMem ha]

/-- At the source `a`, the wired voltage equals the wired resistance. -/
@[simp]
theorem wiredVoltage_self (S : Finset V) (a : V) :
    N.wiredVoltage S a a = N.wiredResistance S a := by
  classical
  by_cases ha : a ∈ S
  · rw [N.wiredVoltage_of_mem ha ha, N.wiredResistance_of_mem ha, effResistance_def]
  · rw [N.wiredVoltage_of_notMem_source ha, N.wiredResistance_of_notMem ha]

/-- Every wired resistance bounds the resistance to infinity from below. -/
theorem wiredResistance_le_resistanceToInfty (S : Finset V) (a : V) :
    ENNReal.ofReal (N.wiredResistance S a) ≤ N.resistanceToInfty a :=
  le_iSup (fun T : Finset V => ENNReal.ofReal (N.wiredResistance T a)) S

/-! ### Connectivity of wired networks -/

/-- A walk in `N` starting in `S` and ending outside `S` yields reachability to `none` in
`N.wired S`. -/
private theorem reachable_none_of_walk {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) {u v : V} (p : N.graph.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    (N.wired S).graph.Reachable (some ⟨u, hu⟩) none := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih =>
    by_cases hy : y ∈ S
    · have hadj : (N.wired S).graph.Adj (some ⟨x, hu⟩) (some ⟨y, hy⟩) := by
        rw [graph_adj, wired_cond_some_some]
        have h := N.graph_adj.1 hxy
        exact ⟨fun hEq => h.1 (congrArg Subtype.val (Option.some.inj hEq)), h.2⟩
      exact hadj.reachable.trans (ih hy hv)
    · have hadj : (N.wired S).graph.Adj (some ⟨x, hu⟩) none := by
        rw [graph_adj]
        refine ⟨Option.some_ne_none _, (wired_cond_some_none_pos_iff hlf S ⟨x, hu⟩).2 ?_⟩
        exact ⟨y, hy, N.cond_pos_of_adj hxy⟩
      exact hadj.reachable

/-- On a locally finite connected network on an infinite vertex type, every wired network
`N.wired S` is connected. -/
theorem wired_connected {N : ElectricalNetwork V} [Infinite V] (hlf : N.IsLocallyFinite)
    (hconn : N.graph.Connected) (S : Finset V) : (N.wired S).graph.Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach : ∀ w : Option S, (N.wired S).graph.Reachable w none := by
    rintro (_ | ⟨x, hx⟩)
    · exact .rfl
    · obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
      obtain ⟨p⟩ := hconn.preconnected x y
      exact reachable_none_of_walk hlf S p hx hy
  exact (hreach u).trans (hreach v).symm

/-! ### Dirichlet energy of potentials on `V` -/

/-- The Dirichlet energy `(∑' x, ∑' y, N.cond x y * (f x - f y) ^ 2) / 2 ∈ [0, ∞]` of a
potential on `V`. -/
noncomputable def potentialEnergy (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) / 2

/-- Definitional characterization of `potentialEnergy`. -/
theorem potentialEnergy_def (f : V → ℝ) :
    N.potentialEnergy f = (∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) / 2 := (rfl)

/-- A constant potential has zero Dirichlet energy. -/
@[simp]
theorem potentialEnergy_const (c : ℝ) : N.potentialEnergy (fun _ => c) = 0 := by
  simp [potentialEnergy_def]

/-- The zero potential has zero Dirichlet energy. -/
@[simp]
theorem potentialEnergy_zero : N.potentialEnergy 0 = 0 :=
  N.potentialEnergy_const 0

/-- Scaling a potential by `c` scales its Dirichlet energy by `ENNReal.ofReal (c ^ 2)`. -/
@[simp]
theorem potentialEnergy_smul (c : ℝ) (f : V → ℝ) :
    N.potentialEnergy (c • f) = ENNReal.ofReal (c ^ 2) * N.potentialEnergy f := by
  rw [potentialEnergy_def, potentialEnergy_def, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc,
    ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  exact congrArg ENNReal.ofReal (by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Adding a constant to a potential does not change its Dirichlet energy. -/
@[simp]
theorem potentialEnergy_add_const (f : V → ℝ) (c : ℝ) :
    N.potentialEnergy (fun x => f x + c) = N.potentialEnergy f := by
  simp [potentialEnergy_def]

/-- For `x ∈ S` and `c : ℝ`, the `tsum` of `N.cond x y * c ^ 2` over `y ∉ S` equals the wired
boundary term at `(some x, none)`. -/
private theorem tsum_cond_mul_sq_notMem [DecidableEq V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite)
    (S : Finset V) (x : S) (c : ℝ) :
    ∑' y : V, (if y ∉ S then ENNReal.ofReal (N.cond x y * c ^ 2) else 0) =
      ENNReal.ofReal ((N.wired S).cond (some x) none * c ^ 2) := by
  set T := (hlf x).toFinset
  have hT : Function.support (N.cond x) \ (S : Set V) ⊆ (T : Set V) := fun y hy =>
    (hlf x).mem_toFinset.2 hy.1
  rw [tsum_eq_sum (s := T.filter fun y => y ∉ S)]
  · rw [wired_cond_some_none_eq_sum S x hT, Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (N.nonneg x y) (sq_nonneg c)]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [(Finset.mem_filter.1 hy).2]
  · intro y hy
    by_cases hyS : y ∈ S
    · simp [hyS]
    · have h0 : N.cond x y = 0 := by
        by_contra hne
        exact hy (Finset.mem_filter.2 ⟨(hlf x).mem_toFinset.2 hne, hyS⟩)
      simp [hyS, h0]

/-- For `x ∈ S` and a potential `f` vanishing outside `S`, the inner `tsum` of Dirichlet energy
at `x` equals the corresponding finite sum in `N.wired S`. -/
private theorem tsum_potentialEnergy_row_mem {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite)
    (S : Finset V) {f : V → ℝ} (hf0 : ∀ x, x ∉ S → f x = 0) (x : S) :
    ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) =
      ∑ v : Option S, ENNReal.ofReal ((N.wired S).cond (some x) v *
        (Option.elim' 0 (fun z : S => f z) (some x) -
          Option.elim' 0 (fun z : S => f z) v) ^ 2) := by
  classical
  rw [← sum_add_tsum_compl S (fun y => ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)),
    _root_.tsum_subtype (↑S : Set V)ᶜ (fun y => ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)),
    Fintype.sum_option, add_comm, ← Finset.sum_coe_sort S]
  congr 1
  have hcompl : (fun y => ((↑S : Set V)ᶜ).indicator
        (fun y => ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) y) =
      (fun y => if y ∉ S then ENNReal.ofReal (N.cond x y * (f x) ^ 2) else 0) := by
    ext y; by_cases hy : y ∈ S <;> simp [hy, hf0]
  rw [hcompl, tsum_cond_mul_sq_notMem hlf S x (f x)]
  simp

/-- For a potential `f` vanishing outside `S`, the sum of Dirichlet energy terms over `x ∉ S`
equals the `none`-row sum in `N.wired S`. -/
private theorem tsum_potentialEnergy_notMem [DecidableEq V] {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite)
    (S : Finset V) {f : V → ℝ} (hf0 : ∀ x, x ∉ S → f x = 0) :
    ∑' x, (if x ∉ S then ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) else 0) =
      ∑ v : Option S, ENNReal.ofReal ((N.wired S).cond none v *
        (Option.elim' 0 (fun z : S => f z) none -
          Option.elim' 0 (fun z : S => f z) v) ^ 2) := by
  have hrow : ∀ x, x ∉ S →
      ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) =
        ∑ y : S, ENNReal.ofReal (N.cond y x * (f y) ^ 2) := by
    intro x hx
    rw [tsum_eq_sum (s := S) fun y hy => by simp [hf0 x hx, hf0 y hy], ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun y _ => by rw [hf0 x hx, zero_sub, neg_sq, N.symm x y]
  have hswap :
      ∑' x, (if x ∉ S then ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) else 0) =
        ∑ y : S, ∑' x, if x ∉ S then ENNReal.ofReal (N.cond y x * (f y) ^ 2) else 0 := by
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∉ S
    · simp only [hx]
      exact hrow x hx
    · simp [hx]
  rw [hswap, Fintype.sum_option]
  simp only [wired_cond_none_none, zero_mul, ENNReal.ofReal_zero, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_cond_mul_sq_notMem hlf S y (f y)]
  simp only [wired_cond_none_some, wired_cond_some_none, Option.elim'_none, Option.elim'_some,
    zero_sub, neg_sq]

/-- For a potential `f` vanishing outside `S`, its infinite Dirichlet energy equals the finite
Dirichlet energy of its restriction to `Option S` (with value `0` at `none`) in `N.wired S`. -/
theorem potentialEnergy_eq_wired_dirichletEnergy {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFinite) (S : Finset V) {f : V → ℝ}
    (hsupp : Function.support f ⊆ (S : Set V)) :
    N.potentialEnergy f =
      ENNReal.ofReal ((N.wired S).dirichletEnergy (Option.elim' 0 fun x : S => f x)) := by
  classical
  have hf0 : ∀ x, x ∉ S → f x = 0 := fun x hx => by by_contra hne; exact hx (hsupp hne)
  rw [potentialEnergy_def, dirichletEnergy_def,
    ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  congr 1
  rw [← sum_add_tsum_compl S (fun x => ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)),
    _root_.tsum_subtype (↑S : Set V)ᶜ
      (fun x => ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)),
    add_comm, ← Finset.sum_coe_sort S]
  simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe]
  rw [tsum_potentialEnergy_notMem hlf S hf0]
  have hmem : ∑ x : S, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) =
      ∑ x : S, ∑ v : Option S, ENNReal.ofReal ((N.wired S).cond (some x) v *
        (Option.elim' 0 (fun z : S => f z) (some x) -
          Option.elim' 0 (fun z : S => f z) v) ^ 2) :=
    Finset.sum_congr rfl fun x _ => tsum_potentialEnergy_row_mem hlf S hf0 x
  rw [hmem,
    ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg ((N.wired S).nonneg u v) (sq_nonneg _)]
  conv_rhs => rw [Fintype.sum_option]
  congr 1
  · rw [ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg ((N.wired S).nonneg none v) (sq_nonneg _)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg ((N.wired S).nonneg (some x) v) (sq_nonneg _)]

/-- The Dirichlet energy of `N.wiredVoltage S a` equals `ENNReal.ofReal (N.wiredResistance S a)`. -/
@[simp]
theorem potentialEnergy_wiredVoltage {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    (S : Finset V) (a : V) :
    N.potentialEnergy (N.wiredVoltage S a) = ENNReal.ofReal (N.wiredResistance S a) := by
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
    rw [hEq, dirichletEnergy_voltage, N.wiredResistance_of_mem ha]
  · have hzero : N.wiredVoltage S a = 0 := funext fun x => N.wiredVoltage_of_notMem_source ha
    simp [hzero, potentialEnergy_def, ha]

/-- On a locally finite connected network on an infinite vertex type, for `a ∈ S`, the inverse
wired resistance `(R_S)⁻¹` is the infimum of `N.potentialEnergy f` over potentials `f` supported
in `S` with `f a = 1`. -/
private theorem inv_wiredResistance_eq_iInf {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {S : Finset V} {a : V} (ha : a ∈ S) :
    (ENNReal.ofReal (N.wiredResistance S a))⁻¹ =
      ⨅ (f : V → ℝ) (_ : f a = 1) (_ : Function.support f ⊆ (S : Set V)),
        N.potentialEnergy f := by
  classical
  have hWc := N.wired_connected hlf hconn S
  have hRpos : 0 < N.wiredResistance S a := by
    rw [N.wiredResistance_of_mem ha]
    exact (N.wired S).effResistance_pos hWc.preconnected (Option.some_ne_none _)
  rw [← ENNReal.ofReal_inv_of_pos hRpos, N.wiredResistance_of_mem ha]
  have hL := (N.wired S).isLeast_dirichletEnergy hWc.preconnected
    (Option.some_ne_none (⟨a, ha⟩ : S))
  refine le_antisymm ?_ ?_
  · refine le_iInf fun f => le_iInf fun hfa => le_iInf fun hsupp => ?_
    rw [potentialEnergy_eq_wired_dirichletEnergy hlf S hsupp]
    exact ENNReal.ofReal_le_ofReal (hL.2 ⟨_, ⟨hfa, rfl⟩, rfl⟩)
  · obtain ⟨g, ⟨hga, hgn⟩, hge⟩ := hL.1
    let f : V → ℝ := fun x => if hx : x ∈ S then g (some ⟨x, hx⟩) else 0
    have hfa : f a = 1 := by simp [f, ha, hga]
    have hsupp : Function.support f ⊆ (S : Set V) := fun x hx => by
      by_contra hxS
      exact hx (by simp [f, Finset.mem_coe.not.1 hxS])
    have hfg : (Option.elim' 0 fun x : S => f x) = g := by
      funext u; cases u with
      | none => exact hgn.symm
      | some x => simp [f]
    have hle : (⨅ (f' : V → ℝ) (_ : f' a = 1) (_ : Function.support f' ⊆ (S : Set V)),
        N.potentialEnergy f') ≤ N.potentialEnergy f :=
      iInf_le_of_le f (iInf_le_of_le hfa (iInf_le_of_le hsupp le_rfl))
    exact hle.trans_eq (by rw [potentialEnergy_eq_wired_dirichletEnergy hlf S hsupp, hfg, hge])

/-! ### Monotonicity, exhaustions, and Dirichlet's principle at infinity -/

/-- On a locally finite connected network on an infinite vertex type, wired resistance is monotone
in the finite set `S`. -/
theorem wiredResistance_mono {N : ElectricalNetwork V} [Infinite V] (hlf : N.IsLocallyFinite)
    (hconn : N.graph.Connected) {S T : Finset V} (hST : S ⊆ T) (a : V) :
    N.wiredResistance S a ≤ N.wiredResistance T a := by
  by_cases ha : a ∈ S
  · have haT : a ∈ T := hST ha
    have hinv : (ENNReal.ofReal (N.wiredResistance T a))⁻¹ ≤
        (ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
      rw [inv_wiredResistance_eq_iInf hlf hconn ha, inv_wiredResistance_eq_iInf hlf hconn haT]
      exact le_iInf fun f => le_iInf fun hfa => le_iInf fun hsupp =>
        iInf_le_of_le f <| iInf_le_of_le hfa <|
          iInf_le_of_le (hsupp.trans (Finset.coe_subset.2 hST)) le_rfl
    exact (ENNReal.ofReal_le_ofReal_iff (N.wiredResistance_nonneg T a)).1
      (ENNReal.inv_le_inv.1 hinv)
  · rw [N.wiredResistance_of_notMem ha]
    exact N.wiredResistance_nonneg T a

/-- Along any monotone exhaustion of `V` by finite sets indexed by a preorder `ι`, the wired
resistances increase and converge to `N.resistanceToInfty a`. -/
theorem tendsto_wiredResistance {N : ElectricalNetwork V} [Infinite V] {ι : Type*} [Preorder ι]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) (a : V) {S : ι → Finset V}
    (hmono : Monotone S) (hcover : ∀ x, ∃ i, x ∈ S i) :
    Monotone (fun i => N.wiredResistance (S i) a) ∧
      Tendsto (fun i => ENNReal.ofReal (N.wiredResistance (S i) a)) atTop
        (𝓝 (N.resistanceToInfty a)) := by
  refine ⟨fun _ _ hmn => wiredResistance_mono hlf hconn (hmono hmn) a, ?_⟩
  exact (tendsto_atTop_iSup fun _ _ h =>
    ENNReal.ofReal_le_ofReal (wiredResistance_mono hlf hconn h a)).comp
    (hmono.tendsto_atTop_finset hcover)

/-- **Dirichlet's principle at infinity**: on a locally finite connected network on an infinite
vertex type, `(N.resistanceToInfty a)⁻¹` is the infimum of `N.potentialEnergy f` over all finitely
supported potentials `f` with `f a = 1`. -/
theorem inv_resistanceToInfty {N : ElectricalNetwork V} [Infinite V] (hlf : N.IsLocallyFinite)
    (hconn : N.graph.Connected) (a : V) :
    (N.resistanceToInfty a)⁻¹ =
      ⨅ (f : V → ℝ) (_ : f a = 1) (_ : (Function.support f).Finite), N.potentialEnergy f := by
  classical
  have hR : N.resistanceToInfty a =
      ⨆ (S : Finset V) (_ : a ∈ S), ENNReal.ofReal (N.wiredResistance S a) := by
    refine le_antisymm (iSup_le fun S => ?_)
      (iSup_le fun S => iSup_le fun _ => N.wiredResistance_le_resistanceToInfty S a)
    by_cases ha : a ∈ S
    · exact le_iSup_of_le S (le_iSup_of_le ha le_rfl)
    · rw [N.wiredResistance_of_notMem ha, ENNReal.ofReal_zero]
      exact zero_le
  rw [hR]
  simp_rw [ENNReal.inv_iSup]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun f => le_iInf fun hfa => le_iInf fun hfin => ?_
    set S := insert a hfin.toFinset
    have haS : a ∈ S := Finset.mem_insert_self a _
    have hsupp : Function.support f ⊆ (S : Set V) := fun x hx =>
      Finset.mem_coe.2 (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hx))
    refine (iInf_le_of_le S (iInf_le_of_le haS le_rfl)).trans ?_
    rw [inv_wiredResistance_eq_iInf hlf hconn haS]
    exact iInf_le_of_le f (iInf_le_of_le hfa (iInf_le_of_le hsupp le_rfl))
  · refine le_iInf fun S => le_iInf fun ha => ?_
    rw [inv_wiredResistance_eq_iInf hlf hconn ha]
    exact le_iInf fun f => le_iInf fun hfa => le_iInf fun hsupp =>
      iInf_le_of_le f (iInf_le_of_le hfa (iInf_le_of_le (S.finite_toSet.subset hsupp) le_rfl))


/-! ### Monotonicity and exhaustion convergence of wired voltages -/

/-- On a locally finite connected network on an infinite type, the sum of outflows of
`N.wiredVoltage S a` at `x ∈ S` over any finite set `W` containing `S` and the support of
`N.cond x` equals `if x = a then 1 else 0`. -/
theorem sum_cond_mul_wiredVoltage_sub [DecidableEq V] {N : ElectricalNetwork V} [Infinite V]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {S W : Finset V} {a x : V}
    (ha : a ∈ S) (hx : x ∈ S) (hSW : S ⊆ W)
    (hNW : Function.support (N.cond x) ⊆ (W : Set V)) :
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
    have hT : Function.support (N.cond x) \ (S : Set V) ⊆ (W : Set V) :=
      Set.sdiff_subset.trans hNW
    rw [wired_cond_some_none_eq_sum S ⟨x, hx⟩ hT, voltage_apply_right, sub_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [N.wiredVoltage_of_notMem (Finset.mem_filter.1 hy).2, sub_zero, N.wiredVoltage_of_mem ha hx]
  rw [h1, h2, hlap]
  simp

/-- From any vertex in `S`, a walk in `N` to a vertex outside `S` reaches `W \ S` inside
`N.induce (W : Set V)` when `W` contains `S` and all positive-conductance neighbors of `S`. -/
private theorem reachable_boundary_induced {N : ElectricalNetwork V} (hlf : N.IsLocallyFinite)
    {S W : Finset V} (hSW : S ⊆ W)
    (hNW : ∀ s ∈ S, (N.isLocallyFinite_def.1 hlf s).toFinset ⊆ W)
    {u v : V} (p : N.graph.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ b : W, b.val ∉ S ∧ (N.induce (W : Set V)).graph.Reachable ⟨u, hSW hu⟩ b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih =>
    have hyW : y ∈ W :=
      hNW x hu ((N.isLocallyFinite_def.1 hlf x).mem_toFinset.2 (N.cond_pos_of_adj hxy).ne')
    have hadj : (N.induce (W : Set V)).graph.Adj ⟨x, hSW hu⟩ ⟨y, hyW⟩ := by
      simpa using hxy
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
  by_cases ha : a ∈ S; swap; · simp [ha, N.wiredVoltage_nonneg]
  by_cases hx : x ∈ S; swap; · simp [hx, N.wiredVoltage_nonneg]
  -- Enlarge `S` by its 1-neighborhood `W` so every vertex of `S` sees all its neighbors in `W`.
  set W : Finset V := S ∪ S.biUnion fun s => (N.isLocallyFinite_def.1 hlf s).toFinset
  have hSW : S ⊆ W := Finset.subset_union_left
  have hNW : ∀ s ∈ S, (N.isLocallyFinite_def.1 hlf s).toFinset ⊆ W := fun s hs =>
    (Finset.subset_biUnion_of_mem (fun t => (N.isLocallyFinite_def.1 hlf t).toFinset) hs).trans
      Finset.subset_union_right
  set NW : ElectricalNetwork W := N.induce (W : Set V)
  let f : W → ℝ := fun w => N.wiredVoltage S a w.val - N.wiredVoltage T a w.val
  let B : Set W := {w : W | w.val ∉ S}
  have hB : ∃ b ∈ B, NW.graph.Reachable ⟨x, hSW hx⟩ b :=
    let ⟨y, hy⟩ := Infinite.exists_notMem_finset S
    let ⟨p⟩ := hconn.preconnected x y
    reachable_boundary_induced hlf hSW hNW p hx hy
  -- Both wired voltages have the same Laplacian on `S`, so their difference `f` is harmonic on `S`.
  have hharm : ∀ w : W, w ∉ B → NW.HarmonicAt f w := by
    intro w hwB
    have hwS : w.val ∈ S := Classical.not_not.1 hwB
    rw [harmonicAt_def]
    have hsuppW : Function.support (N.cond w.val) ⊆ (W : Set V) := fun z hz =>
      Finset.mem_coe.2 (hNW w.val hwS ((N.isLocallyFinite_def.1 hlf w.val).mem_toFinset.2 hz))
    have hsumS := sum_cond_mul_wiredVoltage_sub hlf hconn ha hwS hSW hsuppW
    have hsumT :
        ∑ z : W, N.cond w.val z.val * (N.wiredVoltage T a w.val - N.wiredVoltage T a z.val) =
        if w.val = a then 1 else 0 := by
      have hbig := sum_cond_mul_wiredVoltage_sub hlf hconn (hST ha) (hST hwS)
        Finset.subset_union_left (hsuppW.trans (Finset.coe_subset.2 Finset.subset_union_right))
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
      exact Finset.sum_congr rfl fun z _ => by simp only [NW, induce_cond, f]; ring
    rw [hsub, hsumT, hsumS, sub_self]
  -- By the discrete maximum principle, `f x` is bounded by its nonpositive values on `B = W \ S`.
  obtain ⟨b, hbB, _, hle⟩ := NW.exists_mem_le_of_harmonicAt ⟨x, hSW hx⟩ hB fun w _ => hharm w
  have hfb : f b ≤ 0 := by
    simp only [f, N.wiredVoltage_of_notMem hbB, zero_sub, neg_nonpos]
    exact N.wiredVoltage_nonneg T a b.val
  linarith [hle.trans hfb]

/-- Along any monotone exhaustion `S : ι → Finset V` indexed by a preorder `ι`, the wired
voltages `N.wiredVoltage (S i) a x` converge to the exhaustion-independent limit
`⨆ F : Finset V, N.wiredVoltage F a x` on a locally finite connected network on an infinite
vertex type whenever `N.resistanceToInfty a ≠ ∞`. -/
theorem tendsto_wiredVoltage {N : ElectricalNetwork V} [Infinite V] {ι : Type*} [Preorder ι]
    (hlf : N.IsLocallyFinite) (hconn : N.graph.Connected) {a : V}
    (hR : N.resistanceToInfty a ≠ ∞) {S : ι → Finset V} (hmono : Monotone S)
    (hcover : ∀ x, ∃ i, x ∈ S i) (x : V) :
    Tendsto (fun i => N.wiredVoltage (S i) a x) atTop
      (𝓝 (⨆ F : Finset V, N.wiredVoltage F a x)) := by
  have hbddF : BddAbove (Set.range fun F : Finset V => N.wiredVoltage F a x) := by
    refine ⟨(N.resistanceToInfty a).toReal, ?_⟩
    rintro _ ⟨F, rfl⟩
    have hle := N.wiredVoltage_le_wiredResistance F a x
    have hRle : ENNReal.ofReal (N.wiredResistance F a) ≤ N.resistanceToInfty a :=
      N.wiredResistance_le_resistanceToInfty F a
    exact hle.trans ((ENNReal.ofReal_le_iff_le_toReal hR).1 hRle)
  exact (tendsto_atTop_ciSup (fun _ _ h => wiredVoltage_mono hlf hconn h a x) hbddF).comp
    (hmono.tendsto_atTop_finset hcover)

/-- At the source `a`, the supremum of the wired voltages equals
`(N.resistanceToInfty a).toReal`. -/
theorem iSup_wiredVoltage_self (a : V) :
    (⨆ F : Finset V, N.wiredVoltage F a a) = (N.resistanceToInfty a).toReal := by
  rw [resistanceToInfty_def, ENNReal.toReal_iSup fun _ => ENNReal.ofReal_ne_top]
  simp_rw [wiredVoltage_self, ENNReal.toReal_ofReal (N.wiredResistance_nonneg _ a)]

end TauCeti.ElectricalNetwork
