/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Dirichlet's principle and exhaustion by wired networks

Wiring the complement of a finite set `S` to a single vertex turns a support constraint
into a zero boundary condition. Enlarging `S` relaxes the constraint.

## Main definitions

* `TauCeti.ElectricalNetwork.potentialEnergy` is the `ℝ≥0∞`-valued Dirichlet energy of a
  potential on a possibly infinite network. On finite vertex types it agrees with
  `dirichletEnergy` after applying `ENNReal.ofReal`, by
  `TauCeti.ElectricalNetwork.potentialEnergy_eq_ofReal_dirichletEnergy`.

## Main results

* `TauCeti.ElectricalNetwork.potentialEnergy_eq_zero_iff`: energy vanishes exactly
  when the potential agrees at both ends of every edge.
* `TauCeti.ElectricalNetwork.potentialEnergy_le_of_cond_le`: increasing conductances
  increases energy weakly.
* `TauCeti.ElectricalNetwork.lowerSemicontinuous_potentialEnergy`: energy is a lower
  semicontinuous function of the potential, for the topology of pointwise convergence.
* `TauCeti.ElectricalNetwork.potentialEnergy_le_of_tendsto`: if potentials converge pointwise
  along a filter and frequently have energy at most `E`, the limit has energy at most `E`.
* `TauCeti.ElectricalNetwork.potentialEnergy_induce_le`: restricting a potential to an induced
  network does not increase its energy.
* `TauCeti.ElectricalNetwork.potentialEnergy_eq_induce`: a potential that takes the same value at
  both ends of every edge with an end outside `S` has the same energy in the network induced on `S`.
* `TauCeti.ElectricalNetwork.iInf_potentialEnergy_induce`: if no edge leaves `S` and `a ∈ S`, the
  infimum of the energies of the finitely supported potentials equal to one at `a` is the same for
  the network induced on `S`.
* `TauCeti.ElectricalNetwork.potentialEnergy_eq_wired`: wiring preserves the energy of a potential
  with a constant value `c` outside `S` when the wired vertex is held at `c`, if the conductances
  are summable at each vertex where the potential is not `c`. No connectivity is required.
* `TauCeti.ElectricalNetwork.isLeast_potentialEnergy`: if the conductances at each vertex of `S` are
  summable, the wired graph is preconnected and the source lies in `S`, the reciprocal wired
  resistance is the least energy of a potential supported in `S` and equal to one at
  the source.
* `TauCeti.ElectricalNetwork.wiredResistance_mono`: wired resistances increase from `S` to `T ⊇ S`,
  if the conductances at each vertex of `S` are summable and the graph of `N.wired T` is
  preconnected.

The following results hold on a preconnected network with infinitely many vertices and finite
weights (the conductances at every vertex are summable), in particular on a locally finite
preconnected network with infinitely many vertices:

* `TauCeti.ElectricalNetwork.monotone_wiredResistance`: wired resistance is monotone
  under inclusion of finite sets.
* `TauCeti.ElectricalNetwork.tendsto_wiredResistance_atTop` and
  `TauCeti.ElectricalNetwork.tendsto_wiredResistance`: along the directed set of all finite sets of
  vertices, and along any increasing exhaustion, wired resistances increase to the resistance to
  infinity.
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

/-- A constant potential has zero energy. -/
@[simp]
theorem potentialEnergy_const (c : ℝ) : N.potentialEnergy (fun _ => c) = 0 := by
  simp [potentialEnergy_def]

/-- The zero potential has zero energy. -/
@[simp]
theorem potentialEnergy_zero : N.potentialEnergy 0 = 0 :=
  N.potentialEnergy_const 0

/-- Scaling a potential scales its energy by the square of the scalar. -/
@[simp]
theorem potentialEnergy_smul (c : ℝ) (f : V → ℝ) :
    N.potentialEnergy (c • f) = ENNReal.ofReal (c ^ 2) * N.potentialEnergy f := by
  simp only [potentialEnergy_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow,
    mul_left_comm (N.cond _ _) (c ^ 2), ENNReal.ofReal_mul (sq_nonneg c),
    ENNReal.tsum_mul_left, mul_div_assoc]

/-- Adding a constant to a potential preserves its energy. -/
@[simp]
theorem potentialEnergy_add_const (f : V → ℝ) (c : ℝ) :
    N.potentialEnergy (fun x => f x + c) = N.potentialEnergy f := by
  simp [potentialEnergy_def]

/-- Increasing conductances cannot decrease the energy of a fixed potential. -/
theorem potentialEnergy_le_of_cond_le {N N' : ElectricalNetwork V}
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (f : V → ℝ) :
    N.potentialEnergy f ≤ N'.potentialEnergy f := by
  simp only [potentialEnergy_def]
  gcongr with x y
  exact h x y

/-- Energy vanishes exactly when the potential agrees at both ends of every edge. -/
theorem potentialEnergy_eq_zero_iff {f : V → ℝ} :
    N.potentialEnergy f = 0 ↔ ∀ x y, N.graph.Adj x y → f x = f y := by
  simp only [potentialEnergy_def, ENNReal.div_eq_zero_iff, ENNReal.ofNat_ne_top, or_false,
    tsum_eq_zero_iff, ENNReal.ofReal_eq_zero]
  constructor
  · intro h x y hxy
    by_contra hne
    exact (h x y).not_gt
      (mul_pos (N.cond_pos_of_adj hxy) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  · intro h x y
    by_cases he : f x = f y
    · simp [he]
    rw [N.cond_eq_zero_of_not_adj (fun e => he (congrArg f e)) (mt (h x y) he), zero_mul]

/-- The energy is a lower semicontinuous function of the potential, for the topology of pointwise
convergence. -/
theorem lowerSemicontinuous_potentialEnergy : LowerSemicontinuous N.potentialEnergy := by
  have hsum : LowerSemicontinuous fun f : V → ℝ =>
      ∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) :=
    lowerSemicontinuous_tsum fun x => lowerSemicontinuous_tsum fun y =>
      (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous
  rw [funext N.potentialEnergy_def]
  exact (ENNReal.continuous_div_const 2 two_ne_zero).comp_lowerSemicontinuous hsum
    fun _ _ h => ENNReal.div_le_div_right h 2

/-- If potentials `f i` converge pointwise to `g` along a filter, and frequently have energy at
most `E`, then `g` has energy at most `E`. -/
theorem potentialEnergy_le_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → V → ℝ}
    {g : V → ℝ}
    (hfg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) {E : ℝ≥0∞}
    (hE : ∃ᶠ i in l, N.potentialEnergy (f i) ≤ E) : N.potentialEnergy g ≤ E :=
  (N.lowerSemicontinuous_potentialEnergy.isClosed_preimage E).mem_of_frequently_of_tendsto
    (f := f) (x := g) hE (tendsto_pi_nhds.2 hfg)

/-- On a finite network the two notions of Dirichlet energy agree. -/
theorem potentialEnergy_eq_ofReal_dirichletEnergy [Fintype V] (f : V → ℝ) :
    N.potentialEnergy f = ENNReal.ofReal (N.dirichletEnergy f) := by
  have hn (x y : V) := mul_nonneg (N.nonneg x y) (sq_nonneg (f x - f y))
  rw [potentialEnergy_def, dirichletEnergy_def, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn x y]
  simp only [tsum_fintype, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => hn _ _]

/-- Restricting a potential to a set `S` of vertices does not increase its energy: the pairs with
both entries in `S` contribute at most the whole sum. -/
theorem potentialEnergy_induce_le (S : Set V) (f : V → ℝ) :
    (N.induce S).potentialEnergy (fun x => f x) ≤ N.potentialEnergy f := by
  rw [potentialEnergy_def, potentialEnergy_def]
  refine ENNReal.div_le_div_right ?_ 2
  simp only [induce_cond]
  exact (tsum_le_tsum fun x : S => tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun y => ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)).trans
    (tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun x => ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2))

variable {N}

/-- If both ends of every edge along which the potential `f` changes lie in the set of vertices `S`,
then `f` has the same energy in the induced network `N.induce S` as in `N`. By symmetry it is enough
to assume this of the first end. -/
theorem potentialEnergy_eq_induce {S : Set V} {f : V → ℝ}
    (hS : ∀ x y, N.graph.Adj x y → f x ≠ f y → x ∈ S) :
    N.potentialEnergy f = (N.induce S).potentialEnergy fun x => f x := by
  -- A pair with an entry outside `S` does not contribute.
  have hout (x y : V) (h : ¬(x ∈ S ∧ y ∈ S)) :
      ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) = 0 := by
    by_contra h0
    have hf : f x ≠ f y := fun hf => h0 (by simp [hf])
    have hxy : N.graph.Adj x y := N.graph_adj.2 ⟨fun e => hf (congrArg f e),
      (N.nonneg x y).lt_of_ne' fun hc => h0 (by simp [hc])⟩
    exact h ⟨hS x y hxy hf, hS y x hxy.symm hf.symm⟩
  rw [potentialEnergy_def, potentialEnergy_def]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := S)
    (f := fun x => ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) fun x hx =>
      by_contra fun h => hx (tsum_eq_zero_iff.2 fun y => hout x y fun h' => h h'.1)]
  refine tsum_congr fun x => ?_
  rw [← tsum_subtype_eq_of_support_subset (s := S)
    (f := fun y => ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) fun y hy =>
      by_contra fun h => hy (hout x y fun h' => h h'.2)]
  simp only [induce_cond]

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

variable {S : Finset V}

/-- Let the potential `f` on the vertices of `N` take the value `g none` at every vertex outside
`S`, and agree with the potential `g` on `S`. If the conductances in `N` are summable at every
vertex of `S` where `f` is not `g none`, then the energy of `f` in `N` is that of `g` in
`N.wired S`. No connectivity assumption is needed. -/
theorem potentialEnergy_eq_wired {f : V → ℝ} {g : Option S → ℝ} (hg : ∀ x : S, g (some x) = f x)
    (hf : ∀ x ∉ S, f x = g none) (hsum : ∀ x : S, f x ≠ g none → Summable (N.cond x)) :
    N.potentialEnergy f = ENNReal.ofReal ((N.wired S).dirichletEnergy g) := by
  let E (x y : V) := ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)
  let W (x y : Option S) := ENNReal.ofReal ((N.wired S).cond x y * (g x - g y) ^ 2)
  have hz (y : ↥((↑S : Set V)ᶜ)) : f y = g none := hf y y.property
  have cross (x : S) : ∑' y : ↥((↑S : Set V)ᶜ), E x y = W (some x) none := by
    by_cases hx : f x = g none
    · simp [E, W, hg, hz, hx]
    simp only [E, W, hg, hz, ENNReal.ofReal_mul (N.nonneg _ _),
      ENNReal.ofReal_mul ((N.wired S).nonneg _ _), ENNReal.tsum_mul_right,
      ofReal_wired_cond_some_none x (hsum x hx)]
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

/-- If the conductances at every vertex of `S` are summable and the graph of `N.wired S` is
preconnected, the reciprocal wired resistance is the minimum energy of a potential supported in `S`
and equal to one at the source `a ∈ S`. -/
theorem isLeast_potentialEnergy (hsum : ∀ x : S, Summable (N.cond x))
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
    rw [potentialEnergy_eq_wired (f := f) (g := g) (fun x => by simp [f])
      (fun x hx => by simp [f, hx, h0]) fun x _ => hsum x, he]
  · rintro _ ⟨f, ⟨ha', hs⟩, rfl⟩
    let g : Option S → ℝ := fun y => Option.elim y 0 (fun x => f x)
    rw [potentialEnergy_eq_wired (f := f) (g := g) (fun _ => rfl)
      (fun x hx => notMem_support.1 (mt (@hs x) hx)) fun x _ => hsum x]
    exact ENNReal.ofReal_le_ofReal (hmin.2 ⟨g, ⟨ha', rfl⟩, rfl⟩)

/-- **Wired resistances increase with the finite set**: for `S ⊆ T`, the wired resistance of `S` is
at most that of `T` if the conductances at every vertex of `S` are summable and the graph of
`N.wired T` is preconnected. The source may lie outside `S`. -/
theorem wiredResistance_mono {S T : Finset V} (hST : S ⊆ T) (hsum : ∀ x : S, Summable (N.cond x))
    (hT : (N.wired T).graph.Preconnected) (a : V) :
    N.wiredResistance S a ≤ N.wiredResistance T a := by
  classical
  by_cases ha : a ∈ S
  swap
  · rw [wiredResistance_of_notMem _ ha]
    exact N.wiredResistance_nonneg T a
  by_cases hS : (N.wired S).graph.Connected
  swap
  · rw [wiredResistance_of_mem _ ha, effResistance_eq_zero_of_not_connected _ hS]
    exact N.wiredResistance_nonneg T a
  -- The minimal potential for `S` competes in the minimum for `T`.
  obtain ⟨f, ⟨hfa, hs⟩, he⟩ := (isLeast_potentialEnergy hsum hS.preconnected ha).1
  have h0 {x : V} (hx : x ∉ S) : f x = 0 := notMem_support.1 (mt (@hs x) hx)
  let g (o : Option T) : ℝ := o.elim 0 fun x => f x
  have hE := potentialEnergy_eq_wired (f := f) (g := g) (fun _ => rfl)
    (fun x hx => h0 (mt (@hST x) hx)) fun x hx => hsum ⟨x, by_contra fun h => hx (h0 h)⟩
  have hne : some (⟨a, hST ha⟩ : T) ≠ none := Option.some_ne_none _
  refine (ENNReal.ofReal_le_ofReal_iff (N.wiredResistance_nonneg T a)).1 (ENNReal.inv_le_inv.1 ?_)
  rw [← he, hE, wiredResistance_of_mem _ (hST ha), ← ENNReal.ofReal_inv_of_pos
    ((N.wired T).effResistance_pos hT hne)]
  exact ENNReal.ofReal_le_ofReal (((N.wired T).isLeast_dirichletEnergy hT hne).2
    ⟨g, ⟨hfa, rfl⟩, rfl⟩)

variable [Infinite V]

private theorem leastOnFinset (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (U : Finset V) {a : V} (hu : a ∈ U) :
    IsLeast (N.potentialEnergy '' {f | f a = 1 ∧ support f ⊆ ↑U})
      (ENNReal.ofReal (N.wiredResistance U a))⁻¹ :=
  isLeast_potentialEnergy (fun x => hsum x)
    (connected_wired hc (fun x => hsum x) U.exists_notMem).preconnected hu

/-- On a preconnected network with finite weights and infinitely many vertices, wired resistance
increases under inclusion of finite sets, including when the smaller set omits the source. -/
theorem monotone_wiredResistance (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) : Monotone fun S => N.wiredResistance S a :=
  fun _ T hST => wiredResistance_mono hST (fun x => hsum x)
    (connected_wired hc (fun x => hsum x) T.exists_notMem).preconnected a

/-- On a preconnected network with finite weights and infinitely many vertices, the wired
resistances converge to the resistance to infinity along the directed set of all finite sets of
vertices. -/
theorem tendsto_wiredResistance_atTop (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) :
    Tendsto (fun S : Finset V => ENNReal.ofReal (N.wiredResistance S a)) atTop
      (𝓝 (N.resistanceToInfty a)) := by
  rw [resistanceToInfty_def]
  exact tendsto_atTop_iSup fun _ _ hST =>
    ENNReal.ofReal_le_ofReal (monotone_wiredResistance hsum hc a hST)

/-- On a preconnected network with finite weights and infinitely many vertices, the wired
resistances along any increasing exhaustion increase to the resistance to infinity, independently of
the exhaustion (Lyons–Peres, Exercise 2.4). -/
theorem tendsto_wiredResistance (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) {ι : Type*} [Preorder ι] {S : ι → Finset V}
    (hm : Monotone S) (hcover : ∀ x, ∃ n, x ∈ S n) :
    Monotone (fun n => N.wiredResistance (S n) a) ∧
      Tendsto (fun n => ENNReal.ofReal (N.wiredResistance (S n) a)) atTop
        (𝓝 (N.resistanceToInfty a)) :=
  ⟨(monotone_wiredResistance hsum hc a).comp hm, (tendsto_wiredResistance_atTop hsum hc a).comp
    (tendsto_atTop_finset_of_monotone hm hcover)⟩

/-- Dirichlet's principle at infinity (Lyons–Peres, Exercise 2.93). On a preconnected network with
finite weights and infinitely many vertices, the reciprocal resistance is the infimum of energies of
finitely supported potentials taking value one at the source. In particular this infimum vanishes
for infinite resistance. -/
theorem inv_resistanceToInfty (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) :
    (N.resistanceToInfty a)⁻¹ =
      ⨅ (f : V → ℝ) (_ : f a = 1) (_ : (support f).Finite), N.potentialEnergy f := by
  rw [resistanceToInfty_def, ENNReal.inv_iSup]
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun ha => le_iInf fun hs => ?_
    have hm : a ∈ support f := by simp [ha]
    exact (iInf_le _ hs.toFinset).trans ((leastOnFinset hsum hc _ (hs.mem_toFinset.mpr hm)).2
      ⟨f, ⟨ha, hs.coe_toFinset.ge⟩, rfl⟩)
  · refine le_iInf fun S => ?_
    by_cases ha : a ∈ S
    · obtain ⟨f, ⟨hfa, hs⟩, he⟩ := (leastOnFinset hsum hc S ha).1
      exact iInf_le_of_le f (iInf_le_of_le hfa
        (iInf_le_of_le (S.finite_toSet.subset hs) he.le))
    · simp [ha]

end TauCeti.ElectricalNetwork
