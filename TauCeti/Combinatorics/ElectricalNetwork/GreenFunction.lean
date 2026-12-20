/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Probability.MarkovChain.KilledVisits
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Green functions of an electrical network

Start the walk at `a` and stop it when it first reaches a different vertex `z`. Each visit
to `a`, including time zero, gives the walk a fresh chance to escape to `z` before returning.
On a connected network the number of visits has the geometric law on the positive integers
with parameter `escapeProb {a} {z} a`. Its expectation, the diagonal Green function, is the
weight of `a` times the effective resistance between the vertices. A loop at `a` is a one-step
return.

The Green function `g_B` of the Dirichlet problem outside a finite set `B` of vertices is the
inverse of the Laplacian with the rows and the columns of `B` deleted, a symmetric matrix indexed by
the vertices outside `B`. When every vertex can reach `B` it recovers each potential vanishing on
`B` from its Laplacian outside `B`. Its columns are equilibrium potentials divided by capacities:
the potential `P_·(τ_x < τ_B)` vanishes on `B`, is harmonic outside `B ∪ {x}`, and sends the
current `cap({x}, B)` out of `x`, so `g_B x y = P_y(τ_x < τ_B) / cap({x}, B)`. For `B = {z}` the
matrix `g_B` is the inverse of the grounded Laplacian at `z`, so its columns are voltages and its
diagonal entries are effective resistances.

## Main results

* `TauCeti.ElectricalNetwork.lintegral_encard_before_hittingAfter`: the expected number of visits
  to `a` before reaching `z` is `c(a) R(a ↔ z)`.
* `TauCeti.ElectricalNetwork.dirichletGreen`: the Green function `g_B` of the Dirichlet problem
  outside `B`.
* `TauCeti.ElectricalNetwork.dirichletGreen_mulVec_laplacian_mulVec`: the Green function solves
  the Dirichlet problem.
* `TauCeti.ElectricalNetwork.dirichletGreen_apply`: **the Green function through capacities**,
  `g_B x y = P_y(τ_x < τ_B) / cap({x}, B)`.
* `TauCeti.ElectricalNetwork.dirichletGreen_singleton_apply` and
  `TauCeti.ElectricalNetwork.dirichletGreen_singleton_apply_self`: for `B = {z}` the Green function
  is given by voltages, with diagonal entries `R(a ↔ z)`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, §9.4,
  Lemma 9.6 and equation (9.17).
* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255, Theorem 3.1.
-/
public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Matrix
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] {N : ElectricalNetwork V}

/-! ### Visits before hitting a vertex -/

section Visits

variable [MeasurableSpace V] [MeasurableSingletonClass V] {a z : V}

/-- Every vertex is positive recurrent, even in a disconnected network. Vertices of
weight zero are absorbing. -/
theorem isPositiveRecurrent_walk (N : ElectricalNetwork V) (a : V) :
    N.walk.IsPositiveRecurrent a := by
  rcases (N.weight_nonneg a).lt_or_eq with h | h
  · have ht := h.trans_le (N.weight_le_totalWeight a)
    have := N.isProbabilityMeasure_stationaryMeasure ht
    apply N.invariant_walk.isPositiveRecurrent_of_apply_singleton_pos
    rw [stationaryMeasure_singleton]
    exact ENNReal.ofReal_pos.mpr (div_pos h ht)
  · have hi : N.walk.Invariant (Measure.dirac a) := by
      rw [Kernel.Invariant, Measure.dirac_bind N.walk.measurable,
        N.walk_apply_of_weight_eq_zero h.symm]
    exact hi.isPositiveRecurrent_of_apply_singleton_pos (by simp)

/-- For distinct vertices, the probability of returning to `a` before reaching `z` is
one minus the escape probability, even when the network is disconnected. -/
theorem markovChainLaw_dirac_hittingAfter_one_lt_hittingAfter_eq_one_sub_escapeProb (ha : a ≠ z) :
    markovChainLaw (Measure.dirac a) N.walk
      {x | Function.hittingAfter x {a} 1 < Function.hittingAfter x {z} 0} =
      1 - ENNReal.ofReal (N.escapeProb {a} {z} a) := by
  rw [escapeProb_def, ofReal_measureReal,
    ← prob_compl_eq_one_sub (measurableSet_hittingAfter_coord_lt
      (measurableSet_singleton z) (measurableSet_singleton a) 0 1)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [(N.isPositiveRecurrent_walk a).isRecurrent.ae_hittingAfter_one_ne_top]
    with x hx
  -- The only possible tie between the two times is at infinity.
  have hne : Function.hittingAfter x {a} 1 ≠ Function.hittingAfter x {z} 0 := by
    intro he
    have hxa := Function.hittingAfter_mem_of_ne_top hx
    rw [he] at hxa
    exact ha ((Set.mem_singleton_iff.mp hxa).symm.trans
      (Set.mem_singleton_iff.mp (Function.hittingAfter_mem_of_ne_top (he.symm.trans_ne hx))))
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩

/-- **Geometric tail of visits before hitting a vertex.** For `a ≠ z`, the probability that
the walk started at `a` visits `a` more than `k` times before reaching `z`, counting time zero,
is `(1 - escapeProb {a} {z} a) ^ k`. -/
theorem markovChainLaw_walk_setOf_lt_encard_before_hittingAfter (ha : a ≠ z)
    (k : ℕ) :
    markovChainLaw (Measure.dirac a) N.walk {x | (k : ℕ∞) <
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard} =
      (1 - ENNReal.ofReal (N.escapeProb {a} {z} a)) ^ k := by
  rw [Measure.markovChainLaw_setOf_lt_encard_before_hittingAfter _ _
      (measurableSet_singleton a) (measurableSet_singleton z),
    markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (Set.mem_singleton a)
      (Set.mem_singleton_iff.not.mpr ha), one_mul,
    markovChainLaw_dirac_hittingAfter_one_lt_hittingAfter_eq_one_sub_escapeProb ha]

/-- **Law of the visit count.** For `a ≠ z` and positive escape probability, the count has
Mathlib's geometric law shifted up by one, since the initial visit counts. On a
preconnected network positivity follows from `escapeProb_eq`, `weight_pos_of_preconnected`
and `effResistance_pos`. -/
theorem hasLaw_encard_before_hittingAfter (ha : a ≠ z) (hp : 0 < N.escapeProb {a} {z} a) :
    HasLaw (fun x : ℕ → V =>
      {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard)
      ((geometricMeasure ⟨N.escapeProb {a} {z} a, hp.le, escapeProb_le_one {a} {z} a⟩).map
        (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞))) (markovChainLaw (Measure.dirac a) N.walk) := by
  let p : unitInterval := ⟨N.escapeProb {a} {z} a, hp.le, escapeProb_le_one {a} {z} a⟩
  have hp' : p ≠ 0 := (unitInterval.coe_pos.mp hp).ne'
  let C := fun x : ℕ → V =>
    {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard
  have hm : Measurable C :=
    measurable_encard_before_hittingAfter (measurableSet_singleton a) (measurableSet_singleton z) 0
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun t => ?_⟩
  induction t using ENat.recTopCoe with
  | top => simp
  | coe k =>
    rw [← Set.compl_Ioi]
    simp only [prob_compl_eq_one_sub measurableSet_Ioi]
    rw [Measure.map_apply hm measurableSet_Ioi, geometricMeasure_map_cast_succ_Ioi hp']
    exact congrArg (1 - ·) (markovChainLaw_walk_setOf_lt_encard_before_hittingAfter ha k (N := N))

/-- **Diagonal Green function.** If `N.graph.Preconnected`, the expected number of visits to `a`
before first reaching `z` is `c(a) R(a ↔ z)`. Time zero counts exactly when `a ≠ z`. -/
theorem lintegral_encard_before_hittingAfter [DecidableEq V] (hN : N.graph.Preconnected)
    (a z : V) :
    ∫⁻ x, ({n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {z} 0 ∧ x n = a}.encard : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac a) N.walk =
      ENNReal.ofReal (N.weight a * N.effResistance a z) := by
  rcases eq_or_ne a z with rfl | ha
  · have hzero (x : ℕ → V) :
        {n : ℕ | (n : WithTop ℕ) < Function.hittingAfter x {a} 0 ∧ x n = a} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun n hn => ?_
      exact (Function.notMem_of_lt_hittingAfter (Nat.zero_le n) hn.1) hn.2
    simp [hzero]
  have : Nontrivial V := ⟨a, z, ha⟩
  have hp := mul_pos (N.weight_pos_of_preconnected hN a) (N.effResistance_pos hN ha)
  have he : ENNReal.ofReal (N.escapeProb {a} {z} a) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (escapeProb_le_one {a} {z} a)
  rw [lintegral_enat_eq_tsum]
  · simp_rw [markovChainLaw_walk_setOf_lt_encard_before_hittingAfter ha]
    rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top he,
      escapeProb_eq hN ha, ENNReal.ofReal_inv_of_pos hp, inv_inv]
  · intro k
    exact measurableSet_lt measurable_const
      (measurable_encard_before_hittingAfter (measurableSet_singleton a)
        (measurableSet_singleton z) 0)

end Visits

/-! ### The Green function of the Dirichlet problem -/

section DirichletGreen

variable [DecidableEq V] {B : Finset V}

variable (N) in
/-- The Green function `g_B` of the Dirichlet problem outside a finite set `B` of vertices: the
inverse of the Laplacian with the rows and the columns of the vertices of `B` deleted, a matrix
indexed by the vertices outside `B`. When every vertex can reach `B` it inverts the restricted
Laplacian (`TauCeti.ElectricalNetwork.dirichletGreen_mul_laplacian_submatrix`) and
`g_B x y = P_y(τ_x < τ_B) / cap({x}, B)` (`TauCeti.ElectricalNetwork.dirichletGreen_apply`).
When the restricted Laplacian is singular, for instance when `B` is empty, `g_B` is Mathlib's junk
value `0`. -/
noncomputable def dirichletGreen (B : Finset V) : Matrix {x // x ∉ B} {x // x ∉ B} ℝ :=
  (N.laplacian.submatrix Subtype.val Subtype.val)⁻¹

variable (N) in
/-- The Green function outside `B` is the inverse of the Laplacian restricted to the vertices
outside `B`. -/
theorem dirichletGreen_def (B : Finset V) :
    N.dirichletGreen B = (N.laplacian.submatrix Subtype.val Subtype.val)⁻¹ := (rfl)

/-- The Green function is a symmetric matrix, since the Laplacian is. No connectivity is
assumed. -/
theorem isSymm_dirichletGreen (B : Finset V) : (N.dirichletGreen B).IsSymm :=
  (N.isSymm_laplacian.submatrix _).inv

/-- **Symmetry of the Green function**: `g_B x y = g_B y x`. No connectivity is assumed. -/
theorem dirichletGreen_apply_comm (B : Finset V) (x y : {x // x ∉ B}) :
    N.dirichletGreen B x y = N.dirichletGreen B y x :=
  (isSymm_dirichletGreen B).apply y x

/-- The Laplacian restricted to the vertices outside `B` is invertible when every vertex can
reach `B`. -/
private theorem isUnit_det_laplacian_submatrix_compl (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    IsUnit (N.laplacian.submatrix (Subtype.val : {x // x ∉ B} → V) Subtype.val).det :=
  N.isUnit_det_laplacian_submatrix fun v => (hB v).imp fun _ hb => ⟨not_not.2 hb.1, hb.2⟩

/-- If every vertex can reach `B`, the Green function outside `B` is a right inverse of the
restricted Laplacian. -/
theorem laplacian_submatrix_mul_dirichletGreen (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    N.laplacian.submatrix Subtype.val Subtype.val * N.dirichletGreen B = 1 :=
  mul_nonsing_inv _ (isUnit_det_laplacian_submatrix_compl hB)

/-- If every vertex can reach `B`, the Green function outside `B` is a left inverse of the
restricted Laplacian. -/
theorem dirichletGreen_mul_laplacian_submatrix (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    N.dirichletGreen B * N.laplacian.submatrix Subtype.val Subtype.val = 1 :=
  nonsing_inv_mul _ (isUnit_det_laplacian_submatrix_compl hB)

/-- **The Green function solves the Dirichlet problem.** If every vertex can reach `B`, a potential
`f` vanishing on `B` is recovered outside `B` from its Laplacian there:
`f x = ∑_{y ∉ B} g_B x y (L f) y` for every `x ∉ B`. -/
theorem dirichletGreen_mulVec_laplacian_mulVec (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    {f : V → ℝ} (hf : ∀ x ∈ B, f x = 0) :
    N.dirichletGreen B *ᵥ ((N.laplacian *ᵥ f) ∘ Subtype.val) = f ∘ Subtype.val := by
  have hext : Function.extend Subtype.val (f ∘ Subtype.val : {x // x ∉ B} → ℝ) 0 = f := by
    funext v
    by_cases hv : v ∈ B
    · rw [Function.extend_val_apply' (p := (· ∉ B)) (not_not.2 hv), Pi.zero_apply, hf v hv]
    · exact Function.extend_val_apply (p := (· ∉ B)) hv
  have hL : (N.laplacian *ᵥ f) ∘ Subtype.val =
      N.laplacian.submatrix Subtype.val Subtype.val *ᵥ (f ∘ Subtype.val : {x // x ∉ B} → ℝ) :=
    funext fun x => by rw [Function.comp_apply, N.laplacian_submatrix_mulVec_apply, hext]
  rw [hL, mulVec_mulVec, dirichletGreen_mul_laplacian_submatrix hB, one_mulVec]

/-- **The Green function outside a vertex is given by voltages.** For `B = {z}` and vertices `x`,
`a` other than `z`, `g_{{z}} x a` is the voltage at `x` of a unit current from `a` to `z`. No
connectivity is assumed. -/
theorem dirichletGreen_singleton_apply (z : V) (x a : {x // x ∉ ({z} : Finset V)}) :
    N.dirichletGreen {z} x a = N.voltage a z x := by
  have ha : (a : V) ≠ z := Finset.mem_singleton.not.1 a.property
  have hx : (x : V) ≠ z := Finset.mem_singleton.not.1 x.property
  let e : {x // x ∉ ({z} : Finset V)} ≃ {x // x ≠ z} :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not
  have hL : N.laplacian.submatrix (Subtype.val : {x // x ∉ ({z} : Finset V)} → V) Subtype.val =
      (N.groundedLaplacian z).submatrix e e := by
    ext
    simp [e]
  rw [dirichletGreen_def, hL, inv_submatrix_equiv, submatrix_apply, N.voltage_apply_of_ne ha hx,
    Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_apply]

/-- The diagonal entries of the Green function outside a vertex `z` are effective resistances:
`g_{{z}} a a = R(a ↔ z)`. No connectivity is assumed. -/
theorem dirichletGreen_singleton_apply_self (z : V) (a : {x // x ∉ ({z} : Finset V)}) :
    N.dirichletGreen {z} a a = N.effResistance a z := by
  rw [dirichletGreen_singleton_apply, effResistance_def]

/-! ### The Green function through capacities -/

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Outside `B`, the Laplacian of the equilibrium potential `P_·(τ_x < τ_B)` is `cap({x}, B)` at
`x` and `0` elsewhere: the potential is harmonic outside `B ∪ {x}` and sends the current
`cap({x}, B)` out of `x`. No connectivity is assumed. -/
theorem laplacian_mulVec_hitBefore_singleton_comp_val (x : {x // x ∉ B}) :
    (N.laplacian *ᵥ N.hitBefore {(x : V)} B) ∘ Subtype.val =
      N.capacity {(x : V)} B • Pi.single x 1 := by
  funext w
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w = x
  · subst hw
    rw [laplacian_mulVec_apply, Pi.single_eq_same, mul_one, capacity_singleton_left,
      ← sum_cond_mul_sub_hitBefore (Set.disjoint_singleton_left.2 w.property)
        (Set.mem_singleton _)]
  · rw [Pi.single_eq_of_ne hw, mul_zero,
      ← harmonicAt_iff_laplacian_mulVec_apply_eq_zero]
    exact harmonicAt_hitBefore (Set.mem_singleton_iff.not.2 (Subtype.coe_ne_coe.2 hw)) w.property

/-- **The Green function through capacities.** If every vertex can reach `B`, as on a preconnected
network with `B` nonempty, then for vertices `x` and `y` outside `B`,
`g_B x y = P_y(τ_x < τ_B) / cap({x}, B)`. -/
theorem dirichletGreen_apply (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x y : {x // x ∉ B}) :
    N.dirichletGreen B x y = N.hitBefore {(x : V)} B y / N.capacity {(x : V)} B := by
  -- The column of `x` of `g_B`, scaled by `cap({x}, B)`, is the equilibrium potential.
  have hcol := dirichletGreen_mulVec_laplacian_mulVec hB (f := N.hitBefore {(x : V)} B)
    fun b hb => hitBefore_eq_zero_of_mem (Finset.mem_coe.2 hb)
  rw [laplacian_mulVec_hitBefore_singleton_comp_val, mulVec_smul, mulVec_single_one] at hcol
  have happ (w : {x // x ∉ B}) :
      N.capacity {(x : V)} B * N.dirichletGreen B w x = N.hitBefore {(x : V)} B w :=
    congrFun hcol w
  -- At `x` the potential is `1`, so the capacity does not vanish.
  have hcap : N.capacity {(x : V)} B ≠ 0 := by
    intro h
    have := happ x
    rw [h, zero_mul, hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton _) x.property] at this
    exact zero_ne_one this
  rw [dirichletGreen_apply_comm, eq_div_iff hcap, mul_comm, happ]

/-- The diagonal entries of the Green function are the inverse capacities:
`g_B x x = 1 / cap({x}, B)` when every vertex can reach `B`. -/
theorem dirichletGreen_apply_self (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    (x : {x // x ∉ B}) : N.dirichletGreen B x x = (N.capacity {(x : V)} B)⁻¹ := by
  rw [dirichletGreen_apply hB, hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton _) x.property,
    one_div]

end DirichletGreen

end TauCeti.ElectricalNetwork
