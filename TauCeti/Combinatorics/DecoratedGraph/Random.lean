/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Combinatorics.DecoratedGraph.FreeData
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Combinatorics.DecoratedGraph.BackAndForth
import TauCeti.Combinatorics.DecoratedGraph.WeaklyRado
import TauCeti.Probability.Independence.BorelCantelli
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure
import TauCeti.Topology.Baire.Pi

/-!
# Random decorated graphs are Rado

Fix a countable set of vertices with their levels. A *random decorated graph* has independent
uniform free data (`TauCeti.DecoratedGraph.FreeData`): at each vertex a uniform unit and uniform
labels from `v_ℓ(1)` and `v_ℓ(2)`, subject to the conditions on a decorated graph, and at each pair
of distinct vertices a uniform pair of labels, subject to the reciprocity law if `ℓ = 2`. If every
level `n ≥ 1` is taken by infinitely many vertices, a random decorated graph is Rado almost surely,
and the Rado graphs form a dense `G_δ` for the product topology on the free data. Conversely every
level `n ≥ 1` is taken infinitely often in a Rado graph. It follows that two independent random
decorated graphs are isomorphic almost surely. These are the decorated analogues of the theorem of
Erdős and Rényi on the countable random graph.

Both statements have the same proof. An extension request prescribes finitely many coordinates at
each vertex `v` of the right level outside a finite set, and the coordinates at different `v` are
different. For the product measure the corresponding events are independent with the same positive
probability, so almost surely one of them occurs; for the product topology their union is open and
dense.

## Main definitions

* `TauCeti.DecoratedGraph.freeDataLaw`: the law of the free data of a random decorated graph, the
  product of the uniform probability measures on the choices.

## Main results

* `TauCeti.DecoratedGraph.ae_isRado`: a random decorated graph is Rado almost surely, if every
  level `n ≥ 1` is taken by infinitely many vertices; this condition is necessary by
  `TauCeti.DecoratedGraph.ae_isRado_iff`.
* `TauCeti.DecoratedGraph.ae_nonempty_iso`: two independent random decorated graphs are isomorphic
  almost surely.
* `TauCeti.DecoratedGraph.isGδ_setOf_isRado`, `TauCeti.DecoratedGraph.dense_setOf_isRado`: the
  Rado graphs form a dense `G_δ`.
* `TauCeti.DecoratedGraph.freeDataLaw_setOf_label_eq`: each label between two distinct vertices of a
  random decorated graph is uniformly distributed, also at `ℓ = 2`.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Theorems 2.8 and 3.9.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace TauCeti

namespace DecoratedGraph

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : LogNormalization ℓ} {V : Type*} [LinearOrder V]
  {level : V → ℕ}

/-! ### The discrete structures on the finite sets of choices -/

instance (i : Coord V) : MeasurableSpace (CoordValue L level i) := ⊤

instance (i : Coord V) : DiscreteMeasurableSpace (CoordValue L level i) := ⟨fun _ ↦ trivial⟩

instance (i : Coord V) : TopologicalSpace (CoordValue L level i) := ⊥

instance (i : Coord V) : DiscreteTopology (CoordValue L level i) := ⟨rfl⟩

variable (L level) in
/-- The law of the free data of a **random decorated graph**: the choices at the vertices and at the
pairs of vertices are independent and uniform. For odd `ℓ` this makes the units, the labels from
`v_ℓ(2)` and the labels between distinct vertices independent and uniform; for `ℓ = 2` the labels
are uniform subject to the parity conditions of a reciprocity graph. -/
noncomputable def freeDataLaw : Measure (FreeData L level) :=
  Measure.infinitePi fun _ ↦ uniformOn Set.univ

theorem freeDataLaw_def :
    freeDataLaw L level = Measure.infinitePi fun _ ↦ uniformOn Set.univ := (rfl)

instance : IsProbabilityMeasure (freeDataLaw L level) := by
  rw [freeDataLaw]
  infer_instance

/-- A choice has probability the inverse of the number of choices. -/
private theorem uniformOn_univ_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    uniformOn (Set.univ : Set α) {a} = (Nat.card α : ℝ≥0∞)⁻¹ := by
  have := Fintype.ofFinite α
  rw [uniformOn_univ, Measure.count_singleton, one_div, Nat.card_eq_fintype_card]

/-- **Each label of a random decorated graph is uniform.** The label `λ(v, w)` between two distinct
vertices takes each value with the same probability. At `ℓ = 2` the two labels `λ(v, w)` and
`λ(w, v)` are not independent, since the reciprocity law prescribes the parity of their sum. -/
theorem freeDataLaw_setOf_label_eq (hlevel : ∀ v, 0 < level v) {v w : V} (h : v ≠ w)
    (a : ZMod (ℓ ^ min (level v) (level w))) :
    freeDataLaw L level {x | (ofFreeData hlevel x).label v w = a} =
      ((ℓ : ℝ≥0∞) ^ min (level v) (level w))⁻¹ := by
  let e := CoordValue.pairEquiv L level h
  have hset : {x : FreeData L level | (ofFreeData hlevel x).label v w = a} =
      (fun x ↦ x (.ofNe h)) ⁻¹' {z | (e z).out = a} := by
    ext x
    simp [ofFreeData_label hlevel x h, FreeData.atPair_def, e]
  have hcard : Nat.card {z // (e z).out = a} * ℓ ^ min (level v) (level w) =
      Nat.card (CoordValue L level (.ofNe h)) := by
    rw [Nat.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl :
      {z // (e z).out = a} ≃ {d : PairData ℓ (level v) (level w) // d.out = a}),
      PairData.card_out_eq_mul (hlevel v) (hlevel w), Nat.card_congr e]
  have := Fintype.ofFinite (CoordValue L level (.ofNe h))
  have hpos : 0 < Nat.card {z // (e z).out = a} :=
    Nat.pos_of_mul_pos_right (hcard ▸ Nat.card_pos)
  rw [hset, freeDataLaw, (measurePreserving_eval_infinitePi _ _).measure_preimage
    (Set.toFinite _).measurableSet.nullMeasurableSet, uniformOn_univ, ← Nat.card_eq_fintype_card,
    ← hcard, Measure.count_apply (Set.toFinite _).measurableSet, ← (Set.toFinite _).cast_ncard_eq,
    ← Nat.card_coe_set_eq]
  have h0 : (Nat.card {z // (e z).out = a} : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have htop : (Nat.card {z // (e z).out = a} : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  push_cast
  rw [div_eq_mul_inv, ENNReal.mul_inv (.inl h0) (.inl htop), ← mul_assoc]
  exact (congrArg (· * _) (ENNReal.mul_inv_cancel h0 htop)).trans (one_mul _)

section Realization

variable {S : Finset V} (p : Pattern L level S)

/-- The probability that a vertex realizes a pattern does not depend on the vertex. -/
private theorem freeDataLaw_setOf_forall_block_eq (v : {v // v ∉ S ∧ level v = p.n}) :
    freeDataLaw L level {x | ∀ a, x (Pattern.block v.property.1 a) =
        p.target v.property.1 v.property.2 a} =
      (Nat.card (VertexData L p.n) : ℝ≥0∞)⁻¹ *
        ∏ s : S, (Nat.card (PairData ℓ p.n (level s)) : ℝ≥0∞)⁻¹ := by
  obtain ⟨v, hv, hn⟩ := v
  rw [freeDataLaw, infinitePi_setOf_forall_eq _ (Pattern.block_injective hv), Fintype.prod_option]
  simp only [uniformOn_univ_singleton]
  congr 1
  · rw [← hn]
    rfl
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [← hn, ← Nat.card_congr
      (CoordValue.pairEquiv L level (ne_of_mem_of_not_mem s.property hv).symm)]
    rfl

omit [LinearOrder V] in
/-- The vertices outside a finite set at a given level are infinitely many if the level is taken
infinitely often. -/
private theorem infinite_subtype_notMem_and (S : Finset V) {n : ℕ}
    (h : {v | level v = n}.Infinite) : Infinite {v // v ∉ S ∧ level v = n} := by
  refine Set.Infinite.to_subtype (s := {v | v ∉ S ∧ level v = n})
    ((h.sdiff S.finite_toSet).mono ?_)
  rintro v ⟨hv, hS⟩
  exact ⟨hS, hv⟩

/-- The blocks of different vertices are disjoint. -/
private theorem pairwise_disjoint_range_block (S : Finset V) (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun v : {v // v ∉ S ∧ level v = n} ↦
      Set.range (Pattern.block v.property.1)) := fun v w h ↦
  Pattern.disjoint_range_block v.property.1 w.property.1 (Subtype.coe_injective.ne h)

/-- If the level of a pattern is taken infinitely often, almost surely some vertex realizes the
pattern. -/
private theorem ae_exists_forall_block_eq (h : {v | level v = p.n}.Infinite) :
    ∀ᵐ x ∂freeDataLaw L level, ∃ v : {v // v ∉ S ∧ level v = p.n}, ∀ a,
      x (Pattern.block v.property.1 a) = p.target v.property.1 v.property.2 a := by
  have := infinite_subtype_notMem_and S h
  have hc : (Nat.card (VertexData L p.n) : ℝ≥0∞)⁻¹ *
      ∏ s : S, (Nat.card (PairData ℓ p.n (level s)) : ℝ≥0∞)⁻¹ ≠ 0 :=
    mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.2 fun _ _ ↦ by simp)
  have hind := TauCeti.Probability.iIndepSet_setOf_forall_eq_infinitePi
    (fun i : Coord V ↦ uniformOn (Set.univ : Set (CoordValue L level i)))
    (pairwise_disjoint_range_block S p.n)
    fun v ↦ p.target v.property.1 v.property.2
  refine (hind.ae_frequently_cofinite_mem (fun v ↦ ?_) hc fun v ↦
    (freeDataLaw_setOf_forall_block_eq p v).ge).mono fun x hx ↦ hx.exists
  rw [Set.ofPred_forall]
  exact .iInter fun a ↦ measurable_pi_apply _ (measurableSet_singleton _)

end Realization

/-! ### Random decorated graphs -/

variable [Countable V]

/-- **Random decorated graphs are Rado** (Koymans–Pagano, Theorems 2.8 and 3.9). If every level
`n ≥ 1` is taken by infinitely many vertices, then a decorated graph with independent uniform free
data is Rado almost surely. -/
theorem ae_isRado (hlevel : ∀ v, 0 < level v)
    (hfib : ∀ n, 1 ≤ n → {v | level v = n}.Infinite) :
    ∀ᵐ x ∂freeDataLaw L level, (ofFreeData hlevel x).IsRado := by
  simp only [isRado_ofFreeData_iff, ae_all_iff]
  exact fun S p ↦ ae_exists_forall_block_eq p (hfib _ p.one_le)

/-- A random decorated graph is Rado almost surely if and only if every level `n ≥ 1` is taken by
infinitely many vertices. -/
theorem ae_isRado_iff (hlevel : ∀ v, 0 < level v) :
    (∀ᵐ x ∂freeDataLaw L level, (ofFreeData hlevel x).IsRado) ↔
      ∀ n, 1 ≤ n → {v | level v = n}.Infinite :=
  ⟨fun h _ hn ↦ h.exists.elim fun _ hx ↦ hx.infinite_setOf_level_eq hn, ae_isRado hlevel⟩

/-- **Two independent random decorated graphs are isomorphic almost surely**, if every level
`n ≥ 1` is taken by infinitely many vertices of each. The vertices and their levels may differ. -/
theorem ae_nonempty_iso {W : Type*} [LinearOrder W] [Countable W] {level' : W → ℕ}
    (hlevel : ∀ v, 0 < level v) (hlevel' : ∀ w, 0 < level' w)
    (hfib : ∀ n, 1 ≤ n → {v | level v = n}.Infinite)
    (hfib' : ∀ n, 1 ≤ n → {w | level' w = n}.Infinite) :
    ∀ᵐ x ∂(freeDataLaw L level).prod (freeDataLaw L level'),
      Nonempty (Iso (ofFreeData hlevel x.1) (ofFreeData hlevel' x.2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isRado hlevel hfib),
    Measure.quasiMeasurePreserving_snd.ae (ae_isRado hlevel' hfib')] with x h h'
  exact nonempty_iso_of_isRado h h'

/-! ### Rado graphs are generic -/

/-- The free data of Rado graphs form a `G_δ` set in the product topology. -/
theorem isGδ_setOf_isRado (hlevel : ∀ v, 0 < level v) :
    IsGδ {x : FreeData L level | (ofFreeData hlevel x).IsRado} := by
  simp only [isRado_ofFreeData_iff, Set.ofPred_forall]
  exact .iInter fun S ↦ .iInter fun p ↦ (isOpen_setOf_exists_forall_eq _).isGδ

/-- **Rado graphs are generic.** If every level `n ≥ 1` is taken by infinitely many vertices, the
free data of Rado graphs form a dense set, and a `G_δ` by
`TauCeti.DecoratedGraph.isGδ_setOf_isRado`. -/
theorem dense_setOf_isRado (hlevel : ∀ v, 0 < level v)
    (hfib : ∀ n, 1 ≤ n → {v | level v = n}.Infinite) :
    Dense {x : FreeData L level | (ofFreeData hlevel x).IsRado} := by
  simp only [isRado_ofFreeData_iff, Set.ofPred_forall]
  have hopen (S : Finset V) (p : Pattern L level S) := isOpen_setOf_exists_forall_eq
    fun v : {v // v ∉ S ∧ level v = p.n} ↦ p.target v.property.1 v.property.2
  refine dense_iInter_of_Gδ (fun S ↦ .iInter fun p ↦ (hopen S p).isGδ) fun S ↦
    dense_iInter_of_isOpen (hopen S) fun p ↦ ?_
  have := infinite_subtype_notMem_and S (hfib _ p.one_le)
  exact dense_setOf_exists_forall_eq (fun v ↦ Pattern.block_injective v.property.1)
    (pairwise_disjoint_range_block S p.n) _

/-- The Rado graphs are dense if and only if every level `n ≥ 1` is taken by infinitely many
vertices. -/
theorem dense_setOf_isRado_iff (hlevel : ∀ v, 0 < level v) :
    Dense {x : FreeData L level | (ofFreeData hlevel x).IsRado} ↔
      ∀ n, 1 ≤ n → {v | level v = n}.Infinite :=
  ⟨fun h _ hn ↦ h.nonempty.elim fun _ hx ↦ IsRado.infinite_setOf_level_eq hx hn,
    dense_setOf_isRado hlevel⟩

end DecoratedGraph

end TauCeti
