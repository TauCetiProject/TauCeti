/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Combinatorics.PosetPolytope.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Convex.Polyhedron.Facet
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Order.Interval.Finset.Basic

/-!
# Facets of the order and chain polytopes

Let `P` be a finite poset with `n` elements. The order polytope `TauCeti.orderPolytope P` and the
chain polytope `TauCeti.chainPolytope P` are full-dimensional in `ℝ^P`. This file finds an
irredundant system of linear inequalities for each of them, and with it their facets, the nonempty
exposed faces of dimension `n - 1`.

* The order polytope is cut out by `0 ≤ f x` for `x` minimal, `f x ≤ 1` for `x` maximal, and
  `f x ≤ f y` for `y` covering `x`. Each of these inequalities gives a facet, and different
  inequalities give different facets.
* The chain polytope is cut out by `0 ≤ g x` for all `x`, and `∑ x ∈ s, g x ≤ 1` for the maximal
  chains `s`. If `P` is nonempty, then again each inequality gives a facet, and different
  inequalities give different facets.

The empty poset is excluded in the second case, because its only maximal chain is empty and gives
the inequality `0 ≤ 1`, which is nowhere an equality.

Irredundancy is checked by exhibiting, for each inequality, a point that violates it and satisfies
all the others. The general theory of polyhedra
(`TauCeti.setOf_isExposed_finrank_add_one_eq_range`) then identifies the facets.

## Main results

* `TauCeti.mem_orderPolytope_iff_forall_covBy`, `TauCeti.mem_chainPolytope_iff_forall_isMaxChain`:
  the two systems of inequalities.
* `TauCeti.isConvexPolyhedron_orderPolytope`, `TauCeti.isConvexPolyhedron_chainPolytope`.
* `TauCeti.interior_orderPolytope_nonempty`, `TauCeti.interior_chainPolytope_nonempty`,
  `TauCeti.finrank_vectorSpan_orderPolytope`, `TauCeti.finrank_vectorSpan_chainPolytope`: both
  polytopes have full dimension.
* `TauCeti.isExposed_finrank_add_one_orderPolytope_iff`,
  `TauCeti.isExposed_finrank_add_one_chainPolytope_iff`: the facets.
* `TauCeti.ncard_facets_orderPolytope`, `TauCeti.ncard_facets_chainPolytope`: their numbers.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Sections 1 and 2.
-/

public section

namespace TauCeti

open Set Module

variable {P : Type*} [PartialOrder P] [Finite P]

/-! ### The irredundant inequalities -/

/-- On a finite poset, the order polytope is cut out by the lower bound at the minimal elements,
the upper bound at the maximal elements, and monotonicity along covering pairs. -/
theorem mem_orderPolytope_iff_forall_covBy {f : P → ℝ} :
    f ∈ orderPolytope P ↔
      (∀ x, IsMin x → 0 ≤ f x) ∧ (∀ x, IsMax x → f x ≤ 1) ∧ ∀ x y, x ⋖ y → f x ≤ f y := by
  classical
  have := Fintype.ofFinite P
  let := Fintype.toLocallyFiniteOrder (α := P)
  rw [mem_orderPolytope, monotone_iff_forall_covBy]
  refine ⟨fun h ↦ ⟨fun x _ ↦ (h.1 x).1, fun x _ ↦ (h.1 x).2, h.2⟩, fun ⟨h0, h1, h⟩ ↦ ⟨?_, h⟩⟩
  have hf : Monotone f := (monotone_iff_forall_covBy f).2 h
  intro x
  obtain ⟨a, hax, ha⟩ := exists_minimal_le_of_wellFoundedLT (fun _ ↦ True) x trivial
  obtain ⟨b, hxb, hb⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ ↦ True) x trivial
  exact ⟨(h0 a (minimal_true.1 ha)).trans (hf hax), (hf hxb).trans (h1 b (maximal_true.1 hb))⟩

/-- On a finite poset, the chain polytope is cut out by nonnegativity and the inequalities of the
maximal chains. -/
theorem mem_chainPolytope_iff_forall_isMaxChain {g : P → ℝ} :
    g ∈ chainPolytope P ↔
      (∀ x, 0 ≤ g x) ∧ ∀ s : Finset P, IsMaxChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ 1 := by
  rw [mem_chainPolytope]
  refine and_congr_right fun h0 ↦ ⟨fun h s hs ↦ h s hs.isChain, fun h s hs ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := hs.exists_maxChain
  lift t to Finset P using t.toFinite
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.coe_subset.1 hst) fun x _ _ ↦ h0 x).trans
    (h t ht)

/-! ### Polytopes cut out by finitely many rows -/

section Rows

omit [PartialOrder P]

variable {ι : Type*} [Finite ι] {S : Set (P → ℝ)}

omit [Finite P] in
/-- A point satisfying finitely many continuous inequalities strictly is interior. -/
private theorem interior_nonempty_of_rows (g : ι → ((P → ℝ) →ᴬ[ℝ] ℝ))
    (hS : S = {f | ∀ j, g j f ≤ 0}) {q : P → ℝ}
    (hq : ∀ j, g j q < 0) : (interior S).Nonempty := by
  refine ⟨q, mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [Filter.eventually_all.2 fun j ↦
    (g j).continuous.continuousAt.eventually_lt continuousAt_const (hq j)] with f hf
  exact hS ▸ fun j ↦ (hf j).le

private theorem affineSpan_eq_top_of_interior_nonempty (h : (interior S).Nonempty) :
    affineSpan ℝ S = ⊤ := by
  have := Fintype.ofFinite P
  exact affineSpan_eq_top_of_nonempty_interior (h.mono (interior_mono (subset_convexHull ℝ S)))

private theorem finrank_vectorSpan_of_interior_nonempty (h : (interior S).Nonempty) :
    finrank ℝ (vectorSpan ℝ S) = Nat.card P := by
  have := Fintype.ofFinite P
  rw [← direction_affineSpan, affineSpan_eq_top_of_interior_nonempty h,
    AffineSubspace.direction_top, finrank_top, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- The facets of a full-dimensional set cut out by finitely many irredundant rows are the active
faces of the rows, and different rows have different active faces. -/
private theorem facets_eq_range_of_rows (g : ι → ((P → ℝ) →ᴬ[ℝ] ℝ))
    (hS : S = {f | ∀ j, g j f ≤ 0})
    (hint : (interior S).Nonempty) (hw : ∀ j, ∃ f, 0 < g j f ∧ ∀ l ≠ j, g l f ≤ 0) :
    {F | IsExposed ℝ S F ∧ F.Nonempty ∧ finrank ℝ (vectorSpan ℝ F) + 1 = Nat.card P} =
        range (fun j ↦ {f ∈ S | g j f = 0}) ∧
      Function.Injective fun j ↦ {f ∈ S | g j f = 0} := by
  have hspan := affineSpan_eq_top_of_interior_nonempty hint
  have hS' : S = {f | f ∈ affineSpan ℝ S ∧ ∀ j, g j f ≤ 0} := by simpa [hspan] using hS
  have hw' (j : ι) : ∃ f ∈ affineSpan ℝ S, 0 < g j f ∧ ∀ l ≠ j, g l f ≤ 0 := by
    simpa [hspan] using hw j
  rw [← finrank_vectorSpan_of_interior_nonempty hint]
  exact ⟨setOf_isExposed_finrank_add_one_eq_range g hS' hw',
    injective_active_of_exterior_witness (fun j ↦ (g j).toAffineMap) hS' hw'⟩

end Rows

/-! ### The order polytope -/

/-- The inequalities of the order polytope: minimal elements, maximal elements, covering pairs. -/
private abbrev OrderRow (P : Type*) [PartialOrder P] : Type _ :=
  {x : P // IsMin x} ⊕ {x : P // IsMax x} ⊕ {p : P × P // p.1 ⋖ p.2}

/-- The affine function that is nonpositive exactly where an inequality of the order polytope
holds. -/
private noncomputable def orderRow : OrderRow P → ((P → ℝ) →ᴬ[ℝ] ℝ)
  | .inl x => (-ContinuousLinearMap.proj (R := ℝ) x.val).toContinuousAffineMap
  | .inr (.inl x) => (ContinuousLinearMap.proj (R := ℝ) x.val).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (P → ℝ) 1
  | .inr (.inr p) => (ContinuousLinearMap.proj (R := ℝ) p.val.1).toContinuousAffineMap -
      (ContinuousLinearMap.proj (R := ℝ) p.val.2).toContinuousAffineMap

omit [Finite P] in
private theorem orderRow_inl (x : {x : P // IsMin x}) (f : P → ℝ) :
    orderRow (.inl x) f = -f x := by simp [orderRow]

omit [Finite P] in
private theorem orderRow_inr_inl (x : {x : P // IsMax x}) (f : P → ℝ) :
    orderRow (.inr (.inl x)) f = f x - 1 := by simp [orderRow]

omit [Finite P] in
private theorem orderRow_inr_inr (p : {p : P × P // p.1 ⋖ p.2}) (f : P → ℝ) :
    orderRow (.inr (.inr p)) f = f p.val.1 - f p.val.2 := by simp [orderRow]

private theorem orderPolytope_eq_rows :
    orderPolytope P = {f | ∀ j : OrderRow P, orderRow j f ≤ 0} := by
  ext f
  simp [mem_orderPolytope_iff_forall_covBy, Sum.forall, orderRow_inl, orderRow_inr_inl,
    orderRow_inr_inr]

/-- The order polytope of a finite poset is a convex polyhedron. -/
theorem isConvexPolyhedron_orderPolytope : IsConvexPolyhedron (orderPolytope P) := by
  rw [orderPolytope_eq_rows]
  exact isConvexPolyhedron_setOf_forall orderRow

/-- The order polytope of a finite poset has nonempty interior. -/
theorem interior_orderPolytope_nonempty : (interior (orderPolytope P)).Nonempty := by
  -- The number of elements below `x`, scaled into `(0, 1)`, is strictly increasing in `x`.
  have hpos : (0 : ℝ) < Nat.card P + 1 := by positivity
  refine interior_nonempty_of_rows orderRow orderPolytope_eq_rows
    (q := fun x ↦ (Iic x).ncard / (Nat.card P + 1)) ?_
  rintro (x | x | p)
  · rw [orderRow_inl, neg_lt_zero]
    have : 0 < (Iic x.val).ncard := (ncard_pos (toFinite _)).2 nonempty_Iic
    positivity
  · rw [orderRow_inr_inl, sub_neg, div_lt_one hpos]
    exact_mod_cast Nat.lt_succ_of_le (ncard_le_card _)
  · rw [orderRow_inr_inr, sub_neg]
    gcongr
    exact ncard_lt_ncard (Iic_ssubset_Iic.2 p.property.lt) (toFinite _)

/-- The order polytope of a finite poset spans the whole space. -/
@[simp]
theorem affineSpan_orderPolytope : affineSpan ℝ (orderPolytope P) = ⊤ :=
  affineSpan_eq_top_of_interior_nonempty interior_orderPolytope_nonempty

/-- The dimension of the order polytope is the number of elements of the poset. -/
@[simp]
theorem finrank_vectorSpan_orderPolytope :
    finrank ℝ (vectorSpan ℝ (orderPolytope P)) = Nat.card P :=
  finrank_vectorSpan_of_interior_nonempty interior_orderPolytope_nonempty

omit [Finite P] in
/-- Every inequality of the order polytope is violated at a point satisfying the others. -/
private theorem exists_orderRow_pos (j : OrderRow P) :
    ∃ f, 0 < orderRow j f ∧ ∀ l ≠ j, orderRow l f ≤ 0 := by
  classical
  obtain x | x | ⟨⟨a, b⟩, hab⟩ := j
  · refine ⟨Pi.single x.val (-1), by simp [orderRow_inl], ?_⟩
    have hle (y : P) : (Pi.single x.val (-1) : P → ℝ) y ≤ 0 := by
      by_cases h : y = x.val <;> simp [h]
    rintro (y | y | p) hne
    · have hy : y.val ≠ x.val := fun h ↦ hne (congrArg _ (Subtype.ext h))
      simp [orderRow_inl, hy]
    · rw [orderRow_inr_inl]
      linarith [hle y]
    · have hp : p.val.2 ≠ x.val := fun h ↦ x.property.not_lt (h ▸ p.property.lt)
      rw [orderRow_inr_inr, Pi.single_eq_of_ne hp]
      linarith [hle p.val.1]
  · refine ⟨Pi.single x.val 2, by norm_num [orderRow_inr_inl], ?_⟩
    have hle (y : P) : 0 ≤ (Pi.single x.val 2 : P → ℝ) y := by
      by_cases h : y = x.val <;> simp [h]
    rintro (y | y | p) hne
    · rw [orderRow_inl]
      linarith [hle y]
    · have hy : y.val ≠ x.val := fun h ↦ hne (congrArg _ (congrArg _ (Subtype.ext h)))
      simp [orderRow_inr_inl, hy]
    · have hp : p.val.1 ≠ x.val := fun h ↦ x.property.not_lt (h ▸ p.property.lt)
      rw [orderRow_inr_inr, Pi.single_eq_of_ne hp]
      linarith [hle p.val.2]
  · -- The elements above `a` other than `b` fail to form an upper set only at the pair `(a, b)`.
    refine ⟨(Ici a \ {b}).indicator 1, by simp [orderRow_inr_inr, hab.lt.ne], ?_⟩
    rintro (y | y | ⟨⟨c, d⟩, hcd⟩) hne
    · by_cases hy : y.val ∈ Ici a \ {b} <;> simp [orderRow_inl, hy]
    · by_cases hy : y.val ∈ Ici a \ {b} <;> simp [orderRow_inr_inl, hy]
    · rw [orderRow_inr_inr]
      by_cases hc : c ∈ Ici a \ {b}
      · have hd : d ∈ Ici a \ {b} := by
          refine ⟨hc.1.trans hcd.le, fun hd ↦ hne ?_⟩
          obtain rfl : d = b := hd
          obtain rfl : a = c := hc.1.eq_of_not_lt fun h ↦ hab.2 h hcd.lt
          rfl
        simp [hc, hd]
      · by_cases hd : d ∈ Ici a \ {b} <;> simp [hc, hd]

private theorem facets_orderPolytope :
    {F | IsExposed ℝ (orderPolytope P) F ∧ F.Nonempty ∧
        finrank ℝ (vectorSpan ℝ F) + 1 = Nat.card P} =
        range (fun j : OrderRow P ↦ {f ∈ orderPolytope P | orderRow j f = 0}) ∧
      Function.Injective fun j : OrderRow P ↦ {f ∈ orderPolytope P | orderRow j f = 0} :=
  facets_eq_range_of_rows orderRow orderPolytope_eq_rows interior_orderPolytope_nonempty
    exists_orderRow_pos

/-- **Facets of the order polytope.** The facets of the order polytope of a finite poset `P`, its
nonempty exposed faces of dimension one less than the number of elements of `P`, are the faces
`f x = 0` for `x` minimal, `f x = 1` for `x` maximal, and `f x = f y` for `y` covering `x`. -/
theorem isExposed_finrank_add_one_orderPolytope_iff {F : Set (P → ℝ)} :
    (IsExposed ℝ (orderPolytope P) F ∧ F.Nonempty ∧
        finrank ℝ (vectorSpan ℝ F) + 1 = Nat.card P) ↔
      (∃ x, IsMin x ∧ F = {f ∈ orderPolytope P | f x = 0}) ∨
      (∃ x, IsMax x ∧ F = {f ∈ orderPolytope P | f x = 1}) ∨
      ∃ x y, x ⋖ y ∧ F = {f ∈ orderPolytope P | f x = f y} := by
  refine (Set.ext_iff.1 facets_orderPolytope.1 F).trans ?_
  simp [Sum.exists, orderRow_inl, orderRow_inr_inl, orderRow_inr_inr, sub_eq_zero,
    eq_comm (b := F)]

/-- The number of facets of the order polytope of a finite poset is the number of minimal
elements, plus the number of maximal elements, plus the number of covering pairs. -/
theorem ncard_facets_orderPolytope :
    {F | IsExposed ℝ (orderPolytope P) F ∧ F.Nonempty ∧
        finrank ℝ (vectorSpan ℝ F) + 1 = Nat.card P}.ncard =
      {x : P | IsMin x}.ncard + {x : P | IsMax x}.ncard + {p : P × P | p.1 ⋖ p.2}.ncard := by
  rw [facets_orderPolytope.1, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective facets_orderPolytope.2, Nat.card_sum, Nat.card_sum, add_assoc]
  simp only [← Nat.card_coe_set_eq, coe_ofPred]

/-! ### The chain polytope -/

/-- The inequalities of the chain polytope: elements and maximal chains. -/
private abbrev ChainRow (P : Type*) [PartialOrder P] : Type _ :=
  P ⊕ {s : Finset P // IsMaxChain (· ≤ ·) (s : Set P)}

/-- The affine function that is nonpositive exactly where an inequality of the chain polytope
holds. -/
private noncomputable def chainRow : ChainRow P → ((P → ℝ) →ᴬ[ℝ] ℝ)
  | .inl x => (-ContinuousLinearMap.proj (R := ℝ) x).toContinuousAffineMap
  | .inr s => (∑ x ∈ s.val, ContinuousLinearMap.proj (R := ℝ) x).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (P → ℝ) 1

omit [Finite P] in
private theorem chainRow_inl (x : P) (g : P → ℝ) : chainRow (.inl x) g = -g x := by
  simp [chainRow]

omit [Finite P] in
private theorem chainRow_inr (s : {s : Finset P // IsMaxChain (· ≤ ·) (s : Set P)}) (g : P → ℝ) :
    chainRow (.inr s) g = ∑ x ∈ s.val, g x - 1 := by simp [chainRow]

private theorem chainPolytope_eq_rows :
    chainPolytope P = {g | ∀ j : ChainRow P, chainRow j g ≤ 0} := by
  ext g
  simp [mem_chainPolytope_iff_forall_isMaxChain, Sum.forall, chainRow_inl, chainRow_inr]

/-- The chain polytope of a finite poset is a convex polyhedron. -/
theorem isConvexPolyhedron_chainPolytope : IsConvexPolyhedron (chainPolytope P) := by
  rw [chainPolytope_eq_rows]
  exact isConvexPolyhedron_setOf_forall chainRow

/-- The chain polytope of a finite poset has nonempty interior. -/
theorem interior_chainPolytope_nonempty : (interior (chainPolytope P)).Nonempty := by
  have hpos : (0 : ℝ) < Nat.card P + 1 := by positivity
  refine interior_nonempty_of_rows chainRow chainPolytope_eq_rows
    (q := fun _ ↦ 1 / (Nat.card P + 1)) ?_
  rintro (x | s)
  · rw [chainRow_inl, neg_lt_zero]
    positivity
  · have hcard : s.val.card ≤ Nat.card P := by simpa using ncard_le_card (s.val : Set P)
    rw [chainRow_inr, Finset.sum_const, nsmul_eq_mul, sub_neg, mul_one_div, div_lt_one hpos]
    exact_mod_cast Nat.lt_succ_of_le hcard

/-- The chain polytope of a finite poset spans the whole space. -/
@[simp]
theorem affineSpan_chainPolytope : affineSpan ℝ (chainPolytope P) = ⊤ :=
  affineSpan_eq_top_of_interior_nonempty interior_chainPolytope_nonempty

/-- The dimension of the chain polytope is the number of elements of the poset. -/
@[simp]
theorem finrank_vectorSpan_chainPolytope :
    finrank ℝ (vectorSpan ℝ (chainPolytope P)) = Nat.card P :=
  finrank_vectorSpan_of_interior_nonempty interior_chainPolytope_nonempty

omit [Finite P] in
/-- Every inequality of the chain polytope is violated at a point satisfying the others. -/
private theorem exists_chainRow_pos [Nonempty P] (j : ChainRow P) :
    ∃ g, 0 < chainRow j g ∧ ∀ l ≠ j, chainRow l g ≤ 0 := by
  classical
  obtain x | ⟨s, hs⟩ := j
  · refine ⟨Pi.single x (-1), by simp [chainRow_inl], ?_⟩
    have hle (y : P) : (Pi.single x (-1) : P → ℝ) y ≤ 0 := by
      by_cases h : y = x <;> simp [h]
    rintro (y | t) hne
    · have hy : y ≠ x := fun h ↦ hne (congrArg _ h)
      simp [chainRow_inl, hy]
    · rw [chainRow_inr]
      linarith [Finset.sum_nonpos fun y (_ : y ∈ t.val) ↦ hle y]
  · -- The value `c` on `s` is chosen with `(#s - 1) * c ≤ 1 < #s * c`.
    have hcard : (1 : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.coe_nonempty.1 (hs.nonempty_iff.1 ‹_›))
    have hpos : (0 : ℝ) < 2 * s.card - 1 := by linarith
    refine ⟨fun x ↦ if x ∈ s then 2 / (2 * s.card - 1) else 0, ?_, ?_⟩
    · rw [chainRow_inr, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
        sub_pos, mul_div_assoc', one_lt_div hpos]
      linarith
    rintro (y | ⟨t, ht⟩) hne
    · rw [chainRow_inl, neg_nonpos]
      split_ifs <;> positivity
    · have hlt : (t ∩ s).card < s.card := by
        refine Finset.card_lt_card (Finset.inter_subset_right.ssubset_of_ne fun h ↦ hne ?_)
        have hst : s ⊆ t := Finset.inter_eq_right.1 h
        obtain rfl : s = t := Finset.coe_injective (hs.2 ht.1 (Finset.coe_subset.2 hst))
        rfl
      have hle : ((t ∩ s).card : ℝ) + 1 ≤ s.card := by exact_mod_cast hlt
      rw [chainRow_inr, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, sub_nonpos,
        mul_div_assoc', div_le_one hpos]
      linarith

private theorem facets_chainPolytope [Nonempty P] :
    {F | IsExposed ℝ (chainPolytope P) F ∧ F.Nonempty ∧
        finrank ℝ (vectorSpan ℝ F) + 1 = Nat.card P} =
        range (fun j : ChainRow P ↦ {g ∈ chainPolytope P | chainRow j g = 0}) ∧
      Function.Injective fun j : ChainRow P ↦ {g ∈ chainPolytope P | chainRow j g = 0} :=
  facets_eq_range_of_rows chainRow chainPolytope_eq_rows interior_chainPolytope_nonempty
    exists_chainRow_pos

/-- **Facets of the chain polytope.** The facets of the chain polytope of a nonempty finite poset
`P`, its nonempty exposed faces of dimension one less than the number of elements of `P`, are the
faces `g x = 0` for `x` in `P`, and `∑ x ∈ s, g x = 1` for `s` a maximal chain. -/
theorem isExposed_finrank_add_one_chainPolytope_iff [Nonempty P] {F : Set (P → ℝ)} :
    (IsExposed ℝ (chainPolytope P) F ∧ F.Nonempty ∧
        finrank ℝ (vectorSpan ℝ F) + 1 = Nat.card P) ↔
      (∃ x, F = {g ∈ chainPolytope P | g x = 0}) ∨
      ∃ s : Finset P, IsMaxChain (· ≤ ·) (s : Set P) ∧
        F = {g ∈ chainPolytope P | ∑ x ∈ s, g x = 1} := by
  refine (Set.ext_iff.1 facets_chainPolytope.1 F).trans ?_
  simp [Sum.exists, chainRow_inl, chainRow_inr, sub_eq_zero, eq_comm (b := F)]

/-- The number of facets of the chain polytope of a nonempty finite poset is the number of
elements plus the number of maximal chains. -/
theorem ncard_facets_chainPolytope [Nonempty P] :
    {F | IsExposed ℝ (chainPolytope P) F ∧ F.Nonempty ∧
        finrank ℝ (vectorSpan ℝ F) + 1 = Nat.card P}.ncard =
      Nat.card P + {s : Finset P | IsMaxChain (· ≤ ·) (s : Set P)}.ncard := by
  rw [facets_chainPolytope.1, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective facets_chainPolytope.2, Nat.card_sum]
  simp only [← Nat.card_coe_set_eq, coe_ofPred]

end TauCeti
