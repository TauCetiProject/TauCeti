/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
import TauCeti.Algebra.Order.Field.Basic

/-!
# Uniform progress under correspondences

A correspondence can have many outputs at a point. To move a whole region into a smaller
one by iteration, every branch must reach the desired threshold in uniformly bounded time.
This is the dynamical argument of Bijakowski, Pilloni and Stroh, *Classicité de formes
modulaires surconvergentes*, Proposition 3.2.1 and Corollary 3.2.2.

We act on sets by `SetRel.image`, reading words from left to right. For a nondecreasing
coordinate, a lower bound on its gain under one letter gives a bound in terms of the
number of occurrences of that letter, even with other letters interspersed. For a span
of maps, encoded by the pair of projections `p`, the relation is `Set.range p`. Compactness
and lower semicontinuity are required only on the parameter space over the closed band.
In particular the space of points itself needs no topology.

`TauCeti.eventually_iterate_image_subset_of_eq_imp_intCast` applies this to coordinates that can
stay fixed under their own correspondence only at integral values. It gives a common
iteration bound for all ordered products, including individual correspondences.
`TauCeti.exists_foldl_image_subset_of_isCompact` gives a single word moving a whole box
into the target box under strict gain on each closed band, even when each step can
increase several coordinates. `TauCeti.exists_foldl_image_subset_of_eq_imp_intCast`
specializes this to bands between consecutive integers.
-/

public section

open Set Filter

variable {ι X A : Type*}

namespace SetRel

/-- Every endpoint of a repeated word comes from some starting point. Any relation
preserved in the second argument by each step holds between the two points if it
holds on the diagonal of the starting set. -/
theorem exists_mem_of_mem_iterate_foldl_image (R : ι → SetRel X X) (w : List ι)
    {s : Set X} {P : X → X → Prop} (h : ∀ x ∈ s, P x x)
    (hstep : ∀ i ∈ w, ∀ ⦃x u v⦄, x ∈ s → P x u → u ~[R i] v → P x v)
    {n : ℕ} {y : X} (hy : y ∈ (fun t ↦ w.foldl (fun r i ↦ (R i).image r) t)^[n] s) :
    ∃ x ∈ s, P x y := by
  let T := {t : Set X | ∀ z ∈ t, ∃ x ∈ s, P x z}
  have hT : MapsTo (fun t ↦ w.foldl (fun r i ↦ (R i).image r) t) T T := by
    intro t ht
    apply List.foldlRecOn (motive := fun r ↦ r ∈ T) _ _ ht
    rintro r hr i hi z ⟨u, hu, huz⟩
    obtain ⟨x, hx, hxu⟩ := hr u hu
    exact ⟨x, hx, hstep i hi hx hxu huz⟩
  exact hT.iterate n (fun x hx ↦ ⟨x, hx, h x hx⟩) y hy

section OrderedMonoid

variable [AddCommMonoid A] [Preorder A] [IsOrderedAddMonoid A]

/-- Suppose every step of the word preserves or increases `d`, and the letter `i` gains
at least `ε` in `[a,b)`. Starting at or above `a`, any endpoint strictly below `b`
lies at or above `a + w.count i • ε`. -/
theorem add_count_nsmul_le_of_mem_foldl_image [DecidableEq ι]
    (R : ι → SetRel X X) (w : List ι) (i : ι) {d : X → A} {a b ε : A}
    (hmono : ∀ j ∈ w, ∀ ⦃x y⦄, x ~[R j] y → d x ≤ d y)
    (hgain : ∀ ⦃x y⦄, x ~[R i] y → d x ∈ Ico a b → d x + ε ≤ d y)
    {s : Set X} (hs : ∀ x ∈ s, a ≤ d x) {y : X}
    (hy : y ∈ w.foldl (fun t j ↦ (R j).image t) s) (hb : d y < b) :
    a + w.count i • ε ≤ d y := by
  suffices a ≤ d y ∧ a + w.count i • ε ≤ d y from this.2
  induction w using List.reverseRecOn generalizing y with
  | nil =>
    simp only [List.foldl_nil] at hy
    simpa using hs y hy
  | append_singleton w j ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_image] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hle := hmono j (by simp) hzy
    have hzb := hle.trans_lt hb
    obtain ⟨ha, hz'⟩ := ih (fun k hk ↦ hmono k (by simp [hk])) hz hzb
    refine ⟨ha.trans hle, ?_⟩
    rw [List.count_append]
    by_cases hji : j = i
    · subst j
      simp only [List.count_cons_self, List.count_nil, zero_add, succ_nsmul, ← add_assoc]
      exact (add_le_add_left hz' ε).trans (hgain hzy ⟨ha, hzb⟩)
    · simpa only [List.count_cons_of_ne hji, List.count_nil, add_zero] using hz'.trans hle

end OrderedMonoid

end SetRel

namespace TauCeti

open scoped SetRel

variable {E : ι → Type*} [∀ i, TopologicalSpace (E i)]

section OrderedGroup

variable [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] [Archimedean A]

/-- Suppose every correspondence in the family weakly increases `d`, which takes values
in an Archimedean linearly ordered additive group. If the gain in `d` under `i` is positive
and lower semicontinuous on the compact space of `i`-steps starting at points `x` with
`d x ∈ [a, b]`, sufficiently many occurrences of `i` move the entire region `d ≥ a` into
`d ≥ b`. The bound is independent of the choice and order of intervening steps. -/
theorem exists_le_count_imp_le_of_isCompact [DecidableEq ι]
    (p : ∀ i, E i → X × X) (i : ι) {d : X → A} {a b : A}
    (hmono : ∀ j e, d (p j e).1 ≤ d (p j e).2)
    (hcompact : IsCompact {e | d (p i e).1 ∈ Icc a b})
    (hlsc : LowerSemicontinuousOn (fun e ↦ d (p i e).2 - d (p i e).1)
      {e | d (p i e).1 ∈ Icc a b})
    (hstrict : ∀ e, d (p i e).1 ∈ Icc a b → d (p i e).1 < d (p i e).2) :
    ∃ N : ℕ, ∀ w : List ι, N ≤ w.count i → ∀ s : Set X, (∀ x ∈ s, a ≤ d x) →
      ∀ y ∈ w.foldl (fun t j ↦ SetRel.image (Set.range (p j)) t) s, b ≤ d y := by
  obtain ⟨ε, hε, hgain, N, hN⟩ : ∃ ε : A, 0 ≤ ε ∧
      (∀ e, d (p i e).1 ∈ Icc a b → ε ≤ d (p i e).2 - d (p i e).1) ∧
      ∃ N : ℕ, b - a ≤ N • ε := by
    rcases (Set.eq_empty_or_nonempty {e | d (p i e).1 ∈ Icc a b}) with h | h
    · refine ⟨max 0 (b - a), le_max_left .., ?_, 1, by simp⟩
      exact fun e he ↦ (Set.notMem_empty e (h ▸ he)).elim
    obtain ⟨e, he, hmin⟩ := hlsc.exists_isMinOn h hcompact
    have hpos := sub_pos.mpr (hstrict e he)
    exact ⟨_, hpos.le, fun _ hf ↦ hmin hf, Archimedean.arch _ hpos⟩
  refine ⟨N, fun w hw s hs y hy ↦ ?_⟩
  have hm : ∀ j, ∀ ⦃u v⦄, u ~[Set.range (p j)] v → d u ≤ d v := by
    rintro j u v ⟨e, he⟩
    simpa only [he] using hmono j e
  have hg : ∀ ⦃u v⦄, u ~[Set.range (p i)] v → d u ∈ Ico a b → d u + ε ≤ d v := by
    rintro u v ⟨e, he⟩ hu
    have h := hgain e (by simpa only [he] using Ico_subset_Icc_self hu)
    simpa only [he, le_sub_iff_add_le'] using h
  by_contra! hb
  have h := SetRel.add_count_nsmul_le_of_mem_foldl_image _ w i (fun j _ ↦ hm j) hg hs hy hb
  exact hb.not_ge <| (sub_le_iff_le_add'.mp hN).trans <|
    (add_le_add_right (nsmul_le_nsmul_left hε hw) a).trans h

/-- Suppose every correspondence in a finite family weakly increases every coordinate,
with values in an Archimedean linearly ordered additive group. For each `i`, assume the
space of `i`-steps starting at points `x` with `d i x ∈ [a i, b i]` is compact and the
gain in `d i` is positive and lower semicontinuous on it.

Then a single iteration bound works for all words `w`. If `d i ≥ a i` on the starting set
for every `i` in `w`, then after at least that many repetitions of `w`, every endpoint
satisfies `d i ≥ b i` for every `i` in `w`. The correspondences need not commute. -/
theorem eventually_iterate_image_subset_of_isCompact [Finite ι]
    (p : ∀ i, E i → X × X) (d : ι → X → A) (a b : ι → A)
    (hmono : ∀ i j e, d i (p j e).1 ≤ d i (p j e).2)
    (hcompact : ∀ i, IsCompact {e | d i (p i e).1 ∈ Icc (a i) (b i)})
    (hlsc : ∀ i, LowerSemicontinuousOn (fun e ↦ d i (p i e).2 - d i (p i e).1)
      {e | d i (p i e).1 ∈ Icc (a i) (b i)})
    (hstrict : ∀ i e, d i (p i e).1 ∈ Icc (a i) (b i) → d i (p i e).1 < d i (p i e).2) :
    ∀ᶠ n : ℕ in atTop, ∀ w : List ι, ∀ s : Set X,
      (∀ i ∈ w, ∀ x ∈ s, a i ≤ d i x) →
      (fun t ↦ w.foldl (fun r j ↦ SetRel.image (Set.range (p j)) r) t)^[n] s ⊆
        {y | ∀ i ∈ w, b i ≤ d i y} := by
  classical
  choose N hN using fun i ↦ exists_le_count_imp_le_of_isCompact p i (hmono i)
    (hcompact i) (hlsc i) (hstrict i)
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_ge_atTop (N i))] with n hn
  intro w s hs y hy i hi
  refine hN i (List.replicate n w).flatten ?_ s (hs i hi) y ?_
  · rw [List.count_flatten, List.map_replicate, List.sum_replicate_nat]
    exact (hn i).trans (Nat.le_mul_of_pos_right n (List.count_pos_iff.mpr hi))
  · have hw : List.replicate n w = (List.replicate n ()).map (fun _ ↦ w) := by simp
    -- Present the repetitions as a constant fold to use List.foldl_const.
    rw [List.foldl_flatten, hw, List.foldl_map, List.foldl_const, List.length_replicate]
    exact hy

/-- A single word carries the box with lower bounds `a i` into the box with lower
bounds `b i`. Every step weakly increases every coordinate. On the compact space of
`i`-steps starting with `d i` in `[a i, b i]`, the gain in `d i` is positive and
lower semicontinuous. -/
theorem exists_foldl_image_subset_of_isCompact [Finite ι]
    (p : ∀ i, E i → X × X) (d : ι → X → A) (a b : ι → A)
    (hmono : ∀ i j e, d i (p j e).1 ≤ d i (p j e).2)
    (hcompact : ∀ i, IsCompact {e | d i (p i e).1 ∈ Icc (a i) (b i)})
    (hlsc : ∀ i, LowerSemicontinuousOn (fun e ↦ d i (p i e).2 - d i (p i e).1)
      {e | d i (p i e).1 ∈ Icc (a i) (b i)})
    (hstrict : ∀ i e, d i (p i e).1 ∈ Icc (a i) (b i) → d i (p i e).1 < d i (p i e).2) :
    ∃ w : List ι, w.foldl (fun c i ↦ SetRel.image (range (p i)) c)
      {x | ∀ i, a i ≤ d i x} ⊆ {y | ∀ i, b i ≤ d i y} := by
  classical
  let := Fintype.ofFinite ι
  let w := (Finset.univ : Finset ι).toList
  have hw (i : ι) : i ∈ w := by simp [w]
  obtain ⟨n, hn⟩ := (eventually_iterate_image_subset_of_isCompact p d a b
    hmono hcompact hlsc hstrict).exists
  refine ⟨(List.range n).flatMap (fun _ ↦ w), ?_⟩
  rw [List.foldl_flatMap, List.foldl_const, List.length_range]
  intro y hy i
  exact hn w {x | ∀ j, a j ≤ d j x} (fun j _ x hx ↦ hx j) hy i (hw i)

end OrderedGroup

/-- A nondecreasing step that can fix only integral values strictly increases a
coordinate lying between consecutive integers. -/
theorem lt_of_eq_imp_intCast_of_mem_Ioo [AddCommGroupWithOne A] [PartialOrder A]
    [AddLeftMono A] {x y : A} {m : ℤ} (h : x ≤ y) (hrigid : x = y → ∃ k : ℤ, x = k)
    (hx : x ∈ Ioo ((m : A) - 1) m) : x < y := by
  refine h.lt_of_ne fun heq ↦ ?_
  obtain ⟨k, hk⟩ := hrigid heq
  have hgap : (m : A) - x ∈ Ioo 0 1 :=
    ⟨sub_pos.mpr hx.2, sub_lt_comm.mp hx.1⟩
  have h01 := hgap.1.trans hgap.2
  let : ZeroLEOneClass A := ⟨h01.le⟩
  let : NeZero (1 : A) := ⟨h01.ne'⟩
  exact ne_intCast_of_mem_Ioo_zero_one hgap (m - k) (by rw [hk, Int.cast_sub])

/-- Uniform progress between consecutive integral walls. Let the coordinates take values
in an Archimedean linearly ordered additive group with one. Suppose each correspondence
`i` in a finite family weakly increases `d i`, with equality possible only at integers,
and preserves all other coordinates. Since `ν i < 1` and `0 < η i`, the closed band
`[m i - ν i, m i - η i]` misses the walls. For each `i`, assume the space of `i`-steps
starting with `d i` in this band is compact and the gain in `d i` is lower semicontinuous
on it.

These hypotheses give a common iteration bound for all words. If each active coordinate
starts at or above `m i - ν i`, then after at least that many repetitions of the word
every endpoint satisfies `d i ≥ m i - η i` for each active index `i`. Its inactive
coordinates agree jointly with those of a single starting point.

Take a singleton word to move one coordinate, or a list containing every index to
move all coordinates. For a bounded box, supply global upper bounds on the coordinates
separately. -/
theorem eventually_iterate_image_subset_of_eq_imp_intCast [Finite ι]
    [AddCommGroupWithOne A] [LinearOrder A] [IsOrderedAddMonoid A] [Archimedean A]
    (p : ∀ i, E i → X × X) (d : ι → X → A) (m : ι → ℤ) (ν η : ι → A)
    (hν : ∀ i, ν i < 1) (hη : ∀ i, 0 < η i)
    (hmono : ∀ i e, d i (p i e).1 ≤ d i (p i e).2)
    (hrigid : ∀ i e, d i (p i e).1 = d i (p i e).2 → ∃ k : ℤ, d i (p i e).1 = k)
    (hfixed : ∀ i j, i ≠ j → ∀ e, d i (p j e).2 = d i (p j e).1)
    (hcompact : ∀ i, IsCompact {e | d i (p i e).1 ∈ Icc (m i - ν i) (m i - η i)})
    (hlsc : ∀ i, LowerSemicontinuousOn (fun e ↦ d i (p i e).2 - d i (p i e).1)
      {e | d i (p i e).1 ∈ Icc (m i - ν i) (m i - η i)}) :
    ∀ᶠ n : ℕ in atTop, ∀ w : List ι, ∀ s : Set X,
      (∀ i ∈ w, ∀ x ∈ s, m i - ν i ≤ d i x) →
      (fun t ↦ w.foldl (fun r j ↦ SetRel.image (Set.range (p j)) r) t)^[n] s ⊆
        {y | (∀ i ∈ w, m i - η i ≤ d i y) ∧ ∃ x ∈ s, ∀ i ∉ w, d i y = d i x} := by
  have hm : ∀ i j e, d i (p j e).1 ≤ d i (p j e).2 := by
    intro i j e
    rcases eq_or_ne i j with rfl | h
    · exact hmono i e
    · exact (hfixed i j h e).ge
  have hstrict : ∀ i e, d i (p i e).1 ∈ Icc (m i - ν i) (m i - η i) →
      d i (p i e).1 < d i (p i e).2 := by
    intro i e he
    exact lt_of_eq_imp_intCast_of_mem_Ioo (hmono i e) (hrigid i e)
      (Icc_subset_Ioo (sub_lt_sub_left (hν i) _) (sub_lt_self _ (hη i)) he)
  filter_upwards [eventually_iterate_image_subset_of_isCompact p d _ _ hm hcompact hlsc hstrict]
    with n hn
  intro w s hs y hy
  refine ⟨hn w s hs hy, SetRel.exists_mem_of_mem_iterate_foldl_image _ w
    (P := fun x z ↦ ∀ i ∉ w, d i z = d i x) (by simp) ?_ hy⟩
  rintro j hj x u v _ hxu ⟨e, he⟩ i hi
  have h := hfixed i j (fun hij ↦ hi (hij ▸ hj)) e
  rw [he] at h
  exact h.trans (hxu i hi)

/-- A single word carries an entire box with lower bounds `a i` strictly above the
walls `m i - 1` into the box with lower bounds `m i - η i`. Each correspondence may
increase any coordinate, with equality in its own coordinate only at integers. -/
theorem exists_foldl_image_subset_of_eq_imp_intCast [Finite ι]
    [AddCommGroupWithOne A] [LinearOrder A] [IsOrderedAddMonoid A] [Archimedean A]
    (p : ∀ i, E i → X × X) (d : ι → X → A) (m : ι → ℤ) (η : ι → A)
    (hη : ∀ i, 0 < η i) (hmono : ∀ i j e, d i (p j e).1 ≤ d i (p j e).2)
    (hrigid : ∀ i e, d i (p i e).1 = d i (p i e).2 → ∃ k : ℤ, d i (p i e).1 = k)
    (a : ι → A)
    (ha : ∀ i, (m i : A) - 1 < a i)
    (hcompact : ∀ i, IsCompact {e | d i (p i e).1 ∈ Icc (a i) (m i - η i)})
    (hlsc : ∀ i, LowerSemicontinuousOn (fun e ↦ d i (p i e).2 - d i (p i e).1)
      {e | d i (p i e).1 ∈ Icc (a i) (m i - η i)}) :
    ∃ w : List ι, w.foldl (fun b i ↦ SetRel.image (range (p i)) b)
      {x | ∀ i, a i ≤ d i x} ⊆ {y | ∀ i, (m i : A) - η i ≤ d i y} := by
  refine exists_foldl_image_subset_of_isCompact p d a (fun i ↦ m i - η i) hmono hcompact hlsc ?_
  intro i e he
  exact lt_of_eq_imp_intCast_of_mem_Ioo (hmono i i e) (hrigid i e)
    (Icc_subset_Ioo (ha i) (sub_lt_self _ (hη i)) he)

end TauCeti
