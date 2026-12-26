/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Computability.AlgebraicCircuit.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Homogenization of algebraic circuits

Over a commutative semiring, one circuit can compute all the homogeneous components of
a polynomial through a prescribed degree `d`, with a homogeneous polynomial at every gate.
If the original circuit has `s` gates, `TauCeti.Computes.exists_homogeneous_circuit` gives
a circuit with exactly `s * (d + 1) ^ 2 + 1` gates. The cutoff can be smaller than the
degree of the polynomial.

## Gate count

The surveys below give an asymptotic size bound. To count all gates, including inputs, we reserve
`2 * e + 1` gates for degree `e` at each step of a straight-line program.
At a product, `MvPolynomial.homogeneousComponent_mul` gives a sum of `e + 1` products, all
homogeneous of degree `e`. Starting with the first product leaves just `e` additions,
with homogeneous partial sums throughout. At an input or an addition we fill unused
positions with zeros.

Summing the odd gate counts for degrees below `n` gives `n ^ 2` gates per step.
At cutoff zero each step uses just one gate for the constant coefficient.
At cutoff three a multiplication uses one, three, five and seven gates in the four degrees,
for a total of sixteen. Our construction starts with one extra gate for zero.

## Sharing subcomputations

Using separate circuits for the two arguments of a gate could duplicate their common
subcomputations. We use `TauCeti.computes_iff_exists_seq` to process the original gates
in order. After each step, a single circuit has the required components of *all* values
seen so far. A later step can reuse a component, even twice at the same gate. This also
allows the output of the original circuit to be at any position.

## References

* R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*,
  version 9.0.3, Lemma 5.2, p. 40.
* A. Shpilka and A. Yehudayoff, *Arithmetic circuits: a survey of recent results and
  open questions*, Theorem 2.2, p. 13 (authors' version).
-/

open MvPolynomial

namespace TauCeti

variable {V R : Type*} [CommSemiring R]

/-! ## Keeping earlier values available

We record a set of required polynomials without prescribing their gate numbers.
Different requirements can be met by the same gate, for example when several components vanish.
-/

/-- Some circuit of size `s` has homogeneous values at every gate and computes all of `S`. -/
private def HasHomogeneousCircuit (S : Set (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ c : Circuit V R s, (∀ k, ∃ j, (c.val k).IsHomogeneous j) ∧ S ⊆ Set.range c.val

namespace HasHomogeneousCircuit

variable {S T : Set (MvPolynomial V R)} {s : ℕ} {p a b : MvPolynomial V R}

/-- We can stop tracking a temporary value without removing its gate. -/
private theorem of_subset (h : HasHomogeneousCircuit S s) (hT : T ⊆ S) :
    HasHomogeneousCircuit T s := by
  obtain ⟨c, hc, hS⟩ := h
  exact ⟨c, hc, hT.trans hS⟩

/-- Append a gate whose value is homogeneous and can be obtained in one step from `S`. -/
private theorem insert_gate (h : HasHomogeneousCircuit S s)
    (hp : ∃ j, p.IsHomogeneous j)
    (hg : ∀ l : Fin s → MvPolynomial V R, S ⊆ Set.range l → ∃ g : Gate V R s, g.eval l = p) :
    HasHomogeneousCircuit (insert p S) (s + 1) := by
  obtain ⟨c, hc, hS⟩ := h
  obtain ⟨g, heval⟩ := hg c.val hS
  have hlast := (c.val_snoc_last g).trans heval
  refine ⟨c.snoc g, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ', Circuit.val_snoc_castSucc, hlast]
    exact ⟨hc, hp⟩
  · exact Set.insert_subset_iff.mpr
      ⟨⟨Fin.last s, hlast⟩, hS.trans (c.range_val_subset_range_val_snoc g)⟩

/-- A zero gate can serve as a vanishing component or as padding. -/
private theorem insert_zero (h : HasHomogeneousCircuit S s) :
    HasHomogeneousCircuit (insert 0 S) (s + 1) :=
  h.insert_gate ⟨0, isHomogeneous_zero V R 0⟩ fun _ _ ↦ ⟨.const 0, by simp⟩

/-- Any number of unused positions can be filled with homogeneous values. -/
private theorem pad (h : HasHomogeneousCircuit S s) (n : ℕ) :
    HasHomogeneousCircuit S (s + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    -- Ordinary circuit padding specifies only the old values. Here we need control
    -- of every new value as well.
    exact ih.insert_zero.of_subset (Set.subset_insert _ _)

/-- If the result is homogeneous, we can add or multiply any two values in `S`,
including the same value twice. -/
private theorem insert_binary (h : HasHomogeneousCircuit S s)
    (ha : a ∈ S) (hb : b ∈ S) (hp : ∃ j, p.IsHomogeneous j)
    (hop : p = a + b ∨ p = a * b) :
    HasHomogeneousCircuit (insert p S) (s + 1) := by
  apply h.insert_gate hp
  intro l hl
  obtain ⟨i, hi⟩ := hl ha
  obtain ⟨j, hj⟩ := hl hb
  rcases hop with rfl | rfl
  · exact ⟨.add i j, by rw [Gate.eval_add, hi, hj]⟩
  · exact ⟨.mul i j, by rw [Gate.eval_mul, hi, hj]⟩

/-! ## Product gates

For a fixed output degree, the factors in the convolution are already available.
We need to retain only one more value between terms, the running sum.
-/

/-- If the partial sum `p` and the product `a * b` are homogeneous of the same degree,
we can replace `p` by `p + a * b` while retaining both factors in `S`. -/
private theorem insert_add_mul (h : HasHomogeneousCircuit (insert p S) s)
    (ha : a ∈ S) (hb : b ∈ S) {e : ℕ}
    (hp : p.IsHomogeneous e) (hab : (a * b).IsHomogeneous e) :
    HasHomogeneousCircuit (insert (p + a * b) S) (s + 2) := by
  have hprod := h.insert_binary
    (Set.mem_insert_of_mem p ha) (Set.mem_insert_of_mem p hb) ⟨e, hab⟩ (.inr rfl)
  have hsum := hprod.insert_binary
    (Set.mem_insert_of_mem (a * b) (Set.mem_insert p S))
    (Set.mem_insert (a * b) _) ⟨e, hp.add hab⟩ (.inl rfl)
  -- Neither the old partial sum nor the individual product is needed again.
  exact hsum.of_subset (Set.insert_subset_insert
    ((Set.subset_insert p S).trans (Set.subset_insert (a * b) _)))

/-- If the factors lie in `S` and all `n + 1` products are homogeneous of degree `e`,
we can compute their sum with `2 * n + 1` additional gates. -/
private theorem insert_sum_mul (h : HasHomogeneousCircuit S s)
    (a b : ℕ → MvPolynomial V R) {n e : ℕ}
    (ha : ∀ i ≤ n, a i ∈ S) (hb : ∀ i ≤ n, b i ∈ S)
    (hdeg : ∀ i ≤ n, (a i * b i).IsHomogeneous e) :
    HasHomogeneousCircuit (insert (∑ i ∈ Finset.range (n + 1), a i * b i) S)
      (s + 2 * n + 1) := by
  induction n with
  | zero =>
    -- Start with a product alone to avoid an addition to zero.
    simpa using h.insert_binary (ha 0 le_rfl) (hb 0 le_rfl) ⟨e, hdeg 0 le_rfl⟩ (.inr rfl)
  | succ n ih =>
    have hsum := ih
      (fun i hi ↦ ha i (Nat.le_succ_of_le hi))
      (fun i hi ↦ hb i (Nat.le_succ_of_le hi))
      (fun i hi ↦ hdeg i (Nat.le_succ_of_le hi))
    have hpartial : (∑ i ∈ Finset.range (n + 1), a i * b i).IsHomogeneous e :=
      IsHomogeneous.sum _ _ _ fun i hi ↦ hdeg i (Finset.mem_range.mp hi).le
    have hsize : s + 2 * (n + 1) + 1 = s + 2 * n + 1 + 2 := by ring
    rw [Finset.sum_range_succ, hsize]
    exact hsum.insert_add_mul (ha _ le_rfl) (hb _ le_rfl) hpartial (hdeg _ le_rfl)

/-- All the terms in the degree-`e` convolution use components of degrees at most `e`. -/
private theorem insert_component_mul (h : HasHomogeneousCircuit S s) {e : ℕ}
    (ha : ∀ i ≤ e, homogeneousComponent i a ∈ S)
    (hb : ∀ i ≤ e, homogeneousComponent i b ∈ S) :
    HasHomogeneousCircuit (insert (homogeneousComponent e (a * b)) S) (s + 2 * e + 1) := by
  rw [homogeneousComponent_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine h.insert_sum_mul (e := e)
    (fun i ↦ homogeneousComponent i a)
    (fun i ↦ homogeneousComponent (e - i) b)
    ha (fun i _ ↦ hb _ (Nat.sub_le _ _)) ?_
  intro i hi
  simpa only [Nat.add_sub_of_le hi] using
    (homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous (e - i) b)

/-! ## One step of the original circuit

An input contributes either itself or zero, and an addition only needs the requested
degree from its arguments. A multiplication also needs all lower degrees. Thus to
compute degree `e` at the current step it suffices to have the components through `e`
of the earlier steps, independently of the eventual cutoff.
-/

/-- A component of an input takes a single gate, even in the degrees where the
input contributes zero. -/
private theorem insert_component_of_isProjEntry (h : HasHomogeneousCircuit S s)
    (hp : IsProjEntry p) (e : ℕ) :
    HasHomogeneousCircuit (insert (homogeneousComponent e p) S) (s + 1) := by
  obtain ⟨j, hj, hinput⟩ :
      ∃ j, p.IsHomogeneous j ∧ HasHomogeneousCircuit (insert p S) (s + 1) := by
    rcases isProjEntry_iff.mp hp with ⟨v, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨1, isHomogeneous_X R v, h.insert_gate ⟨1, isHomogeneous_X R v⟩
        fun l _ ↦ ⟨.var v, Gate.eval_var v l⟩⟩
    · exact ⟨0, isHomogeneous_C V r, h.insert_gate ⟨0, isHomogeneous_C V r⟩
        fun l _ ↦ ⟨.const r, Gate.eval_const r l⟩⟩
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule j p).mpr hj)]
  split
  · exact hinput
  · exact h.insert_zero

variable {l : ℕ → MvPolynomial V R} {k : ℕ}

/-- Given the components through degree `e` of all earlier steps, we can compute the
degree-`e` component of the next step with `2 * e + 1` additional gates. -/
private theorem insert_component (h : HasHomogeneousCircuit S s)
    (hk : IsSLPStep l k) {e : ℕ}
    (hprev : ∀ i < k, ∀ j ≤ e, homogeneousComponent j (l i) ∈ S) :
    HasHomogeneousCircuit (insert (homogeneousComponent e (l k)) S) (s + 2 * e + 1) := by
  -- For the three cases needing a single gate, spend the unused budget first.
  have hpad := h.pad (2 * e)
  rcases isSLPStep_iff.mp hk with
    ⟨v, hv⟩ | ⟨r, hr⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · rw [← hv]
    exact hpad.insert_component_of_isProjEntry (isProjEntry_X _) e
  · rw [← hr]
    exact hpad.insert_component_of_isProjEntry (isProjEntry_C _) e
  · apply hpad.insert_binary
      (hprev i hi e le_rfl) (hprev j hj e le_rfl)
      ⟨e, homogeneousComponent_isHomogeneous _ _⟩
    exact .inl (by rw [← hadd, map_add])
  · rw [← hmul]
    exact h.insert_component_mul (hprev i hi) (hprev j hj)

end HasHomogeneousCircuit

/-! ## Collecting all degrees

Here `n` counts degrees, so increasing it to `n + 1` introduces degree `n`. This convention
allows the induction to start with no requirements on the new step.
-/

/-- The components below degree `n`, viewed as requirements on a single circuit. -/
private noncomputable def components (p : MvPolynomial V R) (n : ℕ) : Set (MvPolynomial V R) :=
  ⋃ i < n, {homogeneousComponent i p}

private theorem components_succ {p : MvPolynomial V R} {n : ℕ} :
    components p (n + 1) = insert (homogeneousComponent n p) (components p n) := by
  rw [components, Set.biUnion_lt_succ, Set.union_singleton, components]

variable {l : ℕ → MvPolynomial V R}

/-- A step and a degree within the two bounds specify one of the required values. -/
private theorem mem_iUnion_components {k s i n : ℕ} (hk : k < s) (hi : i < n) :
    homogeneousComponent i (l k) ∈ ⋃ j < s, components (l j) n := by
  refine Set.mem_iUnion₂_of_mem hk ?_
  rw [components]
  exact Set.mem_iUnion₂_of_mem hi (Set.mem_singleton _)

/-- Given the first `n` components of every earlier step, we can compute the first `n`
components of the next step with `n ^ 2` additional gates. -/
private theorem HasHomogeneousCircuit.union_components {S : Set (MvPolynomial V R)} {s k n : ℕ}
    (h : HasHomogeneousCircuit S s) (hk : IsSLPStep l k)
    (hprev : ∀ i < k, ∀ j < n, homogeneousComponent j (l i) ∈ S) :
    HasHomogeneousCircuit (S ∪ components (l k) n) (s + n ^ 2) := by
  induction n with
  | zero => simpa [components] using h
  | succ n ih =>
    -- The induction needs only the lower degrees of earlier steps.
    have hsmall := ih fun i hi j hj ↦ hprev i hi j (Nat.lt_succ_of_lt hj)
    -- Degree n can still use every component available before this step.
    have hnext := hsmall.insert_component hk (e := n) fun i hi j hj ↦
      Set.mem_union_left _ (hprev i hi j (Nat.lt_succ_of_le hj))
    have hsize : s + (n + 1) ^ 2 = s + n ^ 2 + 2 * n + 1 := by ring
    rw [components_succ, Set.union_insert, hsize]
    exact hnext

/-! ## The whole circuit

The outer induction fixes the number of degrees and varies the length of the program.
Each step adds the same number of gates, regardless of the positions of its arguments.
-/

/-- For the first `s` steps of a straight-line program, one circuit of size `s * n ^ 2 + 1`
computes every component of degree below `n` of each step's value. Every gate has a
homogeneous value. -/
private theorem hasHomogeneousCircuit_components {s : ℕ}
    (hl : ∀ k < s, IsSLPStep l k) (n : ℕ) :
    HasHomogeneousCircuit (⋃ k < s, components (l k) n) (s * n ^ 2 + 1) := by
  induction s with
  | zero =>
    -- Start with a single constant-zero gate, even before the first step.
    have h : HasHomogeneousCircuit (∅ : Set (MvPolynomial V R)) 0 :=
      ⟨fun k ↦ k.elim0, fun k ↦ k.elim0, Set.empty_subset _⟩
    simpa using h.pad 1
  | succ s ih =>
    rw [Set.biUnion_lt_succ, Nat.succ_mul, Nat.add_right_comm]
    have hprefix := ih fun k hk ↦ hl k (Nat.lt_succ_of_lt hk)
    apply hprefix.union_components (hl s (Nat.lt_succ_self _))
    exact fun _ hi _ hj ↦ mem_iUnion_components hi hj

/-- **Circuit homogenization.** If a circuit of size `s` over a commutative semiring
computes `f`, then a single circuit with exactly
`s * (d + 1) ^ 2 + 1` gates computes the homogeneous components of `f` of degrees
`0` through `d`. Every gate of this circuit has a homogeneous value. -/
public theorem Computes.exists_homogeneous_circuit {f : MvPolynomial V R} {s : ℕ}
    (hf : Computes f s) (d : ℕ) :
    ∃ c : Circuit V R (s * (d + 1) ^ 2 + 1), (∀ k, ∃ j, (c.val k).IsHomogeneous j) ∧
      ∀ i : Fin (d + 1), ∃ k, c.val k = homogeneousComponent i f := by
  obtain ⟨l, hl, k, hk, rfl⟩ := computes_iff_exists_seq.mp hf
  obtain ⟨c, hc, hvals⟩ := hasHomogeneousCircuit_components hl (d + 1)
  exact ⟨c, hc, fun i ↦ Set.mem_range.mp (hvals (mem_iUnion_components hk i.isLt))⟩

end TauCeti
