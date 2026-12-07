/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Combinatorics.Additive.GeneralizedProgression
public import TauCeti.Probability.LittlewoodOfford.Concentration
public import TauCeti.Probability.LittlewoodOfford.Dispersion

/-!
# Selecting the generators of a progression from a concentrated weight vector

Let `V = (V_x)` be a vector of complex weights, let `μ ≤ 2`, `k ≥ 0`, `m ≥ 1` and `θ ≥ 0`. For
complex numbers `w = (w_1, …, w_r)` write `Q(w) = GAP(w, k)` for the symmetric progression with
generators `w` and all dimensions `k`, and `D(Q) = #Q / #(Q ∩ B(0, 1))` for its dispersion, where
`B(0, 1)` is the closed unit disc. A coordinate `V_x` is *strong* for `w` when adjoining it as a new
generator multiplies the dispersion by at least `θ`: `θ D(Q(w)) ≤ D(Q(w, V_x))`.

Tao and Vu choose generators among the coordinates of `V` greedily. As long as fewer than `d`
generators have been chosen and at least `m` of the remaining coordinates are strong for them,
they set aside `m` strong coordinates and, by Hölder's inequality for concentration probabilities,
keep one of them, `V_s`, such that replacing the `m` coordinates by `m` copies of `V_s` does not
decrease the concentration probability `P_μ`; then `V_s` becomes the next generator. Each round
multiplies the dispersion by at least `θ` and removes `m` coordinates, so the procedure stops,
either with `d` generators (Tao and Vu's "stop with an error") or with fewer than `m` of the
remaining coordinates strong.

The outcome is recorded here. There are `r ≤ d` coordinates `j_1, …, j_r` and a set `U` of
`n - r m` coordinates avoiding them (`n` the number of weights) such that, with generators
`w_i = V_{j_i}`:

* the concentration probability of `V` is at most that of the weight vector consisting of the
  coordinates in `U` followed by `m` copies of each `w_i`;
* `D(Q(w)) ≥ θ ^ r`;
* either `r = d`, or fewer than `m` coordinates in `U` are strong for `w`.

Dropping the coordinates in `U` leaves `m` copies of each generator, so when `k² ≤ μ m` the
forward Littlewood–Offord theorem bounds the concentration probability by `C D(Q(w))^{ε - 1}`,
with `C` depending on `ε`, the rank `r` and the second-moment control of the steps. Together with
the second item this rules out `r = d` as soon as `C (θ ^ d)^{ε - 1} < P_μ(V)`. Then every
coordinate outside a set of fewer than `(r + 1) m` exceptional ones (those outside `U` and the
strong ones in `U`) is *weak* for `w`: `D(Q(w) + {-k V_x, …, k V_x}) < θ D(Q(w))`. In the inverse
Littlewood–Offord theorem, `θ` is a small power of `n`, `k` is slightly smaller than `√n`,
`m = k²`, `μ = 1` and `d` is a large constant, and the structure of weak elements places every
coordinate outside the exceptional set near a set of small metric entropy.

## Main definitions

* `TauCeti.Probability.symmetricGAPDispersion`: the dispersion `D(Q(w))` of `Q(w) = GAP(w, k)`.

## Main results

* `TauCeti.Probability.exists_concentrationProb_le_sumElim_and_eq_or_card_filter_lt`: the greedy
  selection of at most `d` generators.
* `TauCeti.Probability.symmetricGAPDispersion_snoc`: `D(Q(w, z))` is the dispersion of the sumset
  `Q(w) + {-k z, …, k z}`.
* `TauCeti.Probability.exists_concentrationProb_le_mul_rpow_and_forall_notMem_lt`: if
  `C (θ ^ d)^{ε - 1} < P_μ(V)`, then the selection yields `r < d` generators with
  `P_μ(V) ≤ C D(Q(w))^{ε - 1}`, and all coordinates outside fewer than `(r + 1) m` exceptional
  ones are weak for them.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, §10, the algorithm in the proof of Theorem 3.2
  (Steps 0–3), with the rank bounded by the forward Littlewood–Offord theorem (Theorem 6.6).
-/

public section

open Finset MeasureTheory Real
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*}

/-- The dispersion `D(Q(w)) = #Q(w) / #(Q(w) ∩ B(0, 1))` of the symmetric progression `Q(w)` with
generators `w` and all dimensions `k`, where `B(0, 1)` is the closed unit disc. -/
noncomputable def symmetricGAPDispersion {r : ℕ} (w : Fin r → ℂ) (k : ℕ) : ℝ :=
  (#(symmetricGAP w fun _ ↦ k) : ℝ) / #{y ∈ symmetricGAP w (fun _ ↦ k) | ‖y‖ ≤ 1}

/-- The dispersion `symmetricGAPDispersion w k` is the quotient `#Q(w) / #(Q(w) ∩ B(0, 1))`. -/
theorem symmetricGAPDispersion_def {r : ℕ} (w : Fin r → ℂ) (k : ℕ) :
    symmetricGAPDispersion w k =
      (#(symmetricGAP w fun _ ↦ k) : ℝ) / #{y ∈ symmetricGAP w (fun _ ↦ k) | ‖y‖ ≤ 1} := by
  rw [symmetricGAPDispersion]

/-- With no generators the progression is `{0}`, so its dispersion is `1`. -/
@[simp] theorem symmetricGAPDispersion_fin_zero (w : Fin 0 → ℂ) (k : ℕ) :
    symmetricGAPDispersion w k = 1 := by
  have hk : (fun _ : Fin 0 ↦ k) = 0 := Subsingleton.elim _ _
  simp only [symmetricGAPDispersion_def, hk, symmetricGAP_zero]
  simp [filter_singleton]

/-- The dispersion is at least `1`: the progression contains `0`, so `Q(w) ∩ B(0, 1)` is a
nonempty subset of `Q(w)`. -/
theorem one_le_symmetricGAPDispersion {r : ℕ} (w : Fin r → ℂ) (k : ℕ) :
    1 ≤ symmetricGAPDispersion w k := by
  have hpos : 0 < #{y ∈ symmetricGAP w (fun _ ↦ k) | ‖y‖ ≤ 1} :=
    card_pos.2 ⟨0, mem_filter.2 ⟨zero_mem_symmetricGAP _ _, by simp⟩⟩
  rw [symmetricGAPDispersion_def, one_le_div (by exact_mod_cast hpos)]
  exact_mod_cast card_le_card (filter_subset _ _)

/-- For `S ⊆ U`, the weight vector `V|_U w^m` (the coordinates in `U` followed by `m` copies of each
generator `w_i = V_{j_i}`) has concentration probability at most that of `V|_{U \ S} w^m` followed
by the coordinates in `S`, a permutation of it. -/
private theorem concentrationProb_le_sumElim_sdiff [DecidableEq ι] (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) (V : ι → ℂ) {m r : ℕ} (j : Fin r → ι)
    {U S : Finset ι} (hSU : S ⊆ U) :
    concentrationProb ν μ (Sum.elim (fun x : U ↦ V x) fun p : Fin m × Fin r ↦ V (j p.2)) ≤
      concentrationProb ν μ (Sum.elim (Sum.elim (fun x : ↥(U \ S) ↦ V x)
        fun p : Fin m × Fin r ↦ V (j p.2)) fun p : (Σ _ : S, Unit) ↦ V p.1) := by
  let f : (↥(U \ S) ⊕ Fin m × Fin r) ⊕ (Σ _ : S, Unit) → ↥U ⊕ Fin m × Fin r :=
    Sum.elim (Sum.elim (fun x ↦ .inl ⟨x, (mem_sdiff.1 x.property).1⟩) .inr) fun p ↦
      .inl ⟨p.1, hSU p.1.property⟩
  have hf : Function.Injective f := by
    rintro ((⟨x, hx⟩ | p) | ⟨⟨t, ht⟩, ⟨⟩⟩) ((⟨y, hy⟩ | q) | ⟨⟨t', ht'⟩, ⟨⟩⟩) h <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        Subtype.mk.injEq] at h ⊢
    · exact h
    · exact (mem_sdiff.1 hx).2 (h ▸ ht')
    · exact h
    · exact (mem_sdiff.1 hy).2 (h ▸ ht)
    · subst h
      rfl
  refine (concentrationProb_le_comp ν hμ _ ⟨f, hf⟩).trans_eq (congrArg _ ?_)
  ext ((x | p) | ⟨t, -⟩) <;> rfl

/-- If `S` has `m` elements, then the weight vector `V|_T w^m` followed by `m` copies of `V_s`
(indexed by `S`) has concentration probability at most that of `V|_T w'^m`, where `w'` adjoins `V_s`
to the generators `w = V ∘ j`. The two weight vectors are permutations of each other. -/
private theorem concentrationProb_sumElim_le_snoc (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) (V : ι → ℂ) {m r : ℕ} (j : Fin r → ι) {T S : Finset ι} (hS : #S = m)
    (s : ι) :
    concentrationProb ν μ (Sum.elim (Sum.elim (fun x : T ↦ V x) fun p : Fin m × Fin r ↦ V (j p.2))
        ((fun _ : Unit ↦ V s) ∘ Prod.snd : S × Unit → ℂ)) ≤
      concentrationProb ν μ (Sum.elim (fun x : T ↦ V x) fun p : Fin m × Fin (r + 1) ↦
        V ((Fin.snoc j s : Fin (r + 1) → ι) p.2)) := by
  let σ : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
  let f : ↥T ⊕ Fin m × Fin (r + 1) → (↥T ⊕ Fin m × Fin r) ⊕ S × Unit :=
    Sum.elim (fun x ↦ .inl (.inl x)) fun p ↦
      Fin.lastCases (motive := fun _ ↦ (↥T ⊕ Fin m × Fin r) ⊕ S × Unit)
        (.inr (σ p.1, ())) (fun b ↦ .inl (.inr (p.1, b))) p.2
  have hf : Function.Injective f := by
    rintro (x | ⟨a, b⟩) (y | ⟨a', b'⟩) h
    · simpa [f] using h
    · induction b' using Fin.lastCases <;> simp [f] at h
    · induction b using Fin.lastCases <;> simp [f] at h
    · induction b using Fin.lastCases <;> induction b' using Fin.lastCases <;>
        simp [f, σ.injective.eq_iff] at h ⊢ <;> simp [h]
  refine (concentrationProb_le_comp ν hμ _ ⟨f, hf⟩).trans_eq (congrArg _ ?_)
  ext (x | ⟨a, b⟩)
  · rfl
  · induction b using Fin.lastCases <;> simp [f]

/-- One round of the greedy selection. If `S ⊆ U` has `m > 0` elements, then some `s ∈ S` has the
following property: replacing the coordinates in `S` by `m` copies of `V_s`, which becomes a new
generator after those in `j`, does not decrease the concentration probability. This is Hölder's
inequality `TauCeti.Probability.exists_concentrationProb_sumElim_sigma_le` after reindexing. -/
private theorem exists_mem_concentrationProb_le_snoc [DecidableEq ι] (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) (V : ι → ℂ) {m r : ℕ} (j : Fin r → ι)
    {U S : Finset ι} (hSU : S ⊆ U) (hS : #S = m) (hm : 0 < m) :
    ∃ s ∈ S, concentrationProb ν μ (Sum.elim (fun x : U ↦ V x) fun p : Fin m × Fin r ↦ V (j p.2)) ≤
      concentrationProb ν μ
        (Sum.elim (fun x : ↥(U \ S) ↦ V x) fun p : Fin m × Fin (r + 1) ↦
          V ((Fin.snoc j s : Fin (r + 1) → ι) p.2)) := by
  have : Nonempty S := (card_pos.1 (hS ▸ hm)).to_subtype
  obtain ⟨s, hs⟩ := exists_concentrationProb_sumElim_sigma_le ν hμ
    (Sum.elim (fun x : ↥(U \ S) ↦ V x) fun p : Fin m × Fin r ↦ V (j p.2))
    fun (s : S) (_ : Unit) ↦ V s
  exact ⟨s, s.property, (concentrationProb_le_sumElim_sdiff ν hμ V j hSU).trans
    (hs.trans (concentrationProb_sumElim_le_snoc ν hμ V j hS s))⟩

/-- The greedy selection run from a state: generators `w = V ∘ j` with `r ≤ d`, remaining
coordinates `U` avoiding them, `P_μ(V) ≤ P_μ(V|_U w^m)` and `θ ^ r ≤ D(Q(w))`. Rounds are performed
while fewer than `d` generators have been chosen and at least `m` coordinates of `U` are strong;
each removes `m` coordinates from `U`, so the selection stops in a state of the same kind in which
either `d` generators have been chosen or fewer than `m` coordinates are strong. -/
private theorem exists_selection_of_state [Fintype ι] (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) (V : ι → ℂ) (k : ℕ) {m : ℕ} (hm : 0 < m)
    {θ : ℝ} (hθ : 0 ≤ θ) (d : ℕ) (U : Finset ι) {r : ℕ} (hr : r ≤ d) (j : Fin r → ι)
    (hj : ∀ i, j i ∉ U)
    (hP : concentrationProb ν μ V ≤
      concentrationProb ν μ (Sum.elim (fun x : U ↦ V x) fun p : Fin m × Fin r ↦ V (j p.2)))
    (hD : θ ^ r ≤ symmetricGAPDispersion (V ∘ j) k) :
    ∃ (r' : ℕ) (j' : Fin r' → ι) (U' : Finset ι), r' ≤ d ∧ (∀ i, j' i ∉ U') ∧
      #U' + r' * m = #U + r * m ∧
      concentrationProb ν μ V ≤
        concentrationProb ν μ (Sum.elim (fun x : U' ↦ V x) fun p : Fin m × Fin r' ↦ V (j' p.2)) ∧
      θ ^ r' ≤ symmetricGAPDispersion (V ∘ j') k ∧
      (r' = d ∨ #{x ∈ U' | θ * symmetricGAPDispersion (V ∘ j') k ≤
        symmetricGAPDispersion (Fin.snoc (V ∘ j') (V x)) k} < m) := by
  classical
  induction U using Finset.strongInduction generalizing r j with
  | H U ih =>
  by_cases hstop : r = d ∨ #{x ∈ U | θ * symmetricGAPDispersion (V ∘ j) k ≤
    symmetricGAPDispersion (Fin.snoc (V ∘ j) (V x)) k} < m
  · exact ⟨r, j, U, hr, hj, rfl, hP, hD, hstop⟩
  -- Fewer than `d` generators have been chosen and at least `m` coordinates are strong: set `m`
  -- of them aside and keep one as a new generator.
  push Not at hstop
  obtain ⟨S, hS, hSm⟩ := exists_subset_card_eq hstop.2
  have hSU : S ⊆ U := hS.trans (filter_subset _ _)
  obtain ⟨s, hsS, hPs⟩ := exists_mem_concentrationProb_le_snoc ν hμ V j hSU hSm hm
  have hj' : ∀ i, Fin.snoc (α := fun _ ↦ ι) j s i ∉ U \ S := fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa using fun _ ↦ hsS
    | cast i => simpa using fun h ↦ absurd h (hj i)
  -- The strong coordinate `V_s` multiplies the dispersion by at least `θ`.
  have hD' : θ ^ (r + 1) ≤ symmetricGAPDispersion (V ∘ Fin.snoc (α := fun _ ↦ ι) j s) k := by
    rw [Fin.comp_snoc, pow_succ']
    exact (mul_le_mul_of_nonneg_left hD hθ).trans (mem_filter.1 (hS hsS)).2
  obtain ⟨r', j', U', hr', hj'', hU', hP', hD'', hstop'⟩ :=
    ih (U \ S) (sdiff_ssubset hSU ⟨s, hsS⟩) (Nat.add_one_le_iff.2 (lt_of_le_of_ne hr hstop.1))
      (Fin.snoc j s) hj' (hP.trans hPs) hD'
  have hcard : #(U \ S) + m = #U := by
    rw [card_sdiff_of_subset hSU, hSm, Nat.sub_add_cancel (hSm ▸ card_le_card hSU)]
  exact ⟨r', j', U', hr', hj'', by rw [hU', ← hcard]; ring, hP', hD'', hstop'⟩

/-- **Greedy selection of generators** (Tao–Vu, Steps 0–2 of the algorithm in the proof of their
Theorem 3.2). Let `ν` be a probability measure on `ℂ`, `μ ≤ 2`, `V` a vector of complex weights
indexed by a finite type of cardinality `n`, `k` a natural number, `m > 0`, `θ ≥ 0` and `d` a cap
on the number of generators. Write `Q(w)` for the symmetric progression with generators `w` and
all dimensions `k`, and `D(Q(w)) = #Q(w) / #(Q(w) ∩ B(0, 1))` for its dispersion
`symmetricGAPDispersion w k`. Then there are `r ≤ d` coordinates `j_1, …, j_r` and a set `U` of
`n - r m` coordinates avoiding them such that, with generators `w = V ∘ j`:
* `P_μ(V) ≤ P_μ(V|_U w_1^m ⋯ w_r^m)`, where `V|_U w_1^m ⋯ w_r^m` is the weight vector of the
  coordinates in `U` followed by `m` copies of each `w_i`;
* `θ ^ r ≤ D(Q(w))`;
* either `r = d` (Tao and Vu's "stop with an error"), or fewer than `m` coordinates `x ∈ U`
  satisfy `θ D(Q(w)) ≤ D(Q(w, V_x))`.

Since `r ≤ r m ≤ n`, the cap is never reached when `d > n`. -/
theorem exists_concentrationProb_le_sumElim_and_eq_or_card_filter_lt [Fintype ι]
    (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) (V : ι → ℂ) (k : ℕ) {m : ℕ}
    (hm : 0 < m) {θ : ℝ} (hθ : 0 ≤ θ) (d : ℕ) :
    ∃ (r : ℕ) (j : Fin r → ι) (U : Finset ι), r ≤ d ∧ (∀ i, j i ∉ U) ∧
      #U + r * m = Fintype.card ι ∧
      concentrationProb ν μ V ≤
        concentrationProb ν μ (Sum.elim (fun x : U ↦ V x) fun p : Fin m × Fin r ↦ V (j p.2)) ∧
      θ ^ r ≤ symmetricGAPDispersion (V ∘ j) k ∧
      (r = d ∨ #{x ∈ U | θ * symmetricGAPDispersion (V ∘ j) k ≤
        symmetricGAPDispersion (Fin.snoc (V ∘ j) (V x)) k} < m) := by
  classical
  -- Start with no generators and all coordinates.
  have hP : concentrationProb ν μ V ≤ concentrationProb ν μ
      (Sum.elim (fun x : ↥(univ : Finset ι) ↦ V x) fun p : Fin m × Fin 0 ↦ V (Fin.elim0 p.2)) := by
    refine (concentrationProb_le_comp ν hμ V ⟨Sum.elim Subtype.val fun p ↦ p.2.elim0, ?_⟩).trans_eq
      (congrArg _ ?_)
    · rintro (x | ⟨-, b⟩) (y | ⟨-, c⟩) h
      · exact congrArg _ (Subtype.ext h)
      · exact c.elim0
      · exact b.elim0
      · exact b.elim0
    · ext (x | ⟨-, b⟩)
      · rfl
      · exact b.elim0
  obtain ⟨r, j, U, hr, hj, hU, hPU, hD, hstop⟩ := exists_selection_of_state ν hμ V k hm hθ d univ
    (Nat.zero_le d) Fin.elim0 (fun i ↦ i.elim0) hP (by simp)
  exact ⟨r, j, U, hr, hj, by simpa using hU, hPU, hD, hstop⟩

open scoped Pointwise in
/-- Adjoining a generator `z` to `Q(w)` with the common dimension `k` gives the sumset
`Q(w) + {-k z, …, k z}`, so `D(Q(w, z))` is the dispersion of that sumset. -/
theorem symmetricGAPDispersion_snoc {r : ℕ} (w : Fin r → ℂ) (z : ℂ) (k : ℕ) :
    symmetricGAPDispersion (Fin.snoc w z) k =
      (#(symmetricGAP w (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ z) fun _ ↦ k) : ℝ) /
        #{y ∈ symmetricGAP w (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ z) (fun _ ↦ k) |
          ‖y‖ ≤ 1} := by
  have hk : (fun _ : Fin (r + 1) ↦ k) = Fin.snoc (fun _ : Fin r ↦ k) k := by
    funext i
    induction i using Fin.lastCases <;> simp
  rw [symmetricGAPDispersion_def, hk, symmetricGAP_snoc]

/-- Dropping the coordinates in `U` from the weight vector `V|_U w^m` leaves `m` copies of each
generator `w_i = V_{j_i}`, indexed as `(V ∘ j) ∘ Sigma.fst` over `Σ i : Fin r, Fin m`; this does
not decrease the concentration probability. -/
private theorem concentrationProb_sumElim_le_comp_sigmaFst (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2) (V : ι → ℂ) {m r : ℕ} (j : Fin r → ι)
    (U : Finset ι) :
    concentrationProb ν μ (Sum.elim (fun x : U ↦ V x) fun p : Fin m × Fin r ↦ V (j p.2)) ≤
      concentrationProb ν μ ((V ∘ j) ∘ Sigma.fst : (_ : Fin r) × Fin m → ℂ) := by
  refine (concentrationProb_le_comp ν hμ _ ⟨fun p ↦ .inr (p.2, p.1), ?_⟩).trans_eq
    (congrArg _ ?_)
  · rintro ⟨i, a⟩ ⟨i', a'⟩ h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · ext ⟨i, a⟩
    rfl

open scoped Pointwise in
/-- **Weak coordinates of a concentrated weight vector** (Tao–Vu, the algorithm in the proof of
their Theorem 3.2 together with the forward Littlewood–Offord theorem). For every cap `d` on the
rank, every `κ` and every `0 < ε ≤ 1` there is a constant `C ≥ 0` with the following property.
Let `ν` be a probability law with `κ`-controlled second moment, `μ ≤ 2`, `V` a vector of complex
weights, `k` a natural number, `m > 0` with `k² ≤ μ m`, and `θ > 0` with
`C (θ ^ d)^{ε - 1} < P_μ(V)`. Write `Q(w)` for the symmetric progression with generators `w` and
all dimensions `k`, and `D(Q) = #Q / #(Q ∩ B(0, 1))` for the dispersion. Then there are `r < d`
coordinates `j_1, …, j_r`, with generators `w = V ∘ j`, and a set `J` of fewer than `(r + 1) m`
coordinates such that
* `P_μ(V) ≤ C D(Q(w))^{ε - 1}`, which, for `ε < 1`, bounds `D(Q(w))` polynomially in
  `1 / P_μ(V)`;
* every coordinate `x ∉ J` is *weak* for `Q(w)`: `D(Q(w) + {-k V_x, …, k V_x}) < θ D(Q(w))`.

In the inverse Littlewood–Offord theorem, `θ` is a small power of the number of weights,
`m = k²` and `μ = 1`; the structure of weak elements then places every coordinate outside `J`
near a set of small metric entropy. -/
theorem exists_concentrationProb_le_mul_rpow_and_forall_notMem_lt (d : ℕ) (κ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] {ν : Measure ℂ} [IsProbabilityMeasure ν],
      HasControlledSecondMoment ν κ → ∀ {μ : ℝ≥0}, μ ≤ 2 → ∀ (V : ι → ℂ) (k : ℕ) {m : ℕ}, 0 < m →
      (k : ℝ) ^ 2 ≤ μ * m → ∀ {θ : ℝ}, 0 < θ → C * (θ ^ d) ^ (ε - 1) < concentrationProb ν μ V →
      ∃ (r : ℕ) (j : Fin r → ι) (J : Finset ι), r < d ∧
        concentrationProb ν μ V ≤ C * symmetricGAPDispersion (V ∘ j) k ^ (ε - 1) ∧
        #J < (r + 1) * m ∧ ∀ x ∉ J,
          (#(symmetricGAP (V ∘ j) (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ V x) fun _ ↦ k) : ℝ) /
            #{y ∈ symmetricGAP (V ∘ j) (fun _ ↦ k) + symmetricGAP (fun _ : Unit ↦ V x)
              (fun _ ↦ k) | ‖y‖ ≤ 1} < θ * symmetricGAPDispersion (V ∘ j) k := by
  classical
  -- One forward Littlewood–Offord constant for every rank `r ≤ d`.
  choose C hC using fun r : ℕ ↦ exists_concentrationProb_comp_sigmaFst_le_mul_rpow.{0, 0} r κ hε
  set C' := ∑ r ∈ range (d + 1), max (C r) 0
  have hC'0 : 0 ≤ C' := sum_nonneg fun _ _ ↦ le_max_right _ _
  have hC' (r : ℕ) (hr : r ≤ d) : C r ≤ C' :=
    (le_max_left _ _).trans (single_le_sum (f := fun r ↦ max (C r) 0)
      (fun _ _ ↦ le_max_right _ _) (mem_range.2 (Nat.lt_succ_of_le hr)))
  refine ⟨C', hC'0, fun {ι} _ ν _ hν μ hμ V k m hm hkm θ hθ hP ↦ ?_⟩
  obtain ⟨r, j, U, hrd, -, hU, hPU, hD, hstop⟩ :=
    exists_concentrationProb_le_sumElim_and_eq_or_card_filter_lt ν hμ V k hm hθ.le d
  -- Dropping the coordinates in `U` leaves `m` copies of each generator, to which the forward
  -- Littlewood–Offord theorem applies with all dimensions `k`, since `k² ≤ μ m`.
  have hfwd : concentrationProb ν μ V ≤ C' * symmetricGAPDispersion (V ∘ j) k ^ (ε - 1) := by
    have hLO := hC r (ι := Fin r) (Fintype.card_fin r) hν hμ (η := fun _ ↦ Fin m) (V ∘ j)
      (fun _ ↦ k) fun _ ↦ by simpa using hkm
    rw [← symmetricGAPDispersion_def] at hLO
    refine hPU.trans ((concentrationProb_sumElim_le_comp_sigmaFst ν hμ V j U).trans
      (hLO.trans (mul_le_mul_of_nonneg_right (hC' r hrd) ?_)))
    exact rpow_nonneg (zero_le_one.trans (one_le_symmetricGAPDispersion _ _)) _
  -- With `d` generators, `D(Q(w)) ≥ θ ^ d` would contradict the hypothesis on `P_μ(V)`.
  have hrd' : r < d := by
    refine lt_of_le_of_ne hrd fun hr ↦ ?_
    subst hr
    have hmono : C' * symmetricGAPDispersion (V ∘ j) k ^ (ε - 1) ≤ C' * (θ ^ r) ^ (ε - 1) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (pow_pos hθ r) hD
        (by linarith)) hC'0
    linarith
  -- The exceptional coordinates: those outside `U` and the strong ones in `U`.
  refine ⟨r, j, Uᶜ ∪ {x ∈ U | θ * symmetricGAPDispersion (V ∘ j) k ≤
    symmetricGAPDispersion (Fin.snoc (V ∘ j) (V x)) k}, hrd', hfwd, ?_, fun x hx ↦ ?_⟩
  · have hstrong := hstop.resolve_left hrd'.ne
    calc #(Uᶜ ∪ _) ≤ #Uᶜ + _ := card_union_le _ _
      _ < r * m + m := by rw [card_compl]; omega
      _ = (r + 1) * m := by ring
  · simp only [mem_union, mem_compl, mem_filter, not_or, not_not, not_and, not_le] at hx
    have hweak := hx.2 hx.1
    rwa [symmetricGAPDispersion_snoc] at hweak

end TauCeti.Probability
