/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Insertion

/-!
# The energy filtration of tensor words

Let `F` be a real filtration of a module `M` by submodules: `x ∈ F c` reads "`x` has energy at
least `c`". A pure tensor word `x₁ ⋯ xₙ` whose letters have energies at least `e₁, …, eₙ` is given
energy at least `e₁ + ⋯ + eₙ`; the empty word has energy at least `0`. The **energy filtration** of
the coaugmented tensor coalgebra `Tᶜ(M)` (`TauCeti.TensorWords.energyFiltration`) is the
filtration by the spans of these words.

This is the filtration for which filtered `A∞` operations, those satisfying the nonnegative energy
bound `ν(mₙ(a₁, …, aₙ)) ≥ ν(a₁) + ⋯ + ν(aₙ)`, are the Taylor maps sending the energy-`c` words into
`F c`. The operations of the bar construction move energy in the expected way:

* prepending a letter of energy `d` raises energy by `d`
  (`TauCeti.TensorWords.cons_mem_energyFiltration`);
* inserting `t` copies of a letter of energy `ε` raises energy by `t ε`
  (`TauCeti.TensorWords.insertions_mem_energyFiltration`), so that for `ε > 0` the insertion
  series of a filtered `A∞` structure converges;
* the graded coderivation of a Taylor map raising energy by `δ` raises energy by `δ`, provided the
  Koszul twist preserves the filtration
  (`TauCeti.TensorWords.gradedCoderiv_mem_energyFiltration`).

Every word has some energy when the filtration of `M` is exhaustive
(`TauCeti.TensorWords.exists_mem_energyFiltration`).

## Main definitions

* `TauCeti.TensorWords.energyFiltration`: the energy filtration of tensor words.

## Main results

* `TauCeti.TensorWords.of_tprod_mem_energyFiltration` and
  `TauCeti.TensorWords.apply_mem_of_mem_energyFiltration`: the generating words, and the induction
  principle reducing a mapping statement to them.
* `TauCeti.TensorWords.energyFiltration_antitone`, `TauCeti.TensorWords.one_mem_energyFiltration`
  and `TauCeti.TensorWords.exists_mem_energyFiltration`.
* `TauCeti.TensorWords.cons_mem_energyFiltration`,
  `TauCeti.TensorWords.insertions_mem_energyFiltration`,
  `TauCeti.TensorWords.twistedInsert_mem_energyFiltration` and
  `TauCeti.TensorWords.gradedCoderiv_mem_energyFiltration`: energy estimates for the operations
  of the bar construction.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Section 3.2, for the
  energy filtration of the bar complex of a filtered `A∞` algebra.
-/

public section

universe uR uM

namespace TauCeti

namespace TensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]

variable (R) in
/-- The **energy filtration** of the coaugmented tensor words: the span of the pure words
`x₁ ⋯ xₙ` with `xᵢ ∈ F eᵢ` and `c ≤ e₁ + ⋯ + eₙ`. The empty word has energy at least `0`. -/
noncomputable def energyFiltration (F : ℝ → Submodule R M) (c : ℝ) :
    Submodule R (TensorWords R M) :=
  Submodule.span R {w | ∃ (n : ℕ) (x : Fin n → M) (e : Fin n → ℝ),
    (∀ i, x i ∈ F (e i)) ∧ c ≤ ∑ i, e i ∧ of R M n (PiTensorProduct.tprod R x) = w}

variable {F : ℝ → Submodule R M}

/-- A pure word whose letters have energies at least `eᵢ` has energy at least any `c` below
`∑ eᵢ`. -/
theorem of_tprod_mem_energyFiltration {n : ℕ} {x : Fin n → M} {e : Fin n → ℝ}
    (hx : ∀ i, x i ∈ F (e i)) {c : ℝ} (hc : c ≤ ∑ i, e i) :
    of R M n (PiTensorProduct.tprod R x) ∈ energyFiltration R F c :=
  Submodule.subset_span ⟨n, x, e, hx, hc, rfl⟩

/-- **Induction on the energy filtration.** A linear map sends the words of energy at least `c`
into a submodule `S` as soon as it does so on the generating pure words. -/
theorem apply_mem_of_mem_energyFiltration {N : Type*} [AddCommGroup N] [Module R N]
    {f : TensorWords R M →ₗ[R] N} {S : Submodule R N} {c : ℝ}
    (h : ∀ (n : ℕ) (x : Fin n → M) (e : Fin n → ℝ), (∀ i, x i ∈ F (e i)) → c ≤ ∑ i, e i →
      f (of R M n (PiTensorProduct.tprod R x)) ∈ S)
    {w : TensorWords R M} (hw : w ∈ energyFiltration R F c) : f w ∈ S := by
  refine (Submodule.span_le (p := S.comap f)).2 ?_ hw
  rintro _ ⟨n, x, e, hx, hc, rfl⟩
  exact h n x e hx hc

/-- The energy filtration of the words is decreasing. -/
theorem energyFiltration_antitone : Antitone (energyFiltration R F) := fun _ _ hcd ↦
  Submodule.span_mono fun _ ⟨n, x, e, hx, hc, hw⟩ ↦ ⟨n, x, e, hx, hcd.trans hc, hw⟩

/-- The empty word has energy at least `c` for every `c ≤ 0`. -/
theorem one_mem_energyFiltration {c : ℝ} (hc : c ≤ 0) :
    (1 : TensorWords R M) ∈ energyFiltration R F c := by
  rw [one_eq_of_zero]
  exact of_tprod_mem_energyFiltration (e := fun i ↦ i.elim0) (fun i ↦ i.elim0) (by simpa using hc)

/-- **Every word has some energy**, when every letter does. -/
theorem exists_mem_energyFiltration (hF : ∀ x, ∃ c, x ∈ F c) (w : TensorWords R M) :
    ∃ c, w ∈ energyFiltration R F c := by
  have hadd {u v : TensorWords R M} : (∃ c, u ∈ energyFiltration R F c) →
      (∃ c, v ∈ energyFiltration R F c) → ∃ c, u + v ∈ energyFiltration R F c :=
    fun ⟨c, hc⟩ ⟨d, hd⟩ ↦ ⟨min c d, add_mem (energyFiltration_antitone (min_le_left c d) hc)
      (energyFiltration_antitone (min_le_right c d) hd)⟩
  induction w using DirectSum.induction_on with
  | zero => exact ⟨0, zero_mem _⟩
  | add u v hu hv => exact hadd hu hv
  | of n z =>
    rw [← DirectSum.lof_eq_of R, ← of_def]
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      choose e he using fun i ↦ hF (x i)
      exact ⟨∑ i, e i, by
        rw [map_smul]
        exact Submodule.smul_mem _ r (of_tprod_mem_energyFiltration he le_rfl)⟩
    | add y z hy hz => simpa only [map_add] using hadd hy hz

/-- **Prepending a letter of energy `d`** to a word of energy `c` gives a word of energy
`d + c`. -/
theorem cons_mem_energyFiltration {x : M} {d c : ℝ} (hx : x ∈ F d) {w : TensorWords R M}
    (hw : w ∈ energyFiltration R F c) : cons R M x w ∈ energyFiltration R F (d + c) := by
  refine apply_mem_of_mem_energyFiltration (f := cons R M x) (fun n y e hy hc ↦ ?_) hw
  rw [cons_of_tprod]
  refine of_tprod_mem_energyFiltration (e := Fin.cons d e)
    (fun i ↦ Fin.cases (by simpa using hx) (fun j ↦ by simpa using hy j) i) ?_
  rw [Fin.sum_cons]
  linarith

/-- Prepending `k` copies of a letter of energy `ε` raises energy by `k ε`. -/
theorem cons_pow_mem_energyFiltration {a : M} {ε : ℝ} (ha : a ∈ F ε) (k : ℕ) {c : ℝ}
    {w : TensorWords R M} (hw : w ∈ energyFiltration R F c) :
    (cons R M a ^ k) w ∈ energyFiltration R F (k * ε + c) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    convert cons_mem_energyFiltration ha ih using 2
    push_cast
    ring

/-- **Inserting `t` copies of a letter of energy `ε`** into a word of energy `c` gives a sum of
words of energy `c + t ε`. -/
theorem insertions_mem_energyFiltration {a : M} {ε : ℝ} (ha : a ∈ F ε) (t : ℕ) {c : ℝ}
    {w : TensorWords R M} (hw : w ∈ energyFiltration R F c) :
    insertions R a t w ∈ energyFiltration R F (c + t * ε) := by
  -- On pure words, by induction on the length, generalizing the number of inserted letters.
  have key (n : ℕ) : ∀ (x : Fin n → M) (e : Fin n → ℝ), (∀ i, x i ∈ F (e i)) → ∀ t : ℕ,
      insertions R a t (of R M n (PiTensorProduct.tprod R x)) ∈
        energyFiltration R F (∑ i, e i + t * ε) := by
    induction n with
    | zero =>
      intro x e _ t
      rw [Subsingleton.elim x fun i ↦ i.elim0, ← one_eq_of_zero,
        insertions_apply_one, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      simpa using cons_pow_mem_energyFiltration ha t (one_mem_energyFiltration (le_refl 0))
    | succ n ih =>
      intro x e hx t
      rw [← Fin.cons_self_tail x, ← cons_of_tprod, insertions_cons]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      have h := cons_pow_mem_energyFiltration ha p.1 (cons_mem_energyFiltration (hx 0)
        (ih (Fin.tail x) (Fin.tail e) (fun i ↦ hx i.succ) p.2))
      refine energyFiltration_antitone (le_of_eq ?_) h
      rw [← Finset.mem_antidiagonal.1 hp, Fin.sum_univ_succ]
      simp only [Fin.tail]
      push_cast
      ring
  exact apply_mem_of_mem_energyFiltration (f := insertions R a t) (fun n x e hx hc ↦
    energyFiltration_antitone (by linarith) (key n x e hx t)) hw

/-- **Inserting a letter of energy `δ` once**, along a map `τ` preserving energies, raises energy
by `δ`. -/
theorem twistedInsert_mem_energyFiltration {τ : M →ₗ[R] M} (hτ : ∀ c x, x ∈ F c → τ x ∈ F c)
    {y : M} {δ : ℝ} (hy : y ∈ F δ) {c : ℝ} {w : TensorWords R M}
    (hw : w ∈ energyFiltration R F c) :
    twistedInsert R τ y w ∈ energyFiltration R F (c + δ) := by
  have key (n : ℕ) : ∀ (x : Fin n → M) (e : Fin n → ℝ), (∀ i, x i ∈ F (e i)) →
      twistedInsert R τ y (of R M n (PiTensorProduct.tprod R x)) ∈
        energyFiltration R F (∑ i, e i + δ) := by
    induction n with
    | zero =>
      intro x e _
      rw [Subsingleton.elim x fun i ↦ i.elim0, ← one_eq_of_zero,
        twistedInsert_one, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      simpa using cons_mem_energyFiltration hy (one_mem_energyFiltration (F := F) (le_refl 0))
    | succ n ih =>
      intro x e hx
      rw [← Fin.cons_self_tail x, ← cons_of_tprod, twistedInsert_cons, Fin.sum_univ_succ]
      -- The letter goes before the first letter, or into the tail after the twisted first letter.
      refine add_mem (energyFiltration_antitone (le_of_eq ?_) (cons_mem_energyFiltration hy
        (cons_mem_energyFiltration (hx 0) (of_tprod_mem_energyFiltration
          (e := Fin.tail e) (fun i ↦ hx i.succ) le_rfl))))
        (energyFiltration_antitone (le_of_eq ?_) (cons_mem_energyFiltration (hτ _ _ (hx 0))
          (ih (Fin.tail x) (Fin.tail e) fun i ↦ hx i.succ)))
      · simp only [Fin.tail]
        ring
      · simp only [Fin.tail]
        ring
  exact apply_mem_of_mem_energyFiltration (f := twistedInsert R τ y) (fun n x e hx hc ↦
    energyFiltration_antitone (by linarith) (key n x e hx)) hw

/-- Collapsing a block of a pure word of energy-bounded letters into a single letter: if the
twisted letters before the block keep their energies and the new letter has energy at least the
energy of the block plus `δ`, the spliced word has energy at least the energy of the word plus
`δ`. -/
private theorem reducedInclusion_splice_mem_energyFiltration {n : ℕ} {x x' : Fin n → M}
    {e : Fin n → ℝ} (hx : ∀ i, x i ∈ F (e i)) (hx' : ∀ i, x' i ∈ F (e i)) (p d : ℕ) {δ : ℝ}
    {y : M} (hy : 0 < d → ∀ hpd : p + d ≤ n,
      y ∈ F (∑ j : Fin d, e ⟨p + j.val, by omega⟩ + δ)) :
    reducedInclusion R M (ReducedTensorWords.splice R
        (fun i ↦ if i.val < p then x' i else x i) 0 n p d y) ∈
      energyFiltration R F (∑ i, e i + δ) := by
  by_cases hfit : 0 < d ∧ p + d ≤ n
  swap
  · rw [ReducedTensorWords.splice_eq_zero R _ y (by tauto), map_zero]
    exact zero_mem _
  obtain ⟨hd, hpd⟩ := hfit
  -- Energies indexed by absolute position, so that the splice can shift them.
  set g : ℕ → ℝ := fun k ↦ if h : k < n then e ⟨k, h⟩ else 0 with hg
  have hge (i : Fin n) : g i.val = e i := by simp [hg]
  rw [ReducedTensorWords.splice_eq_of_tprod R _ y hd hpd (by omega), reducedInclusion_of]
  refine of_tprod_mem_energyFiltration (e := fun j : Fin (n + 1 - d) ↦ if j.val < p then g j.val
    else if j.val = p then ∑ j : Fin d, e ⟨p + j.val, by omega⟩ + δ else g (j.val + d - 1))
    (fun j ↦ ?_) (le_of_eq ?_)
  · by_cases h₁ : j.val < p
    · simpa [h₁, ← hge] using hx' ⟨j.val, by omega⟩
    · by_cases h₂ : j.val = p
      · simpa [h₁, h₂] using hy hd hpd
      · simpa [h₁, h₂, ← hge, show ¬(j.val + d - 1 < p) by omega] using
          hx ⟨j.val + d - 1, by omega⟩
  · -- Both sides split into the prefix, the block and the suffix.
    have hsum : ∑ i, e i = ∑ k ∈ Finset.range n, g k := by
      rw [← Fin.sum_univ_eq_sum_range g]
      exact Finset.sum_congr rfl fun i _ ↦ (hge i).symm
    have hblock : ∑ j : Fin d, e ⟨p + j.val, by omega⟩ = ∑ k ∈ Finset.range d, g (p + k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (p + k))]
      exact Finset.sum_congr rfl fun j _ ↦ (hge ⟨p + j.val, by omega⟩).symm
    rw [hsum, sum_range_add_add g hpd, Fin.sum_univ_eq_sum_range (fun k ↦ if k < p then g k
      else if k = p then ∑ j : Fin d, e ⟨p + j.val, by omega⟩ + δ else g (k + d - 1)),
      show n + 1 - d = p + (1 + (n - p - d)) by omega, Finset.sum_range_add,
      Finset.sum_range_add, Finset.sum_range_one, hblock]
    have s1 : ∑ k ∈ Finset.range p, (if k < p then g k else if k = p then
        ∑ k ∈ Finset.range d, g (p + k) + δ else g (k + d - 1)) = ∑ k ∈ Finset.range p, g k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]
    have s2 : ∑ k ∈ Finset.range (n - p - d), (if p + (1 + k) < p then g (p + (1 + k))
        else if p + (1 + k) = p then ∑ k ∈ Finset.range d, g (p + k) + δ
        else g (p + (1 + k) + d - 1)) = ∑ k ∈ Finset.range (n - p - d), g (p + d + k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp [show p + (1 + k) + d - 1 = p + d + k by omega]
    simp only [s1, s2, add_zero, lt_irrefl, ite_false, ite_true]
    ring

variable (G : InternalGrading R M ℤ) (q : ℤ)

/-- **Graded coderivations respect energy.** If the Koszul twist of parameter `q` preserves the
filtration and the Taylor map `f` raises energy by `δ`, its value on the empty word included, then
so does the graded coderivation with Taylor map `f`. -/
theorem gradedCoderiv_mem_energyFiltration (hτ : ∀ c x, x ∈ F c → G.koszulTwist q x ∈ F c)
    {f : TensorWords R M →ₗ[R] M} {δ : ℝ}
    (hf : ∀ c w, w ∈ energyFiltration R F c → f w ∈ F (c + δ)) {c : ℝ} {w : TensorWords R M}
    (hw : w ∈ energyFiltration R F c) :
    gradedCoderiv G f q w ∈ energyFiltration R F (c + δ) := by
  rw [gradedCoderiv_def, LinearMap.add_apply]
  refine add_mem ?_ (twistedInsert_mem_energyFiltration hτ
    (by simpa using hf 0 1 (one_mem_energyFiltration le_rfl)) hw)
  refine apply_mem_of_mem_energyFiltration (fun n x e hx hc ↦ ?_) hw
  refine energyFiltration_antitone (show c + δ ≤ ∑ i, e i + δ by linarith) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [extendReduced_of_zero]
    exact zero_mem _
  rw [extendReduced_of _ hn, ReducedTensorWords.gradedCoderiv_of_tprod, map_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  have htw : InternalGrading.twistedTuple G q x 0 p =
      fun i ↦ if i.val < p then G.koszulTwist q (x i) else x i := by
    funext i
    simp [InternalGrading.twistedTuple_apply]
  rw [htw]
  refine reducedInclusion_splice_mem_energyFiltration hx (fun i ↦ hτ _ _ (hx i)) p d
    fun hd hpd ↦ ?_
  rw [LinearMap.comp_apply, reducedInclusion_subword R x hd]
  refine hf _ _ ?_
  rw [subword_eq_of_tprod R x hpd]
  exact of_tprod_mem_energyFiltration (fun j ↦ hx _) le_rfl

end TensorWords

end TauCeti
