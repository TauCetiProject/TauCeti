/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DivByMonic
public import TauCeti.NumberTheory.Transcendental.Baker.MDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Schwarz's lemma for Cartesian products

Let `E₁, …, Eₙ` be finite subsets of the closed disc of radius `r` in `ℂ`, each with at least `S₁`
elements, and let `f : ℂⁿ → ℂ` be an entire function whose mixed partial derivatives `D^σ f`
(`TauCeti.Baker.mDeriv`) of order `σᵢ < S₀` in each variable vanish on the grid `E₁ × ⋯ × Eₙ`.
*Schwarz's lemma for Cartesian products* bounds `f` on the closed polydisc of radius `r` by its
size on the closed polydisc of radius `R ≥ 18ⁿ r`:

  `|f|_r ≤ (18ⁿ r / R) ^ (S₀ S₁) |f|_R`

(`TauCeti.Baker.norm_le_pow_mul_of_mDeriv_eq_zero`). This is the extrapolation step of the
transcendence method of Schneider, Lang and Baker in several variables: an auxiliary function
that vanishes to high order on a large grid is very small on a polydisc.

The bound comes from a division of `f` by one-variable polynomials. Let `P₁, …, Pₙ ∈ ℂ[X]` be
monic with roots in the closed disc of radius `r`, with `5 r ≤ R`, and suppose that `D^σ f (ξ) = 0`
whenever each `σᵢ` is less than the multiplicity of `ξᵢ` as a root of `Pᵢ`. Then

  `f z = ∑ᵢ Pᵢ(zᵢ) gᵢ(z)`, with `gᵢ` entire and `|gᵢ|_R ≤ 3 ^ (∑ⱼ deg Pⱼ) R ^ (-deg Pᵢ) |f|_R`

(`TauCeti.Baker.exists_eq_sum_eval_mul_of_mDeriv_eq_zero`). This is the case of Waldschmidt's
Lemma 4.8 in which the remainder `f₀` vanishes, with the constant `3 ^ (∑ⱼ deg Pⱼ)` in place of
Waldschmidt's `9 ^ (n maxⱼ deg Pⱼ)`. It follows by dividing by `Pᵢ(zᵢ)` in one variable after
another (`TauCeti.partialDivByMonic`): the remainder modulo `Pᵢ(zᵢ)` inherits the vanishing of `f`
in the other variables, since derivatives in those variables commute with it
(`TauCeti.Baker.mDeriv_partialModByMonic`) and its value at a point only depends on the
derivatives of `f` in the `i`-th variable where the `i`-th coordinate is a root of `Pᵢ`
(`TauCeti.partialModByMonic_apply_eq_zero`). For Schwarz's lemma, `Pᵢ = ∏_{ζ ∈ Eᵢ} (X - ζ) ^ S₀`
is bounded by `(2 r) ^ (S₀ S₁)` on the disc of radius `r`, and `n 2 ^ p 3 ^ (n p) ≤ 18 ^ (n p)` for
`p = S₀ S₁ ≥ 1`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §4.3, Proposition 4.7 (p. 122), Lemma 4.8
  (pp. 123–126) and the proof of Proposition 4.7 (pp. 129–130).
-/

public section

open Function Finset Polynomial

namespace TauCeti.Baker

variable {n : ℕ}

/-- The mixed partial derivatives `D^σ` that do not differentiate in the `i`-th variable commute
with the remainder modulo `P(zᵢ)` on entire functions. -/
theorem mDeriv_partialModByMonic {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {i : Fin n}
    (P : ℂ[X]) {σ : Fin n → ℕ} (hσ : σ i = 0) :
    mDeriv σ (partialModByMonic i f P) = partialModByMonic i (mDeriv σ f) P := by
  induction σ using Pi.single_induction generalizing f with
  | zero => simp
  | add σ τ hσ' hτ' =>
    rw [Pi.add_apply, Nat.add_eq_zero_iff] at hσ
    rw [← mDeriv_mDeriv (differentiable_partialModByMonic hf i P), hτ' hf hσ.2,
      hσ' (differentiable_mDeriv hf τ) hσ.1, mDeriv_mDeriv hf]
  | single j k =>
    rcases eq_or_ne j i with rfl | hji
    · rw [Pi.single_eq_same] at hσ
      simp [hσ]
    · have h (g : (Fin n → ℂ) → ℂ) (hg : Differentiable ℂ g) :
          mDeriv (Pi.single j k) g = (partialDeriv j)^[k] g := by
        simpa using (iterate_partialDeriv_mDeriv hg 0 j k).symm
      rw [h _ (differentiable_partialModByMonic hf i P), h f hf,
        iterate_partialDeriv_partialModByMonic_of_ne hf hji]

variable {P : Fin n → ℂ[X]} {r R : ℝ}

/-- The division of `f` by `Pᵢ(zᵢ)` for the coordinates `i ∈ s`, one after another, when the
derivatives `D^σ f` in these coordinates vanish to the orders prescribed by the roots of the `Pᵢ`.
-/
private theorem exists_eq_sum_eval_mul_of_mDeriv_eq_zero_aux (hP : ∀ i, (P i).Monic)
    (hroots : ∀ i, ∀ ζ ∈ (P i).roots, ‖ζ‖ ≤ r) (hR : 0 < R) (hrR : 5 * r ≤ R)
    (s : Finset (Fin n)) {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ w : Fin n → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M)
    (hvan : ∀ ξ σ, (∀ i ∉ s, σ i = 0) → (∀ i ∈ s, σ i < rootMultiplicity (ξ i) (P i)) →
      mDeriv σ f ξ = 0) :
    ∃ g : Fin n → (Fin n → ℂ) → ℂ, (∀ i, Differentiable ℂ (g i)) ∧
      (∀ z, f z = ∑ i ∈ s, (P i).eval (z i) * g i z) ∧
      ∀ i ∈ s, ∀ z : Fin n → ℂ, ‖z‖ ≤ R →
        ‖g i z‖ ≤ 3 ^ (∑ j ∈ s, (P j).natDegree) / R ^ (P i).natDegree * M := by
  induction s using Finset.induction_on generalizing f M with
  | empty =>
    refine ⟨0, fun _ ↦ differentiable_const 0, fun z ↦ ?_, by simp⟩
    simpa using hvan z 0 (fun _ _ ↦ rfl) (by simp)
  | insert i t hit ih =>
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR.le))
    -- The remainder `f₁` of `f` modulo `Pᵢ(zᵢ)` vanishes as required by the coordinates in `t`.
    have hvan₁ : ∀ ξ σ, (∀ j ∉ t, σ j = 0) → (∀ j ∈ t, σ j < rootMultiplicity (ξ j) (P j)) →
        mDeriv σ (partialModByMonic i f (P i)) ξ = 0 := by
      intro ξ σ hσ hσt
      have hσi : σ i = 0 := hσ i hit
      rw [mDeriv_partialModByMonic hf _ hσi]
      refine partialModByMonic_apply_eq_zero (hP i) (differentiable_mDeriv hf σ)
        fun ζ κ hκ ↦ ?_
      rw [iterate_partialDeriv_mDeriv hf]
      refine hvan _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · rw [mem_insert, not_or] at hj
        simp [hσ j hj.2, hj.1]
      · rcases mem_insert.1 hj with rfl | hj
        · simpa [hσi] using hκ
        · have hji : j ≠ i := ne_of_mem_of_not_mem hj hit
          simpa [hji] using hσt j hj
    obtain ⟨g, hg, hfg, hgle⟩ := ih (differentiable_partialModByMonic hf i (P i))
      (fun w hw ↦ norm_partialModByMonic_le_of_five_mul_le (hP i) hf (hroots i) hR hrR hM hw)
      hvan₁
    have hsum : ∑ j ∈ insert i t, (P j).natDegree = (P i).natDegree + ∑ j ∈ t, (P j).natDegree :=
      sum_insert hit
    refine ⟨update g i (partialDivByMonic i f (P i)), fun j ↦ ?_, fun z ↦ ?_,
      fun j hj z hz ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using differentiable_partialDivByMonic hf j (P j)
      · simpa [hj] using hg j
    · rw [sum_insert hit, update_self, ← partialModByMonic_add_smul_partialDivByMonic i f (P i) z,
        hfg z, smul_eq_mul, add_comm]
      congr 1
      exact sum_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hj hit)]
    · rcases mem_insert.1 hj with rfl | hj
      · rw [update_self]
        refine (norm_partialDivByMonic_le_of_five_mul_le hf (hroots j) hR hrR hM hz).trans ?_
        rw [div_pow, hsum, pow_add]
        gcongr
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      · rw [update_of_ne (ne_of_mem_of_not_mem hj hit)]
        refine (hgle j hj z hz).trans (le_of_eq ?_)
        rw [hsum, pow_add]
        ring

/-- **Division by polynomials in each variable** (Waldschmidt, Lemma 4.8, in the case of a zero
remainder). Let `P₁, …, Pₙ ∈ ℂ[X]` be monic with roots in the closed disc of radius `r`, let
`5 r ≤ R` with `R > 0`, and let `f : ℂⁿ → ℂ` be entire with `‖f‖ ≤ M` on the closed polydisc of
radius `R`. If `D^σ f (ξ) = 0` whenever each `σᵢ` is less than the multiplicity of `ξᵢ` as a root
of `Pᵢ`, then `f z = ∑ᵢ Pᵢ(zᵢ) gᵢ(z)` for entire `gᵢ` bounded by `3 ^ (∑ⱼ deg Pⱼ) R ^ (-deg Pᵢ) M`
on that polydisc. -/
theorem exists_eq_sum_eval_mul_of_mDeriv_eq_zero (hP : ∀ i, (P i).Monic)
    (hroots : ∀ i, ∀ ζ ∈ (P i).roots, ‖ζ‖ ≤ r) (hR : 0 < R) (hrR : 5 * r ≤ R)
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ w : Fin n → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M)
    (hvan : ∀ ξ σ, (∀ i, σ i < rootMultiplicity (ξ i) (P i)) → mDeriv σ f ξ = 0) :
    ∃ g : Fin n → (Fin n → ℂ) → ℂ, (∀ i, Differentiable ℂ (g i)) ∧
      (∀ z, f z = ∑ i, (P i).eval (z i) * g i z) ∧
      ∀ i, ∀ z : Fin n → ℂ, ‖z‖ ≤ R →
        ‖g i z‖ ≤ 3 ^ (∑ j, (P j).natDegree) / R ^ (P i).natDegree * M := by
  obtain ⟨g, hg, hfg, hgle⟩ := exists_eq_sum_eval_mul_of_mDeriv_eq_zero_aux hP hroots hR hrR univ
    hf hM fun ξ σ _ hσ ↦ hvan ξ σ fun i ↦ hσ i (mem_univ i)
  exact ⟨g, hg, hfg, fun i ↦ hgle i (mem_univ i)⟩

/-- The numerical inequality `n 2 ^ p 3 ^ (n p) ≤ 18 ^ (n p)` for `p ≥ 1` behind the constant of
Schwarz's lemma for Cartesian products. -/
private theorem mul_two_pow_mul_three_pow_le {p : ℕ} (hp : 0 < p) :
    n * 2 ^ p * 3 ^ (n * p) ≤ (18 ^ n) ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h₁ : n ≤ 3 ^ (n * p) := (Nat.lt_pow_self (by norm_num)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right n hp))
  have h₂ : 2 ^ p ≤ 2 ^ (n * p) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left p hn)
  calc n * 2 ^ p * 3 ^ (n * p) ≤ 3 ^ (n * p) * 2 ^ (n * p) * 3 ^ (n * p) := by gcongr
    _ = (18 ^ n) ^ p := by
      rw [← pow_mul, show (18 : ℕ) = 3 * 2 * 3 by norm_num, mul_pow, mul_pow]

/-- On the closed disc of radius `r`, the polynomial `∏_{ζ ∈ E} (X - ζ) ^ S₀` with roots in that
disc is bounded by `(2 r) ^ (S₀ #E)`. -/
private theorem norm_eval_prod_X_sub_C_pow_le {E : Finset ℂ} (hE : ∀ ζ ∈ E, ‖ζ‖ ≤ r) (S₀ : ℕ)
    {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖((∏ ζ ∈ E, (X - C ζ)) ^ S₀).eval x‖ ≤ (2 * r) ^ (S₀ * #E) := by
  rw [eval_pow, norm_pow, pow_mul']
  gcongr
  rw [eval_prod, norm_prod]
  calc ∏ ζ ∈ E, ‖eval x (X - C ζ)‖ ≤ ∏ _ζ ∈ E, 2 * r :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ζ hζ ↦ by
          rw [eval_sub, eval_X, eval_C, two_mul]
          exact (norm_sub_le _ _).trans (add_le_add hx (hE ζ hζ))
    _ = (2 * r) ^ #E := prod_const _

/-- The final estimate of Schwarz's lemma for Cartesian products: if `‖Qᵢ‖ ≤ (2 r) ^ p` and
`‖Gᵢ‖ ≤ 3 ^ (n p) R ^ (-p) M` for `i < n`, with `p ≥ 1`, then `‖∑ᵢ Qᵢ Gᵢ‖ ≤ (18ⁿ r / R) ^ p M`. -/
private theorem norm_sum_mul_le {Q G : Fin n → ℂ} {p : ℕ} (hp : 0 < p) (hr : 0 ≤ r) (hR : 0 < R)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ i, ‖Q i‖ ≤ (2 * r) ^ p)
    (hG : ∀ i, ‖G i‖ ≤ 3 ^ (n * p) / R ^ p * M) :
    ‖∑ i, Q i * G i‖ ≤ (18 ^ n * r / R) ^ p * M := by
  have hnum : ((n * 2 ^ p * 3 ^ (n * p) : ℕ) : ℝ) ≤ ((18 ^ n) ^ p : ℕ) := by
    exact_mod_cast mul_two_pow_mul_three_pow_le hp
  calc ‖∑ i, Q i * G i‖ ≤ ∑ _i : Fin n, (2 * r) ^ p * (3 ^ (n * p) / R ^ p * M) :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hQ i) (hG i) (norm_nonneg _) (by positivity))
    _ = ((n * 2 ^ p * 3 ^ (n * p) : ℕ) : ℝ) * (r / R) ^ p * M := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, mul_pow]
      push_cast
      ring
    _ ≤ ((18 ^ n) ^ p : ℕ) * (r / R) ^ p * M := by gcongr
    _ = (18 ^ n * r / R) ^ p * M := by
      push_cast
      rw [mul_div_assoc, mul_pow]

/-- **Schwarz's lemma for Cartesian products** (Waldschmidt, Proposition 4.7). Let
`E₁, …, Eₙ ⊆ ℂ` be finite sets with at least `S₁` elements each, all in the closed disc of radius
`r`, and let `R > 0` with `18ⁿ r ≤ R`. Let `f : ℂⁿ → ℂ` be entire with `‖f‖ ≤ M` on the closed
polydisc of radius `R`, and suppose `D^σ f (ξ) = 0` for every `ξ ∈ E₁ × ⋯ × Eₙ` and every
multi-index `σ` with `σᵢ < S₀` for all `i`. Then `‖f z‖ ≤ (18ⁿ r / R) ^ (S₀ S₁) M` for every `z`
in the closed polydisc of radius `r`. -/
theorem norm_le_pow_mul_of_mDeriv_eq_zero {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f)
    {E : Fin n → Finset ℂ} {S₀ S₁ : ℕ} (hE : ∀ i, S₁ ≤ #(E i)) (hEr : ∀ i, ∀ ζ ∈ E i, ‖ζ‖ ≤ r)
    (hR : 0 < R) (hrR : 18 ^ n * r ≤ R) {M : ℝ} (hM : ∀ w : Fin n → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M)
    (hvan : ∀ ξ : Fin n → ℂ, (∀ i, ξ i ∈ E i) → ∀ σ : Fin n → ℕ, (∀ i, σ i < S₀) →
      mDeriv σ f ξ = 0)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ (18 ^ n * r / R) ^ (S₀ * S₁) * M := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR.le))
  have hzR : ‖z‖ ≤ R := hz.trans ((le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))).trans hrR)
  rcases Nat.eq_zero_or_pos (S₀ * S₁) with hp | hp
  · -- Without vanishing conditions this is the maximum modulus bound `‖f‖_r ≤ ‖f‖_R`.
    rw [hp, pow_zero, one_mul]
    exact hM z hzR
  obtain _ | n := n
  · -- On `ℂ⁰`, which is a point, the vanishing of `f` on the grid is the vanishing of `f`.
    have : f z = 0 := by
      rw [← mDeriv_zero f]
      exact hvan z (fun i ↦ i.elim0) 0 fun i ↦ i.elim0
    rw [this, norm_zero]
    positivity
  -- Divide by `Pᵢ(zᵢ)`, where `Pᵢ = ∏_{ζ ∈ E'ᵢ} (X - ζ) ^ S₀` for `S₁`-element subsets `E'ᵢ ⊆ Eᵢ`.
  choose E' hE'E hE'card using fun i ↦ exists_subset_card_eq (hE i)
  set P : Fin (n + 1) → ℂ[X] := fun i ↦ (∏ ζ ∈ E' i, (X - C ζ)) ^ S₀ with hP_def
  have hroots (i) : (P i).roots = S₀ • (E' i).val := by
    rw [hP_def, roots_pow, roots_prod_X_sub_C]
  have hdeg (i) : (P i).natDegree = S₀ * S₁ := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, hroots, Multiset.card_nsmul, card_val, hE'card]
  have h5 : 5 * r ≤ R := le_trans (mul_le_mul_of_nonneg_right
    ((by norm_num : (5 : ℝ) ≤ 18).trans (le_self_pow₀ (by norm_num) n.succ_ne_zero)) hr) hrR
  -- `σᵢ` is less than the multiplicity of `ξᵢ` as a root of `Pᵢ` iff `ξᵢ ∈ E'ᵢ` and `σᵢ < S₀`.
  have hvanP (ξ : Fin (n + 1) → ℂ) (σ) (hσ : ∀ i, σ i < rootMultiplicity (ξ i) (P i)) :
      mDeriv σ f ξ = 0 := by
    have hσ' (i) : ξ i ∈ E i ∧ σ i < S₀ := by
      have h := hσ i
      rw [← count_roots, hroots, Multiset.count_nsmul,
        Multiset.count_eq_of_nodup (E' i).nodup] at h
      split_ifs at h with hmem
      · exact ⟨hE'E i hmem, by simpa using h⟩
      · simp at h
    exact hvan ξ (fun i ↦ (hσ' i).1) σ fun i ↦ (hσ' i).2
  obtain ⟨g, -, hfg, hgle⟩ := exists_eq_sum_eval_mul_of_mDeriv_eq_zero (P := P)
    (fun i ↦ (monic_prod_of_monic _ _ fun ζ _ ↦ monic_X_sub_C ζ).pow S₀)
    (fun i ζ hζ ↦ hEr i ζ (hE'E i (Multiset.mem_of_mem_nsmul (hroots i ▸ hζ)))) hR h5 hf hM hvanP
  have hsum : ∑ j, (P j).natDegree = (n + 1) * (S₀ * S₁) := by simp [hdeg]
  rw [hfg z]
  refine norm_sum_mul_le hp hr hR hM0 (fun i ↦ ?_) fun i ↦ ?_
  · simp only [hP_def]
    rw [← hE'card i]
    exact norm_eval_prod_X_sub_C_pow_le (fun ζ hζ ↦ hEr i ζ (hE'E i hζ)) S₀
      ((norm_le_pi_norm z i).trans hz)
  · have h := hgle i z hzR
    rwa [hsum, hdeg] at h

end TauCeti.Baker
