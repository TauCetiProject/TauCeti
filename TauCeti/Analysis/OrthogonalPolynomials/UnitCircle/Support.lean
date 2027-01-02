/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.MeasureTheory.OuterMeasure.Basic

/-!
# Verblunsky coefficients and the number of points carrying a measure

For a nonzero finite measure `μ` on the unit circle, the Verblunsky coefficients `α₀, ..., αₙ₋₁` lie
in the open unit disc exactly when every finite set carrying `μ` has more than `n` points. So the
first coefficient outside the open disc counts the points: `μ` is carried by `N + 1` points and by
no fewer if and only if `|αₙ| < 1` for `n < N` and `|α_N| = 1`, and `μ` is nontrivial if and only if
every coefficient lies in the open disc.

The link between the two is definiteness: every finite set carrying `μ` has at least `n` points
exactly when no nonzero polynomial of degree less than `n` has norm `0` in `L²(μ)`.

## Main statements

* `TauCeti.forall_le_card_iff_forall_degree_lt`: every finite set carrying `μ` has at least `n`
  points if and only if the inner product of `L²(μ)` is definite on the polynomials of degree less
  than `n`.
* `TauCeti.forall_lt_card_iff_forall_norm_verblunsky_lt_one`: every finite set carrying `μ` has more
  than `n` points if and only if `α₀, ..., αₙ₋₁` lie in the open unit disc.
* `TauCeti.isNontrivial_iff_forall_norm_verblunsky_lt_one`: a nonzero finite measure is nontrivial
  if and only if all its Verblunsky coefficients lie in the open unit disc.
* `TauCeti.isNontrivial_iff_forall_norm_verblunsky_ne_one`: it is nontrivial if and only if no
  Verblunsky coefficient has modulus one.
* `TauCeti.isNontrivial_iff_forall_polyInner_monicOP_self_ne_zero` and
  `TauCeti.eventually_polyInner_monicOP_self_eq_zero`: a finite measure is nontrivial if and only if
  every monic orthogonal polynomial has nonzero norm; for every measure carried by a finite set,
  those of large degree have norm `0`.
* `TauCeti.forall_norm_verblunsky_lt_one_and_norm_eq_one_iff` and
  `TauCeti.norm_verblunsky_of_card`: the measures carried by exactly `N + 1` points are those with
  `|αₙ| < 1` for `n < N` and `|α_N| = 1`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1, Theorem 2.1.
-/

public section

open Filter MeasureTheory Polynomial
open scoped ComplexOrder

namespace TauCeti

variable {μ : Measure Circle} {n : ℕ}

/-- Every finite set carrying the finite measure `μ` has at least `n` points if and only if no
nonzero polynomial of degree less than `n` has norm `0` in `L²(μ)`. -/
theorem forall_le_card_iff_forall_degree_lt [IsFiniteMeasure μ] :
    (∀ s : Finset Circle, μ (↑s)ᶜ = 0 → n ≤ s.card) ↔
      ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0 := by
  -- Both say that the Toeplitz section of size `n` of the moments of `μ` is positive definite.
  rw [← Measure.posDef_toeplitzSection_circleMoment_iff]
  refine ⟨fun hT p hp hp0 ↦ ?_, fun h ↦ .of_dotProduct_mulVec_pos
    (Measure.isHermitian_toeplitzSection_circleMoment μ n) fun x hx ↦
      ((Measure.posSemidef_toeplitzSection_circleMoment μ n).dotProduct_mulVec_nonneg x).lt_of_ne'
        fun h0 ↦ hx ?_⟩
  · by_contra hpne
    have hpn : ofFn n (toFn n p) = p :=
      ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hpne).2 hp)
    have hx : star (toFn n p) ≠ 0 := fun h ↦ hpne <| by
      rw [← hpn, star_eq_zero.1 h, map_zero]
    refine (hT.dotProduct_mulVec_pos hx).ne'
      ((Measure.star_dotProduct_toeplitzSection_circleMoment_mulVec_eq_zero_iff μ _).2 ?_)
    filter_upwards [ae_eval_eq_zero_of_polyInner_self_eq_zero hp0] with z hz
    rw [← hpn, eval_ofFn] at hz
    simpa using hz
  · have hzero := h (ofFn n (star x)) (ofFn_degree_lt _) <| by
      rw [polyInner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(Measure.star_dotProduct_toeplitzSection_circleMoment_mulVec_eq_zero_iff
        μ x).1 h0] with z hz
      have hz' : (ofFn n (star x)).eval (z : ℂ) = 0 := by simpa [eval_ofFn] using hz
      simp [hz']
    simpa using injective_ofFn n (hzero.trans (map_zero (ofFn n)).symm)

/-- For a nonzero finite measure, no nonzero polynomial of degree at most `n` has norm `0` in
`L²(μ)` if and only if the Verblunsky coefficients `α₀, ..., αₙ₋₁` lie in the open unit disc. -/
theorem forall_degree_lt_succ_iff_forall_norm_verblunsky_lt_one [IsFiniteMeasure μ] [NeZero μ] :
    (∀ p : ℂ[X], p.degree < (n + 1 : ℕ) → polyInner μ p p = 0 → p = 0) ↔
      ∀ j < n, ‖verblunsky μ j‖ < 1 := by
  induction n with
  | zero =>
    refine ⟨fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ p hp hp0 ↦ ?_⟩
    by_contra hpne
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1
      (Nat.lt_one_iff.1 ((natDegree_lt_iff_degree_lt hpne).2 hp))
    exact hpne (by simpa [polyInner_def, measureReal_eq_zero_iff, NeZero.ne μ] using hp0)
  | succ n ih =>
    have key (h : ∀ p : ℂ[X], p.degree < (n + 1 : ℕ) → polyInner μ p p = 0 → p = 0) :
        0 < (polyInner μ (monicOP μ (n + 1)) (monicOP μ (n + 1))).re ↔ ‖verblunsky μ n‖ < 1 := by
      have hpos : 0 < (polyInner μ (monicOP μ n) (monicOP μ n)).re :=
        re_polyInner_monicOP_self_pos h
      rw [polyInner_monicOP_succ_self_of_forall_degree_lt fun p hp ↦
          h p (hp.trans (by exact_mod_cast n.lt_succ_self)), Complex.re_ofReal_mul,
        mul_pos_iff_of_pos_right hpos, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
    rw [Nat.forall_lt_succ_right, ← ih]
    refine ⟨fun h ↦ ?_, fun ⟨h, hα⟩ p hp hp0 ↦ ?_⟩
    · have h' : ∀ p : ℂ[X], p.degree < (n + 1 : ℕ) → polyInner μ p p = 0 → p = 0 := fun p hp ↦
        h p (hp.trans (by exact_mod_cast (n + 1).lt_succ_self))
      exact ⟨h', (key h').1 (re_polyInner_monicOP_self_pos h)⟩
    · -- A monic multiple of `p` would have degree `n + 1` and smaller norm than `Φₙ₊₁`.
      by_contra hpne
      have hdeg : p.natDegree = n + 1 := by
        refine le_antisymm (Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hpne).2 hp)) ?_
        by_contra! hlt
        exact hpne (h p ((natDegree_lt_iff_degree_lt hpne).1 hlt) hp0)
      have hmonic : (C p.leadingCoeff⁻¹ * p).Monic := by
        rw [mul_comm]
        exact monic_mul_leadingCoeff_inv hpne
      have hle := polyInner_monicOP_le μ hmonic
        ((natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hpne))).trans hdeg)
      rw [polyInner_C_mul_left, polyInner_C_mul_right, hp0, mul_zero, mul_zero,
        Complex.zero_re] at hle
      exact hle.not_gt ((key h).2 hα)

/-- For a nonzero finite measure, every finite set carrying `μ` has more than `n` points if and only
if the Verblunsky coefficients `α₀, ..., αₙ₋₁` lie in the open unit disc. -/
theorem forall_lt_card_iff_forall_norm_verblunsky_lt_one [IsFiniteMeasure μ] [NeZero μ] :
    (∀ s : Finset Circle, μ (↑s)ᶜ = 0 → n < s.card) ↔ ∀ j < n, ‖verblunsky μ j‖ < 1 := by
  rw [← forall_degree_lt_succ_iff_forall_norm_verblunsky_lt_one,
    ← forall_le_card_iff_forall_degree_lt]
  simp only [Nat.succ_le_iff]

/-- A nonzero finite measure on the unit circle is nontrivial if and only if all its Verblunsky
coefficients lie in the open unit disc. -/
theorem isNontrivial_iff_forall_norm_verblunsky_lt_one [IsFiniteMeasure μ] [NeZero μ] :
    IsNontrivial μ ↔ ∀ n, ‖verblunsky μ n‖ < 1 :=
  ⟨norm_verblunsky_lt_one, fun h ↦ isNontrivial_iff.2 fun s hs ↦
    (forall_lt_card_iff_forall_norm_verblunsky_lt_one.2 (fun j _ ↦ h j) s hs).false⟩

/-- If the Verblunsky coefficients `α₀, ..., αₙ₋₁` lie in the open unit disc, then `αₙ` lies in the
closed unit disc. -/
theorem norm_verblunsky_le_one_of_forall_norm_lt_one (h : ∀ j < n, ‖verblunsky μ j‖ < 1) :
    ‖verblunsky μ n‖ ≤ 1 := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · simp [verblunsky_eq_zero_of_not_isFiniteMeasure hfin]
  rcases eq_zero_or_neZero μ with rfl | _
  · simp [verblunsky_def, monicOP_eq_X_pow_of_measureReal_univ_eq_zero (μ := 0) (by simp)]
  have hdef := forall_degree_lt_succ_iff_forall_norm_verblunsky_lt_one.2 h
  have h₁ := polyInner_self_nonneg μ (monicOP μ (n + 1))
  rw [polyInner_monicOP_succ_self_of_forall_degree_lt fun p hp ↦
    hdef p (hp.trans (by exact_mod_cast n.lt_succ_self)), Complex.re_ofReal_mul,
    mul_nonneg_iff_of_pos_right (re_polyInner_monicOP_self_pos hdef), sub_nonneg,
    sq_le_one_iff₀ (norm_nonneg _)] at h₁
  exact h₁

/-- A nonzero finite measure on the unit circle is nontrivial if and only if none of its Verblunsky
coefficients has modulus one: the first coefficient outside the open unit disc has modulus one. -/
theorem isNontrivial_iff_forall_norm_verblunsky_ne_one [IsFiniteMeasure μ] [NeZero μ] :
    IsNontrivial μ ↔ ∀ n, ‖verblunsky μ n‖ ≠ 1 := by
  refine isNontrivial_iff_forall_norm_verblunsky_lt_one.trans
    ⟨fun h n ↦ (h n).ne, fun h n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih => exact (norm_verblunsky_le_one_of_forall_norm_lt_one ih).lt_of_ne (h n)

/-- A finite measure on the unit circle is nontrivial if and only if all its monic orthogonal
polynomials have nonzero norm. -/
theorem isNontrivial_iff_forall_polyInner_monicOP_self_ne_zero [IsFiniteMeasure μ] :
    IsNontrivial μ ↔ ∀ n, polyInner μ (monicOP μ n) (monicOP μ n) ≠ 0 := by
  refine ⟨fun hμ n ↦ mt hμ.polyInner_self_eq_zero_iff.1 (monicOP_monic μ n).ne_zero,
    fun h ↦ isNontrivial_iff.2 fun s hs ↦ ?_⟩
  -- The monic polynomial with the zero set `s` has norm `0`.
  let p : ℂ[X] := ∏ z ∈ s, (X - C (z : ℂ))
  have hp : polyInner μ p p = 0 := by
    rw [polyInner_def]
    refine integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 hs).mono fun z hz ↦ ?_)
    have hz' : p.eval (z : ℂ) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (by simpa using hz) (by simp)
    simp [hz']
  have hle := polyInner_monicOP_le μ (P := p) (monic_prod_X_sub_C _ s)
    (natDegree_finsetProd_X_sub_C_eq_card s _)
  rw [hp] at hle
  exact (re_polyInner_self_pos_iff.2 (h _)).not_ge hle

/-- If a finite set carries the measure `μ`, then the monic orthogonal polynomials of all
sufficiently large degrees have norm `0`. -/
theorem eventually_polyInner_monicOP_self_eq_zero (hμ : ¬IsNontrivial μ) :
    ∀ᶠ n in atTop, polyInner μ (monicOP μ n) (monicOP μ n) = 0 := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · exact .of_forall fun n ↦ by rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hfin,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hfin]
  obtain ⟨N, hN⟩ : ∃ N, polyInner μ (monicOP μ N) (monicOP μ N) = 0 := by
    simpa [isNontrivial_iff_forall_polyInner_monicOP_self_ne_zero] using hμ
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra h
  refine (re_polyInner_self_pos_iff.2 h).not_ge
    ((antitone_re_polyInner_monicOP_self μ hn).trans_eq ?_)
  simp [hN]

/-- The nonzero finite measure `μ` is carried by `N + 1` points and by no fewer if and only if its
Verblunsky coefficients satisfy `|αₙ| < 1` for `n < N` and `|α_N| = 1`. -/
theorem forall_norm_verblunsky_lt_one_and_norm_eq_one_iff [IsFiniteMeasure μ] [NeZero μ] {N : ℕ} :
    ((∀ n < N, ‖verblunsky μ n‖ < 1) ∧ ‖verblunsky μ N‖ = 1) ↔
      (∃ s : Finset Circle, s.card = N + 1 ∧ μ (↑s)ᶜ = 0) ∧
        ∀ t : Finset Circle, μ (↑t)ᶜ = 0 → N + 1 ≤ t.card := by
  have hN := forall_lt_card_iff_forall_norm_verblunsky_lt_one (μ := μ) (n := N)
  have hN1 := forall_lt_card_iff_forall_norm_verblunsky_lt_one (μ := μ) (n := N + 1)
  rw [Nat.forall_lt_succ_right] at hN1
  constructor
  · rintro ⟨hlt, heq⟩
    obtain ⟨s, hs0, hs⟩ : ∃ s : Finset Circle, μ (↑s)ᶜ = 0 ∧ s.card ≤ N + 1 := by
      by_contra! h
      exact (hN1.1 h).2.ne heq
    exact ⟨⟨s, hs.antisymm (hN.2 hlt s hs0), hs0⟩, hN.2 hlt⟩
  · rintro ⟨⟨s, hs, hs0⟩, hmin⟩
    have hlt := hN.1 hmin
    exact ⟨hlt, (norm_verblunsky_le_one_of_forall_norm_lt_one hlt).eq_of_not_lt fun h ↦
      (hN1.2 ⟨hlt, h⟩ s hs0).ne' hs⟩

/-- If a nonzero finite measure is carried by a set of `N + 1` points and by no smaller set, then
`|αₙ| < 1` for `n < N` and `|α_N| = 1`. -/
theorem norm_verblunsky_of_card [IsFiniteMeasure μ] [NeZero μ] {s : Finset Circle}
    (hs : μ (↑s)ᶜ = 0) (hmin : ∀ t : Finset Circle, μ (↑t)ᶜ = 0 → s.card ≤ t.card) {N : ℕ}
    (hN : s.card = N + 1) : (∀ n < N, ‖verblunsky μ n‖ < 1) ∧ ‖verblunsky μ N‖ = 1 :=
  forall_norm_verblunsky_lt_one_and_norm_eq_one_iff.2 ⟨⟨s, hN, hs⟩, fun t ht ↦ hN ▸ hmin t ht⟩

/-- The Verblunsky products decrease even for finite support. Once a coefficient has modulus
one, all subsequent products vanish. -/
theorem _root_.MeasureTheory.Measure.antitone_verblunskyProd (μ : Measure Circle) :
    Antitone (verblunskyProd μ) := by
  have aux (n : ℕ) : verblunskyProd μ n = 0 ∨ ∀ j < n, ‖verblunsky μ j‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [verblunskyProd_succ]
      rcases ih with h | h
      · simp [h]
      rcases (norm_verblunsky_le_one_of_forall_norm_lt_one h).eq_or_lt with he | hl
      · simp [he]
      exact Or.inr (Nat.forall_lt_succ_right.2 ⟨h, hl⟩)
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [verblunskyProd_succ]
  refine mul_le_of_le_one_right ?_ (sub_le_self _ (sq_nonneg _))
  rcases aux n with h | h
  · exact h.ge
  rw [verblunskyProd_def]
  exact Finset.prod_nonneg fun j hj ↦ sub_nonneg.2
    (pow_le_one₀ (norm_nonneg _) (h j (Finset.mem_range.1 hj)).le)

/-! ## Measures carried by a finite set -/

open Filter Topology

/-- If the finite set `s` carries `μ`, then `polyInner μ Φₙ Φₙ` vanishes for `n ≥ s.card`
by comparison with a multiple of `∏ (X - ζ)`. For finite `μ` this gives zero `L²(μ)` norm. -/
theorem polyInner_monicOP_self_eq_zero {s : Finset Circle} (hs : μ (↑s)ᶜ = 0) {n : ℕ}
    (hn : s.card ≤ n) : polyInner μ (monicOP μ n) (monicOP μ n) = 0 := by
  let p : ℂ[X] := X ^ (n - s.card) * Lagrange.nodal s (fun ζ : Circle ↦ (ζ : ℂ))
  have hp : p.Monic := (monic_X_pow _).mul Lagrange.nodal_monic
  have hdeg : p.natDegree = n := by
    rw [(monic_X_pow _).natDegree_mul Lagrange.nodal_monic, natDegree_X_pow,
      Lagrange.natDegree_nodal, Nat.sub_add_cancel hn]
  have hp0 : polyInner μ p p = 0 := by
    rw [polyInner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 hs] with z hz
    have hz : p.eval (z : ℂ) = 0 := by
      unfold p
      rw [eval_mul, Lagrange.eval_nodal_at_node (v := fun ζ : Circle ↦ (ζ : ℂ))
        (show z ∈ s by simpa using hz),
        mul_zero]
    simp [hz]
  have h := polyInner_monicOP_le μ hp hdeg
  rw [hp0, Complex.zero_re] at h
  rw [polyInner_self_eq_integral_norm_sq] at h ⊢
  rw [Complex.ofReal_re] at h
  rw [h.antisymm (integral_nonneg fun _ ↦ by positivity), Complex.ofReal_zero]

/-- A nonzero finite measure carried by a finite set is carried by the set `s` of its atoms, and
`Xⁿ - Φₙ` with `n ≥ card s` interpolates `zⁿ` at the points of `s`. So the constant coefficient of
`Φₙ` is the negative of a combination of the numbers `ζⁿ` with `ζ ∈ s`, with weights
given by the Lagrange basis polynomials at `0`. These weights sum to `1`. -/
private theorem exists_coeff_zero_monicOP_eq_neg_sum [IsFiniteMeasure μ] [NeZero μ]
    (h : ¬IsNontrivial μ) :
    ∃ (s : Finset Circle) (b : Circle → ℂ), ∑ ζ ∈ s, b ζ = 1 ∧
      ∀ n, s.card ≤ n → (monicOP μ n).coeff 0 = -∑ ζ ∈ s, (ζ : ℂ) ^ n * b ζ := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Finset Circle, μ (↑t)ᶜ = 0 := by
    simpa only [isNontrivial_iff, not_forall, not_not] using h
  obtain ⟨s, -, hs, hatom⟩ := exists_finset_subset_measure_compl_eq_zero ht
  have hne : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 (by simpa using hs))
  have hinj : Set.InjOn (fun z : Circle ↦ (z : ℂ)) s := fun _ _ _ _ h ↦ Circle.ext h
  refine ⟨s, fun ζ ↦ (Lagrange.basis s (fun z : Circle ↦ (z : ℂ)) ζ).eval 0, ?_, fun n hn ↦ ?_⟩
  · simpa [eval_finsetSum] using congrArg (eval 0) (Lagrange.sum_basis hinj hne)
  have hdeg : (X ^ n - monicOP μ n).degree < (s.card : WithBot ℕ) := by
    have h : X ^ n - monicOP μ n = ∑ k : Fin n,
        C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
          monicOP μ k := by rw [monicOP_def, sub_sub_cancel]
    rw [h]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ ↦ ?_)
    rcases lt_or_ge (k : ℕ) s.card with hk | hk
    · rw [← smul_eq_C_mul]
      refine (degree_smul_le _ _).trans_lt ?_
      rw [degree_monicOP]
      exact_mod_cast hk
    · rw [polyInner_monicOP_self_eq_zero hs hk, div_zero, C_0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe _
  have heval : ∀ ζ ∈ s, (X ^ n - monicOP μ n).eval (ζ : ℂ) = (ζ : ℂ) ^ n := fun ζ hζ ↦ by
    have h := ae_eval_eq_zero_of_polyInner_self_eq_zero (polyInner_monicOP_self_eq_zero hs hn)
    have h0 := h.self_of_ae_of_measure_singleton_ne_zero (hatom ζ hζ)
    simp [h0]
  have h := congrArg (eval 0) (Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg heval)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  simp only [eval_sub, eval_pow, eval_X, zero_pow (hne.card_pos.trans_le hn).ne', zero_sub,
    eval_mul, eval_C] at h
  rw [coeff_zero_eq_eval_zero, ← h, neg_neg]

/-- The Verblunsky coefficients of a nonzero finite measure carried by a finite set do not tend to
`0`: eventually `αₙ = conj(F(gⁿ⁺¹))` for a continuous function on a compact group with
`F(1) = 1`, and `1` is a cluster point of the powers of `g`. -/
theorem not_tendsto_norm_verblunsky [IsFiniteMeasure μ] [NeZero μ] (h : ¬IsNontrivial μ) :
    ¬Tendsto (fun n ↦ ‖verblunsky μ n‖) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨s, b, hb, hcoeff⟩ := exists_coeff_zero_monicOP_eq_neg_sum h
  let F : (Circle → Circle) → ℂ := fun x ↦ ∑ ζ ∈ s, (x ζ : ℂ) * b ζ
  have hF : Continuous F := by fun_prop
  have hF1 : F 1 = 1 := by simpa [F] using hb
  have hF0 : Tendsto (fun n ↦ F (id ^ n)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_zero_iff_norm_tendsto_zero.2
      (hlim.congr' ?_))
    filter_upwards [eventually_ge_atTop s.card] with n hn
    rw [verblunsky_def, norm_neg, RCLike.norm_conj, hcoeff _ (hn.trans n.le_succ),
      norm_neg]
    simp [F]
  have hcl := (mapClusterPt_one_atTop_pow (id : Circle → Circle)).continuousAt_comp hF.continuousAt
  have := ClusterPt.mono hcl hF0
  exact one_ne_zero (hF1.symm.trans (eq_of_nhds_neBot this))

end TauCeti
