/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finsupp.Indicator

/-!
# Formal threshold slope factorization of skew Laurent operators

Over a division ring `K` with a sequentially complete `ℤ`-invariant additive valuation `v`, any
skew Laurent operator `P ∈ K[Φ, Φ⁻¹; σ]` with singleton Newton face `{d}` at geometric slope `γ`
factors uniquely as `P = Q * R` (`Q` supported in `≥ 0` of face `{0}`; `R` supported in `≤ d`
with `R_d = 1` of face `{d}`), and symmetrically as `P = R' * Q'` (`Q'` with constant term `1`).
At every geometric slope, each factor carries the slopes on one side of `γ` and has multiplicity
zero on the other.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §§2.2.2–2.3.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci. Toulouse
  Math. (6) **16** (2007), §§1.3–1.4, Proposition 1.3 and Corollary 1.5.
-/

public noncomputable section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

section WindowLimit

private theorem exists_nat_le_add_nat_succ_mul {ε : ℝ} (hε : 0 < ε) (c M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, M ≤ c + (n + 1 : ℕ) * ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - c) / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hleN : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ n + 1)
  have hlt : M - c < (n + 1 : ℕ) * ε := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hleN)
  linarith

/-- A sequence of skew Laurent operators supported in a fixed finite window `[a, b]` whose
consecutive differences satisfy linearly growing tilted valuation bounds converges in the tilted
valuation topology to an operator supported in `[a, b]`. -/
theorem exists_limit_of_isTiltedBound_succ {K : Type*} [Ring K]
    {v : AddValuation K (WithTop ℝ)}
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    {a b : ℤ} {γ c ε : ℝ} (hε : 0 < ε) {F : ℕ → SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hsupp : ∀ m (i : ℤ), i < a ∨ b < i → (F m).coeff (ofAdd i) = 0)
    (hstep : ∀ m : ℕ, IsTiltedBound v γ (c + (m + 1 : ℕ) * ε) (F (m + 1) - F m)) :
    ∃ L : SkewMonoidAlgebra K (Multiplicative ℤ),
      (∀ i : ℤ, i < a ∨ b < i → L.coeff (ofAdd i) = 0) ∧
      ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (L - F n) := by
  classical
  have hlim (i : ℤ) : ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (M : WithTop ℝ) ≤ v (x - (F n).coeff (ofAdd i)) :=
    hcomplete (fun m ↦ (F m).coeff (ofAdd i)) fun M ↦ by
      obtain ⟨N, hN⟩ := exists_nat_le_add_nat_succ_mul hε (c + γ * i) M
      refine ⟨N, fun n hn ↦ ?_⟩
      have hs := (hstep n).le i
      rw [coeff_sub, Finsupp.sub_apply] at hs
      exact le_trans (WithTop.coe_le_coe.mpr (by linarith [hN n hn])) hs
  choose lim hlim using hlim
  let L : SkewMonoidAlgebra K (Multiplicative ℤ) :=
    ofCoeff (Finsupp.indicator ((Finset.Icc a b).image ofAdd) fun x _ ↦ lim x.toAdd)
  have hL_coeff (i : ℤ) : L.coeff (ofAdd i) = if i ∈ Finset.Icc a b then lim i else 0 := by
    have him : ofAdd i ∈ (Finset.Icc a b).image ofAdd ↔ i ∈ Finset.Icc a b := by
      simp [ofAdd.injective.eq_iff]
    dsimp [L]
    rw [Finsupp.indicator_apply]
    simp [him]
  refine ⟨L, fun i hi ↦ by
      rw [hL_coeff, ite_eq_right fun h ↦ by simp [Finset.mem_Icc] at h; omega], fun M ↦ ?_⟩
  choose N hN using fun i : ℤ ↦ hlim i (M + γ * i)
  refine ⟨Finset.sup (Finset.Icc a b) N, fun n hn ↦ isTiltedBound_iff.mpr fun i ↦ ?_⟩
  rw [coeff_sub, Finsupp.sub_apply, hL_coeff]
  split_ifs with hi
  · exact hN i n (le_trans (Finset.le_sup hi) hn)
  · rw [hsupp n i (by simp [Finset.mem_Icc] at hi; omega), sub_zero, v.map_zero]
    exact le_top

/-- If `Qm → Q`, `Rm → R`, and `Qm * Rm → P` in the tilted valuation topology while `Qm` stays
uniformly tilted-bounded below, then `Q * R = P`. -/
theorem mul_eq_of_tendsto_isTiltedBound {K : Type*} [DivisionRing K]
    [MulSemiringAction (Multiplicative ℤ) K] {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ rQ : ℝ} {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {Qm Rm : ℕ → SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hbQ : ∀ n, IsTiltedBound v γ rQ (Qm n))
    (hQ : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (Q - Qm n))
    (hR : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (R - Rm n))
    (hP : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (P - Qm n * Rm n)) :
    Q * R = P := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_isTiltedBound (v := v) (γ := γ)
  intro M
  obtain ⟨rR, hrR⟩ := exists_isTiltedBound (v := v) (γ := γ) R
  obtain ⟨N₁, hN₁⟩ := hQ (M - rR)
  obtain ⟨N₂, hN₂⟩ := hR (M - rQ)
  obtain ⟨N₃, hN₃⟩ := hP M
  let n := max N₁ (max N₂ N₃)
  have hdiff : Q * R - P = (Q - Qm n) * R + Qm n * (R - Rm n) - (P - Qm n * Rm n) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [hdiff]
  exact isTiltedBound_sub (isTiltedBound_add
    (by simpa [sub_add_cancel] using isTiltedBound_mul hv (hN₁ n (le_max_left _ _)) hrR)
    (by simpa [add_sub_cancel] using isTiltedBound_mul hv (hbQ n) (hN₂ n
      (le_trans (le_max_left _ _) (le_max_right _ _)))))
    (hN₃ n (le_trans (le_max_right _ _) (le_max_right _ _)))

end WindowLimit

section ThresholdFactorization

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℤ) K]
  {v : AddValuation K (WithTop ℝ)}

private def henselStep (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (d : ℤ) :
    ℕ → SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)
  | 0 => (1, single (ofAdd d) 1)
  | m + 1 =>
    let QR := henselStep P d m
    let E := P - QR.1 * QR.2
    (QR.1 + E.filter (fun a ↦ d ≤ a.toAdd) * single (ofAdd d)⁻¹ 1,
      QR.2 + E.filter (fun a ↦ a.toAdd < d))

private theorem henselStep_supp
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b d : ℤ} (ha : a ≤ d) (hb : d ≤ b)
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0) (m : ℕ) :
    let Q := (henselStep P d m).1; let R := (henselStep P d m).2
    (∀ i : ℤ, i < 0 ∨ b - d < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ i : ℤ, i < a ∨ d < i → R.coeff (ofAdd i) = 0) ∧ R.coeff (ofAdd d) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ ?_, by simp [henselStep]⟩
    · rw [henselStep, one_def, coeff_single_apply,
        ite_eq_right fun h ↦ by have := congrArg toAdd h; simp at this; omega]
    · rw [henselStep, coeff_single_apply, ite_eq_right fun h ↦ by cases ofAdd.injective h; omega]
  | succ m ih =>
    obtain ⟨hQs, hRs, hRd⟩ := ih
    set Q := (henselStep P d m).1; set R := (henselStep P d m).2; set E := P - Q * R
    have hEs : ∀ i : ℤ, i < a ∨ b < i → E.coeff (ofAdd i) = 0 := fun i hi ↦ by
      rw [coeff_sub, Finsupp.sub_apply, hsupp i hi, coeff_mul_eq_zero_outside hQs hRs (by omega),
        sub_zero]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, by
      dsimp [henselStep]
      rw [coeff_add, Finsupp.add_apply, hRd, coeff_filter, toAdd_ofAdd,
        ite_eq_right (lt_irrefl d), add_zero]⟩
    · dsimp [henselStep]
      rw [coeff_add, Finsupp.add_apply, hQs i hi, coeff_mul_single_ofAdd, toAdd_inv, toAdd_ofAdd,
        sub_neg_eq_add, smul_one, mul_one, coeff_filter, toAdd_ofAdd]
      split_ifs
      exacts [by rw [hEs (i + d) (by omega), add_zero], add_zero 0]
    · dsimp [henselStep]
      rw [coeff_add, Finsupp.add_apply, hRs i hi, coeff_filter, toAdd_ofAdd]
      rcases hi with hia | hdi
      · split_ifs
        exacts [by rw [hEs i (Or.inl hia), add_zero], add_zero 0]
      · rw [ite_eq_right (by omega), add_zero]

private theorem henselStep_bound
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {d : ℤ} {γ ε : ℝ} (hε : 0 < ε)
    (hinit : IsTiltedBound v γ (-γ * d + ε) (P - single (ofAdd d) 1)) (m : ℕ) :
    let Q := (henselStep P d m).1; let R := (henselStep P d m).2
    IsTiltedBound v γ ε (Q - 1) ∧
      IsTiltedBound v γ (-γ * d + ε) (R - single (ofAdd d) 1) ∧
      IsTiltedBound v γ (-γ * d + (m + 1 : ℕ) * ε) (P - Q * R) := by
  induction m with
  | zero =>
    exact ⟨isTiltedBound_iff.mpr fun _ ↦ by simp [henselStep],
      isTiltedBound_iff.mpr fun _ ↦ by simp [henselStep],
      by simpa [henselStep] using hinit⟩
  | succ m ih =>
    obtain ⟨hQb, hRb, hEb⟩ := ih
    set Q := (henselStep P d m).1; set R := (henselStep P d m).2; set E := P - Q * R
    set U := E.filter (fun a ↦ d ≤ a.toAdd) * single (ofAdd d)⁻¹ 1
    set V := E.filter (fun a ↦ a.toAdd < d)
    have hUb : IsTiltedBound v γ ((m + 1 : ℕ) * ε) U := by
      simpa [toAdd_inv, toAdd_ofAdd, neg_mul, sub_neg_eq_add, add_comm, add_assoc] using
        isTiltedBound_mul_single_one (ofAdd d)⁻¹ (isTiltedBound_filter _ hEb)
    have hVb : IsTiltedBound v γ (-γ * d + (m + 1 : ℕ) * ε) V := isTiltedBound_filter _ hEb
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hE_eq : P - (Q + U) * (R + V) =
        -(Q - 1) * V - U * (R - single (ofAdd d) 1) - U * V := by
      have hUV : U * single (ofAdd d) 1 + V = E := by
        dsimp [U, V]
        rw [mul_assoc, single_mul_single, inv_mul_cancel, smul_one, mul_one, ← one_def, mul_one]
        simpa only [not_le] using filter_add_filter_not (fun a : Multiplicative ℤ ↦ d ≤ a.toAdd) E
      have hP : P = E + Q * R := by dsimp [E]; abel
      rw [hP, ← hUV]
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, neg_mul]
      abel
    refine ⟨?_, ?_, ?_⟩
    · dsimp [henselStep]; rw [add_sub_right_comm]
      exact isTiltedBound_add hQb (isTiltedBound_mono (by nlinarith) hUb)
    · dsimp [henselStep]; rw [add_sub_right_comm]
      exact isTiltedBound_add hRb (isTiltedBound_mono (by nlinarith) hVb)
    · dsimp only [henselStep]
      rw [hE_eq]
      exact isTiltedBound_sub (isTiltedBound_sub
        (isTiltedBound_mono (by push_cast; linarith)
          (isTiltedBound_mul hv (isTiltedBound_neg hQb) hVb))
        (isTiltedBound_mono (by push_cast; linarith) (isTiltedBound_mul hv hUb hRb)))
        (isTiltedBound_mono (by push_cast; nlinarith) (isTiltedBound_mul hv hUb hVb))

private theorem exists_mul_of_newtonFace_eq_singleton_normalized
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b d : ℤ} (ha : a ≤ d) (hb : d ≤ b)
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (hcoeff : P.coeff (ofAdd d) = 1) {γ : ℝ} (hface : P.newtonFace v γ = {d}) :
    ∃ Q R : SkewMonoidAlgebra K (Multiplicative ℤ),
      Q * R = P ∧ (∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) ∧ Q.newtonFace v γ = {0} ∧
      (∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) ∧ R.coeff (ofAdd d) = 1 ∧
      R.newtonFace v γ = {d} := by
  obtain ⟨ε, hε, hinit⟩ :=
    exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton hface hcoeff
  have hsup := henselStep_supp ha hb hsupp; have hinv := henselStep_bound hv hε hinit
  obtain ⟨Q, hQs, hQlim⟩ := exists_limit_of_isTiltedBound_succ hcomplete (c := 0) hε
    (fun m ↦ (hsup m).1) fun m ↦ by
      dsimp [henselStep]; rw [add_sub_cancel_left]
      simpa [toAdd_inv, toAdd_ofAdd, sub_neg_eq_add, add_comm] using
        isTiltedBound_mul_single_one (ofAdd d)⁻¹ (isTiltedBound_filter _ (hinv m).2.2)
  obtain ⟨R, hRs, hRlim⟩ := exists_limit_of_isTiltedBound_succ hcomplete hε (fun m ↦ (hsup m).2.1)
    fun m ↦ by
      dsimp [henselStep]; rw [add_sub_cancel_left]
      exact isTiltedBound_filter _ (hinv m).2.2
  have hQR : Q * R = P := by
    refine mul_eq_of_tendsto_isTiltedBound hv (rQ := min 0 ε) (fun n ↦ ?_) hQlim hRlim fun M ↦ ?_
    · simpa using isTiltedBound_add (isTiltedBound_mono (min_le_right 0 ε) (hinv n).1)
        (isTiltedBound_mono (min_le_left 0 ε) (isTiltedBound_one v γ))
    · obtain ⟨N, hN⟩ := exists_nat_le_add_nat_succ_mul hε (-γ * d) M
      exact ⟨N, fun n hn ↦ isTiltedBound_mono (hN n hn) (hinv n).2.2⟩
  have hQb : IsTiltedBound v γ ε (Q - 1) := by
    obtain ⟨N, hN⟩ := hQlim ε; simpa using isTiltedBound_add (hN N le_rfl) (hinv N).1
  have hRb : IsTiltedBound v γ (-γ * d + ε) (R - single (ofAdd d) 1) := by
    obtain ⟨N, hN⟩ := hRlim (-γ * d + ε); simpa using isTiltedBound_add (hN N le_rfl) (hinv N).2.1
  have hRd : R.coeff (ofAdd d) = 1 := by
    rw [← sub_eq_zero]
    have hsingle : (single (ofAdd d) (R.coeff (ofAdd d) - 1) :
        SkewMonoidAlgebra K (Multiplicative ℤ)) = 0 := by
      refine eq_zero_of_forall_isTiltedBound (v := v) (γ := γ) fun M ↦
        isTiltedBound_iff.mpr fun i ↦ ?_
      by_cases hid : i = d
      · rw [hid]
        obtain ⟨N, hN⟩ := hRlim M
        have h1 := (hN N le_rfl).le d
        rw [coeff_sub, Finsupp.sub_apply, (hsup N).2.2] at h1
        simpa using h1
      · simp [ofAdd.injective.eq_iff, hid]
    simpa using congrArg (fun f : SkewMonoidAlgebra K (Multiplicative ℤ) ↦ f.coeff (ofAdd d))
      hsingle
  exact ⟨Q, R, hQR, fun i hi ↦ hQs i (Or.inl hi),
    (newtonFace_eq_singleton_zero_of_isTiltedBound_sub_one hε hQb).1,
    fun i hi ↦ hRs i (Or.inr hi), hRd,
    newtonFace_eq_singleton_of_isTiltedBound_val_zero hε (by simp [hRd]) fun i hid ↦ by
      have hbi := hRb.le i; rwa [coeff_sub, Finsupp.sub_apply, coeff_single_apply,
        ite_eq_right fun h ↦ hid (ofAdd.injective h).symm, sub_zero] at hbi⟩

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem exists_min_tilted_pair {γ : ℝ} {d : ℤ}
    {dQ dR : SkewMonoidAlgebra K (Multiplicative ℤ)} (hdisj : dQ ≠ 0 ∨ dR ≠ 0) :
    ∃ r : ℝ, IsTiltedBound v γ r dQ ∧ IsTiltedBound v γ (-γ * d + r) dR ∧
      ((∃ i : ℤ, dQ.coeff (ofAdd i) ≠ 0 ∧
          v (dQ.coeff (ofAdd i)) = ((r + γ * i : ℝ) : WithTop ℝ)) ∨
       (∃ j : ℤ, dR.coeff (ofAdd j) ≠ 0 ∧
          v (dR.coeff (ofAdd j)) = ((-γ * d + r + γ * j : ℝ) : WithTop ℝ))) := by
  rcases eq_or_ne dQ 0 with rfl | hQ
  · have hR : dR ≠ 0 := hdisj.resolve_left (not_not.mpr rfl)
    obtain ⟨j, hj⟩ := newtonFace_nonempty hR v γ
    obtain ⟨cR, hcR, hvj⟩ := mem_newtonFace.mp hj
    refine ⟨cR + γ * d, isTiltedBound_zero v γ _,
      isTiltedBound_iff_coe_le_intSupportingValue.mpr (by simpa using hcR.ge),
      Or.inr ⟨j, coeff_ne_zero_of_mem_newtonFace hj, by simpa [add_assoc] using hvj⟩⟩
  rcases eq_or_ne dR 0 with rfl | hR
  · obtain ⟨i, hi⟩ := newtonFace_nonempty hQ v γ
    obtain ⟨cQ, hcQ, hvi⟩ := mem_newtonFace.mp hi
    exact ⟨cQ, isTiltedBound_iff_coe_le_intSupportingValue.mpr hcQ.ge,
      isTiltedBound_zero v γ _, Or.inl ⟨i, coeff_ne_zero_of_mem_newtonFace hi, hvi⟩⟩
  obtain ⟨i, hi⟩ := newtonFace_nonempty hQ v γ
  obtain ⟨cQ, hcQ, hvi⟩ := mem_newtonFace.mp hi
  obtain ⟨j, hj⟩ := newtonFace_nonempty hR v γ
  obtain ⟨cR, hcR, hvj⟩ := mem_newtonFace.mp hj
  refine ⟨min cQ (cR + γ * d),
    isTiltedBound_mono (min_le_left _ _) (isTiltedBound_iff_coe_le_intSupportingValue.mpr hcQ.ge),
    isTiltedBound_mono (by linarith [min_le_right cQ (cR + γ * d)])
      (isTiltedBound_iff_coe_le_intSupportingValue.mpr hcR.ge), ?_⟩
  rcases le_total cQ (cR + γ * d) with hle | hle
  · exact Or.inl ⟨i, coeff_ne_zero_of_mem_newtonFace hi, by rw [min_eq_left hle]; exact hvi⟩
  · refine Or.inr ⟨j, coeff_ne_zero_of_mem_newtonFace hj, ?_⟩
    rw [min_eq_right hle]
    simpa [add_assoc] using hvj

private theorem eq_of_mul_eq_of_isTiltedBound_one
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ ε : ℝ} {d : ℤ} (hε : 0 < ε)
    {Q₁ R₁ Q₂ R₂ : SkewMonoidAlgebra K (Multiplicative ℤ)} (hmul : Q₁ * R₁ = Q₂ * R₂)
    (hQ₁s : ∀ i : ℤ, i < 0 → Q₁.coeff (ofAdd i) = 0)
    (hQ₂s : ∀ i : ℤ, i < 0 → Q₂.coeff (ofAdd i) = 0)
    (hR₁s : ∀ i : ℤ, d < i → R₁.coeff (ofAdd i) = 0)
    (hR₂s : ∀ i : ℤ, d < i → R₂.coeff (ofAdd i) = 0)
    (hR₁d : R₁.coeff (ofAdd d) = 1) (hR₂d : R₂.coeff (ofAdd d) = 1)
    (hQ₁b : IsTiltedBound v γ ε (Q₁ - 1))
    (hR₂b : IsTiltedBound v γ (-γ * d + ε) (R₂ - single (ofAdd d) 1)) : Q₁ = Q₂ ∧ R₁ = R₂ := by
  set dQ := Q₂ - Q₁; set dR := R₁ - R₂; by_contra hne
  obtain ⟨r, hrQ, hrR, hmin⟩ := exists_min_tilted_pair (v := v) (γ := γ) (d := d) <| by_contra
    fun h ↦ by push Not at h; exact hne ⟨(sub_eq_zero.mp h.1).symm, sub_eq_zero.mp h.2⟩
  have hbound : IsTiltedBound v γ (-γ * d + r + ε) (dQ * single (ofAdd d) 1 - dR) := by
    have h0 : dQ * R₂ - Q₁ * dR = 0 := by dsimp [dQ, dR]; simp only [sub_mul, mul_sub, hmul]; abel
    have hdiff : dQ * single (ofAdd d) 1 - dR = (Q₁ - 1) * dR - dQ * (R₂ - single (ofAdd d) 1) := by
      rw [← sub_zero (dQ * single (ofAdd d) 1 - dR), ← h0]
      simp only [sub_mul, mul_sub, one_mul]
      abel
    rw [hdiff]
    exact isTiltedBound_sub (isTiltedBound_mono (by linarith) (isTiltedBound_mul hv hQ₁b hrR))
      (isTiltedBound_mono (by linarith) (isTiltedBound_mul hv hrQ hR₂b))
  rcases hmin with ⟨i, hi, hvi⟩ | ⟨j, hj, hvj⟩
  · have hi0 : 0 ≤ i := not_lt.mp fun h ↦ hi (by simp [hQ₁s _ h, hQ₂s _ h])
    have hdr0 : dR.coeff (ofAdd (i + d)) = 0 := by
      dsimp only [dR]; rw [coeff_sub, Finsupp.sub_apply]
      have hle : d ≤ i + d := by omega
      rcases eq_or_lt_of_le hle with he | hgt
      exacts [by rw [← he, hR₁d, hR₂d, sub_self], by rw [hR₁s _ hgt, hR₂s _ hgt, sub_self]]
    have hbi := hbound.le (i + d)
    rw [coeff_sub, Finsupp.sub_apply, hdr0, sub_zero, coeff_mul_single_ofAdd, toAdd_ofAdd,
      add_sub_cancel_right, smul_one, mul_one, hvi, WithTop.coe_le_coe] at hbi
    push_cast at hbi; linarith
  · have hjd : j < d := by_contra fun hge ↦ by
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | rfl
      exacts [hj (by simp [hR₁s _ hgt, hR₂s _ hgt]), hj (by simp [hR₁d, hR₂d])]
    have hbi := hbound.le j
    rw [coeff_sub, Finsupp.sub_apply, coeff_mul_single_ofAdd, toAdd_ofAdd, smul_one, mul_one] at hbi
    dsimp only [dQ] at hbi
    rw [coeff_sub, Finsupp.sub_apply, hQ₁s _ (by omega), hQ₂s _ (by omega), sub_self, zero_sub,
      v.map_neg, hvj, WithTop.coe_le_coe] at hbi
    linarith

/-- Uniqueness of the right-monic threshold factorization at a singleton Newton face `{d}`. -/
theorem eq_of_mul_eq_of_newtonFace_eq_singleton
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ : ℝ} {d : ℤ} {Q₁ R₁ Q₂ R₂ : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hmul : Q₁ * R₁ = Q₂ * R₂)
    (hQ₁s : ∀ i : ℤ, i < 0 → Q₁.coeff (ofAdd i) = 0)
    (hQ₂s : ∀ i : ℤ, i < 0 → Q₂.coeff (ofAdd i) = 0) (hQ₁f : Q₁.newtonFace v γ = {0})
    (hR₁s : ∀ i : ℤ, d < i → R₁.coeff (ofAdd i) = 0)
    (hR₂s : ∀ i : ℤ, d < i → R₂.coeff (ofAdd i) = 0)
    (hR₁d : R₁.coeff (ofAdd d) = 1) (hR₂d : R₂.coeff (ofAdd d) = 1)
    (hR₂f : R₂.newtonFace v γ = {d}) : Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hc₁ : Q₁.coeff 1 ≠ 0 := by
    have h0 := coeff_ne_zero_of_mem_newtonFace (hQ₁f ▸ Set.mem_singleton (0 : ℤ))
    rwa [ofAdd_zero] at h0
  let u : SkewMonoidAlgebra K (Multiplicative ℤ) := single 1 (Q₁.coeff 1)⁻¹
  let Q₁' := u * Q₁; let Q₂' := u * Q₂
  obtain ⟨ε₁, hε₁, hbQ⟩ := exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton
    (by simpa [hQ₁f] using newtonFace_single_mul hv Q₁ γ 1 (v.ne_top_iff.mpr (inv_ne_zero hc₁)))
    (by simp [inv_mul_cancel₀ hc₁])
  obtain ⟨ε₂, hε₂, hbR⟩ :=
    exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton hR₂f hR₂d
  have hQ₁'_b : IsTiltedBound v γ ε₁ (Q₁' - 1) := by
    simpa [Q₁', u, one_def, ← ofAdd_zero] using hbQ
  have ⟨hQ', hR⟩ := eq_of_mul_eq_of_isTiltedBound_one (Q₁ := Q₁') (Q₂ := Q₂') hv (lt_min hε₁ hε₂)
    (by dsimp [Q₁', Q₂']; rw [mul_assoc, mul_assoc, hmul])
    (fun i hi ↦ by simp [Q₁', u, hQ₁s i hi]) (fun i hi ↦ by simp [Q₂', u, hQ₂s i hi])
    hR₁s hR₂s hR₁d hR₂d
    (isTiltedBound_mono (min_le_left ε₁ ε₂) hQ₁'_b)
    (isTiltedBound_mono (by linarith [min_le_right ε₁ ε₂]) hbR)
  have hu : single 1 (Q₁.coeff 1) * u = 1 := by
    dsimp [u]; rw [single_mul_single, one_mul, one_smul, mul_inv_cancel₀ hc₁, ← one_def]
  exact ⟨by dsimp [Q₁', Q₂'] at hQ'
            rw [← one_mul Q₁, ← hu, mul_assoc, hQ', ← mul_assoc, hu, one_mul], hR⟩

/-- Existence and uniqueness of the right-monic threshold factorization at `{d}`: `P = Q * R`
with `Q` supported in `≥ 0` of face `{0}` and `R` supported in `≤ d` (`R_d = 1`) of face `{d}`. -/
theorem existsUnique_mul_of_newtonFace_eq_singleton
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace v γ = {d}) :
    ∃! p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, i < 0 → p.1.coeff (ofAdd i) = 0) ∧ p.1.newtonFace v γ = {0} ∧
      (∀ i : ℤ, d < i → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff (ofAdd d) = 1 ∧
      p.2.newtonFace v γ = {d} := by
  classical
  have hc : P.coeff (ofAdd d) ≠ 0 := coeff_ne_zero_of_mem_newtonFace (hface ▸ Set.mem_singleton d)
  let c := P.coeff (ofAdd d); let P' := single 1 c⁻¹ * P
  have hS : (P'.support.image toAdd ∪ {d}).Nonempty := ⟨d, by simp⟩
  have hsupp : ∀ i : ℤ, i < (P'.support.image toAdd ∪ {d}).min' hS ∨
      (P'.support.image toAdd ∪ {d}).max' hS < i → P'.coeff (ofAdd i) = 0 := fun i hi ↦ by
    by_contra h0
    have him : i ∈ P'.support.image toAdd ∪ {d} :=
      Finset.mem_union_left {d} (Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr h0, rfl⟩)
    have := Finset.min'_le _ i him; have := Finset.le_max' _ i him; omega
  obtain ⟨Q', R, hQR, hQs, hQf, hRs, hRd, hRf⟩ := exists_mul_of_newtonFace_eq_singleton_normalized
    hcomplete hv (Finset.min'_le _ d (by simp)) (Finset.le_max' _ d (by simp)) hsupp
    (by simp [P', c, inv_mul_cancel₀ hc])
    (by simpa [hface] using newtonFace_single_mul hv P γ 1 (v.ne_top_iff.mpr (inv_ne_zero hc)))
  let Q := single 1 c * Q'
  have hQR' : Q * R = P := by
    dsimp [Q, P'] at hQR ⊢; rw [mul_assoc, hQR, ← mul_assoc, single_mul_single, one_mul, one_smul,
      mul_inv_cancel₀ hc, ← one_def, one_mul]
  refine ⟨(Q, R), ⟨hQR', fun i hi ↦ by simp [Q, hQs i hi],
    by simpa [hQf] using newtonFace_single_mul hv Q' γ 1 (v.ne_top_iff.mpr hc), hRs, hRd, hRf⟩,
    fun p hp ↦ ?_⟩
  have huniq := eq_of_mul_eq_of_newtonFace_eq_singleton hv (hp.1.trans hQR'.symm) hp.2.1
    (fun i hi ↦ by simp [Q, hQs i hi]) hp.2.2.1 hp.2.2.2.1 hRs hp.2.2.2.2.1 hRd hRf
  ext <;> simp [huniq]

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem newtonSlopeMultiplicity_split_of_add
    {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ : ℝ} {d : ℤ}
    (hmul : ∀ σ : ℝ, P.newtonSlopeMultiplicity v σ =
      Q.newtonSlopeMultiplicity v σ + R.newtonSlopeMultiplicity v σ)
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQf : Q.newtonFace v γ = {0})
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d}) :
    (∀ σ ≤ γ, R.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      Q.newtonSlopeMultiplicity v σ = 0) ∧
    (∀ σ ≥ γ, Q.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      R.newtonSlopeMultiplicity v σ = 0) :=
  ⟨fun σ hσ ↦ have hq := newtonSlopeMultiplicity_eq_zero_of_le (v := v) hQs hQf hσ
      ⟨by rw [hmul σ, hq, zero_add], hq⟩,
    fun σ hσ ↦ have hr := newtonSlopeMultiplicity_eq_zero_of_ge (v := v) hRs hRf hσ
      ⟨by rw [hmul σ, hr, add_zero], hr⟩⟩

/-- A right-monic threshold factorization separates the Newton slope multiplicities below and
above `γ`. -/
theorem newtonSlopeMultiplicity_eq_of_mul_of_newtonFace_eq_singleton
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ : ℝ} {d : ℤ} (hPR : Q * R = P)
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQf : Q.newtonFace v γ = {0})
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d}) :
    (∀ σ ≤ γ, R.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      Q.newtonSlopeMultiplicity v σ = 0) ∧
    (∀ σ ≥ γ, Q.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      R.newtonSlopeMultiplicity v σ = 0) :=
  newtonSlopeMultiplicity_split_of_add
    (fun σ ↦ by
      rw [← hPR]
      exact newtonSlopeMultiplicity_mul hv
        (fun h ↦ (Set.singleton_nonempty (0 : ℤ)).ne_empty (by simpa [h] using hQf.symm))
        (fun h ↦ (Set.singleton_nonempty d).ne_empty (by simpa [h] using hRf.symm)))
    hQs hQf hRs hRf

/-- A left threshold factorization `R * Q = P` separates the Newton slope multiplicities below
and above `γ`. -/
theorem newtonSlopeMultiplicity_eq_of_left_mul_of_newtonFace_eq_singleton
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P R Q : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ : ℝ} {d : ℤ} (hPR : R * Q = P)
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d})
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQf : Q.newtonFace v γ = {0}) :
    (∀ σ ≤ γ, R.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      Q.newtonSlopeMultiplicity v σ = 0) ∧
    (∀ σ ≥ γ, Q.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      R.newtonSlopeMultiplicity v σ = 0) :=
  newtonSlopeMultiplicity_split_of_add
    (fun σ ↦ by
      rw [← hPR]
      exact (newtonSlopeMultiplicity_mul hv
        (fun h ↦ (Set.singleton_nonempty d).ne_empty (by simpa [h] using hRf.symm))
        (fun h ↦ (Set.singleton_nonempty (0 : ℤ)).ne_empty (by simpa [h] using hQf.symm))).trans
        (add_comm _ _))
    hQs hQf hRs hRf

private def shiftU (K : Type*) [Ring K] [MulSemiringAction (Multiplicative ℤ) K] (d : ℤ) :
    (SkewMonoidAlgebra K (Multiplicative ℤ))ˣ :=
  (of K (Multiplicative ℤ)).toHomUnits (ofAdd d)

@[simp]
private theorem coe_shiftU (d : ℤ) :
    (shiftU K d : SkewMonoidAlgebra K (Multiplicative ℤ)) = single (ofAdd d) 1 := rfl

@[simp]
private theorem coe_shiftU_inv (d : ℤ) :
    (↑((shiftU K d)⁻¹) : SkewMonoidAlgebra K (Multiplicative ℤ)) = single (ofAdd (-d)) 1 := by
  rw [shiftU, ← MonoidHom.map_inv, MonoidHom.coe_toHomUnits, of_apply, ofAdd_neg]

private def invReverseEquiv (K : Type*) [Ring K]
    [MulSemiringAction (Multiplicative ℤ) K] :
    SkewMonoidAlgebra K (Multiplicative ℤ) ≃ SkewMonoidAlgebra K (Multiplicative ℤ) :=
  @RingEquiv.toEquiv _ _ _ (reverseMul (Multiplicative ℤ) K) _ _
    (invReverse (G := Multiplicative ℤ) K)

private theorem invReverse_injective :
    Function.Injective (invReverse (G := Multiplicative ℤ) K) :=
  (invReverseEquiv K).injective

private def leftFactorEquiv (K : Type*) [Ring K] [MulSemiringAction (Multiplicative ℤ) K]
    (d : ℤ) :
    SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ) ≃
      SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ) :=
  Equiv.prodCongr
    ((Units.mulRight (shiftU K d)⁻¹).trans (invReverseEquiv K))
    ((Units.mulLeft (shiftU K d)).trans (invReverseEquiv K))

private theorem leftFactorEquiv_apply (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    leftFactorEquiv K d p =
      (invReverse (G := Multiplicative ℤ) K (p.1 * ↑((shiftU K d)⁻¹)),
        invReverse (G := Multiplicative ℤ) K (↑(shiftU K d) * p.2)) :=
  rfl

private theorem leftFactorEquiv_fst_coeff (d i : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (leftFactorEquiv K d p).1.coeff (ofAdd i) = p.1.coeff (ofAdd (d - i)) := by
  rw [leftFactorEquiv_apply, coeff_invReverse, ← ofAdd_neg, coe_shiftU_inv,
    coeff_mul_single_ofAdd, smul_one, mul_one, toAdd_ofAdd]
  congr 2
  ring

private theorem leftFactorEquiv_snd_coeff (d i : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (leftFactorEquiv K d p).2.coeff (ofAdd i) = ofAdd d • p.2.coeff (ofAdd (-(i + d))) := by
  rw [leftFactorEquiv_apply, coeff_invReverse, ← ofAdd_neg, coe_shiftU,
    coeff_single_mul_ofAdd, toAdd_ofAdd, one_mul]
  congr 3
  ring

private theorem leftFactorEquiv_mul (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    @HMul.hMul _ _ _ (@instHMul _ (reverseMul (Multiplicative ℤ) K))
        (leftFactorEquiv K d p).1 (leftFactorEquiv K d p).2 =
      invReverse (G := Multiplicative ℤ) K (p.1 * p.2) := by
  rw [leftFactorEquiv_apply, ← @RingEquiv.map_mul _ _ _ (reverseMul (Multiplicative ℤ) K) _ _
      (invReverse (G := Multiplicative ℤ) K),
    mul_assoc p.1, ← mul_assoc _ _ p.2, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem leftFactorEquiv_fst_supp_iff (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (∀ i : ℤ, d < i → p.1.coeff (ofAdd i) = 0) ↔
      (∀ i : ℤ, i < 0 → (leftFactorEquiv K d p).1.coeff (ofAdd i) = 0) := by
  simp only [leftFactorEquiv_fst_coeff]
  exact ⟨fun h i hi ↦ h (d - i) (by omega), fun h i hi ↦ by simpa using h (d - i) (by omega)⟩

private theorem leftFactorEquiv_snd_supp_iff (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (∀ i : ℤ, i < 0 → p.2.coeff (ofAdd i) = 0) ↔
      (∀ i : ℤ, -d < i → (leftFactorEquiv K d p).2.coeff (ofAdd i) = 0) := by
  have hsmul0 {x : K} : ofAdd d • x = 0 ↔ x = 0 :=
    ⟨fun h ↦ by simpa [inv_smul_smul, smul_zero] using congrArg ((ofAdd d)⁻¹ • ·) h,
      fun h ↦ by rw [h, smul_zero]⟩
  simp only [leftFactorEquiv_snd_coeff, hsmul0]
  exact ⟨fun h i hi ↦ h (-(i + d)) (by omega), fun h i hi ↦ by simpa using h (-(i + d)) (by omega)⟩

private theorem leftFactorEquiv_snd_coeff_iff (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    p.2.coeff 1 = 1 ↔ (leftFactorEquiv K d p).2.coeff (ofAdd (-d)) = 1 := by
  have hsmul1 {x : K} : ofAdd d • x = 1 ↔ x = 1 :=
    ⟨fun h ↦ by simpa [inv_smul_smul, smul_one] using congrArg ((ofAdd d)⁻¹ • ·) h,
      fun h ↦ by rw [h, smul_one]⟩
  rw [leftFactorEquiv_snd_coeff, neg_add_cancel, neg_zero, ofAdd_zero, hsmul1]

private theorem leftFactorEquiv_fst_face_iff
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (γ : ℝ) (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    p.1.newtonFace v γ = {d} ↔ (leftFactorEquiv K d p).1.newtonFace v (-γ) = {0} := by
  have hf : (leftFactorEquiv K d p).1.newtonFace v (-γ) =
      (fun x : ℤ ↦ -(x + -d)) '' p.1.newtonFace v γ := by
    rw [leftFactorEquiv_apply, newtonFace_invReverse, neg_neg, coe_shiftU_inv,
      newtonFace_mul_single hv _ _ _ (v.ne_top_iff.mpr one_ne_zero), toAdd_ofAdd, Set.image_image]
  have hinj : Function.Injective (fun x : ℤ ↦ -(x + -d)) := fun _ _ h ↦ by dsimp only at h; omega
  have h0_eq : ({0} : Set ℤ) = (fun x : ℤ ↦ -(x + -d)) '' {d} := by simp [Set.image_singleton]
  rw [hf, h0_eq]
  exact hinj.image_injective.eq_iff.symm

private theorem leftFactorEquiv_snd_face_iff
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (γ : ℝ) (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    p.2.newtonFace v γ = {0} ↔ (leftFactorEquiv K d p).2.newtonFace v (-γ) = {-d} := by
  have hf : (leftFactorEquiv K d p).2.newtonFace v (-γ) =
      (fun x : ℤ ↦ -(x + d)) '' p.2.newtonFace v γ := by
    rw [leftFactorEquiv_apply, newtonFace_invReverse, neg_neg, coe_shiftU,
      newtonFace_single_mul hv _ _ _ (v.ne_top_iff.mpr one_ne_zero), toAdd_ofAdd, Set.image_image]
  have hinj : Function.Injective (fun x : ℤ ↦ -(x + d)) := fun _ _ h ↦ by dsimp only at h; omega
  have hd_eq : ({-d} : Set ℤ) = (fun x : ℤ ↦ -(x + d)) '' {0} := by simp [Set.image_singleton]
  rw [hf, hd_eq]
  exact hinj.image_injective.eq_iff.symm

private theorem leftFactorEquiv_spec_iff
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)) :
    (p.1 * p.2 = P ∧ (∀ i : ℤ, d < i → p.1.coeff (ofAdd i) = 0) ∧
      p.1.newtonFace v γ = {d} ∧ (∀ i : ℤ, i < 0 → p.2.coeff (ofAdd i) = 0) ∧
      p.2.coeff 1 = 1 ∧ p.2.newtonFace v γ = {0}) ↔
    (@HMul.hMul _ _ _ (@instHMul _ (reverseMul (Multiplicative ℤ) K))
        (leftFactorEquiv K d p).1 (leftFactorEquiv K d p).2 =
      invReverse (G := Multiplicative ℤ) K P ∧
      (∀ i : ℤ, i < 0 → (leftFactorEquiv K d p).1.coeff (ofAdd i) = 0) ∧
      (leftFactorEquiv K d p).1.newtonFace v (-γ) = {0} ∧
      (∀ i : ℤ, -d < i → (leftFactorEquiv K d p).2.coeff (ofAdd i) = 0) ∧
      (leftFactorEquiv K d p).2.coeff (ofAdd (-d)) = 1 ∧
      (leftFactorEquiv K d p).2.newtonFace v (-γ) = {-d}) := by
  rw [leftFactorEquiv_mul, invReverse_injective.eq_iff,
    ← leftFactorEquiv_fst_supp_iff d p, ← leftFactorEquiv_fst_face_iff hv γ d p,
    ← leftFactorEquiv_snd_supp_iff d p, ← leftFactorEquiv_snd_coeff_iff d p,
    ← leftFactorEquiv_snd_face_iff hv γ d p]

/-- Uniqueness of the left threshold factorization at a singleton Newton face `{d}`. -/
theorem eq_of_left_mul_eq_of_newtonFace_eq_singleton
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ : ℝ} {d : ℤ} {R₁ Q₁ R₂ Q₂ : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hmul : R₁ * Q₁ = R₂ * Q₂)
    (hR₁s : ∀ i : ℤ, d < i → R₁.coeff (ofAdd i) = 0)
    (hR₂s : ∀ i : ℤ, d < i → R₂.coeff (ofAdd i) = 0) (hR₁f : R₁.newtonFace v γ = {d})
    (hQ₁s : ∀ i : ℤ, i < 0 → Q₁.coeff (ofAdd i) = 0)
    (hQ₂s : ∀ i : ℤ, i < 0 → Q₂.coeff (ofAdd i) = 0)
    (hQ₁0 : Q₁.coeff 1 = 1) (hQ₂0 : Q₂.coeff 1 = 1)
    (hQ₂f : Q₂.newtonFace v γ = {0}) : R₁ = R₂ ∧ Q₁ = Q₂ := by
  have hmul' : @HMul.hMul _ _ _ (@instHMul _ (reverseMul (Multiplicative ℤ) K))
        (leftFactorEquiv K d (R₁, Q₁)).1 (leftFactorEquiv K d (R₁, Q₁)).2 =
      @HMul.hMul _ _ _ (@instHMul _ (reverseMul (Multiplicative ℤ) K))
        (leftFactorEquiv K d (R₂, Q₂)).1 (leftFactorEquiv K d (R₂, Q₂)).2 := by
    rw [leftFactorEquiv_mul, leftFactorEquiv_mul, hmul]
  have ⟨h1, h2⟩ := @eq_of_mul_eq_of_newtonFace_eq_singleton K _
    (reverseAction (Multiplicative ℤ) K) v (fun a x ↦ hv a⁻¹ x) (-γ) (-d)
    (leftFactorEquiv K d (R₁, Q₁)).1 (leftFactorEquiv K d (R₁, Q₁)).2
    (leftFactorEquiv K d (R₂, Q₂)).1 (leftFactorEquiv K d (R₂, Q₂)).2 hmul'
    ((leftFactorEquiv_fst_supp_iff d (R₁, Q₁)).mp hR₁s)
    ((leftFactorEquiv_fst_supp_iff d (R₂, Q₂)).mp hR₂s)
    ((leftFactorEquiv_fst_face_iff hv γ d (R₁, Q₁)).mp hR₁f)
    ((leftFactorEquiv_snd_supp_iff d (R₁, Q₁)).mp hQ₁s)
    ((leftFactorEquiv_snd_supp_iff d (R₂, Q₂)).mp hQ₂s)
    ((leftFactorEquiv_snd_coeff_iff d (R₁, Q₁)).mp hQ₁0)
    ((leftFactorEquiv_snd_coeff_iff d (R₂, Q₂)).mp hQ₂0)
    ((leftFactorEquiv_snd_face_iff hv γ d (R₂, Q₂)).mp hQ₂f)
  have heq := (leftFactorEquiv K d).injective (Prod.ext h1 h2)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Existence and uniqueness of the left threshold factorization at `{d}`: `P = R * Q` with
`R` supported in `≤ d` of face `{d}` and `Q` supported in `≥ 0` (`Q_0 = 1`) of face `{0}`. -/
theorem existsUnique_left_mul_of_newtonFace_eq_singleton
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace v γ = {d}) :
    ∃! p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, d < i → p.1.coeff (ofAdd i) = 0) ∧ p.1.newtonFace v γ = {d} ∧
      (∀ i : ℤ, i < 0 → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff 1 = 1 ∧
      p.2.newtonFace v γ = {0} := by
  have hex := @existsUnique_mul_of_newtonFace_eq_singleton K _
    (reverseAction (Multiplicative ℤ) K) v hcomplete (fun a x ↦ hv a⁻¹ x)
    (invReverse (G := Multiplicative ℤ) K P) (-γ) (-d)
    (by rw [newtonFace_invReverse, neg_neg, hface, Set.image_singleton])
  exact ((leftFactorEquiv K d).existsUnique_congr (leftFactorEquiv_spec_iff hv P γ d)).mpr hex

end ThresholdFactorization

end SkewMonoidAlgebra
