/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.Forms
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz

import Mathlib.Data.Fintype.Order
import TauCeti.NumberTheory.Height.Basic
import TauCeti.RingTheory.MvPolynomial.Abv.Eval

/-!
# Height comparison for projective forms

For a fixed family of homogeneous polynomials of degree `d`, the logarithmic projective
height of the value tuple is at most `d` times the height of the input plus a constant. For
forms without a common projective zero on a homogeneous algebraic set, the reverse inequality
holds up to a constant on that set. Both inequalities use Mathlib's native `Height.logHeight`.

The local estimate and cancellation adapt the proof for linear forms in AxiomMath/Mordell at
revision `5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/Height/Weil/LinearMapLower.lean`, lines 125–265 (Apache 2.0).
We use the existing local-to-global comparison, so the results apply to fields equipped with
`Height.AdmissibleAbsValues`.
-/

public section

open Finset MvPolynomial
open Height.AdmissibleAbsValues

namespace Height

section Evaluation

variable {K σ ι : Type*} [CommSemiring K]

private def formCoefficients (F : ι → MvPolynomial σ K) :
    Option (Σ j : ι, (F j).support) → K
  | none => 1
  | some ⟨j, s⟩ => (F j).coeff s

private def formSupportBound [Fintype ι] (F : ι → MvPolynomial σ K) : ℕ :=
  (∑ j, (F j).support.card) + 1

private theorem one_le_formSupportBound [Fintype ι] (F : ι → MvPolynomial σ K) :
    (1 : ℝ) ≤ formSupportBound F := by
  exact_mod_cast Nat.succ_pos (∑ j, (F j).support.card)

private theorem card_support_le_formSupportBound [Fintype ι] (F : ι → MvPolynomial σ K) (j : ι) :
    (F j).support.card ≤ formSupportBound F :=
  (Finset.single_le_sum (f := fun i => (F i).support.card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans
    (Nat.le_succ _)

private theorem coeff_le_iSup_formCoefficients [Finite ι] (v : AbsoluteValue K ℝ)
    (F : ι → MvPolynomial σ K) (j : ι) {s : σ →₀ ℕ} (hs : s ∈ (F j).support) :
    v ((F j).coeff s) ≤ ⨆ a, v (formCoefficients F a) :=
  Finite.le_ciSup (fun a => v (formCoefficients F a)) (some ⟨j, ⟨s, hs⟩⟩)

private theorem eval_term_le_of_isHomogeneous [Fintype σ] (v : AbsoluteValue K ℝ)
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d)
    (x : σ → K) {B : ℝ} {s : σ →₀ ℕ} (hs : s ∈ P.support) (hB : v (P.coeff s) ≤ B) :
    v (P.coeff s) * ∏ i, v (x i) ^ s i ≤ B * (⨆ i, v (x i)) ^ d := by
  have hdeg : d = ∑ i, s i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact hP.degree_eq_sum_deg_support hs
  rw [hdeg, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul hB
    (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (v.nonneg (x i)) _) (fun i _ =>
      pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup (fun j => v (x j)) i) _))
    (Finset.prod_nonneg fun i _ => pow_nonneg (v.nonneg _) _)
    ((v.nonneg _).trans hB)

private theorem apply_eval_le_formCoefficients {K : Type*} [CommRing K] [Finite σ] [Fintype ι]
    (v : AbsoluteValue K ℝ) {F : ι → MvPolynomial σ K} {d : ℕ} {j : ι}
    (hF : (F j).IsHomogeneous d) (x : σ → K) :
    v (eval x (F j)) ≤ formSupportBound F *
      ((⨆ a, v (formCoefficients F a)) * (⨆ i, v (x i)) ^ d) := by
  let := Fintype.ofFinite σ
  refine (v.apply_eval_le_card_support_mul (x := x)
    (fun s hs => eval_term_le_of_isHomogeneous v hF x hs
      (coeff_le_iSup_formCoefficients v F j hs))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le_formSupportBound F j)
    (mul_nonneg (Real.iSup_nonneg fun a => v.nonneg _)
      (pow_nonneg (Real.iSup_nonneg fun i => v.nonneg _) _))

private theorem apply_eval_le_formCoefficients_nonarch {K : Type*} [CommRing K]
    [Finite σ] [Finite ι]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {F : ι → MvPolynomial σ K} {d : ℕ}
    {j : ι} (hF : (F j).IsHomogeneous d) (x : σ → K) :
    v (eval x (F j)) ≤ (⨆ a, v (formCoefficients F a)) * (⨆ i, v (x i)) ^ d := by
  let := Fintype.ofFinite σ
  refine hv.apply_eval_le_of_forall_mem_support
    (mul_nonneg (Real.iSup_nonneg fun a => v.nonneg _)
      (pow_nonneg (Real.iSup_nonneg fun i => v.nonneg _) _)) (fun s hs => ?_)
  exact eval_term_le_of_isHomogeneous v hF x hs (coeff_le_iSup_formCoefficients v F j hs)

private theorem iSup_apply_pow [Nontrivial K] [Nonempty σ] (v : AbsoluteValue K ℝ)
    (x : σ → K) (d : ℕ) :
    (⨆ i, v ((x ^ d) i)) = (⨆ i, v (x i)) ^ d := by
  simpa only [Pi.pow_apply, map_pow] using (Real.iSup_pow (fun i => v.nonneg (x i)) d).symm

end Evaluation

section Global

variable {K σ ι : Type*} [Field K] [AdmissibleAbsValues K]

private theorem logHeight_le_of_local_mul {κ τ : Type*} [Finite σ] [Finite κ] [Finite τ]
    (c : κ → K) (x : σ → K) (z : τ → K) {N : ℝ} (hN : 1 ≤ N)
    (harch : ∀ v ∈ archAbsVal, (⨆ i, v (z i)) ≤ N * ((⨆ a, v (c a)) * (⨆ j, v (x j))))
    (hnon : ∀ v ∈ nonarchAbsVal, (⨆ i, v (z i)) ≤ (⨆ a, v (c a)) * (⨆ j, v (x j))) :
    logHeight z ≤ totalWeight K * Real.log N + (logHeight c + logHeight x) := by
  let w : κ × σ → K := fun a => c a.1 * x a.2
  have hmul := mulHeight_le_of_forall_iSup_le w z hN (p := 1)
    (fun v hv => by
      simpa only [w, pow_one, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg] using harch v hv)
    (fun v hv => by
      simpa only [w, pow_one, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg] using hnon v hv)
  rw [pow_one] at hmul
  have hlog := Real.log_le_log (mulHeight_pos z) hmul
  rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hN) _).ne' (mulHeight_ne_zero w),
    Real.log_pow] at hlog
  rw [← logHeight_eq_log_mulHeight, ← logHeight_eq_log_mulHeight] at hlog
  apply hlog.trans (add_le_add le_rfl ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · have hw : w = 0 := funext fun a => zero_mul (x a.2)
    simpa only [hw, logHeight_zero, zero_add] using logHeight_nonneg x
  rcases eq_or_ne x 0 with rfl | hx
  · have hw : w = 0 := funext fun a => mul_zero (c a.1)
    simpa only [hw, logHeight_zero, add_zero] using logHeight_nonneg c
  exact (logHeight_fun_mul_eq hc hx).le

/-- An equal-degree family of polynomials increases logarithmic projective height by at most
its degree times the input height plus a constant. No hypothesis about simultaneous zeros is
needed, with the native convention that the zero tuple has height zero. -/
theorem exists_logHeight_eval_forms_le [Finite σ] [Finite ι] {d : ℕ}
    (F : ι → MvPolynomial σ K) (hF : ∀ j, (F j).IsHomogeneous d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → K, logHeight (fun j => eval x (F j)) ≤ d * logHeight x + C := by
  classical
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite ι
  let c := formCoefficients F
  let C := (totalWeight K : ℝ) * Real.log (formSupportBound F) + logHeight c
  have hN := one_le_formSupportBound F
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN)) (logHeight_nonneg _)
  let C₀ := logHeight (fun j => eval (0 : σ → K) (F j))
  refine ⟨C + C₀, add_nonneg hC (logHeight_nonneg _), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero, mul_zero, zero_add]
    exact le_add_of_nonneg_left hC
  have : Nonempty σ := let ⟨i, _⟩ := Function.ne_iff.mp hx; ⟨i⟩
  have h := logHeight_le_of_local_mul c (x ^ d) (fun j => eval x (F j)) hN
    (fun v _ => by
      rw [iSup_apply_pow]
      exact Real.iSup_le (fun j => apply_eval_le_formCoefficients v (hF j) x)
        (mul_nonneg (zero_le_one.trans hN) (mul_nonneg (Real.iSup_nonneg fun a => v.nonneg _)
          (pow_nonneg (Real.iSup_nonneg fun i => v.nonneg _) _))))
    (fun v hv => by
      rw [iSup_apply_pow]
      exact Real.iSup_le (fun j => apply_eval_le_formCoefficients_nonarch (isNonarchimedean v hv)
        (hF j) x) (mul_nonneg (Real.iSup_nonneg fun a => v.nonneg _)
          (pow_nonneg (Real.iSup_nonneg fun i => v.nonneg _) _)))
  rw [logHeight_pow] at h
  have h₀ : 0 ≤ C₀ := logHeight_nonneg _
  dsimp only [C]
  linarith

end Global

section Certificate

variable {K σ ι : Type*} [Semiring K]

private theorem apply_sum_le_max_card [Fintype ι] (v : AbsoluteValue K ℝ)
    (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ j, v (f j) ≤ M) :
    v (∑ j, f j) ≤ (max 1 (Fintype.card ι) : ℕ) * M := by
  calc
    v (∑ j, f j) ≤ ∑ j, v (f j) := v.sum_le _ _
    _ ≤ ∑ _j : ι, M := Finset.sum_le_sum fun j _ => hf j
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 (Fintype.card ι)) hM

private theorem apply_sum_le_of_nonarch [Fintype ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (f : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ j, v (f j) ≤ M) : v (∑ j, f j) ≤ M := by
  rcases (univ : Finset ι).eq_empty_or_nonempty with h | h
  · simpa only [h, sum_empty, map_zero] using hM
  · have hs : v (∑ j, f j) ≤ (univ : Finset ι).sup' h (fun j => v (f j)) :=
      hv.apply_sum_le_sup h
    exact hs.trans (sup'_le h _ fun j _ => hf j)

private theorem local_bound_of_certificate [Finite σ] [Fintype ι] (v : AbsoluteValue K ℝ)
    {x : σ → K} (hx : x ≠ 0) (y : ι → K) (g : ι → σ → K) (d e : ℕ)
    (hid : ∀ i, x i ^ (d + e) = ∑ j, g j i * y j)
    {A D : ℝ}
    (hval : ∀ j i, v (g j i) ≤ A * (⨆ i, v (x i)) ^ e)
    (hsum : ∀ (f : ι → K) {M : ℝ}, 0 ≤ M → (∀ j, v (f j) ≤ M) →
      v (∑ j, f j) ≤ D * M) :
    (⨆ i, v (x i)) ^ d ≤ D * A * (⨆ j, v (y j)) := by
  let Xmax := ⨆ i, v (x i)
  let Ymax := ⨆ j, v (y j)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty σ := ⟨i₀⟩
  have hX : 0 < Xmax := (v.pos hi₀).trans_le (Finite.le_ciSup (fun i => v (x i)) i₀)
  have : Nontrivial K := nontrivial_of_ne _ _ hi₀
  have hι : Nonempty ι := by
    by_contra! h
    have hz : v (x i₀ ^ (d + e)) = 0 := by rw [hid i₀]; simp
    rw [map_pow] at hz
    exact (pow_pos (v.pos hi₀) _).ne' hz
  obtain ⟨j₀⟩ := hι
  have hA : 0 ≤ A := le_of_mul_le_mul_right
    (by simpa only [zero_mul] using (v.nonneg _).trans (hval j₀ i₀)) (pow_pos hX e)
  have hD : 0 ≤ D := by
    simpa using hsum (fun _ => 0) (M := 1) zero_le_one (by simp)
  have hY : 0 ≤ Ymax := Real.iSup_nonneg fun j => v.nonneg _
  have hB : 0 ≤ A * Xmax ^ e * Ymax := mul_nonneg (mul_nonneg hA (pow_nonneg hX.le _)) hY
  have hpow : Xmax ^ (d + e) ≤ D * (A * Xmax ^ e * Ymax) := by
    rw [show Xmax = ⨆ i, v (x i) from rfl, Real.iSup_pow (fun i => v.nonneg _)]
    refine Real.iSup_le (fun i => ?_) (mul_nonneg hD hB)
    rw [← map_pow, hid i]
    exact hsum (fun j => g j i * y j) hB (fun j => by
      rw [map_mul]
      exact mul_le_mul (hval j i) (Finite.le_ciSup (fun j => v (y j)) j)
        (v.nonneg _) (mul_nonneg hA (pow_nonneg hX.le _)))
  apply le_of_mul_le_mul_right _ (pow_pos hX e)
  calc
    Xmax ^ d * Xmax ^ e = Xmax ^ (d + e) := (pow_add _ _ _).symm
    _ ≤ _ := hpow.trans_eq (by ring)

end Certificate

section Lower

variable {K σ ι : Type*} [Field K] [AdmissibleAbsValues K]

/-- A homogeneous certificate gives a uniform projective height lower bound for all input
and value tuples satisfying its coordinate identities. -/
theorem exists_logHeight_le_of_homogeneous_certificate [Finite σ] [Fintype ι] (d e : ℕ)
    (G : ι → σ → MvPolynomial σ K) (hG : ∀ j i, (G j i).IsHomogeneous e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : σ → K) (y : ι → K),
      (∀ i, x i ^ (d + e) = ∑ j, eval x (G j i) * y j) →
      d * logHeight x ≤ logHeight y + C := by
  classical
  let := Fintype.ofFinite σ
  let F : ι × σ → MvPolynomial σ K := fun a => G a.1 a.2
  let c := formCoefficients F
  let A : ℝ := formSupportBound F
  let D : ℝ := (max 1 (Fintype.card ι) : ℕ)
  have hA : 1 ≤ A := one_le_formSupportBound F
  have hD : 1 ≤ D := by
    change (1 : ℝ) ≤ ((max 1 (Fintype.card ι) : ℕ) : ℝ)
    exact_mod_cast le_max_left 1 (Fintype.card ι)
  have hAD : 1 ≤ D * A := one_le_mul_of_one_le_of_one_le hD hA
  let C := (totalWeight K : ℝ) * Real.log (D * A) + logHeight c
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hAD)) (logHeight_nonneg _)
  refine ⟨C, hC, fun x y hid => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero, mul_zero]
    exact add_nonneg (logHeight_nonneg y) hC
  have : Nonempty σ := let ⟨i, _⟩ := Function.ne_iff.mp hx; ⟨i⟩
  have h := logHeight_le_of_local_mul c y (x ^ d) hAD
    (fun v _ => by
      rw [iSup_apply_pow]
      have h := local_bound_of_certificate v hx y (fun j i => eval x (G j i)) d e hid
        (fun j i => (apply_eval_le_formCoefficients (F := F) (j := (j, i)) v
          (hG j i) x).trans_eq (by rw [mul_assoc]))
        (apply_sum_le_max_card v)
      simpa only [mul_assoc] using h)
    (fun v hv => by
      rw [iSup_apply_pow]
      have h := local_bound_of_certificate v hx y (fun j i => eval x (G j i)) d e hid
        (D := 1)
        (fun j i => apply_eval_le_formCoefficients_nonarch (F := F) (j := (j, i))
          (isNonarchimedean v hv) (hG j i) x)
        (fun f _ hM hf => by simpa only [one_mul] using
          apply_sum_le_of_nonarch (isNonarchimedean v hv) f hM hf)
      simpa only [one_mul] using h)
  rw [logHeight_pow] at h
  dsimp only [C]
  linarith

/-- If the forms have no common nonzero zero on the homogeneous locus, then their value tuple
has height bounded below by the degree times the input height minus a constant. For degree zero
the lower bound follows from nonnegativity, so no geometric hypothesis is used. -/
theorem exists_logHeight_forms_ge_of_zeroLocus [Finite σ] [Finite ι] {d : ℕ}
    (S : Set (MvPolynomial σ K)) (hS : d ≠ 0 → ∀ P ∈ S, ∃ e, P.IsHomogeneous e)
    (F : ι → MvPolynomial σ K) (hF : d ≠ 0 → ∀ j, (F j).IsHomogeneous d)
    (hzero : d ≠ 0 →
      zeroLocus (AlgebraicClosure K) (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → K, (∀ P ∈ S, eval x P = 0) →
      d * logHeight x ≤ logHeight (fun j => eval x (F j)) + C := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, le_rfl, fun x _ => by simpa using logHeight_nonneg (fun j => eval x (F j))⟩
  classical
  let := Fintype.ofFinite ι
  obtain ⟨n, hn, G, hG, hcert⟩ :=
    TauCeti.exists_homogeneous_coordinate_certificate S (hS hd) F (hF hd) (hzero hd)
  obtain ⟨C, hC, h⟩ := exists_logHeight_le_of_homogeneous_certificate d (n - d) G hG
  refine ⟨C, hC, fun x hx => h x (fun j => eval x (F j)) fun i => ?_⟩
  have hker : Ideal.span S ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr (hx P hP)
  have he := RingHom.mem_ker.mp (hker (hcert i))
  rw [Nat.add_sub_of_le hn]
  exact sub_eq_zero.mp (by simpa only [map_sub, map_pow, eval_X, map_sum, map_mul] using he)

/-- Projective forms without common nonzero zeros on a homogeneous algebraic set multiply
the input height by their degree up to a bounded error. -/
theorem exists_abs_logHeight_eval_forms_sub_le [Finite σ] [Finite ι] {d : ℕ}
    (S : Set (MvPolynomial σ K)) (hS : d ≠ 0 → ∀ P ∈ S, ∃ e, P.IsHomogeneous e)
    (F : ι → MvPolynomial σ K) (hF : ∀ j, (F j).IsHomogeneous d)
    (hzero : d ≠ 0 →
      zeroLocus (AlgebraicClosure K) (Ideal.span S ⊔ Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → K, (∀ P ∈ S, eval x P = 0) →
      |logHeight (fun j => eval x (F j)) - d * logHeight x| ≤ C := by
  obtain ⟨A, hA, hu⟩ := exists_logHeight_eval_forms_le F hF
  obtain ⟨B, _, hl⟩ := exists_logHeight_forms_ge_of_zeroLocus S hS F (fun _ => hF) hzero
  refine ⟨max A B, hA.trans (le_max_left _ _), fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hl x hx, le_max_right A B]
  · linarith [hu x, le_max_left A B]

/-- A projective map given by equal-degree forms multiplies the logarithmic height of
projective points by its degree up to a uniform bounded error, provided there is no common
projective zero over the algebraic closure in positive degree. -/
theorem exists_abs_logHeight_projectiveFormsMap_sub_le [Finite σ] [Finite ι] {d : ℕ}
    (F : ι → MvPolynomial σ K) (hF : ∀ j, (F j).IsHomogeneous d)
    (hbase : ∀ x : σ → K, x ≠ 0 → (fun j => eval x (F j)) ≠ 0)
    (hzero : d ≠ 0 → zeroLocus (AlgebraicClosure K) (Ideal.span (Set.range F)) ⊆ {0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Projectivization K (σ → K),
      |(TauCeti.projectiveFormsMap F hF hbase x).logHeight - d * x.logHeight| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_logHeight_eval_forms_sub_le ∅ (by simp) F hF
    (by simpa using hzero)
  refine ⟨C, hC, fun x => ?_⟩
  rw [← x.mk_rep, TauCeti.projectiveFormsMap_mk, Projectivization.logHeight_mk,
    Projectivization.logHeight_mk]
  exact h x.rep (by simp)

end Lower

end Height
