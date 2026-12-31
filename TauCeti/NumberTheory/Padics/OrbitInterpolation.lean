/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# Iterated differences of orbits of maps congruent to the identity

Let `Φ = (Φ₁, …, Φₙ)` be restricted power series over `ℤ_[p]` with every coefficient of
`Φᵢ - Xᵢ` divisible by `p`, and let `F : ℤ_[p]ⁿ → ℤ_[p]ⁿ` be the map `x ↦ (Φᵢ(x))ᵢ`. Then the
`m`-th forward difference at `0` of every coordinate of every orbit `k ↦ Fᵏ(ω)` is divisible
by `pᵐ`. This is the divisibility estimate behind the `p`-adic analytic interpolation of such
orbits (Bell–Ghioca–Tucker), in the form of Poonen's proof, which needs less than the
hypotheses of Bell–Ghioca–Tucker.

## Main results

* `MvPolynomial.pow_dvd_fwdDiff_iter_eval_iterate`: if `π` divides `Pᵢ - Xᵢ` for every `i`,
  then over any commutative ring `πᵐ` divides every `m`-th forward difference of
  `k ↦ h(Pᵏ(ω))`.
* `TauCeti.exists_mvPolynomial_C_dvd_sub_X_and_pow_dvd_coeff_sub`: a restricted series congruent
  to `Xᵢ` modulo `p` agrees modulo `pᵐ` with a polynomial congruent to `Xᵢ` modulo `p`.
* `TauCeti.pow_dvd_weightedEval_sub_eval`: series congruent modulo `pᵐ` have values congruent
  modulo `pᵐ` at every point of `ℤ_[p]ⁿ`.
* `TauCeti.pow_dvd_fwdDiff_iter_weightedEval_iterate`: the divisibility by `pᵐ` of the `m`-th
  differences of the orbits of a map given by restricted power series over `ℤ_[p]` congruent
  to the identity modulo `p`.

## References

* J. P. Bell, D. Ghioca, T. J. Tucker, *The dynamical Mordell–Lang problem for étale maps*,
  Amer. J. Math. 132 (2010), 1655–1675, Theorem 3.3.
* B. Poonen, *p-adic interpolation of iterates*, Bull. London Math. Soc. 46 (2014), 525–527.
-/

public section

open Filter Topology

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- **Poonen's divisibility estimate for polynomial maps.** If `π` divides `Pᵢ - Xᵢ` for every
`i`, then for every polynomial `h` and every starting point `ω`, `πᵐ` divides every `m`-th
forward difference of the sequence `k ↦ h(Pᵏ(ω))`. -/
theorem pow_dvd_fwdDiff_iter_eval_iterate (π : R) (P : σ → MvPolynomial σ R)
    (hP : ∀ i, C π ∣ P i - X i) (m : ℕ) (h : MvPolynomial σ R) (ω : σ → R) (j : ℕ) :
    π ^ m ∣ (fwdDiff 1)^[m] (fun k : ℕ ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) h) j := by
  induction m generalizing h j with
  | zero => simp
  | succ m ih =>
    -- `h(P) - h = π g`, since `P ≡ X` modulo `π`
    have hmem := aeval_sub_aeval_mem (I := Ideal.span {C π}) (x := P) (t := X) h
      fun i ↦ Ideal.mem_span_singleton.mpr (hP i)
    rw [aeval_X_left_apply] at hmem
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hΔ : fwdDiff 1 (fun k : ℕ ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) h) =
        π • fun k ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) g := by
      funext k
      have hk := congr_arg (eval ((fun x i ↦ eval x (P i))^[k] ω)) hg
      rw [map_sub, map_mul, eval_C] at hk
      have he : eval ((fun x i ↦ eval x (P i))^[k] ω) (aeval P h) =
          eval (fun i ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) (P i)) h :=
        comp_aeval_apply P (aeval ((fun x i ↦ eval x (P i))^[k] ω)) h
      rw [he] at hk
      rw [fwdDiff, Function.iterate_succ_apply', Pi.smul_apply, smul_eq_mul]
      exact hk
    rw [Function.iterate_succ_apply, hΔ, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
      pow_succ']
    exact mul_dvd_mul_left π (ih g j)

end MvPolynomial

namespace TauCeti

open _root_.MvPowerSeries (restrictedEval₂ hasSum_restrictedEval₂ restrictedEval₂_polynomial
  restrictedEval₂_apply)
open TauCeti.Huber (weightedEval weightedEvalTerm weightedEvalTerm_def)

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- A series over `ℤ_[p]` restricted at radius `1` and congruent to `Xᵢ` modulo `p` agrees
modulo `pᵐ` with a polynomial that is still congruent to `Xᵢ` modulo `p`. -/
theorem exists_mvPolynomial_C_dvd_sub_X_and_pow_dvd_coeff_sub {ψ : MvPowerSeries (Fin n) ℤ_[p]}
    (hψ : _root_.MvPowerSeries.IsRestricted (fun _ ↦ (1 : ℝ)) ψ) {i : Fin n}
    (hψX : ∀ t, (p : ℤ_[p]) ∣ MvPowerSeries.coeff t (ψ - MvPowerSeries.X i)) (m : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℤ_[p], MvPolynomial.C (p : ℤ_[p]) ∣ P - MvPolynomial.X i ∧
      ∀ t, (p : ℤ_[p]) ^ m ∣ MvPowerSeries.coeff t (ψ - (P : MvPowerSeries (Fin n) ℤ_[p])) := by
  classical
  have hr : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  -- only finitely many coefficients of `ψ` are not divisible by `pᵐ`
  have hfin : {t | ¬ (p : ℤ_[p]) ^ m ∣ MvPowerSeries.coeff t ψ}.Finite := by
    have h : Tendsto (fun t ↦ ‖MvPowerSeries.coeff t ψ‖ *
        t.prod ((fun _ : Fin n ↦ (1 : ℝ)) · ^ ·)) cofinite (𝓝 0) := hψ
    simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one] at h
    refine (eventually_cofinite.mp (h.eventually (gt_mem_nhds hr))).subset fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt] at ht ⊢
    contrapose! ht
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp ht.le)
  set S : Finset (Fin n →₀ ℕ) := insert (Finsupp.single i 1) hfin.toFinset
  set P : MvPolynomial (Fin n) ℤ_[p] :=
    ∑ t ∈ S, MvPolynomial.monomial t (MvPowerSeries.coeff t ψ)
  have hcoeffP : ∀ t, P.coeff t = if t ∈ S then MvPowerSeries.coeff t ψ else 0 := by
    intro t
    simp [P]
  refine ⟨P, ?_, fun t ↦ ?_⟩
  · rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro t
    have hX : (MvPolynomial.X i : MvPolynomial (Fin n) ℤ_[p]).coeff t =
        MvPowerSeries.coeff t (MvPowerSeries.X i) := by
      rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_X]
    have hsub : (P - MvPolynomial.X i : MvPolynomial (Fin n) ℤ_[p]).coeff t =
        P.coeff t - (MvPolynomial.X i : MvPolynomial (Fin n) ℤ_[p]).coeff t := by
      simp
    rw [hsub, hcoeffP, hX]
    by_cases ht : t ∈ S
    · rw [show (if t ∈ S then MvPowerSeries.coeff t ψ else 0) = MvPowerSeries.coeff t ψ by
        simp [ht], ← map_sub]
      exact hψX t
    · have hne : t ≠ Finsupp.single i 1 := fun h ↦ ht (h ▸ Finset.mem_insert_self _ _)
      simp [ht, MvPowerSeries.coeff_X, hne]
  · rw [map_sub, MvPolynomial.coeff_coe, hcoeffP]
    split_ifs with ht
    · simp
    · rw [sub_zero]
      by_contra hdvd
      exact ht (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hdvd))

/-- If every coefficient of `ψ - P` is divisible by `pᵐ`, then so is `ψ(x) - P(x)` for every
`x ∈ ℤ_[p]ⁿ`. -/
theorem pow_dvd_weightedEval_sub_eval {ψ : MvPowerSeries (Fin n) ℤ_[p]}
    (hψ : _root_.MvPowerSeries.IsRestricted (fun _ ↦ (1 : ℝ)) ψ) {P : MvPolynomial (Fin n) ℤ_[p]}
    {m : ℕ} (hP : ∀ t, (p : ℤ_[p]) ^ m ∣
      MvPowerSeries.coeff t (ψ - (P : MvPowerSeries (Fin n) ℤ_[p])))
    (x : Fin n → ℤ_[p]) :
    (p : ℤ_[p]) ^ m ∣ weightedEval (RingHom.id ℤ_[p]) x ψ - MvPolynomial.eval x P := by
  have hr : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
  have hx : ∀ i, ‖x i‖ ≤ (fun _ : Fin n ↦ (1 : ℝ)) i := fun i ↦ PadicInt.norm_le_one _
  have hφ : ∀ r : ℤ_[p], ‖RingHom.id ℤ_[p] r‖ ≤ ‖r‖ := fun r ↦ le_rfl
  let f : _root_.MvPowerSeries.IsRestricted.subring (R := ℤ_[p]) (fun _ : Fin n ↦ (1 : ℝ)) :=
    ⟨ψ, hψ⟩ - ⟨(P : MvPowerSeries (Fin n) ℤ_[p]), P.isRestricted _⟩
  have hsum := hasSum_restrictedEval₂ (RingHom.id ℤ_[p]) x hφ hx f
  have hf : restrictedEval₂ (RingHom.id ℤ_[p]) x hφ hx f =
      weightedEval (RingHom.id ℤ_[p]) x ψ - MvPolynomial.eval x P := by
    rw [map_sub, restrictedEval₂_polynomial, restrictedEval₂_apply]
    -- `MvPolynomial.eval x` is `MvPolynomial.eval₂ (RingHom.id _) x` by definition
    rfl
  have hterm : ∀ t, ‖weightedEvalTerm (RingHom.id ℤ_[p]) x
      (f : MvPowerSeries (Fin n) ℤ_[p]) t‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    intro t
    have hc : ‖MvPowerSeries.coeff t (f : MvPowerSeries (Fin n) ℤ_[p])‖ ≤
        (p : ℝ) ^ (-(m : ℤ)) := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact hP t
    rw [weightedEvalTerm_def, RingHom.id_apply, norm_mul]
    calc _ ≤ ‖MvPowerSeries.coeff t (f : MvPowerSeries (Fin n) ℤ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ ≤ _ := by rwa [mul_one]
  rw [← hf, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact hsum.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr.le hterm

/-- **Divisibility of the iterated differences of an orbit.** Let `Φ : Fin n → ℤ_[p]⟨X⟩` be
restricted power series with every coefficient of `Φᵢ - Xᵢ` divisible by `p`, and let `F` be the
map `x ↦ (Φᵢ(x))ᵢ` of `ℤ_[p]ⁿ`. Then `pᵐ` divides the `m`-th forward difference at `0` of every
coordinate of every orbit `k ↦ Fᵏ(ω)`. -/
theorem pow_dvd_fwdDiff_iter_weightedEval_iterate (Φ : Fin n → MvPowerSeries (Fin n) ℤ_[p])
    (hΦ : ∀ i, _root_.MvPowerSeries.IsRestricted (fun _ ↦ (1 : ℝ)) (Φ i))
    (hΦX : ∀ i t, (p : ℤ_[p]) ∣ MvPowerSeries.coeff t (Φ i - MvPowerSeries.X i))
    (ω : Fin n → ℤ_[p]) (i : Fin n) (m : ℕ) :
    (p : ℤ_[p]) ^ m ∣ (fwdDiff 1)^[m]
      (fun k : ℕ ↦ ((fun x j ↦ weightedEval (RingHom.id ℤ_[p]) x (Φ j))^[k] ω) i) 0 := by
  -- polynomials `P` agreeing with `Φ` modulo `pᵐ` and with `X` modulo `p`
  choose P hPX hPΦ using fun j ↦
    exists_mvPolynomial_C_dvd_sub_X_and_pow_dvd_coeff_sub (i := j) (hΦ j) (hΦX j) m
  set F : (Fin n → ℤ_[p]) → Fin n → ℤ_[p] := fun x j ↦ weightedEval (RingHom.id ℤ_[p]) x (Φ j)
  set G : (Fin n → ℤ_[p]) → Fin n → ℤ_[p] := fun x j ↦ MvPolynomial.eval x (P j)
  -- the orbits of `F` and `G` agree modulo `pᵐ`
  have horb : ∀ k j, (p : ℤ_[p]) ^ m ∣ (F^[k] ω) j - (G^[k] ω) j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← sub_add_sub_cancel _ (G (F^[k] ω) j)]
      exact dvd_add (pow_dvd_weightedEval_sub_eval (hΦ j) (hPΦ j) _)
        (Ideal.mem_span_singleton.mp (MvPolynomial.eval_sub_eval_mem (P j) fun i ↦
          Ideal.mem_span_singleton.mpr (ih i)))
  have hsplit : (fun k : ℕ ↦ (F^[k] ω) i) =
      (fun k : ℕ ↦ (F^[k] ω) i - (G^[k] ω) i) + fun k : ℕ ↦ (G^[k] ω) i := by
    funext k
    simp
  rw [hsplit, fwdDiff_iter_add, Pi.add_apply]
  refine dvd_add (dvd_fwdDiff_iter_of_forall_dvd fun k _ ↦ by simpa using horb k i) ?_
  simpa only [MvPolynomial.eval_X] using
    MvPolynomial.pow_dvd_fwdDiff_iter_eval_iterate (p : ℤ_[p]) P hPX m (MvPolynomial.X i) ω 0

end TauCeti
