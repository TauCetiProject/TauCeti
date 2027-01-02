/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.ForwardDiff
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients

/-!
# Iterated differences of orbits of maps congruent to the identity

Let `Φ = (Φ₁, …, Φₙ)` be restricted power series over `ℤ_[p]` with every coefficient of
`Φᵢ - Xᵢ` divisible by `p`, and let `F : ℤ_[p]ⁿ → ℤ_[p]ⁿ` be the map `x ↦ (Φᵢ(x))ᵢ`. Then the
`m`-th forward difference at `0` of every coordinate of every orbit `k ↦ Fᵏ(ω)` is divisible
by `pᵐ`. This is the divisibility estimate behind the `p`-adic analytic interpolation of such
orbits (Bell–Ghioca–Tucker), in the form of Poonen's proof, which needs less than the
hypotheses of Bell–Ghioca–Tucker.

## Main results

* `TauCeti.exists_mvPolynomial_C_dvd_sub_X_and_pow_dvd_coeff_sub`: a restricted series congruent
  to `Xᵢ` modulo `p` agrees modulo `pᵐ` with a polynomial congruent to `Xᵢ` modulo `p`.
* `TauCeti.pow_dvd_restrictedEval₂`: if `pᵐ` divides every coefficient of a restricted series,
  then `pᵐ` divides its value at every point of `ℤ_[p]ⁿ`.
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

namespace TauCeti

open _root_.MvPowerSeries (restrictedEval₂ restrictedEval₂_polynomial restrictedEval₂_apply)
open TauCeti.Huber (weightedEval)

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
    have h := _root_.MvPowerSeries.isRestricted_one_iff.mp hψ
    refine (eventually_cofinite.mp (h.eventually (gt_mem_nhds hr))).subset fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt] at ht ⊢
    contrapose! ht
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp ht.le)
  set S : Finset (Fin n →₀ ℕ) := insert (Finsupp.single i 1) hfin.toFinset
  set P : MvPolynomial (Fin n) ℤ_[p] := MvPowerSeries.truncFinset ℤ_[p] S ψ
  refine ⟨P, ?_, fun t ↦ ?_⟩
  · rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro t
    have hX : (MvPolynomial.X i : MvPolynomial (Fin n) ℤ_[p]).coeff t =
        MvPowerSeries.coeff t (MvPowerSeries.X i) := by
      rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_X]
    have hsub : (P - MvPolynomial.X i : MvPolynomial (Fin n) ℤ_[p]).coeff t =
        P.coeff t - (MvPolynomial.X i : MvPolynomial (Fin n) ℤ_[p]).coeff t := by
      simp
    rw [hsub, hX]
    by_cases ht : t ∈ S
    · rw [MvPowerSeries.coeff_truncFinset_of_mem ψ ht, ← map_sub]
      exact hψX t
    · have hne : t ≠ Finsupp.single i 1 := fun h ↦ ht (h ▸ Finset.mem_insert_self _ _)
      rw [MvPowerSeries.coeff_truncFinset_eq_zero ψ ht]
      simp [MvPowerSeries.coeff_X, hne]
  · rw [map_sub, MvPolynomial.coeff_coe]
    by_cases ht : t ∈ S
    · rw [MvPowerSeries.coeff_truncFinset_of_mem ψ ht, sub_self]
      exact dvd_zero _
    · rw [MvPowerSeries.coeff_truncFinset_eq_zero ψ ht, sub_zero]
      by_contra hdvd
      exact ht (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hdvd))

/-- If `pᵐ` divides every coefficient of a series `f` restricted at radius `1`, then `pᵐ` divides
the value of `f` at every point of `ℤ_[p]ⁿ`. -/
theorem pow_dvd_restrictedEval₂
    (f : _root_.MvPowerSeries.IsRestricted.subring (R := ℤ_[p]) (fun _ : Fin n ↦ (1 : ℝ)))
    {m : ℕ}
    (hf : ∀ t, (p : ℤ_[p]) ^ m ∣ MvPowerSeries.coeff t (f : MvPowerSeries (Fin n) ℤ_[p]))
    (x : Fin n → ℤ_[p]) (hφ : ∀ r : ℤ_[p], ‖RingHom.id ℤ_[p] r‖ ≤ ‖r‖)
    (hx : ∀ i, ‖x i‖ ≤ (fun _ : Fin n ↦ (1 : ℝ)) i) :
    (p : ℤ_[p]) ^ m ∣ restrictedEval₂ (RingHom.id ℤ_[p]) x hφ hx f := by
  have : ∀ _ : Fin n, Fact ((0 : ℝ) < 1) := fun _ ↦ ⟨one_pos⟩
  have hc : ∀ t, ‖MvPowerSeries.coeff t (f : MvPowerSeries (Fin n) ℤ_[p])‖ ≤
      (p : ℝ) ^ (-(m : ℤ)) := by
    intro t
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact hf t
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact (_root_.MvPowerSeries.norm_restrictedEval₂_le (RingHom.id ℤ_[p]) x hφ hx f).trans
    (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by simpa using hc t)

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
      set x := F^[k] ω
      have hx : ∀ i, ‖x i‖ ≤ (fun _ : Fin n ↦ (1 : ℝ)) i := fun i ↦ PadicInt.norm_le_one _
      have hφ : ∀ r : ℤ_[p], ‖RingHom.id ℤ_[p] r‖ ≤ ‖r‖ := fun _ ↦ le_rfl
      let f : _root_.MvPowerSeries.IsRestricted.subring (R := ℤ_[p])
          (fun _ : Fin n ↦ (1 : ℝ)) :=
        ⟨Φ j, hΦ j⟩ - ⟨(P j : MvPowerSeries (Fin n) ℤ_[p]), (P j).isRestricted _⟩
      have hf : ∀ t, (p : ℤ_[p]) ^ m ∣
          MvPowerSeries.coeff t (f : MvPowerSeries (Fin n) ℤ_[p]) := by
        intro t
        simpa only [f, AddSubgroupClass.coe_sub, Subtype.coe_mk] using hPΦ j t
      have hd := pow_dvd_restrictedEval₂ f hf x hφ hx
      have he : restrictedEval₂ (RingHom.id ℤ_[p]) x hφ hx f = F x j - G x j := by
        dsimp only [f, F, G]
        rw [map_sub, restrictedEval₂_polynomial, restrictedEval₂_apply, MvPolynomial.eval₂_id]
      rw [he] at hd
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← sub_add_sub_cancel _ (G (F^[k] ω) j)]
      exact dvd_add hd
        (Ideal.mem_span_singleton.mp (MvPolynomial.eval_sub_eval_mem (P j) fun i ↦
          Ideal.mem_span_singleton.mpr (ih i)))
  have hsplit : (fun k : ℕ ↦ (F^[k] ω) i) =
      (fun k : ℕ ↦ (F^[k] ω) i - (G^[k] ω) i) + fun k : ℕ ↦ (G^[k] ω) i := by
    funext k
    simp
  rw [hsplit, fwdDiff_iter_add, Pi.add_apply]
  refine dvd_add (dvd_fwdDiff_iter_of_forall_dvd fun k _ ↦ by simpa using horb k i) ?_
  simpa only [MvPolynomial.eval_X] using
    pow_dvd_fwdDiff_iter_eval_iterate (p : ℤ_[p]) P hPX m (MvPolynomial.X i) ω 0

end TauCeti
