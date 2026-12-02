/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicIndependent

/-!
# Injective evaluation of integer polynomials in the p-adic integers

A multivariate polynomial ring over the integers admits an injective evaluation in some ring of
p-adic integers that sends a prescribed nonzero polynomial to a unit. This allows the evaluation
to extend to a localization that inverts the polynomial.
-/

public section

open MvPolynomial Set

namespace TauCeti

/-- A nonzero integer polynomial admits an injective evaluation in some ring of p-adic integers
at which its value is a unit. -/
theorem exists_injective_aeval_padicInt_isUnit {ι : Type*} [Finite ι]
    {P : MvPolynomial ι ℤ} (hP : P ≠ 0) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (b : ι → ℤ_[p]),
      Function.Injective (aeval b : MvPolynomial ι ℤ →ₐ[ℤ] ℤ_[p]) ∧ IsUnit (aeval b P) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ : ∃ a : ι → ℤ, eval a P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun a ↦ by simpa only [map_zero] using h a)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes ((eval a P).natAbs + 1)
  have : Fact p.Prime := ⟨hprime⟩
  have ha' : ‖((eval a P : ℤ) : ℚ_[p])‖ = 1 := by
    refine (Padic.norm_int_le_one _).antisymm (le_of_not_gt fun h ↦ ?_)
    have hd := Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp h)
    exact (Nat.not_le_of_lt (Nat.lt_of_succ_le hp))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)
  let a' (i : ι) : ℚ_[p] := a i
  let Q := P.map (algebraMap ℤ ℚ_[p])
  have hQa : eval a' Q = ((eval a P : ℤ) : ℚ_[p]) := by
    simpa [a', Q, Function.comp_def] using (map_eval (algebraMap ℤ ℚ_[p]) a P).symm
  have hQanorm : ‖eval a' Q‖ = 1 := hQa ▸ ha'
  let U := Metric.ball a' 1 ∩ (fun x ↦ eval x Q) ⁻¹' Metric.ball (eval a' Q) 1
  obtain ⟨x, hx, hind⟩ :=
    (dense_setOf_algebraicIndependent (R := ℤ) (E := ℚ_[p]) (ι := ι)).inter_open_nonempty U
      (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_eval Q)))
      ⟨a', Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
  have hxnorm (i : ι) : ‖x i‖ ≤ 1 := by
    have hi := (dist_le_pi_dist x a' i).trans_lt (Metric.mem_ball.mp hx.1)
    rw [dist_eq_norm] at hi
    calc
      ‖x i‖ = ‖(x i - a' i) + a' i‖ := by rw [sub_add_cancel]
      _ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hi.le (Padic.norm_int_le_one (a i)))
  let b (i : ι) : ℤ_[p] := Padic.lift (x i) (hxnorm i)
  have hcoe (q : MvPolynomial ι ℤ) : ((aeval b q : ℤ_[p]) : ℚ_[p]) = aeval x q := by
    simpa only [b, RingHom.toIntAlgHom_apply, PadicInt.Coe.ringHom_apply, PadicInt.coe_lift] using
      comp_aeval_apply b (PadicInt.Coe.ringHom (p := p)).toIntAlgHom q
  refine ⟨p, inferInstance, b, fun f g heq ↦
    (algebraicIndependent_iff_injective_aeval.mp hind) ?_, PadicInt.isUnit_iff.mpr ?_⟩
  · simpa only [← hcoe] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) heq
  · rw [← PadicInt.norm_coe, hcoe, aeval_def, eval₂_eq_eval_map]
    refine (Padic.norm_eq_of_norm_sub_lt_right ?_).trans hQanorm
    rw [hQanorm, ← dist_eq_norm]
    exact Metric.mem_ball.mp hx.2

end TauCeti
