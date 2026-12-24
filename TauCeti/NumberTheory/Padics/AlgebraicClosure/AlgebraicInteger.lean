/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.LinearAlgebra.Countable
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ComplexEmbed
import TauCeti.NumberTheory.Padics.Cardinality
import TauCeti.NumberTheory.Padics.RatCast

/-!
# Algebraic integers from `p`-adic embeddings of `ℂ`

A complex number `z` is an algebraic integer as soon as its images under all ring homomorphisms
`ℂ →+* PadicAlgCl p`, for all primes `p`, have norm at most `1`. The bound at one prime already
makes `z` algebraic (`TauCeti.isAlgebraic_of_forall_ringEquiv_norm_apply_le`). Every root of the
minimal polynomial of `z` in `PadicAlgCl p` is such an image, since `ℚ(z)` is countable and
`PadicAlgCl p` is algebraically closed of the cardinality of the continuum; so the minimal
polynomial is a product of factors `X - r` with `‖r‖ ≤ 1`, and its rational coefficients have no
denominators.

## Main results

* `TauCeti.Complex.exists_ringHom_padicAlgCl_apply_eq`: every root in `PadicAlgCl p` of the minimal
  polynomial of an algebraic `z : ℂ` is `ι z` for a ring homomorphism `ι : ℂ →+* PadicAlgCl p`.
* `TauCeti.Complex.norm_coeff_minpoly_le_one_of_forall_norm_padicAlgCl_le_one`: if `‖ι z‖ ≤ 1` for
  every `ι : ℂ →+* PadicAlgCl p`, the coefficients of the minimal polynomial of `z` over `ℚ` have
  `p`-adic norm at most `1`.
* `TauCeti.Complex.isIntegral_of_forall_norm_padicAlgCl_le_one`: a complex number integral under
  every `ι : ℂ →+* PadicAlgCl p`, for every prime `p`, is an algebraic integer.

## Provenance

The source (https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6`,
Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC)
states the integrality of the values of the integral vacuum through the `p`-adic embeddings
`New.Parameters.ι_p` (`exists_mul_vacElem_integral_bounded` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean`); Tau Ceti states it as `IsIntegral ℤ`
(`TauCeti.WeilData.IsVacuumScale`). The results here relate the two; the proofs are new.
-/

public section

open Polynomial

namespace TauCeti.Complex

/-- Every root in `PadicAlgCl p` of the minimal polynomial of an algebraic complex number `z` is
the image of `z` under some ring homomorphism `ℂ →+* PadicAlgCl p`. -/
theorem exists_ringHom_padicAlgCl_apply_eq (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : IsIntegral ℚ z) {r : PadicAlgCl p} (hr : aeval r (minpoly ℚ z) = 0) :
    ∃ ι : ℂ →+* PadicAlgCl p, ι z = r := by
  let k := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ k := IntermediateField.adjoin.finiteDimensional hz
  have : Countable k := Countable.of_moduleFinite (R := ℚ)
  let φ₀ : k →ₐ[ℚ] PadicAlgCl p := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hz).symm
    ⟨r, by
      rw [mem_aroots]
      exact ⟨minpoly.ne_zero hz, hr⟩⟩
  let : Algebra k (PadicAlgCl p) := φ₀.toRingHom.toAlgebra
  obtain ⟨σ, hσ⟩ :=
    Padic.exists_ringEquiv_complex_apply_algebraMap p (PadicAlgCl p) (algebraMap k ℂ)
  have hgen : algebraMap k (PadicAlgCl p) (IntermediateField.AdjoinSimple.gen ℚ z) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hz _
  refine ⟨σ.symm.toRingHom, σ.symm_apply_eq.mpr ?_⟩
  rw [← hgen, hσ, IntermediateField.AdjoinSimple.algebraMap_gen]

/-- The coefficients of the minimal polynomial over `ℚ` of a complex number `z` whose images
under all ring homomorphisms `ℂ →+* PadicAlgCl p` have norm at most `1` have `p`-adic norm at
most `1`. -/
theorem norm_coeff_minpoly_le_one_of_forall_norm_padicAlgCl_le_one (p : ℕ) [Fact p.Prime] {z : ℂ}
    (h : ∀ ι : ℂ →+* PadicAlgCl p, ‖ι z‖ ≤ 1) (n : ℕ) :
    ‖((minpoly ℚ z).coeff n : ℚ_[p])‖ ≤ 1 := by
  by_cases hz : IsIntegral ℚ z
  swap
  · simp [minpoly.eq_zero hz]
  set f := (minpoly ℚ z).map (algebraMap ℚ (PadicAlgCl p))
  have hf : f.Monic := (minpoly.monic hz).map _
  -- The roots of `f` have norm at most `1`, so `f` lifts to the closed unit ball.
  have hroot {r : PadicAlgCl p} (hr : r ∈ f.roots) : ‖r‖ ≤ 1 := by
    rw [mem_roots_map (minpoly.ne_zero hz), ← aeval_def] at hr
    obtain ⟨ι, rfl⟩ := exists_ringHom_padicAlgCl_apply_eq p hz hr
    exact h ι
  have hlifts : f ∈ lifts (Subring.unitClosedBall (PadicAlgCl p)).subtype :=
    (IsAlgClosed.splits f).mem_lift_of_roots_mem_range hf _ fun r hr ↦
      ⟨⟨r, Subring.mem_unitClosedBall.mpr (hroot hr)⟩, rfl⟩
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts f).mp hlifts n
  have hcoe : (((minpoly ℚ z).coeff n : ℚ_[p]) : PadicAlgCl p) = f.coeff n := by
    simp [f, coeff_map]
  rw [← PadicAlgCl.norm_extends, hcoe, ← hc]
  exact Subring.mem_unitClosedBall.mp c.property

/-- **Algebraic integers from `p`-adic bounds.** A complex number whose images under all ring
homomorphisms `ℂ →+* PadicAlgCl p`, for all primes `p`, have norm at most `1` is an algebraic
integer. -/
theorem isIntegral_of_forall_norm_padicAlgCl_le_one {z : ℂ}
    (h : ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p), ‖ι z‖ ≤ 1) : IsIntegral ℤ z := by
  -- The bound at the prime `2` already makes `z` algebraic.
  have hz : IsIntegral ℚ z :=
    (isAlgebraic_of_forall_ringEquiv_norm_apply_le fun ι ↦ h 2 ι.toRingHom).isIntegral
  have hcoeff (n : ℕ) : (minpoly ℚ z).coeff n ∈ Set.range (Int.castRingHom ℚ) := by
    have hden := _root_.Padic.forall_norm_rat_le_one_iff_den_eq_one.mp fun p ↦
      norm_coeff_minpoly_le_one_of_forall_norm_padicAlgCl_le_one p (h p) n
    exact ⟨_, (Rat.den_eq_one_iff _).mp hden⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hz)
  refine ⟨Q, hQm, ?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← eval₂_map, algebraMap_int_eq, hQ]
  exact minpoly.aeval ℚ z

end TauCeti.Complex
