/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Analysis.Complex.AlgebraicOrbit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.NumberTheory.Padics.Cardinality

/-!
# Algebraic integers from bounded conjugates and `p`-adic embeddings of `ℂ`

A complex number `z` whose conjugates under all field automorphisms of `ℂ` are bounded is algebraic
(`TauCeti.Complex.isAlgebraic_of_forall_norm_ringEquiv_le`). It is moreover an algebraic integer
as soon as its images under all ring homomorphisms `ℂ →+* PadicAlgCl p`, for all primes `p`, have
norm at most `1`. Every root of the minimal polynomial of `z` in `PadicAlgCl p` is such an image,
since `ℚ(z)` is countable and `PadicAlgCl p` is algebraically closed of the cardinality of the
continuum; so the minimal polynomial is a product of factors `X - r` with `‖r‖ ≤ 1`, and its
rational coefficients have no denominators.

## Main results

* `TauCeti.Complex.exists_ringHom_padicAlgCl_apply_eq`: every root in `PadicAlgCl p` of the minimal
  polynomial of an algebraic `z : ℂ` is `ι z` for a ring homomorphism `ι : ℂ →+* PadicAlgCl p`.
* `TauCeti.Complex.isIntegral_of_forall_norm_padicAlgCl_le_one`: an algebraic `z` integral under
  every `ι : ℂ →+* PadicAlgCl p` is an algebraic integer.
* `TauCeti.Complex.isIntegral_of_forall_norm_le`: a complex number with bounded conjugates that is
  integral under every `ι : ℂ →+* PadicAlgCl p` is an algebraic integer.

## Provenance

The source (https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6`,
Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC)
states the integrality of the values of the integral vacuum through the `p`-adic embeddings
`New.Parameters.ι_p` (`exists_mul_vacElem_integral_bounded` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean`); Tau Ceti states it as `IsIntegral ℤ`
(`TauCeti.WeilData.IsVacuumScale`). The results here relate the two; the proofs are new.
-/

public section

open Polynomial Cardinal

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
  have : FaithfulSMul k (PadicAlgCl p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr φ₀.toRingHom.injective
  obtain ⟨ψ⟩ := nonempty_algEquiv (k := k)
    (Padic.cardinalMk_eq_continuum_of_isAlgebraic (p := p) (PadicAlgCl p))
  refine ⟨ψ.symm.toRingEquiv.toRingHom, ?_⟩
  have h := ψ.symm.commutes (IntermediateField.AdjoinSimple.gen ℚ z)
  simp only [φ₀, RingHom.algebraMap_toAlgebra] at h
  simpa using h.trans (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hz _)

/-- The coefficients of the minimal polynomial over `ℚ` of a complex number `z` whose images
under all ring homomorphisms `ℂ →+* PadicAlgCl p` have norm at most `1` have `p`-adic norm at
most `1`. -/
theorem norm_coeff_minpoly_le_one_of_forall_padicAlgCl (p : ℕ) [Fact p.Prime] {z : ℂ}
    (h : ∀ ι : ℂ →+* PadicAlgCl p, ‖ι z‖ ≤ 1) (n : ℕ) :
    ‖((minpoly ℚ z).coeff n : ℚ_[p])‖ ≤ 1 := by
  by_cases hz : IsIntegral ℚ z
  swap
  · simp [minpoly.eq_zero hz]
  set f := (minpoly ℚ z).map (algebraMap ℚ (PadicAlgCl p))
  have hf : f.Monic := (minpoly.monic hz).map _
  -- `f` is the product of the `X - r` over its roots, each of norm at most `1`.
  have hroot {r : PadicAlgCl p} (hr : r ∈ f.roots) : ‖r‖ ≤ 1 := by
    rw [mem_roots_map (minpoly.ne_zero hz), ← aeval_def] at hr
    obtain ⟨ι, rfl⟩ := exists_ringHom_padicAlgCl_apply_eq p hz hr
    exact h ι
  have hlifts : f ∈ lifts (Subring.unitClosedBall (PadicAlgCl p)).subtype := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf IsAlgClosed.card_roots_eq_natDegree]
    refine Subsemiring.multiset_prod_mem _ _ fun q hq ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
    exact ⟨X - C ⟨r, Subring.mem_unitClosedBall.mpr (hroot hr)⟩, by simp⟩
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts f).mp hlifts n
  have hcoe : (((minpoly ℚ z).coeff n : ℚ_[p]) : PadicAlgCl p) = f.coeff n := by
    simp [f, coeff_map]
  rw [← PadicAlgCl.norm_extends, hcoe, ← hc]
  exact Subring.mem_unitClosedBall.mp c.property

/-- **Algebraic integers from `p`-adic bounds.** An algebraic complex number whose images under
all ring homomorphisms `ℂ →+* PadicAlgCl p`, for all primes `p`, have norm at most `1` is an
algebraic integer. -/
theorem isIntegral_of_forall_norm_padicAlgCl_le_one {z : ℂ} (hz : IsIntegral ℚ z)
    (h : ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p), ‖ι z‖ ≤ 1) : IsIntegral ℤ z := by
  have hcoeff (n : ℕ) : (minpoly ℚ z).coeff n ∈ Set.range (Int.castRingHom ℚ) := by
    set c := (minpoly ℚ z).coeff n
    suffices hden : c.den = 1 from ⟨c.num, by simp [Rat.intCast_num_of_den_eq_one hden]⟩
    by_contra hne
    have hp : Fact c.den.minFac.Prime := ⟨Nat.minFac_prime hne⟩
    have hunit := PadicInt.isUnit_den c
      (norm_coeff_minpoly_le_one_of_forall_padicAlgCl c.den.minFac (h _) n)
    rw [PadicInt.isUnit_iff, ← Int.cast_natCast] at hunit
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (Int.natCast_dvd_natCast.mpr c.den.minFac_dvd)
      |>.ne hunit
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hz)
  refine ⟨Q, hQm, ?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← eval₂_map, algebraMap_int_eq, hQ]
  exact minpoly.aeval ℚ z

/-- **Algebraic integers from bounded conjugates and `p`-adic bounds.** A complex number whose
conjugates under all automorphisms of `ℂ` are bounded, and whose images under all ring
homomorphisms `ℂ →+* PadicAlgCl p`, for all primes `p`, have norm at most `1`, is an algebraic
integer. -/
theorem isIntegral_of_forall_norm_le {z : ℂ} {B : ℝ} (hB : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ B)
    (h : ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p), ‖ι z‖ ≤ 1) : IsIntegral ℤ z :=
  isIntegral_of_forall_norm_padicAlgCl_le_one
    (isAlgebraic_of_forall_norm_ringEquiv_le mk_complex hB).isIntegral h

end TauCeti.Complex
