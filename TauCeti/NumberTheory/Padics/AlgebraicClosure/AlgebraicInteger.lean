/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.LinearAlgebra.Countable
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Minpoly.Lifts
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ComplexEmbed
import TauCeti.NumberTheory.Padics.Cardinality
import TauCeti.NumberTheory.Padics.RatCast

/-!
# Algebraic integers from `p`-adic embeddings

If every root in `PadicAlgCl p` of the minimal polynomial over `ℚ` of an element has norm at most
`1`, the minimal polynomial is a product of factors `X - r` with `‖r‖ ≤ 1`, so its rational
coefficients are `p`-adic integers (`TauCeti.norm_coeff_minpoly_le_one_of_forall_mem_aroots`).
In an algebraic extension `F` of `ℚ` these roots are the images of the element under the
embeddings `F →ₐ[ℚ] PadicAlgCl p`. Hence, for a prime `l`, some `lⁿ x` with `x ∈ F` is an algebraic
integer exactly when `x` has norm at most `1` under every embedding into `PadicAlgCl p`, for every
prime `p ≠ l` (`TauCeti.exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one`): the
coefficients of the minimal polynomial then have `l`-power denominators, which scaling the roots by
a power of `l` clears.

Similarly, a complex number `z` is an algebraic integer as soon as its images under all ring
isomorphisms `ℂ ≃+* PadicAlgCl p`, for all primes `p`, have norm at most `1`. The bound at one
prime already makes `z` algebraic (`TauCeti.isAlgebraic_of_forall_ringEquiv_norm_apply_le`).
Every root of the minimal polynomial of `z` in `PadicAlgCl p` is such an image, since `ℚ(z)` is
countable and `PadicAlgCl p` is algebraically closed of the cardinality of the continuum; so the
minimal polynomial is a product of factors `X - r` with `‖r‖ ≤ 1`, and its rational coefficients
have no denominators.

## Main results

* `TauCeti.norm_coeff_minpoly_le_one_of_forall_mem_aroots`: if the roots of the minimal polynomial
  in `PadicAlgCl p` have norm at most `1`, its coefficients have `p`-adic norm at most `1`.
* `TauCeti.norm_coeff_minpoly_le_one_of_forall_norm_algHom_le_one`: the same conclusion for an
  element of an algebraic extension of `ℚ` of norm at most `1` under every embedding into
  `PadicAlgCl p`.
* `TauCeti.exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one`: integrality after
  multiplication by a power of a prime `l` is integrality under every embedding into
  `PadicAlgCl p`, for every prime `p ≠ l`.
* `TauCeti.Complex.exists_ringEquiv_padicAlgCl_apply_eq`: every root in `PadicAlgCl p` of the
  minimal polynomial of an algebraic `z : ℂ` is `ι z` for a ring isomorphism
  `ι : ℂ ≃+* PadicAlgCl p`.
* `TauCeti.Complex.norm_coeff_minpoly_le_one_of_forall_norm_padicAlgCl_le_one`: if `‖ι z‖ ≤ 1` for
  every `ι : ℂ ≃+* PadicAlgCl p`, the coefficients of the minimal polynomial of `z` over `ℚ` have
  `p`-adic norm at most `1`.
* `TauCeti.Complex.isIntegral_of_forall_norm_padicAlgCl_le_one`: a complex number integral under
  every `ι : ℂ ≃+* PadicAlgCl p`, for every prime `p`, is an algebraic integer.

## Provenance

The source (https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6`,
Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC)
states the integrality of the values of the integral vacuum through the `p`-adic embeddings
`New.Parameters.ι_p` (`exists_mul_vacElem_integral_bounded` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean`); Tau Ceti states it as `IsIntegral ℤ`
(`TauCeti.WeilData.IsVacuumScale`). The results on complex numbers relate the two; the proofs are
new.
-/

public section

open Polynomial

namespace TauCeti

/-- If every root in `PadicAlgCl p` of the minimal polynomial over `ℚ` of an element `x` has norm
at most `1`, the coefficients of this minimal polynomial have `p`-adic norm at most `1`: the
minimal polynomial is then a product of factors `X - r` over the closed unit ball. -/
theorem norm_coeff_minpoly_le_one_of_forall_mem_aroots {A : Type*} [Ring A] [Algebra ℚ A]
    (p : ℕ) [Fact p.Prime] {x : A} (h : ∀ r ∈ (minpoly ℚ x).aroots (PadicAlgCl p), ‖r‖ ≤ 1)
    (n : ℕ) : ‖((minpoly ℚ x).coeff n : ℚ_[p])‖ ≤ 1 := by
  by_cases hx : IsIntegral ℚ x
  swap
  · simp [minpoly.eq_zero hx]
  set f := (minpoly ℚ x).map (algebraMap ℚ (PadicAlgCl p))
  have hlifts : f ∈ lifts (Subring.unitClosedBall (PadicAlgCl p)).subtype :=
    (IsAlgClosed.splits f).mem_lift_of_roots_mem_range ((minpoly.monic hx).map _) _ fun r hr ↦
      ⟨⟨r, Subring.mem_unitClosedBall.mpr (h r hr)⟩, rfl⟩
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts f).mp hlifts n
  have hcoe : (((minpoly ℚ x).coeff n : ℚ_[p]) : PadicAlgCl p) = f.coeff n := by
    simp [f, coeff_map]
  rw [← PadicAlgCl.norm_extends, hcoe, ← hc]
  exact Subring.mem_unitClosedBall.mp c.property

section Algebraic

variable {F : Type*} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]

/-- Let `F` be an algebraic extension of `ℚ`. If the images of `x ∈ F` under all embeddings
`F →ₐ[ℚ] PadicAlgCl p` have norm at most `1`, the coefficients of the minimal polynomial of `x`
over `ℚ` have `p`-adic norm at most `1`. -/
theorem norm_coeff_minpoly_le_one_of_forall_norm_algHom_le_one (p : ℕ) [Fact p.Prime] {x : F}
    (h : ∀ ι : F →ₐ[ℚ] PadicAlgCl p, ‖ι x‖ ≤ 1) (n : ℕ) :
    ‖((minpoly ℚ x).coeff n : ℚ_[p])‖ ≤ 1 := by
  refine norm_coeff_minpoly_le_one_of_forall_mem_aroots p (fun r hr ↦ ?_) n
  -- Every root of the minimal polynomial is the image of `x` under some embedding.
  obtain ⟨ι, rfl⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun y ↦ ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩) (mem_aroots.mp hr).2
  exact h ι

/-- **Integrality away from a prime.** Let `F` be an algebraic extension of `ℚ` and `l` a prime.
Some `lⁿ x` with `x ∈ F` is an algebraic integer exactly when, for every prime `p ≠ l`, the images
of `x` under all embeddings `F →ₐ[ℚ] PadicAlgCl p` have norm at most `1`. -/
theorem exists_isIntegral_pow_mul_iff_forall_norm_algHom_le_one {l : ℕ} (hl : l.Prime) {x : F} :
    (∃ n : ℕ, IsIntegral ℤ ((l : F) ^ n * x)) ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≠ l → ∀ ι : F →ₐ[ℚ] PadicAlgCl p, ‖ι x‖ ≤ 1 := by
  constructor
  · rintro ⟨n, hn⟩ p _ hp ι
    -- `ι (lⁿ x)` is integral, so has norm at most `1`, and `l` has norm `1` away from `l`.
    have hl1 : ‖(l : PadicAlgCl p)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
        Padic.norm_natCast_eq_one_iff, Nat.coprime_primes Fact.out hl]
      exact hp
    simpa [hl1] using IsUltrametricDist.norm_le_one_of_isIntegral (fun y k _ ↦ norm_pow y k)
      (hn.map (ι.restrictScalars ℤ))
  · intro h
    have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    set P := minpoly ℚ x
    -- The coefficients of the minimal polynomial have `l`-power denominators.
    have hk (j : ℕ) : ∃ k : ℕ, (P.coeff j).den = l ^ k :=
      (Padic.forall_norm_rat_le_one_iff_exists_den_eq_pow hl).mp fun p hp ↦
        let : Fact (p : ℕ).Prime := ⟨p.prop⟩
        norm_coeff_minpoly_le_one_of_forall_norm_algHom_le_one p (h p hp) j
    choose k hk using hk
    let N := ∑ j ∈ Finset.range (P.natDegree + 1), k j
    -- Scaling the roots by `l ^ N` clears these denominators.
    have hlifts : P.scaleRoots ((l : ℚ) ^ N) ∈ lifts (algebraMap ℤ ℚ) := by
      refine (lifts_iff_coeff_lifts _).mpr fun j ↦ ?_
      rw [coeff_scaleRoots]
      rcases lt_trichotomy j P.natDegree with hj | rfl | hj
      · have hkN : k j ≤ N :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        refine ⟨(P.coeff j).num * (l : ℤ) ^ (N - k j) * ((l : ℤ) ^ N) ^ (P.natDegree - j - 1),
          ?_⟩
        have hpow : ((l : ℚ) ^ N) ^ (P.natDegree - j) =
            (l : ℚ) ^ k j * (l : ℚ) ^ (N - k j) * ((l : ℚ) ^ N) ^ (P.natDegree - j - 1) := by
          rw [← pow_add, Nat.add_sub_cancel' hkN, ← pow_succ', Nat.sub_add_cancel (by omega)]
        have hnum : P.coeff j * (l : ℚ) ^ k j = (P.coeff j).num := by
          rw [← Rat.mul_den_eq_num, hk j, Nat.cast_pow]
        rw [hpow, ← mul_assoc, ← mul_assoc, hnum]
        push_cast
        ac_rfl
      · exact ⟨1, by simpa using ((minpoly.monic hx : P.Monic).leadingCoeff).symm⟩
      · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt hj]⟩
    obtain ⟨g, hg, -, hgm⟩ :=
      lifts_and_natDegree_eq_and_monic hlifts ((monic_scaleRoots_iff _).mpr (minpoly.monic hx))
    refine ⟨N, g, hgm, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap ℚ, hg]
    simpa using scaleRoots_aeval_eq_zero (r := (l : ℚ) ^ N) (minpoly.aeval ℚ x)

end Algebraic

end TauCeti

namespace TauCeti.Complex

/-- Every root in `PadicAlgCl p` of the minimal polynomial of an algebraic complex number `z` is
the image of `z` under some ring isomorphism `ℂ ≃+* PadicAlgCl p`. -/
theorem exists_ringEquiv_padicAlgCl_apply_eq (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : IsIntegral ℚ z) {r : PadicAlgCl p} (hr : aeval r (minpoly ℚ z) = 0) :
    ∃ ι : ℂ ≃+* PadicAlgCl p, ι z = r := by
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
    (AlgHom.algebraMap_toAlgebra_apply φ₀ _).trans
      (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hz _)
  refine ⟨σ.symm, σ.symm_apply_eq.mpr ?_⟩
  rw [← hgen, hσ, IntermediateField.AdjoinSimple.algebraMap_gen]

/-- The coefficients of the minimal polynomial over `ℚ` of a complex number `z` whose images
under all ring isomorphisms `ℂ ≃+* PadicAlgCl p` have norm at most `1` have `p`-adic norm at
most `1`. -/
theorem norm_coeff_minpoly_le_one_of_forall_norm_padicAlgCl_le_one (p : ℕ) [Fact p.Prime] {z : ℂ}
    (h : ∀ ι : ℂ ≃+* PadicAlgCl p, ‖ι z‖ ≤ 1) (n : ℕ) :
    ‖((minpoly ℚ z).coeff n : ℚ_[p])‖ ≤ 1 := by
  refine norm_coeff_minpoly_le_one_of_forall_mem_aroots p (fun r hr ↦ ?_) n
  obtain ⟨hne, hr⟩ := mem_aroots.mp hr
  obtain ⟨ι, rfl⟩ := exists_ringEquiv_padicAlgCl_apply_eq p
    (minpoly.ne_zero_iff.mp fun h0 ↦ hne (by simp [h0])) hr
  exact h ι

/-- **Algebraic integers from `p`-adic bounds.** A complex number whose images under all ring
isomorphisms `ℂ ≃+* PadicAlgCl p`, for all primes `p`, have norm at most `1` is an algebraic
integer. -/
theorem isIntegral_of_forall_norm_padicAlgCl_le_one {z : ℂ}
    (h : ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p), ‖ι z‖ ≤ 1) : IsIntegral ℤ z := by
  -- The bound at the prime `2` already makes `z` algebraic.
  have hz : IsIntegral ℚ z :=
    (isAlgebraic_of_forall_ringEquiv_norm_apply_le (h 2)).isIntegral
  have hcoeff (n : ℕ) : (minpoly ℚ z).coeff n ∈ Set.range (algebraMap ℤ ℚ) := by
    have hden := _root_.Padic.forall_norm_rat_le_one_iff_den_eq_one.mp fun p ↦
      norm_coeff_minpoly_le_one_of_forall_norm_padicAlgCl_le_one p (h p) n
    exact ⟨_, (Rat.den_eq_one_iff _).mp hden⟩
  exact hz.of_minpoly_mem_lifts ((lifts_iff_coeff_lifts _).mpr hcoeff)

end TauCeti.Complex
