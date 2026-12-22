/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Residue
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.PointMass

/-!
# Vacuum combinations from functions modulo an ideal

Let `W` be Weil data for a CM type of a CM field `E`, `S` a set of finite places disjoint from its
conjugate, `N ≠ ⊥` an ideal of `𝒪_E`, and `Ψ` a complex function on `R_N^n`, where `R_N = Ô / N Ô`.
By finite Fourier inversion (`TauCeti.WeilData.schrodingerOp_integralBoxResidueLift`), the datum
named by `Ψ` on the integral vacuum is a finite combination of finite Heisenberg translates of the
integral vacuum whose coefficients are root-of-unity averages of `Ψ` with denominator `#(R_N^n)`.
The same holds for any datum `f`, with the translates of the projection `P^S f`: a denominator and
a size for the values of `Ψ` give a denominator and a size for the combination.

## Main results

* `TauCeti.WeilData.isBoundedCombination_schrodingerOp_integralBoxResidueLift`: the datum named by
  `Ψ` sends `f` to a bounded combination of translates of `P^S f`, in the sense of
  `TauCeti.IsBoundedCombination`.
* `TauCeti.WeilData.absNorm_pow_mul_inv_card_mem`: if `N` divides `g * q` and `q⁻¹ ∈ R`, then
  `N(g) ^ #n * #(R_N^n)⁻¹ ∈ R`.
* `TauCeti.WeilData.isBoundedCombination_schrodingerOp_integralBoxResidueLift_of_mul_mem`: if `N`
  divides `g * q` and `d * q`, the datum is a combination of translates by vectors `y` with
  `star d * y` integral away from `q`, with denominator `N(g) ^ #n`.
* `TauCeti.WeilData.isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le`:
  if `∑_a ‖σ (Ψ a)‖ ≤ B` for every `σ : ℂ ≃+* ℂ`, the datum on `vac°` is a vacuum combination of
  size `B`.
* `TauCeti.WeilData.isVacuumCombination_schrodingerOp_integralBoxResidueLift`:
  a uniform bound `‖σ (Ψ a)‖ ≤ M` gives size `#(R_N^n) * M`.
* `TauCeti.WeilData.isVacuumCombination_schrodingerOp_integralBoxResidueLift_single`:
  the point mass at one residue gives a vacuum combination of size `1`.

## Provenance

Adapted from `New.Parameters.isAdmissibleCombination_vacuumDatum_of_sum_le`,
`New.Parameters.isVacuumCombination_vacuumDatum`, and
`New.Parameters.isAdmissibleCombination_vacuumDatum_indicator` in
`grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to any set of places `S` disjoint from its conjugate, any nonzero ideal `N`, and any
scale `c`.

The bounded combinations are adapted from `New.Seesaw.card_residueRing_pi_dvd`,
`New.Seesaw.star_idem_smul_mem_translations`,
`New.Seesaw.isAdmissibleCombination_schrodingerOp_of_reduction` and
`New.Seesaw.isAdmissibleCombination_schrodingerOp` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where `S` is the set of places dividing `N`
and `R` is the ring of numbers integral away from `q`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}

local notation "O" => integralAdeles (𝓞 E) E

/-- **Functions modulo an ideal name bounded combinations of translates.** Let `Ψ` be a function on
`R_N^n` with values in a subring `R` of `ℂ` that contains the roots of unity, and let `D` be a
scalar with `D * #(R_N^n)⁻¹ ∈ R`. If `∑_a ‖τ_k (Ψ a)‖ ≤ B` for every automorphism `τ_k` of a
family, then the datum named by the lift of `Ψ` sends `f` to a combination of the translates
`ϱ_f(y) (P^S f)` with coefficients `r_y` such that `D * r_y ∈ R` and `∑_y ‖τ_k r_y‖ ≤ B`. The
vectors `y` are supported at the conjugate of `S`, and `m * star y` is integral for every
`m ∈ N Ô`. -/
theorem isBoundedCombination_schrodingerOp_integralBoxResidueLift {κ : Type*} (τ : κ → ℂ ≃+* ℂ)
    {R : Subring ℂ} (hR : ∀ ζ : ℂ, IsOfFinOrder ζ → ζ ∈ R)
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {Ψ : (n → O ⧸ completedIdeal E N) → ℂ} {D : ℂ} {B : ℝ}
    (hD : D * (Nat.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ ∈ R) (hΨ : ∀ a, Ψ a ∈ R)
    (hB : ∀ k, ∑ᶠ a, ‖τ k (Ψ a)‖ ≤ B) (f : W.spaceOfData s) :
    IsBoundedCombination R (Complex.autSeminorm ∘ τ)
      (fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (W.projOn s S f))
      {y | projectPlaces S (star y) = star y ∧
        ∀ m ∈ completedIdeal E N, ∀ i, (m : 𝔸ᶠ[E]) * star (y i) ∈ O} D B
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) f) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  let := Fintype.ofFinite (O ⧸ completedIdeal E N)
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (K := E)
    (FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
  let u (b : n → O ⧸ completedIdeal E N) (i : n) : O := (b i).out
  let y (b : n → O ⧸ completedIdeal E N) : n → 𝔸ᶠ[E] :=
    star (projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (u b i : 𝔸ᶠ[E]))
  let χ (z : O ⧸ completedIdeal E N) : ℂ := completedIdealAddChar W.selfDualAddChar
    W.forall_selfDualAddChar_mul_eq_one_iff hN ht z
  -- the character `χ` of the finite ring `R_N` takes values in the roots of unity
  have hχ z : IsOfFinOrder (χ z) := Circle.coeHom.isOfFinOrder <|
    (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff hN
      ht).toMonoidHom.isOfFinOrder (isOfFinOrder_of_finite (Multiplicative.ofAdd z))
  have hy b : y b ∈ {y : n → 𝔸ᶠ[E] | projectPlaces S (star y) = star y ∧
      ∀ m ∈ completedIdeal E N, ∀ i, (m : 𝔸ᶠ[E]) * star (y i) ∈ O} := by
    refine ⟨by simp only [y, star_star, projectPlaces_projectPlaces], fun m hm i ↦ ?_⟩
    rw [completedIdeal_eq_span_singleton hN ht, Ideal.mem_span_singleton'] at hm
    obtain ⟨m, rfl⟩ := hm
    have h : ((m * ⟨t, coe_mem_integralAdeles_of_toFractionalIdeal_eq hN ht⟩ : O) : 𝔸ᶠ[E]) *
        star (y b i) = indicatorOne S * ((m : 𝔸ᶠ[E]) * (u b i : 𝔸ᶠ[E])) := by
      simp only [y, projectPlaces_eq_smul, Pi.star_apply, Pi.smul_apply, star_star, smul_eq_mul,
        MulMemClass.coe_mul]
      linear_combination (indicatorOne S * (m : 𝔸ᶠ[E]) * (u b i : 𝔸ᶠ[E])) * t.mul_inv
    rw [h]
    exact mul_mem (indicatorOne_mem_integralAdeles S) (mul_mem m.property (u b i).property)
  have hcomb : IsBoundedCombination R (Complex.autSeminorm ∘ τ)
      (fun b ↦ W.finHeisenbergOp s (y b) (W.projOn s S f))
      (Finset.univ : Finset (n → O ⧸ completedIdeal E N)) D B
      (∑ b, ((Nat.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ * ∑ a, Ψ a * χ (-(a ⬝ᵥ b))) •
        W.finHeisenbergOp s (y b) (W.projOn s S f)) := by
    refine .sum_smul (fun b _ ↦ ?_) fun k ↦ ?_
    · rw [← mul_assoc]
      exact R.mul_mem hD (sum_mem fun a _ ↦ R.mul_mem (hΨ a) (hR _ (hχ _)))
    · -- each of the `#(R_N^n)` coefficients has size at most `#(R_N^n)⁻¹ * B`
      refine (Finset.sum_le_card_nsmul _ _
        ((Nat.card (n → O ⧸ completedIdeal E N) : ℝ)⁻¹ * B) fun b _ ↦ ?_).trans_eq ?_
      · simp only [Function.comp_apply, Complex.autSeminorm_apply, map_mul, map_inv₀, map_natCast,
          map_sum, norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        refine (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun a _ ↦ ?_).trans_le
          ((finsum_eq_sum_of_fintype _).symm.trans_le (hB k)))
        have h : ‖τ k (χ (-(a ⬝ᵥ b)))‖ = 1 := ((τ k : ℂ →* ℂ).isOfFinOrder (hχ _)).norm_eq_one
        rw [norm_mul, h, mul_one]
      · rw [Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
  rw [W.schrodingerOp_integralBoxResidueLift hc hN ht u (fun b i ↦ Ideal.Quotient.mk_out (b i)) Ψ]
  simp only [finsum_eq_sum_of_fintype]
  exact hcomb.of_eq_smul fun b _ ↦ ⟨1, R.one_mem, fun k ↦ by simp, y b, hy b, (one_smul ℂ _).symm⟩

omit [IsCMField E] [DecidableEq n] in
/-- Let the nonzero ideal `N` divide `g * q`, for `g ∈ 𝒪_E` and a natural number `q ≠ 0` that is
invertible in a subring `R` of `ℂ`. Then `N(g) ^ #n` is a denominator for `#(R_N^n)⁻¹` in `R`,
where `N(g)` is the absolute norm of the ideal `(g)`. -/
theorem absNorm_pow_mul_inv_card_mem {R : Subring ℂ} {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {g : 𝓞 E}
    {q : ℕ} (hq : q ≠ 0) (hqR : (q : ℂ)⁻¹ ∈ R) (hg : g * q ∈ N) :
    (Ideal.absNorm (Ideal.span {g}) ^ Fintype.card n : ℂ) *
      (Nat.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ ∈ R := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  have hcard : Nat.card (n → O ⧸ completedIdeal E N) = Ideal.absNorm N ^ Fintype.card n := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := n), ← Submodule.cardQuot_apply,
      cardQuot_completedIdeal E hN, Ideal.absNorm_apply]
  obtain ⟨k, hk⟩ : Nat.card (n → O ⧸ completedIdeal E N) ∣ Ideal.absNorm (Ideal.span {g}) ^
      Fintype.card n * (q ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card n := by
    rw [hcard, ← mul_pow, ← Ideal.absNorm_span_natCast, ← map_mul,
      Ideal.span_singleton_mul_span_singleton]
    exact pow_dvd_pow_of_dvd (Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem N).2 hg)) _
  have hk' : (Ideal.absNorm (Ideal.span {g}) ^ Fintype.card n : ℂ) *
      (Nat.card (n → O ⧸ completedIdeal E N) : ℂ)⁻¹ =
        k * (((q : ℂ)⁻¹) ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card n := by
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
    have h0 : (Nat.card (n → O ⧸ completedIdeal E N) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h0
      (pow_ne_zero _ (pow_ne_zero _ hq'))]
    exact_mod_cast hk.trans (mul_comm _ _)
  rw [hk']
  exact R.mul_mem (natCast_mem R k) (R.pow_mem (R.pow_mem hqR _) _)

/-- **Functions modulo an ideal, away from a level.** Let the nonzero ideal `N` divide `g * q` and
`d * q`, for `g ∈ 𝒪_E`, `d ∈ Ô` and a natural number `q ≠ 0`, and let `R` be a subring of `ℂ` that
contains `q⁻¹` and the roots of unity. If `Ψ` has values in `R` and `∑_a ‖τ_k (Ψ a)‖ ≤ B` for every
automorphism `τ_k` of a family, then the datum named by the lift of `Ψ` sends `f` to a combination
of translates `ϱ_f(y) (P^S f)` for which `star d * y` is integral at every place not dividing `q`.
Its coefficients have the denominator `N(g) ^ #n` in `R` and the size `B`. -/
theorem isBoundedCombination_schrodingerOp_integralBoxResidueLift_of_mul_mem {κ : Type*}
    (τ : κ → ℂ ≃+* ℂ) {R : Subring ℂ} (hR : ∀ ζ : ℂ, IsOfFinOrder ζ → ζ ∈ R)
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) {g : 𝓞 E} {d : O} {q : ℕ} (hq : q ≠ 0)
    (hqR : (q : ℂ)⁻¹ ∈ R) (hg : g * q ∈ N) (hd : d * q ∈ completedIdeal E N)
    {Ψ : (n → O ⧸ completedIdeal E N) → ℂ} {B : ℝ} (hΨ : ∀ a, Ψ a ∈ R)
    (hB : ∀ k, ∑ᶠ a, ‖τ k (Ψ a)‖ ≤ B) (f : W.spaceOfData s) :
    IsBoundedCombination R (Complex.autSeminorm ∘ τ)
      (fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (W.projOn s S f))
      {y | ∀ i, star (d : 𝔸ᶠ[E]) * y i ∈
        sIntegralAdeles (𝓞 E) E {v | (q : 𝓞 E) ∈ v.asIdeal}}
      (Ideal.absNorm (Ideal.span {g}) ^ Fintype.card n) B
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) f) := by
  have h := W.isBoundedCombination_schrodingerOp_integralBoxResidueLift (s := s) τ hR hc hN
    (absNorm_pow_mul_inv_card_mem (n := n) hN hq hqR hg) hΨ hB f
  rw [← one_mul (Ideal.absNorm (Ideal.span {g}) ^ Fintype.card n : ℂ)]
  refine h.mono (Set.ofPred_subset_ofPred.2 fun y hy i ↦ ?_) R.one_mem le_rfl
  have hq' : (q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hinv : algebraMap E 𝔸ᶠ[E] (algebraMap (𝓞 E) E q)⁻¹ * (q : 𝔸ᶠ[E]) = 1 := by
    rw [← map_natCast (algebraMap E 𝔸ᶠ[E]), ← map_mul, map_natCast (algebraMap (𝓞 E) E),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hq), map_one]
  have hint : (q : 𝔸ᶠ[E]) * (star (d : 𝔸ᶠ[E]) * y i) ∈ O := by
    rw [← IsCMField.star_mem_integralAdeles_iff]
    have := hy.2 _ hd i
    push_cast at this
    convert this using 1
    simp only [star_mul', star_star, star_natCast]
    ring
  rw [← one_mul (star (d : 𝔸ᶠ[E]) * y i), ← hinv, mul_assoc]
  exact mul_mem ((algebraMap_inv_mem_sIntegralAdeles_iff hq').2 subset_rfl)
    (sIntegralAdeles_mono (𝓞 E) E (Set.empty_subset _) (by rwa [sIntegralAdeles_empty]))

/-- If `∑_a ‖σ (Ψ a)‖ ≤ B` for every automorphism `σ` of `ℂ`, then the datum named by the lift of
`Ψ` applied to the integral vacuum is a vacuum combination of size `B`. -/
theorem isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (c : ℂ)
    {Ψ : (n → O ⧸ completedIdeal E N) → ℂ} {B : ℝ}
    (hB : ∀ σ : ℂ ≃+* ℂ, ∑ᶠ a, ‖σ (Ψ a)‖ ≤ B) :
    W.IsVacuumCombination c s B
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) (W.integralVacuum c s)) := by
  have hproj : W.projOn s S (W.integralVacuum c s) = W.integralVacuum c s := by
    rw [W.integralVacuum_def, map_smul, W.projOn_dataVacuum]
  have h := W.isBoundedCombination_schrodingerOp_integralBoxResidueLift (s := s) id
    (fun _ _ ↦ Subring.mem_top _) hc hN (D := 1) (Subring.mem_top _) (fun _ ↦ Subring.mem_top _) hB
    (W.integralVacuum c s)
  rw [hproj, isBoundedCombination_iff] at h
  obtain ⟨r, hr, hF⟩ := h
  exact W.isVacuumCombination_iff.2 ⟨r, fun σ ↦ by simpa using hr.sum_le σ, hF⟩

/-- If `‖σ (Ψ a)‖ ≤ M` for every automorphism `σ` of `ℂ` and every residue vector `a`, then the
datum named by the lift of `Ψ` on the integral vacuum is a vacuum combination of size
`#(R_N^n) * M`. -/
theorem isVacuumCombination_schrodingerOp_integralBoxResidueLift
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (c : ℂ)
    {Ψ : (n → O ⧸ completedIdeal E N) → ℂ} {M : ℝ}
    (hM : ∀ (σ : ℂ ≃+* ℂ) a, ‖σ (Ψ a)‖ ≤ M) :
    W.IsVacuumCombination c s (Nat.card (n → O ⧸ completedIdeal E N) * M)
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) (W.integralVacuum c s)) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  let := Fintype.ofFinite (O ⧸ completedIdeal E N)
  refine W.isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le hc hN c fun σ ↦ ?_
  rw [finsum_eq_sum_of_fintype]
  simpa only [Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] using
    Finset.sum_le_card_nsmul Finset.univ (fun a ↦ ‖σ (Ψ a)‖) M (fun a _ ↦ hM σ a)

/-- The datum named by the lift of the point mass at one residue vector `a₀` on the integral vacuum
is a vacuum combination of size `1`. -/
theorem isVacuumCombination_schrodingerOp_integralBoxResidueLift_single
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (c : ℂ)
    [DecidableEq (n → O ⧸ completedIdeal E N)] (a₀ : n → O ⧸ completedIdeal E N) :
    W.IsVacuumCombination c s 1
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN (Pi.single a₀ 1))
        (W.integralVacuum c s)) := by
  refine W.isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le hc hN c fun σ ↦ ?_
  rw [finsum_eq_single _ a₀ fun a ha ↦ by simp [ha]]
  simp

end TauCeti.WeilData
