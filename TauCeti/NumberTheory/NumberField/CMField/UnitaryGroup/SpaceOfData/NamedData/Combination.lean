/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Residue
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.PointMass
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Vacuum combinations from functions modulo an ideal

Let `W` be Weil data for a CM type of a CM field `E`, `S` a set of finite places disjoint from its
conjugate, `N ≠ ⊥` an ideal of `𝒪_E`, and `Ψ` a complex function on `R_N^n`, where `R_N = Ô / N Ô`.
By finite Fourier inversion (`TauCeti.WeilData.schrodingerOp_integralBoxResidueLift`), the datum
named by `Ψ` on the integral vacuum is a finite combination of finite Heisenberg translates of the
integral vacuum whose coefficients are root-of-unity averages of `Ψ` with denominator `#(R_N^n)`.

## Main results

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
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}

local notation "O" => integralAdeles (𝓞 E) E

/-- If `∑_a ‖σ (Ψ a)‖ ≤ B` for every automorphism `σ` of `ℂ`, then the datum named by the lift of
`Ψ` applied to the integral vacuum is a vacuum combination of size `B`. -/
theorem isVacuumCombination_schrodingerOp_integralBoxResidueLift_of_sum_le
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (c : ℂ)
    {Ψ : (n → O ⧸ completedIdeal E N) → ℂ} {B : ℝ}
    (hB : ∀ σ : ℂ ≃+* ℂ, ∑ᶠ a, ‖σ (Ψ a)‖ ≤ B) :
    W.IsVacuumCombination c s B
      (W.schrodingerOp s hc (W.integralBoxResidueLiftRange hc hN Ψ) (W.integralVacuum c s)) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot N hN
  have := finite_quotient_completedIdeal E hN
  let := Fintype.ofFinite (O ⧸ completedIdeal E N)
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (K := E)
    (FractionalIdeal.mk0 E ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
  let u : (n → O ⧸ completedIdeal E N) → n → O :=
    fun b i ↦ (Ideal.Quotient.mk_surjective (b i)).choose
  let y (b : n → O ⧸ completedIdeal E N) : n → 𝔸ᶠ[E] :=
    star (projectPlaces S fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (u b i : 𝔸ᶠ[E]))
  have hproj : W.projOn s S (W.integralVacuum c s) = W.integralVacuum c s := by
    rw [W.integralVacuum_def, map_smul, W.projOn_dataVacuum]
  rw [W.schrodingerOp_integralBoxResidueLift hc hN ht u
    (fun b i ↦ (Ideal.Quotient.mk_surjective (b i)).choose_spec) Ψ, hproj]
  simp only [finsum_eq_sum_of_fintype]
  refine (IsVacuumCombination.sum (t := Finset.univ)
    (C := fun _ : n → O ⧸ completedIdeal E N ↦
      ((Nat.card (n → O ⧸ completedIdeal E N) : ℝ)⁻¹ * B) * 1)
    fun b _ ↦ (IsVacuumCombination.finHeisenbergOp_integralVacuum (W := W) (c := c) (s := s)
      (y b)).smul_of_le (C := (Nat.card (n → O ⧸ completedIdeal E N) : ℝ)⁻¹ * B) fun σ ↦ ?_).mono
      (le_of_eq ?_)
  · simp only [map_mul, map_inv₀, map_natCast, map_sum, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    have hchar (z : O ⧸ completedIdeal E N) :
        ‖σ (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
          hN ht z : ℂ)‖ = 1 :=
      ((σ.toMonoidHom.comp Circle.coeHom).compAddChar (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff hN ht)).norm_apply z
    have hle : ∑ a, ‖σ (Ψ a) * σ (completedIdealAddChar W.selfDualAddChar
        W.forall_selfDualAddChar_mul_eq_one_iff hN ht (-(a ⬝ᵥ b)) : ℂ)‖ = ∑ a, ‖σ (Ψ a)‖ :=
      Finset.sum_congr rfl fun a _ ↦ by rw [norm_mul, hchar, mul_one]
    rw [hle]
    simpa only [finsum_eq_sum_of_fintype] using hB σ
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← mul_assoc,
      ← Nat.card_eq_fintype_card, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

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
  calc ∑ a, ‖σ (Ψ a)‖ ≤ ∑ _a : n → O ⧸ completedIdeal E N, M := Finset.sum_le_sum fun a _ ↦ hM σ a
    _ = Nat.card (n → O ⧸ completedIdeal E N) * M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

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
