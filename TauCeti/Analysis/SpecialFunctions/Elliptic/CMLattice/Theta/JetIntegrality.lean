/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Integrality
public import TauCeti.RingTheory.MvPowerSeries.LogDerivJet
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.IntegralParameter
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Multiplier
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.LogDeriv
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Analysis.Complex.Sqrt

/-!
# Integrality of the jets of products of CM theta series

Let `(L, t, a₁)` be a CM lattice for a squarefree `d ≡ 7 mod 8` (`PeriodPair.IsCMLattice`), and let
`ι : ℂ →+* K` be a ring homomorphism into an ultrametric normed field `K`, with closed unit ball
`𝒪 = Subring.unitClosedBall K`. Write `Θ` and `Y` for the Taylor series at `0` of
`θ = L.translatedTheta t` and `y = L.translatedY t a₁`, with coefficients read through `ι`, and
`𝒪⟦y⟧` for `PowerSeries.substSubring 𝒪 Y`.

* `PeriodPair.IsCMLattice.smul_derivative_logDeriv_mem_substSubring`: for `K` a `ℚ`-algebra, the
  derivative of the logarithmic derivative `(log Θ)'` of `Θ`, multiplied by `d`, lies in `𝒪⟦y⟧`.
  Equivalently `d g'' ∈ 𝒪⟦y⟧` for `g = -log Θ`, since `g'' = -(log Θ)''`.
* `PeriodPair.IsCMLattice.norm_jetPairing_prod_pow_mul_subst_le_one`: for linear forms
  `μ j = d ν j` with coefficients `ν j i ∈ 𝒪`, natural numbers `m j` and `N`, a series `H` over `𝒪`
  and a polynomial `Q` over `𝒪`, the jet `Q(∂) F (0)` of
  `F = (∏ⱼ Θ(μ j z) ^ m j) ^ N · H(Y(μ z))` lies in `𝒪`.

The second result applies `TauCeti.jetPairing_map_prod_pow_mul_subst_mem` to `Θ` and its
logarithmic derivative `(log Θ)' = -g'`; the hypothesis `d • (log Θ)'' ∈ 𝒪⟦y⟧` of that lemma is the
first result, that is `-d g'' ∈ 𝒪⟦y⟧`. Its proof writes `g'' = ℘(t) + s₂ + x`
(`PeriodPair.derivative_derivative_neg_logOf_map_taylorSeries_translatedTheta`): the series `x`
lies in `𝒪⟦y⟧`, and `d (℘(t) + s₂) = -2 √-d · (√-d (℘(t) + s₂) / 2)` is integral because `√-d`,
a square root of the integer `-d`, is integral, and `√-d (℘(t) + s₂) / 2` is integral
(`PeriodPair.IsCMLattice.norm_map_sqrt_mul_weierstrassP_add_sigmaCorrection_le_one`).

## Provenance

Adapted from `New.CMLattice.smul_derivative_derivative_negLogTheta_mem` and
`New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` in
`src/New/Derivatives/Vacuum/JetIntegrality.lean` of leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0).
There they are stated over `ℂ_[p]` for a prime `d`, with `g = -log θ`; here over any ultrametric
normed field that is a `ℚ`-algebra, for squarefree `d`, with the logarithmic derivative of `Θ`.
-/

public section

open Complex PowerSeries TauCeti
open scoped ComplexConjugate Pointwise

namespace PeriodPair.IsCMLattice

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **`d g''` is an integral series in `y`.** For a CM lattice `L` (squarefree `d ≡ 7 mod 8`), the
derivative of the logarithmic derivative of the Taylor series `Θ` of `θ`, read through `ι` and
multiplied by `d`, lies in `𝒪⟦y⟧`. This series is `-d g''` for `g = -log Θ`. -/
theorem smul_derivative_logDeriv_mem_substSubring [Algebra ℚ K] (h : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) :
    (d : K) • derivative (logDeriv ((taylorSeries (L.translatedTheta t) 0).map ι)) ∈
      substSubring (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  have e := L.derivative_derivative_neg_logOf_map_taylorSeries_translatedTheta ι
    h.isNormalizedPointed.notMem
  rw [map_neg, map_neg, ← logDeriv_def, neg_eq_iff_eq_neg] at e
  rw [e, smul_neg, smul_add, smul_eq_C_mul, ← map_mul, Nat.cast_smul_eq_nsmul]
  refine neg_mem (add_mem (C_mem_substSubring_iff.2 (Subring.mem_unitClosedBall.2 ?_))
    (nsmul_mem (h.taylorSeries_translatedX_mem_substSubring_unitClosedBall hd hsq ι) d))
  -- `d (℘(t) + s₂) = -2 √-d (√-d (℘(t) + s₂) / 2)`.
  have hs : ((√(d : ℝ) : ℂ) * I) ^ 2 = -(d : ℂ) := by
    rw [mul_comm _ I, Complex.I_mul_ofReal_sqrt_sq (Nat.cast_nonneg d), Complex.ofReal_natCast]
  have e' : (d : ℂ) * (℘[L] t + L.sigmaCorrection) = -(((2 : ℕ) : ℂ) * ((√(d : ℝ) : ℂ) * I) *
      ((√(d : ℝ) : ℂ) * I * (℘[L] t + L.sigmaCorrection) / 2)) := by
    linear_combination (℘[L] t + L.sigmaCorrection) * hs
  -- `√-d` is integral, as its square `-d` is.
  have hs' : ι ((√(d : ℝ) : ℂ) * I) ∈ Subring.unitClosedBall K := by
    refine Subring.mem_unitClosedBall.2
      ((pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
    rw [← norm_pow, ← map_pow, hs, map_neg, norm_neg, map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one K d
  rw [← Subring.mem_unitClosedBall, ← map_natCast ι, ← map_mul, e', map_neg, map_mul, map_mul,
    map_natCast]
  exact neg_mem (mul_mem (mul_mem (natCast_mem _ 2) hs') (Subring.mem_unitClosedBall.2
    (h.norm_map_sqrt_mul_weierstrassP_add_sigmaCorrection_le_one hd hsq ι)))

/-- **Integrality of the jets of products of `θ` along scaled integral forms.** Let `L` be a CM
lattice (squarefree `d ≡ 7 mod 8`), `ν j i` elements of `𝒪` and `μ j = d ∑ᵢ ν j i zᵢ` the scaled
linear forms. For natural numbers `m j` and `N`, a series `H` over `𝒪` and a polynomial `Q` over
`𝒪`, the jet along `Q` of `(∏ⱼ Θ(μ j) ^ m j) ^ N · H(Y(μ))` has norm at most `1`. -/
theorem norm_jetPairing_prod_pow_mul_subst_le_one (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hsq : Squarefree d) (ι : ℂ →+* K) {σ τ : Type*} [Fintype σ] [Fintype τ]
    (ν : σ → τ → Subring.unitClosedBall K) (m : σ → ℕ) (N : ℕ)
    (H : MvPowerSeries σ (Subring.unitClosedBall K))
    (Q : MvPolynomial τ (Subring.unitClosedBall K)) :
    ‖MvPolynomial.jetPairing (Q.map (algebraMap (Subring.unitClosedBall K) K))
      ((∏ j, ((taylorSeries (L.translatedTheta t) 0).map ι).subst
          (∑ i, ((d : K) * ν j i) • MvPowerSeries.X (R := K) i) ^ m j) ^ N *
        MvPowerSeries.subst (fun j ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
          (∑ i, ((d : K) * ν j i) • MvPowerSeries.X (R := K) i)) H)‖ ≤ 1 := by
  -- `K` is a `ℚ`-algebra, as `ι` makes it of characteristic zero.
  have : CharZero K := (RingHom.charZero_iff ι.injective).1 inferInstance
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  set Θ := (taylorSeries (L.translatedTheta t) 0).map ι
  set Y := (taylorSeries (L.translatedY t a₁) 0).map ι
  set b : σ → MvPowerSeries τ K := fun j ↦ ∑ i, ((d : K) * ν j i) • MvPowerSeries.X i
  have hY₀ : constantCoeff Y = 0 :=
    (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y
  have hb₀ (j : σ) : MvPowerSeries.constantCoeff (b j) = 0 := by simp [b]
  have hb (j : σ) : HasSubst (b j) := HasSubst.of_constantCoeff_zero (hb₀ j)
  have hYs : HasSubst Y := HasSubst.of_constantCoeff_zero' hY₀
  -- `Y' = Y₁(Y)` and `-d g'' = G(Y)` with `Y₁` and `G` over `𝒪`.
  obtain ⟨Y₁, hY₁⟩ := mem_substSubring_iff.1
    (h.derivative_mem_substSubring_unitClosedBall hd hsq ι (self_mem_substSubring _ hY₀))
  obtain ⟨G, hG⟩ := mem_substSubring_iff.1 (h.smul_derivative_logDeriv_mem_substSubring hd hsq ι)
  rw [← Algebra.algebraMap_ofSubring, subst_map_algebraMap hYs] at hY₁ hG
  have hΘ₀ : constantCoeff Θ = 1 :=
    L.constantCoeff_map_taylorSeries_translatedTheta h.isNormalizedPointed.notMem ι
  have hg₀ : constantCoeff (logDeriv Θ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_logDeriv, zero_add, coeff_one_logOf hΘ₀,
      coeff_map, L.coeff_one_taylorSeries_translatedTheta_of_two_mul_mem
        h.isNormalizedPointed.two_mul_mem, map_zero, zero_mul]
  have hc (i : τ) (j : σ) : MvPowerSeries.pderiv i (b j) =
      algebraMap (Subring.unitClosedBall K) (MvPowerSeries τ K)
        ((d : Subring.unitClosedBall K) * ν j i) := by
    classical
    simp only [b, map_sum, Derivation.map_smul, MvPowerSeries.pderiv_X, Pi.single_apply, smul_ite,
      smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_ofSubring, Subring.subtype_apply,
      Subring.coe_mul, Subring.coe_natCast, MvPowerSeries.smul_eq_C_mul, mul_one]
  have hmem := jetPairing_map_prod_pow_mul_subst_mem (A := ⊥) (m := fun j ↦ m j * N) hYs hb
    hY₁.symm (logDeriv_mul Θ hΘ₀).symm
    (by rw [hG, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]) hc
    (fun j ↦ by rw [constantCoeff_subst_of_constantCoeff_zero (hb₀ j), hY₀]; exact zero_mem _)
    (fun j ↦ by rw [constantCoeff_subst_of_constantCoeff_zero (hb₀ j), hΘ₀]; exact one_mem _)
    (fun j ↦ by rw [constantCoeff_subst_of_constantCoeff_zero (hb₀ j), hg₀]; exact zero_mem _)
    Q H
  simp only [pow_mul, Finset.prod_pow] at hmem
  exact Subring.mem_unitClosedBall.1 (Subalgebra.mem_bot_subring.1 hmem)

end PeriodPair.IsCMLattice
