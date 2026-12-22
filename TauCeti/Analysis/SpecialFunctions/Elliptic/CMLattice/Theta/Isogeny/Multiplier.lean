/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Integrality
public import TauCeti.RingTheory.PowerSeries.PowOf
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.LogDeriv
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# CM multipliers and their limits act integrally on `θ`

Let `(L, t, a₁)` be a CM lattice for a squarefree `d ≡ 7 mod 8` (`PeriodPair.IsCMLattice`), and let
`ι : ℂ →+* K` be a ring homomorphism into an ultrametric normed field `K` (closed unit ball
`𝒪 = Subring.unitClosedBall K`). Write `Θ` and `Y` for the Taylor series at `0` of
`θ = L.translatedTheta t` and `y = L.translatedY t a₁`, with coefficients read through `ι`,
`𝒪⟦y⟧` for `PowerSeries.substSubring 𝒪 Y`, and `S` for the multipliers of `L`, the elements `α`
of `L.lattice.leftOrder` (those with `α Λ ⊆ Λ`). For `g = -log Θ` and `s ∈ K`, the power
`Θ ^ (-s) = exp (s g)` is `PowerSeries.powOf Θ (-s)`.

* `PeriodPair.IsNormalizedPointed.isClosed_substSubring`: `𝒪⟦y⟧` is closed for the topology of
  coefficientwise convergence.

In the namespace `PeriodPair.IsCMLattice`:
* `rescale_map_taylorSeries_translatedTheta_mul_powOf_mem_substSubring`:
  for `α ∈ S`, the series `θ(α z) / θ(z) ^ (α conj α) = exp (α conj α g(z) - g(α z))` lies in
  `𝒪⟦y⟧`.
* `rescale_map_taylorSeries_translatedTheta_mul_powOf_mem_substSubring_of_mem_closure`:
  the same for `θ(δ z) / θ(z) ^ s` whenever `(δ, s)` lies in the closure of the pairs
  `(ι α, ι (α conj α))`, `α ∈ S`.
* `rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_closure`:
  `y(δ z) ∈ 𝒪⟦y⟧` whenever `δ` lies in the closure of `ι S`.
* `norm_map_mul_sub_mul_weierstrassP_add_sigmaCorrection_le_one`: for
  `α ∈ S`, `ι (α (conj α - α) g''(0) / 2)` lies in `𝒪`, where `g''(0) = ℘(t) + s₂` by
  `PeriodPair.derivative_derivative_neg_logOf_taylorSeries_translatedTheta`.
* `norm_map_sqrt_mul_weierstrassP_add_sigmaCorrection_le_one`:
  `ι (√-d g''(0) / 2)` lies in `𝒪`.

## Provenance

Adapted from `New.CMLattice.expSubst_sub_rescale_mem_of_mem_quadInt`,
`New.CMLattice.mem_integralSeriesRing_of_mem_normPairClosure`,
`New.CMLattice.rescale_translatedY_mem_of_mem_normPairClosure`,
`New.CMLattice.expSubst_sub_rescale_mem`, `New.CMLattice.mul_coeff_two_negLogTheta_mem_valRingCp`
and `New.CMLattice.sqrt_mul_coeff_two_negLogTheta_mem_valRingCp` in
`src/Lib/CM/Integrality/LogTheta.lean` of leanprover-community/riemann-hypothesis (commit
`bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC). There they are stated over `ℂ_[p]`, for
the integers of `ℚ(√-d)` and the closure `New.normPairClosure d`; here over any ultrametric normed
field, for all multipliers of the lattice, with the power `Θ ^ (-s)` of `PowerSeries.powOf` in
place of `exp (s g)`, and with `g''(0)` written as `℘(t) + s₂`.
-/

public section

open Complex PowerSeries TauCeti
open scoped ComplexConjugate Pointwise PowerSeries.WithPiTopology

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A] {f : A⟦X⟧}

/-- The linear coefficient of `f ^ a = exp (a log f)` is `a` times that of `log f`. -/
private theorem coeff_one_powOf (hf : constantCoeff f = 1) (a : A) :
    coeff 1 (powOf f a) = a * coeff 1 (logOf f) := by
  rw [powOf_def, coeff_one_subst (by simp [constantCoeff_logOf hf]), coeff_exp]
  simp

/-- The series `log f` has the same linear coefficient as `f`. -/
private theorem coeff_one_logOf (hf : constantCoeff f = 1) : coeff 1 (logOf f) = coeff 1 f := by
  simpa [powOf_one hf] using (coeff_one_powOf hf 1).symm

/-- If `f` has no linear term, the quadratic coefficient of `f ^ a = exp (a log f)` is `a` times
that of `log f`. -/
private theorem coeff_two_powOf (hf : constantCoeff f = 1) (hf₁ : coeff 1 f = 0) (a : A) :
    coeff 2 (powOf f a) = a * coeff 2 (logOf f) := by
  rw [powOf_def, coeff_two_subst (by simp [constantCoeff_logOf hf]), coeff_exp, coeff_exp]
  simp [coeff_one_logOf hf, hf₁]

/-- If `f` has no linear term, `log f` has the same quadratic coefficient as `f`. -/
private theorem coeff_two_logOf (hf : constantCoeff f = 1) (hf₁ : coeff 1 f = 0) :
    coeff 2 (logOf f) = coeff 2 f := by
  simpa [powOf_one hf] using (coeff_two_powOf hf hf₁ 1).symm

end PowerSeries

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- For a normalized pointed lattice, the ring `𝒪⟦y⟧` of series in `y` with coefficients in the
closed unit ball of `K` is closed for the topology of coefficientwise convergence. -/
theorem isClosed_substSubring (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K) :
    IsClosed (PowerSeries.substSubring (Subring.unitClosedBall K)
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y : Set K⟦X⟧) := by
  refine PowerSeries.isClosed_substSubring
    (Subring.coe_unitClosedBall K ▸ Metric.isClosed_closedBall) ?_
  rw [(h.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y]
  exact isUnit_one

end PeriodPair.IsNormalizedPointed

namespace PeriodPair.IsCMLattice

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **`θ(α z) / θ(z) ^ (α conj α)` is integral.** For a multiplier `α` of a CM lattice `L`
(squarefree `d ≡ 7 mod 8`), the series `θ(α z) · θ(z) ^ (-(α conj α))`, that is
`exp (α conj α g(z) - g(α z))` for `g = -log θ`, read through `ι`, lies in `𝒪⟦y⟧`. -/
theorem rescale_map_taylorSeries_translatedTheta_mul_powOf_mem_substSubring [Algebra ℚ K]
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ}
    (hα : α ∈ L.lattice.leftOrder) :
    ((taylorSeries (L.translatedTheta t) 0).map ι).rescale (ι α) *
        powOf ((taylorSeries (L.translatedTheta t) 0).map ι) (-ι (α * conj α)) ∈
      PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  set Θ := (taylorSeries (L.translatedTheta t) 0).map ι
  have hΘ : constantCoeff Θ = 1 :=
    L.constantCoeff_map_taylorSeries_translatedTheta h.isNormalizedPointed.notMem ι
  have hle : α • L.lattice ≤ L.lattice := fun _ hx ↦ by
    obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact Submodule.mem_leftOrder_iff.1 hα l hl
  obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice hle
  -- The degree of the isogeny is `α conj α`.
  have hαN : α * conj α = N := by
    have hnorm : ‖α‖ ^ 2 = (N : ℝ) := mul_right_cancel₀
      (ZLattice.covolume_pos L.lattice MeasureTheory.volume).ne' hN.norm_sq_mul_covolume
    rw [Complex.mul_conj', ← Complex.ofReal_pow, hnorm, Complex.ofReal_natCast]
  obtain ⟨u, hu, hΘu⟩ :=
    h.exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul h.isCMPoint hd hsq ι hN
  rw [hΘu, hαN, map_natCast, mul_right_comm, ← powOf_natCast hΘ, mul_comm (powOf Θ _),
    powOf_neg_mul_powOf hΘ, one_mul]
  exact hu

/-- **Limits of CM multipliers act integrally on `θ`.** Let `L` be a CM lattice (squarefree
`d ≡ 7 mod 8`). If `(δ, s)` lies in the closure of the pairs `(ι α, ι (α conj α))` over the
multipliers `α` of `L`, then `θ(δ z) · θ(z) ^ (-s)`, that is `exp (s g(z) - g(δ z))` for
`g = -log θ`, read through `ι`, lies in `𝒪⟦y⟧`. -/
theorem rescale_map_taylorSeries_translatedTheta_mul_powOf_mem_substSubring_of_mem_closure
    [Algebra ℚ K] (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {δ s : K}
    (hδs : (δ, s) ∈ closure ((fun α : ℂ ↦ (ι α, ι (α * conj α))) ''
      (L.lattice.leftOrder : Set ℂ))) :
    ((taylorSeries (L.translatedTheta t) 0).map ι).rescale δ *
        powOf ((taylorSeries (L.translatedTheta t) 0).map ι) (-s) ∈
      PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  set Θ := (taylorSeries (L.translatedTheta t) 0).map ι
  have hΘ : constantCoeff Θ = 1 :=
    L.constantCoeff_map_taylorSeries_translatedTheta h.isNormalizedPointed.notMem ι
  have hℓ : HasSubst (logOf Θ) := .of_constantCoeff_zero' (constantCoeff_logOf hΘ)
  -- `Θ ^ (-s) = exp (-s log Θ)` is `exp (-s X)` evaluated at `log Θ`.
  have hpow (s : K) : powOf Θ (-s) = ((exp K).rescale (-s)).subst (logOf Θ) := by
    rw [powOf_def, subst_smul_eq_subst_rescale hℓ]
  have hcont : Continuous fun q : K × K ↦ Θ.rescale q.1 * powOf Θ (-q.2) := by
    simp only [hpow]
    have hexp : Continuous fun q : K × K ↦ (exp K).rescale (-q.2) :=
      ((WithPiTopology.continuous_rescale (exp K)).comp continuous_neg).comp continuous_snd
    exact ((WithPiTopology.continuous_rescale Θ).comp continuous_fst).mul
      (hexp.powerSeries_subst continuous_const fun _ ↦ constantCoeff_logOf hΘ)
  have hclosed := (h.isNormalizedPointed.isClosed_substSubring ι).preimage hcont
  refine closure_minimal ?_ hclosed hδs
  rintro _ ⟨α, hα, rfl⟩
  exact h.rescale_map_taylorSeries_translatedTheta_mul_powOf_mem_substSubring hd hsq ι hα

/-- **Limits of CM multipliers act integrally on `y`.** Let `L` be a CM lattice (squarefree
`d ≡ 7 mod 8`). If `δ` lies in the closure of the images `ι α` of the multipliers `α` of `L`,
then the series `y(δ z)`, read through `ι`, lies in `𝒪⟦y⟧`. -/
theorem rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_closure
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {δ : K}
    (hδ : δ ∈ closure (ι '' (L.lattice.leftOrder : Set ℂ))) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).rescale δ ∈
      PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  have hclosed := (h.isNormalizedPointed.isClosed_substSubring ι).preimage
    (WithPiTopology.continuous_rescale ((taylorSeries (L.translatedY t a₁) 0).map ι))
  refine closure_minimal ?_ hclosed hδ
  rintro _ ⟨α, hα, rfl⟩
  refine h.rescale_map_taylorSeries_translatedY_mem_substSubring h hd hsq ι fun _ hx ↦ ?_
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact Submodule.mem_leftOrder_iff.1 hα l hl

/-- **The quadratic coefficient of `-log θ` times `α (conj α - α)` is integral.** For a
multiplier `α` of a CM lattice `L` (squarefree `d ≡ 7 mod 8`),
`ι (α (conj α - α) (℘(t) + s₂) / 2)` lies in the closed unit ball of `K`; here
`℘(t) + s₂ = g''(0)` for `g = -log θ`. -/
theorem norm_map_mul_sub_mul_weierstrassP_add_sigmaCorrection_le_one (h : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ} (hα : α ∈ L.lattice.leftOrder) :
    ‖ι (α * (conj α - α) * (℘[L] t + L.sigmaCorrection) / 2)‖ ≤ 1 := by
  have : CharZero K := (RingHom.charZero_iff ι.injective).1 inferInstance
  let : Algebra ℚ K := DivisionRing.toRatAlgebra
  have ht := h.isNormalizedPointed.notMem
  set Θ := (taylorSeries (L.translatedTheta t) 0).map ι
  have hΘ : constantCoeff Θ = 1 := L.constantCoeff_map_taylorSeries_translatedTheta ht ι
  -- `θ` is even, so `Θ` has no linear term.
  have hΘ₁ : coeff 1 Θ = 0 := by
    rw [coeff_map, L.coeff_one_taylorSeries_translatedTheta h.isNormalizedPointed.two_mul_mem,
      map_zero]
  -- `g''(0) = 2 coeff 2 g = ℘(t) + s₂` for `g = -log Θ`, and `coeff 2 g = -coeff 2 Θ`.
  have hΘ₂ : coeff 2 Θ = -(ι (℘[L] t) + ι L.sigmaCorrection) / 2 := by
    have hg := congrArg (coeff 0)
      (L.derivative_derivative_neg_logOf_map_taylorSeries_translatedTheta ι ht)
    simp only [coeff_derivative, coeff_zero_eq_constantCoeff_apply, map_neg, map_add,
      constantCoeff_C, constantCoeff_map, constantCoeff_taylorSeries, L.translatedX_zero, map_zero,
      add_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd] at hg
    linear_combination (-1 / 2 : K) * hg - coeff_two_logOf hΘ hΘ₁
  -- The coefficients of `f = Θ(ι α X) Θ ^ (-ι (α conj α))`.
  set f := Θ.rescale (ι α) * powOf Θ (-ι (α * conj α))
  have hf := h.rescale_map_taylorSeries_translatedTheta_mul_powOf_mem_substSubring hd hsq ι hα
  have hf₁ : coeff 1 f = 0 := by
    simp [f, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_rescale, hΘ, hΘ₁, coeff_one_powOf hΘ,
      coeff_one_logOf hΘ]
  have hf₂ : coeff 2 f = ι (α * (conj α - α) * (℘[L] t + L.sigmaCorrection) / 2) := by
    simp only [f, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, hΘ, hΘ₁, hΘ₂, constantCoeff_powOf hΘ, coeff_one_powOf hΘ,
      coeff_one_logOf hΘ, coeff_two_powOf hΘ hΘ₁, coeff_two_logOf hΘ hΘ₁]
    simp only [map_div₀, map_mul, map_sub, map_add, map_ofNat]
    ring
  rw [← hf₂, ← Subring.mem_unitClosedBall]
  exact coeff_two_mem_of_mem_substSubring
    ((h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y ▸
      one_mem _)
    ((h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y ▸
      isRegular_one.right) hf hf₁

/-- **`√-d g''(0) / 2` is integral.** For a CM lattice `L` (squarefree `d ≡ 7 mod 8`),
`ι (√-d (℘(t) + s₂) / 2)` lies in the closed unit ball of `K`; here `℘(t) + s₂ = g''(0)` for
`g = -log θ`. -/
theorem norm_map_sqrt_mul_weierstrassP_add_sigmaCorrection_le_one (h : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) :
    ‖ι ((√(d : ℝ) : ℂ) * I * (℘[L] t + L.sigmaCorrection) / 2)‖ ≤ 1 := by
  have hω : cmOmega d ∈ L.lattice.leftOrder := h.isCMPoint.cmOmega_mem_leftOrder
  have hω' : conj (cmOmega d) ∈ L.lattice.leftOrder :=
    Submodule.mem_leftOrder_iff.2 fun _ ↦ h.isCMPoint.conj_cmOmega_mul_mem
  -- `√-d = ω - conj ω = conj ω (ω - conj ω) - ω (conj ω - ω)`, as `ω + conj ω = 1`.
  have h2 : (√(d : ℝ) : ℂ) * I = 2 * cmOmega d - 1 := by rw [cmOmega_def]; ring
  have hsqrt : (√(d : ℝ) : ℂ) * I = conj (cmOmega d) * (conj (conj (cmOmega d)) -
      conj (cmOmega d)) - cmOmega d * (conj (cmOmega d) - cmOmega d) := by
    rw [Complex.conj_conj]
    linear_combination h2 + (1 - (cmOmega d - conj (cmOmega d))) * cmOmega_add_conj (d := d)
  rw [hsqrt, sub_mul, sub_div, map_sub, ← Subring.mem_unitClosedBall]
  exact sub_mem (Subring.mem_unitClosedBall.mpr
    (h.norm_map_mul_sub_mul_weierstrassP_add_sigmaCorrection_le_one hd hsq ι hω'))
    (Subring.mem_unitClosedBall.mpr
      (h.norm_map_mul_sub_mul_weierstrassP_add_sigmaCorrection_le_one hd hsq ι hω))

end PeriodPair.IsCMLattice
