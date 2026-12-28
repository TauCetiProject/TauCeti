/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.HeisenbergModel.Schroedinger
public import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import TauCeti.Analysis.Fourier.STFT.Moyal
import TauCeti.Analysis.HeisenbergModel.VacuumVector

/-!
# The Schrödinger model of the Fock datum

Let `ε` be signs on a finite type `ι`, and `β_ε`, `e` and `μ` the Heisenberg datum, the Gaussian
vacuum and the measure `π^{-|ι|} dx` of the Fock model on `ℂ^ι` (`TauCeti.Fock.heisenbergDatum`,
`TauCeti.Fock.gaussian`, `TauCeti.Fock.measure`). Write `E = EuclideanSpace ℝ ι` with its
Lebesgue measure.

* `(u, t) ↦ u + i t`, the inverse of `TauCeti.complexEuclideanEquivRealProd`, is a Lagrangian
  decomposition `E × E ≃ ℂ^ι` of `β_ε`. In these coordinates
  `β_ε(u + i t, u' + i t') = exp (i ∑ᵢ εᵢ (u'ᵢ tᵢ - uᵢ t'ᵢ))`, so `β_ε` is `1` on `ℝ^ι` and on
  `i ℝ^ι`, and `t ↦ β_ε(·, i t) ^ 2 = 𝐞 (-π⁻¹ ∑ᵢ εᵢ uᵢ tᵢ)` identifies the second factor with the
  Pontryagin dual of the first. The vacuum is `e(u + i t) = exp (-(|u|² + |t|²) / 2)`.
* Its Schrödinger representation on `L²(E)` is
  `(ϱ(s + i t) φ)(u) = exp (-i ∑ᵢ εᵢ sᵢ tᵢ) exp (-2i ∑ᵢ εᵢ uᵢ tᵢ) φ(u + s)`. The time-frequency
  shift `shift (x, ω)` of `TauCeti.TimeFrequencyAnalysis` is `exp (π i ⟪x, ω⟫)` times the operator
  of `-x - π i ε ω`.
  The centered shift `centeredShift (x, ω)` is that operator itself.
* The vacuum vector is the Schwartz function `φ_e(u) = (2 / π)^{|ι|/4} exp (-|u|²)`: its
  coefficient `⟪φ_e, ϱ(z) φ_e⟫` is `e(z)` for every `z`. For `z = s + i t`, the substitution
  `u = v - s / 2` turns the coefficient into `(2 / π)^{|ι|/2} exp (-|s|² / 2)` times the Gaussian
  integral `∫ exp (-2 |v|² - 2i ⟪ε t, v⟫) dv = (π / 2)^{|ι|/2} exp (-|t|² / 2)`.
* `ϱ` is irreducible: a bounded operator that commutes with every `ϱ(z)` commutes with every
  time-frequency shift, so it is the scalar `⟪φ_e, T φ_e⟫` by Moyal's identity
  (`TauCeti.TimeFrequencyAnalysis.eq_smul_one_of_commute_shift`).
* By irreducibility `φ_e` is unique up to a factor of modulus one: a vector `φ` with
  `⟪φ, ϱ(z) φ⟫ = e(z)` for every `z` is `c • φ_e` with `‖c‖ = 1`.

So `ϱ` and `φ_e` satisfy the two hypotheses, scalar commutant and vacuum vector, of the
Stone–von Neumann theorem `TauCeti.HeisenbergDatum.Representation.vacuumEquiv`.

Hence, for the multiplier `Δ_∞(u) = conj (det u₋₋)` of the Fock datum, the Weil representation of
a representation with a vacuum vector (`TauCeti.HeisenbergDatum.Representation.vacuumWeilRep`)
is a strongly continuous homomorphism `ω` from `U(ε)` to the unitary operators of `L²(E)`, and
`ω(u)` is the only bounded operator `A` with `A ϱ(z) = ϱ(u • z) A` for every `z` and
`⟪φ_e, A φ_e⟫ = det(u₋₋)⁻¹`, where `u₋₋` is the block of `u` on the coordinates of sign `-1`.

## Main definitions

* `TauCeti.Fock.realLagrangian`: the Lagrangian decomposition `(u, t) ↦ u + i t` of `β_ε`.
* `TauCeti.Fock.schroedingerRep`: its Schrödinger representation on `L²(E)`.
* `TauCeti.Fock.schroedingerVacuum`: the vacuum vector `φ_e`, as a Schwartz function.
* `TauCeti.Fock.schroedingerWeilRep`: the Weil representation `ω` of `U(ε)` on `L²(E)`.

## Main results

* `TauCeti.Fock.heisenbergDatum_realLagrangian_equiv`,
  `TauCeti.Fock.gaussian_realLagrangian_equiv`: `β_ε` and `e` in the real coordinates.
* `TauCeti.Fock.coeFn_schroedingerRep`: the formula for `ϱ(s + i t)`.
* `TauCeti.Fock.shift_eq_smul_schroedingerRep`: each time-frequency shift is a phase times an
  operator `ϱ(z)`.
* `TauCeti.Fock.centeredShift_eq_schroedingerRep`: each centered time-frequency shift is an
  operator `ϱ(z)`.
* `TauCeti.Fock.inner_toLp_schroedingerVacuum_schroedingerRep`,
  `TauCeti.Fock.norm_toLp_schroedingerVacuum`: `⟪φ_e, ϱ(z) φ_e⟫ = e(z)`, and `‖φ_e‖ = 1`.
* `TauCeti.Fock.eq_smul_one_of_commute_schroedingerRep`: an operator commuting with every
  `ϱ(z)` is `⟪φ_e, T φ_e⟫ • 1`.
* `TauCeti.Fock.exists_norm_eq_one_and_eq_smul_toLp_schroedingerVacuum`: a vector `φ` with
  `⟪φ, ϱ(z) φ⟫ = e(z)` for every `z` is `c • φ_e` with `‖c‖ = 1`.
* `TauCeti.Fock.eq_schroedingerWeilRep_iff`: `ω(u)` is the only bounded operator `A` with
  `A ϱ(z) = ϱ(u • z) A` for every `z` and `⟪φ_e, A φ_e⟫ = det(u₋₋)⁻¹`.
* `TauCeti.Fock.continuous_schroedingerWeilRep_apply`: every orbit `u ↦ ω(u) f` is continuous.

## References

* The Lagrangian decompositions and the Schrödinger representation are those of
  `TauCeti.Analysis.HeisenbergModel.Schroedinger`, and the time-frequency shifts and Moyal's
  identity those of `TauCeti.Analysis.Fourier.STFT.Basic` and `TauCeti.Analysis.Fourier.STFT.Moyal`.
* The Weil representation of a representation with a vacuum vector is that of
  `TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`, and the multiplier `Δ_∞` that of
  `TauCeti.Analysis.HeisenbergModel.Fock.Basic`.
* The characterization of `ω(u)` and its proof follow those of the Weil operators of the Bargmann
  space, `TauCeti.Fock.eq_bargmannWeilRep_iff` in
  `TauCeti.Analysis.HeisenbergModel.Fock.Irreducible`.
-/

public noncomputable section

open MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace Real SchwartzMap

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι]

/-! ### The real Lagrangian decomposition -/

variable (ε : ι → ℤˣ)

/-- The sign map `t ↦ (εᵢ tᵢ)ᵢ` of `ℝ^ι`. -/
private def signVec : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun t := WithLp.toLp 2 fun i ↦ ((ε i : ℤ) : ℝ) * t.ofLp i
  map_add' s t := by ext i; simp [mul_add]
  map_smul' c t := by ext i; simp [mul_left_comm]

omit [Fintype ι] in
private theorem signVec_apply (t : EuclideanSpace ℝ ι) (i : ι) :
    (signVec ε t).ofLp i = ((ε i : ℤ) : ℝ) * t.ofLp i :=
  (rfl)

private theorem sum_eq_inner_signVec (u t : EuclideanSpace ℝ ι) :
    ∑ i, ((ε i : ℤ) : ℂ) * ((u.ofLp i : ℂ) * t.ofLp i) = ((⟪u, signVec ε t⟫_ℝ : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, signVec_apply, RCLike.inner_apply, conj_trivial, ofReal_sum,
    ofReal_mul, ofReal_intCast]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype ι] in
private theorem signVec_signVec (t : EuclideanSpace ℝ ι) : signVec ε (signVec ε t) = t := by
  ext i
  simp only [signVec_apply, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
    one_mul]

private theorem norm_signVec (t : EuclideanSpace ℝ ι) : ‖signVec ε t‖ = ‖t‖ := by
  have h (i : ι) : ‖((ε i : ℤ) : ℝ)‖ = 1 := by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  simp [EuclideanSpace.norm_eq, signVec_apply, norm_mul, h]

/-- The pairing `(u, t) ↦ -π⁻¹ ⟪u, ε t⟫ = -π⁻¹ ∑ᵢ εᵢ uᵢ tᵢ`, for which
`β_ε(u, i t) ^ 2 = 𝐞 (B u t)`. -/
private def pairing : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
  -π⁻¹ • (innerₗ (EuclideanSpace ℝ ι)).compl₂ (signVec ε)

private theorem pairing_apply (u t : EuclideanSpace ℝ ι) :
    pairing ε u t = -π⁻¹ * ⟪u, signVec ε t⟫_ℝ :=
  (rfl)

private theorem pairing_flip_injective : Function.Injective (pairing ε).flip := by
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  -- Pairing `t` with `ε t` gives `-π⁻¹ ‖ε t‖² = 0`, so `ε t = 0`.
  have h : signVec ε t = 0 := by
    simpa [pairing_apply, Real.pi_ne_zero] using LinearMap.congr_fun ht (signVec ε t)
  simpa [signVec_signVec] using congrArg (signVec ε) h

variable [DecidableEq ι]

/-- The Fock datum at the points `p.1 + i p.2` and `q.1 + i q.2`, written with the inverse of
`TauCeti.complexEuclideanEquivRealProd`. -/
private theorem heisenbergDatum_ofLp_complexEuclideanEquivRealProd_symm
    (p q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    heisenbergDatum ε ((complexEuclideanEquivRealProd ι).symm p).ofLp
        ((complexEuclideanEquivRealProd ι).symm q).ofLp =
      cexp (I * ∑ i, ((ε i : ℤ) : ℂ) * (q.1.ofLp i * p.2.ofLp i - p.1.ofLp i * q.2.ofLp i)) := by
  simp only [heisenbergDatum_apply, star_dotProduct_signMatrix_mulVec, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [complexEuclideanEquivRealProd_symm_apply, map_add, map_mul, conj_ofReal, conj_I]
  ring

/-- The *real Lagrangian decomposition* `(u, t) ↦ u + i t` of the Fock datum `β_ε` on `ℂ^ι`, with
both factors `EuclideanSpace ℝ ι`: the inverse of `TauCeti.complexEuclideanEquivRealProd`, read
as a map to `ι → ℂ`. `β_ε` is `1` on `ℝ^ι` and on `i ℝ^ι`, and
`t ↦ (u ↦ β_ε(u, i t) ^ 2) = (u ↦ exp (-2i ∑ᵢ εᵢ uᵢ tᵢ))` is an isomorphism of topological groups
onto the Pontryagin dual of `ℝ^ι` (`TauCeti.Fock.heisenbergDatum_realLagrangian_equiv`). -/
def realLagrangian :
    (heisenbergDatum ε).LagrangianDecomposition (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  equiv := ((complexEuclideanEquivRealProd ι).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ)).toContinuousAddEquiv
  apply_inl_inl u u' := by
    simpa [PiLp.coe_continuousLinearEquiv] using
      heisenbergDatum_ofLp_complexEuclideanEquivRealProd_symm ε (u, 0) (u', 0)
  apply_inr_inr t t' := by
    simpa [PiLp.coe_continuousLinearEquiv] using
      heisenbergDatum_ofLp_complexEuclideanEquivRealProd_symm ε (0, t) (0, t')
  exists_continuousMulEquiv_pontryaginDual := by
    let : IsModuleTopology ℝ (EuclideanSpace ℝ ι) := isModuleTopologyOfFiniteDimensional
    refine ⟨Real.fourierCharPairingContinuousMulEquiv (pairing ε) (pairing_flip_injective ε),
      fun t u ↦ ?_⟩
    -- Both sides are `exp (-2i ⟪u, ε t⟫)`.
    simp only [Real.fourierCharPairingContinuousMulEquiv_apply_apply, Real.fourierChar_apply,
      pairing_apply, ContinuousLinearEquiv.toContinuousAddEquiv_coe,
      ContinuousLinearEquiv.trans_apply, PiLp.coe_continuousLinearEquiv,
      heisenbergDatum_ofLp_complexEuclideanEquivRealProd_symm, ← Complex.exp_natCast_mul,
      WithLp.ofLp_zero, Pi.zero_apply, ofReal_zero, mul_zero, zero_sub, mul_neg,
      Finset.sum_neg_distrib, sum_eq_inner_signVec]
    congr 1
    push_cast
    field_simp

/-- The decomposition map of `TauCeti.Fock.realLagrangian` is the inverse of
`TauCeti.complexEuclideanEquivRealProd`, read as a map to `ι → ℂ`. -/
theorem coe_realLagrangian_equiv :
    ⇑(realLagrangian ε).equiv = WithLp.ofLp ∘ (complexEuclideanEquivRealProd ι).symm := by
  funext p
  simp [realLagrangian, PiLp.coe_continuousLinearEquiv]

/-- The decomposition map of `TauCeti.Fock.realLagrangian` is `(u, t) ↦ u + i t`. -/
@[simp]
theorem realLagrangian_equiv_apply (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    (realLagrangian ε).equiv p i = (p.1.ofLp i : ℂ) + p.2.ofLp i * I := by
  rw [coe_realLagrangian_equiv, Function.comp_apply, complexEuclideanEquivRealProd_symm_apply]

/-- The inverse of the decomposition map of `TauCeti.Fock.realLagrangian` takes `z` to its real and
imaginary parts `(Re z, Im z)`. -/
@[simp]
theorem realLagrangian_equiv_symm_apply (z : ι → ℂ) :
    (realLagrangian ε).equiv.symm z =
      (WithLp.toLp 2 fun i ↦ (z i).re, WithLp.toLp 2 fun i ↦ (z i).im) := by
  refine (realLagrangian ε).equiv.symm_apply_eq.2 (funext fun i ↦ ?_)
  simp

/-- The Fock datum in the coordinates of the real Lagrangian decomposition:
`β_ε(u + i t, u' + i t') = exp (i ∑ᵢ εᵢ (u'ᵢ tᵢ - uᵢ t'ᵢ))`. -/
theorem heisenbergDatum_realLagrangian_equiv (p q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    heisenbergDatum ε ((realLagrangian ε).equiv p) ((realLagrangian ε).equiv q) =
      cexp (I * ∑ i, ((ε i : ℤ) : ℂ) * (q.1.ofLp i * p.2.ofLp i - p.1.ofLp i * q.2.ofLp i)) := by
  simp only [coe_realLagrangian_equiv, Function.comp_apply,
    heisenbergDatum_ofLp_complexEuclideanEquivRealProd_symm]

/-- The Gaussian vacuum of the Fock datum in the coordinates of the real Lagrangian
decomposition: `e(s + i t) = exp (-(‖s‖² + ‖t‖²) / 2)`. -/
theorem gaussian_realLagrangian_equiv (s t : EuclideanSpace ℝ ι) :
    gaussian ι ((realLagrangian ε).equiv (s, t)) =
      cexp (-((‖s‖ : ℂ) ^ 2 + (‖t‖ : ℂ) ^ 2) / 2) := by
  rw [gaussian_apply, coe_realLagrangian_equiv, Function.comp_apply]
  congr 3
  -- `∑ᵢ |zᵢ|² = ‖z‖² = ‖s‖² + ‖t‖²` for `z = s + i t`.
  exact_mod_cast (EuclideanSpace.norm_sq_eq _).symm.trans
    (norm_complexEuclideanEquivRealProd_symm_sq (s, t))

/-! ### The Schrödinger representation -/

/-- The *Schrödinger representation* of the Fock datum `β_ε` on `L²(ℝ^ι)` for the real Lagrangian
decomposition and Lebesgue measure:
`(ϱ(s + i t) φ)(u) = exp (-i ∑ᵢ εᵢ sᵢ tᵢ) exp (-2i ∑ᵢ εᵢ uᵢ tᵢ) φ(u + s)`
(`TauCeti.Fock.coeFn_schroedingerRep`). -/
abbrev schroedingerRep :
    (heisenbergDatum ε).Representation (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :=
  (realLagrangian ε).schroedinger volume 2 ENNReal.ofNat_ne_top

/-- The Schrödinger operator of `s + i t` is almost everywhere
`φ ↦ (u ↦ exp (-i ∑ᵢ εᵢ sᵢ tᵢ) exp (-2i ∑ᵢ εᵢ uᵢ tᵢ) φ(u + s))`. -/
theorem coeFn_schroedingerRep (s t : EuclideanSpace ℝ ι)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    schroedingerRep ε ((realLagrangian ε).equiv (s, t)) f =ᵐ[volume] fun u ↦
      cexp (-(I * ∑ i, ((ε i : ℤ) : ℂ) * (s.ofLp i * t.ofLp i))) *
        cexp (-(2 * I * ∑ i, ((ε i : ℤ) : ℂ) * (u.ofLp i * t.ofLp i))) * f (u + s) := by
  filter_upwards [(realLagrangian ε).coeFn_schroedinger volume 2 ENNReal.ofNat_ne_top s t f]
    with u hu
  rw [hu, heisenbergDatum_realLagrangian_equiv, heisenbergDatum_realLagrangian_equiv,
    ← Complex.exp_natCast_mul]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, ofReal_zero, zero_mul, zero_sub, mul_neg,
    Finset.sum_neg_distrib, Nat.cast_ofNat]
  ring_nf

/-- Each time-frequency shift is a phase times a Schrödinger operator:
`shift (x, ω) = exp (π i ⟪x, ω⟫) ϱ(-x - π i ε ω)`, where `(ε ω)ᵢ = εᵢ ωᵢ`. -/
theorem shift_eq_smul_schroedingerRep (x ω : EuclideanSpace ℝ ι)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    TimeFrequencyAnalysis.shift (x, ω) f = cexp (π * I * ⟪x, ω⟫_ℝ) •
      schroedingerRep ε (fun i ↦ -(x.ofLp i : ℂ) - π * ((ε i : ℤ) : ℂ) * ω.ofLp i * I) f := by
  -- The point `-x - π i ε ω` is `-x + i t` with `t = ε (-π ω)`.
  set t := signVec ε (-π • ω) with ht
  have hz : (fun i ↦ -(x.ofLp i : ℂ) - π * ((ε i : ℤ) : ℂ) * ω.ofLp i * I) =
      (realLagrangian ε).equiv (-x, t) := by
    funext i
    simp only [realLagrangian_equiv_apply, ht, signVec_apply, WithLp.ofLp_neg, WithLp.ofLp_smul,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofReal_neg, ofReal_mul, ofReal_intCast]
    ring
  rw [hz]
  refine Lp.ext ?_
  filter_upwards [TimeFrequencyAnalysis.coeFn_shift (x, ω) f,
    Lp.coeFn_smul (cexp (π * I * ⟪x, ω⟫_ℝ))
      (schroedingerRep ε ((realLagrangian ε).equiv (-x, t)) f),
    coeFn_schroedingerRep ε (-x) t f] with u h1 h2 h3
  -- In `h3`, the sums are `⟪-x, ε t⟫` and `⟪u, ε t⟫`, with `ε t = -π ω`.
  simp only [sum_eq_inner_signVec, ht, signVec_signVec] at h3
  rw [h1, h2, Pi.smul_apply, h3]
  -- Both sides are `exp (2π i ⟪u, ω⟫ - π i ⟪x, ω⟫) f (u - x)`.
  simp only [smul_eq_mul, sub_eq_add_neg, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add,
    inner_neg_left, inner_smul_right]
  congr 2
  push_cast
  ring

/-- Each centered time-frequency shift is a Schrödinger operator:
`centeredShift (x, ω) = ϱ(-x - π i ε ω)`, where `(ε ω)ᵢ = εᵢ ωᵢ`. -/
theorem centeredShift_eq_schroedingerRep (x ω : EuclideanSpace ℝ ι)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    TimeFrequencyAnalysis.centeredShift (x, ω) f =
      schroedingerRep ε (fun i ↦ -(x.ofLp i : ℂ) - π * ((ε i : ℤ) : ℂ) * ω.ofLp i * I) f := by
  -- The phase `𝐞 (-⟪x, ω⟫ / 2)` of the centered shift cancels the phase of `shift (x, ω)`.
  have h : (Real.fourierChar (-⟪x, ω⟫_ℝ / 2) : ℂ) * cexp (π * I * ⟪x, ω⟫_ℝ) = 1 := by
    rw [Real.fourierChar_apply, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [TimeFrequencyAnalysis.centeredShift_apply, shift_eq_smul_schroedingerRep, smul_smul, h,
    one_smul]

/-! ### The vacuum vector -/

variable (ι) in
/-- The *vacuum vector* `φ_e(u) = (2 / π)^{|ι|/4} exp (-|u|²)` of the Schrödinger model of the Fock
datum, as a Schwartz function on `ℝ^ι`. Its class in `L²(ℝ^ι)` is a unit vector with
`⟪φ_e, ϱ(z) φ_e⟫ = e(z)` (`TauCeti.Fock.inner_toLp_schroedingerVacuum_schroedingerRep`). -/
def schroedingerVacuum : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  (((2 / π) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) : ℂ) •
    SchwartzMap.gaussian (V := EuclideanSpace ℝ ι) (b := 1) (by simp)

omit [DecidableEq ι] in
/-- The vacuum vector is `φ_e(u) = (2 / π)^{|ι|/4} exp (-|u|²)`. -/
@[simp]
theorem schroedingerVacuum_apply (u : EuclideanSpace ℝ ι) :
    schroedingerVacuum ι u =
      ((2 / π) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) * cexp (-(‖u‖ : ℂ) ^ 2) := by
  simp [schroedingerVacuum]

omit [DecidableEq ι] in
/-- The normalisation `((2 / π)^{|ι|/4})² (π / 2)^{|ι|/2} = 1`. -/
private theorem sq_mul_cpow_eq_one :
    (((2 / π) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) : ℂ) ^ 2 *
      ((π : ℂ) / 2) ^ ((Fintype.card ι : ℂ) / 2) = 1 := by
  have h : ((π : ℂ) / 2) ^ ((Fintype.card ι : ℂ) / 2) =
      (((π / 2) ^ ((Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
    norm_num
  have h2 : (Fintype.card ι : ℝ) / 4 * (2 : ℕ) = Fintype.card ι / 2 := by
    push_cast
    ring
  have h3 : 2 / π * (π / 2) = 1 := by field_simp
  rw [h]
  norm_cast
  -- `((2 / π)^{|ι|/4})² = (2 / π)^{|ι|/2}`, and `(2 / π)^{|ι|/2} (π / 2)^{|ι|/2} = 1^{|ι|/2}`.
  rw [← Real.rpow_mul_natCast (by positivity), h2, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [h3, Real.one_rpow]

omit [DecidableEq ι] in
/-- Completing the square in the integrand of the vacuum coefficient. -/
private theorem conj_mul_schroedingerVacuum (s w u : EuclideanSpace ℝ ι) :
    conj (schroedingerVacuum ι u) * (cexp (-(I * ⟪s, w⟫_ℝ)) * cexp (-(2 * I * ⟪u, w⟫_ℝ)) *
        schroedingerVacuum ι (u + s)) =
      (((2 / π) ^ ((Fintype.card ι : ℝ) / 4) : ℝ) : ℂ) ^ 2 * cexp (-(‖s‖ : ℂ) ^ 2 / 2) *
        cexp (-2 * (‖u + (2⁻¹ : ℝ) • s‖ : ℂ) ^ 2 + -2 * I * ⟪w, u + (2⁻¹ : ℝ) • s⟫_ℝ) := by
  simp only [schroedingerVacuum_apply, map_mul, conj_ofReal, ← Complex.exp_conj, map_neg,
    map_pow]
  have h (a b c d : ℂ) : cexp (a + b + c + d) = cexp a * cexp b * cexp c * cexp d := by
    simp only [Complex.exp_add]
  have hexp : -(‖s‖ : ℂ) ^ 2 / 2 +
      (-2 * (‖u + (2⁻¹ : ℝ) • s‖ : ℂ) ^ 2 + -2 * I * ⟪w, u + (2⁻¹ : ℝ) • s⟫_ℝ) =
      -(‖u‖ : ℂ) ^ 2 + -(I * ⟪s, w⟫_ℝ) + -(2 * I * ⟪u, w⟫_ℝ) + -(‖u + s‖ : ℂ) ^ 2 := by
    simp only [← ofReal_pow, norm_add_sq_real, inner_add_right, inner_smul_right, norm_smul,
      real_inner_comm w, norm_inv, Real.norm_ofNat]
    push_cast
    ring
  rw [mul_assoc _ (cexp (-(‖s‖ : ℂ) ^ 2 / 2)), ← Complex.exp_add (-(‖s‖ : ℂ) ^ 2 / 2), hexp, h]
  ring

/-- The vacuum coefficient as a Gaussian integral. -/
private theorem integral_conj_mul_schroedingerVacuum (s t : EuclideanSpace ℝ ι) :
    ∫ u, conj (schroedingerVacuum ι u) * (cexp (-(I * ⟪s, signVec ε t⟫_ℝ)) *
        cexp (-(2 * I * ⟪u, signVec ε t⟫_ℝ)) * schroedingerVacuum ι (u + s)) =
      gaussian ι ((realLagrangian ε).equiv (s, t)) := by
  simp only [conj_mul_schroedingerVacuum]
  -- Translate by `s / 2` and evaluate the Gaussian integral.
  rw [integral_const_mul,
    integral_add_right_eq_self (fun u ↦ cexp (-2 * (‖u‖ : ℂ) ^ 2 + -2 * I * ⟪signVec ε t, u⟫_ℝ)),
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace (by simp)]
  rw [gaussian_realLagrangian_equiv, norm_signVec]
  have he : cexp (-((‖s‖ : ℂ) ^ 2 + (‖t‖ : ℂ) ^ 2) / 2) =
      cexp (-(‖s‖ : ℂ) ^ 2 / 2) * cexp ((-2 * I) ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * 2)) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination (-(‖t‖ : ℂ) ^ 2 / 2) * I_sq
  rw [he]
  linear_combination (cexp (-(‖s‖ : ℂ) ^ 2 / 2) * cexp ((-2 * I) ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * 2))) *
    sq_mul_cpow_eq_one (ι := ι)

/-- **The vacuum vector of the Schrödinger model**: `⟪φ_e, ϱ(z) φ_e⟫ = e(z)` for every `z`, where
`e(z) = exp (-|z|² / 2)` is the Gaussian vacuum of the Fock datum. -/
theorem inner_toLp_schroedingerVacuum_schroedingerRep (z : ι → ℂ) :
    ⟪(schroedingerVacuum ι).toLp 2, schroedingerRep ε z ((schroedingerVacuum ι).toLp 2)⟫_ℂ =
      gaussian ι z := by
  obtain ⟨⟨s, t⟩, rfl⟩ := (realLagrangian ε).equiv.surjective z
  have hφ := (schroedingerVacuum ι).coeFn_toLp (p := 2) two_ne_zero
  have hφs := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp hφ
  rw [L2.inner_def, ← integral_conj_mul_schroedingerVacuum ε s t]
  refine integral_congr_ae ?_
  filter_upwards [hφ, hφs, coeFn_schroedingerRep ε s t ((schroedingerVacuum ι).toLp 2)]
    with u h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [RCLike.inner_apply, h1, h3, h2, mul_comm]
  simp only [sum_eq_inner_signVec]

omit [DecidableEq ι] in
/-- The vacuum vector is a unit vector of `L²(ℝ^ι)`. -/
theorem norm_toLp_schroedingerVacuum : ‖(schroedingerVacuum ι).toLp 2‖ = 1 := by
  classical
  -- `‖φ_e‖ ^ 2` is the vacuum coefficient at `0` for any signs, here all `1`.
  exact (schroedingerRep (1 : ι → ℤˣ)).norm_eq_one_of_inner_apply (measure ι)
    (inner_toLp_schroedingerVacuum_schroedingerRep 1)

/-! ### Irreducibility -/

/-- **The Schrödinger representation of the Fock datum is irreducible**: a bounded operator `T` of
`L²(ℝ^ι)` that commutes with every `ϱ(z)` is the scalar `⟪φ_e, T φ_e⟫`. -/
theorem eq_smul_one_of_commute_schroedingerRep
    (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)))
    (hT : ∀ z, Commute T (schroedingerRep ε z)) :
    T = ⟪(schroedingerVacuum ι).toLp 2, T ((schroedingerVacuum ι).toLp 2)⟫_ℂ • 1 := by
  -- Each shift is a scalar times some `ϱ(z)`, so `T` commutes with it.
  refine TimeFrequencyAnalysis.eq_smul_one_of_commute_shift T (fun w f ↦ ?_)
    norm_toLp_schroedingerVacuum
  simp only [shift_eq_smul_schroedingerRep ε w.1 w.2, map_smul]
  rw [← mul_apply_eq_comp, (hT _).eq, mul_apply_eq_comp]

/-- **Uniqueness of the vacuum vector**: a vector `φ` of `L²(ℝ^ι)` with `⟪φ, ϱ(z) φ⟫ = e(z)` for
every `z` is `c • φ_e` for some `c` of modulus one. This is
`TauCeti.HeisenbergDatum.Representation.exists_norm_eq_one_and_eq_smul_of_inner_apply` for the
irreducible representation `ϱ`. -/
theorem exists_norm_eq_one_and_eq_smul_toLp_schroedingerVacuum
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hφ : ∀ z, ⟪φ, schroedingerRep ε z φ⟫_ℂ = gaussian ι z) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • (schroedingerVacuum ι).toLp 2 :=
  (schroedingerRep ε).exists_norm_eq_one_and_eq_smul_of_inner_apply (measure ι)
    (fun T hT ↦ ⟨_, eq_smul_one_of_commute_schroedingerRep ε T hT⟩) hφ
    (inner_toLp_schroedingerVacuum_schroedingerRep ε)

/-! ### The Weil representation -/

/-- The *Weil representation* `ω` of `U(ε)` on `L²(ℝ^ι)`: the Weil representation
`TauCeti.HeisenbergDatum.Representation.vacuumWeilRep` of `ϱ` for the vacuum vector `φ_e` and the
multiplier `Δ_∞(u) = conj (det u₋₋)` of the Fock datum. Its operator `ω(u)` is the only bounded
operator `A` with `A ϱ(z) = ϱ(u • z) A` for every `z` and `⟪φ_e, A φ_e⟫ = det(u₋₋)⁻¹`
(`TauCeti.Fock.eq_schroedingerWeilRep_iff`). -/
abbrev schroedingerWeilRep :
    unitaryGroup ε →* unitary (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :=
  (schroedingerRep ε).vacuumWeilRep (measure ι) (inner_toLp_schroedingerVacuum_schroedingerRep ε)
    (fun T hT ↦ ⟨_, eq_smul_one_of_commute_schroedingerRep ε T hT⟩) (multiplier ε)
    cocycle_multiplier

/-- **The Weil operators of the Schrödinger model**: a bounded operator `A` of `L²(ℝ^ι)` is the
Weil operator `ω(u)` of `u ∈ U(ε)` if and only if `A ϱ(z) = ϱ(u • z) A` for every `z` and
`⟪φ_e, A φ_e⟫ = det(u₋₋)⁻¹`, where `u₋₋` is the block of `u` on the coordinates of sign `-1`. -/
theorem eq_schroedingerWeilRep_iff {u : unitaryGroup ε}
    {A : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))} :
    A = schroedingerWeilRep ε u ↔
      (∀ z f, A (schroedingerRep ε z f) = schroedingerRep ε (u • z) (A f)) ∧
        ⟪(schroedingerVacuum ι).toLp 2, A ((schroedingerVacuum ι).toLp 2)⟫_ℂ =
          (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ := by
  -- This is the characterization of the Weil operators of a representation with a vacuum vector,
  -- with `(conj Δ_∞(u))⁻¹ = det(u₋₋)⁻¹`.
  rw [HeisenbergDatum.Representation.eq_vacuumWeilRep_iff]
  simp [multiplier_apply]

/-- **The Weil representation of `L²(ℝ^ι)` is strongly continuous**: every orbit `u ↦ ω(u) f` is
continuous. -/
theorem continuous_schroedingerWeilRep_apply (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    Continuous fun u : unitaryGroup ε ↦
      (schroedingerWeilRep ε u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) f := by
  simpa using StrongUnitary.continuous_iff_forall_continuous.1
    ((schroedingerRep ε).continuous_vacuumWeilStrongUnitary
      (inner_toLp_schroedingerVacuum_schroedingerRep ε)
      (fun T hT ↦ ⟨_, eq_smul_one_of_commute_schroedingerRep ε T hT⟩) (multiplier ε)
      cocycle_multiplier) f

end TauCeti.Fock
