/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodStrip
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent.FiniteFamily
public import TauCeti.Topology.Algebra.IsUniformGroup.Basic
public import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Logarithmic cusp expansions for a supplied nilpotent block

This file treats one fixed cusp monodromy whose logarithm is supplied as a scalar matrix plus a
nilpotent matrix. After the exponential gauge removes the monodromy, the existing scalar Laurent
construction is applied coordinate by coordinate.

The supplied scalar-plus-nilpotent-block formulation is motivated by Knopp–Mason §2.2.
The comparison with that primary source remains unverified; the results below are stated
explicitly in terms of the supplied block and the analytic hypotheses.

## References

* Marvin Knopp and Geoffrey Mason, *Logarithmic vector-valued modular forms*,
  [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1), §2.2, pp. 4–6.
-/

public noncomputable section

open Asymptotics Filter Function Matrix UpperHalfPlane
open scoped Manifold MatrixGroups Matrix.Norms.Operator Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponential gauge which removes a supplied logarithm of cusp monodromy. -/
def logarithmicCuspGauge (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (z : ℍ) : ι → ℂ :=
  (NormedSpace.exp ((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) • A)).mulVec (F z)

/-- The coordinate Laurent series of the periodic logarithmic gauge. -/
def logarithmicCuspLaurent (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (i : ι) : LaurentSeries ℂ :=
  UpperHalfPlane.laurentQExpansion w fun z ↦ logarithmicCuspGauge w A F z i

/-- The defining formula for the gauge, available to importing consumers. -/
theorem logarithmicCuspGauge_def (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (z : ℍ) :
    logarithmicCuspGauge w A F z =
      (NormedSpace.exp ((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) • A)).mulVec (F z) :=
  (rfl)

/-- The native scalar Laurent expansion used in each gauge coordinate. -/
theorem logarithmicCuspLaurent_def (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (i : ι) :
    logarithmicCuspLaurent w A F i =
      UpperHalfPlane.laurentQExpansion w (fun z ↦ logarithmicCuspGauge w A F z i) :=
  (rfl)

/-- With a supplied scalar-plus-nilpotent decomposition, the negative-exponent cusp gauge applied
to `F` is a scalar complex exponential times a finite matrix polynomial acting on `F`. -/
theorem logarithmicCuspGauge_eq_exp_smul_sum_mulVec (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hA : A = r • (1 : Matrix ι ι ℂ) + N)
    (hN : N ^ ell = 0) (z : ℍ) :
    logarithmicCuspGauge w A F z =
      (Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((-(2 * Real.pi * Complex.I * (z : ℂ) / w)) ^ j) • N ^ j))).mulVec (F z) := by
  let c : ℂ := -(2 * Real.pi * Complex.I * (z : ℂ) / w)
  have hcomm : Commute (c • (r • (1 : Matrix ι ι ℂ))) (c • N) :=
    (((Commute.one_left N).smul_left r).smul_left c).smul_right c
  have hscalar : NormedSpace.exp ((c * r) • (1 : Matrix ι ι ℂ)) =
      Complex.exp (c * r) • 1 := by
    -- The public algebra-map identity uses the operator-norm instance, whereas the cusp
    -- formula uses the entrywise topology. Normalize through the public series formula.
    convert (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix ι ι ℂ) (c * r)).symm using 1
    all_goals
      simp only [Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ,
        NormedSpace.exp_eq_tsum_rat]
    rfl
  rw [logarithmicCuspGauge_def, hA, smul_add, Matrix.exp_add_of_commute _ _ hcomm,
    NormedSpace.exp_eq_sum_of_pow_eq_zero ℚ (a := c • N) (n := ell)
      (by rw [smul_pow, hN, smul_zero]),
    smul_smul, hscalar, smul_mul, one_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro j _hj
  rw [smul_pow]

private theorem mdifferentiableAt_logarithmicCuspGauge_scalar (w : ℝ) (z : ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℍ ↦ -(2 * Real.pi * Complex.I * (z : ℂ) / w)) z := by
  have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (-((((fun _ : ℍ ↦ (2 : ℂ)) * fun _ ↦ (Real.pi : ℂ)) *
        fun _ ↦ Complex.I) * (fun z : ℍ ↦ (z : ℂ)) * fun _ ↦ ((w : ℂ)⁻¹))) z :=
    (((mdifferentiableAt_const.mul mdifferentiableAt_const).mul
      mdifferentiableAt_const).mul (mdifferentiable_coe z)).mul mdifferentiableAt_const |>.neg
  refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [Pi.neg_apply, Pi.mul_apply, div_eq_mul_inv]

/-- Eventual coordinate holomorphy of the original function gives holomorphy of the gauge
for any supplied matrix logarithm; no scalar-plus-nilpotent decomposition is needed. -/
theorem eventually_mdifferentiableAt_logarithmicCuspGauge_of_mdifferentiableAt
    (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (hFhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ F z i) z) :
    ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ logarithmicCuspGauge w A F z i) z := by
  have hFall := Filter.eventually_all.2 hFhol
  intro i
  filter_upwards [hFall] with z hz
  have hc := mdifferentiableAt_logarithmicCuspGauge_scalar w z
  have hentry (a : ι) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y : ℍ ↦ NormedSpace.exp ((-(2 * Real.pi * Complex.I * (y : ℂ) / w)) • A) i a) z :=
    ((Matrix.hasDerivAt_exp_smul_apply A i a _).differentiableAt.mdifferentiableAt).comp z hc
  have hsum := MDifferentiableAt.sum (t := Finset.univ) (fun a _ha ↦ (hentry a).mul (hz a))
  refine hsum.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [logarithmicCuspGauge_def, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.mul_apply]

/-- Applying the inverse gauge recovers the original vector-valued function. -/
@[simp]
theorem exp_mulVec_logarithmicCuspGauge (w : ℝ) (A : Matrix ι ι ℂ)
    (F : ℍ → ι → ℂ) (z : ℍ) :
    (NormedSpace.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) • A)).mulVec
      (logarithmicCuspGauge w A F z) = F z := by
  rw [logarithmicCuspGauge_def, Matrix.mulVec_mulVec, _root_.neg_smul,
    Matrix.exp_mul_exp_neg, Matrix.one_mulVec]

private theorem logarithmicCuspGauge_scalar_vadd (w : ℝ) (hw : w ≠ 0) (z : ℍ) :
    -(2 * Real.pi * Complex.I * ((w +ᵥ z : ℍ) : ℂ) / w) =
      -(2 * Real.pi * Complex.I * (z : ℂ) / w) - 2 * Real.pi * Complex.I := by
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  rw [UpperHalfPlane.coe_vadd]
  field_simp [hwc]
  ring

/-- If `F (w +ᵥ z) = exp(2πi A) F z`, every coordinate of the logarithmic gauge is
`w`-periodic. -/
theorem periodic_logarithmicCuspGauge (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z)) :
    ∀ i, Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w := by
  by_cases hw : w = 0
  · subst w
    exact fun _ z ↦ by simp
  have hvadd (z : ℍ) : logarithmicCuspGauge w A F (w +ᵥ z) =
      logarithmicCuspGauge w A F z := by
    rw [logarithmicCuspGauge_def, logarithmicCuspGauge_def, hF, Matrix.mulVec_mulVec,
      logarithmicCuspGauge_scalar_vadd w hw z, sub_smul, sub_eq_add_neg,
      Matrix.exp_add_of_commute _ _
        (((Commute.refl A).smul_left _).smul_right _).neg_right,
      Matrix.mul_assoc, Matrix.exp_neg_mul_exp, mul_one]
  exact fun i ↦ TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr
    (fun z ↦ congrFun (hvadd z) i)

/-- Periodicity identifies the logarithmic gauge with its value on the canonical period-strip
representative. -/
theorem logarithmicCuspGauge_periodStripRepresentative (w : ℝ) (A : Matrix ι ι ℂ)
    (F : ℍ → ι → ℂ)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (z : ℍ) :
    logarithmicCuspGauge w A F (periodStripRepresentative w z) =
      logarithmicCuspGauge w A F z := by
  obtain ⟨n, hn⟩ := exists_int_periodStripRepresentative_eq_vadd w z
  rw [hn]
  funext i
  have hp := (periodic_logarithmicCuspGauge w A F hF i).int_mul n
  have hp' : Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex)
      (((n : ℝ) * w : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using hp
  exact (TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff (c := (n : ℝ) * w)).mp hp' z

private theorem isBigO_logarithmicCuspGauge_scalar (w : ℝ) (hw : 0 < w) :
    (fun z : ℍ ↦ -(2 * Real.pi * Complex.I *
      (periodStripRepresentative w z : ℂ) / w)) =O[atImInfty] fun z ↦ z.im := by
  refine (((periodStripRepresentative_isBigO_im w hw).const_mul_left
    (-(2 * (Real.pi : ℂ) * Complex.I))).const_mul_left (w : ℂ)⁻¹).congr_left fun z ↦ ?_
  simp only [div_eq_mul_inv]
  ring

/-- An exponential bound on period-strip representatives of the original function gives an
exponential bound for every gauge coordinate, for an arbitrary matrix logarithm. -/
theorem exists_isBigO_exp_logarithmicCuspGauge_of_isBigO_periodStripRepresentative
    (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (hFgrowth : ∃ C : ℝ, ∀ i,
      (fun z ↦ F (periodStripRepresentative w z) i) =O[atImInfty]
        fun z ↦ Real.exp (C * z.im)) :
    ∀ i, ∃ C : ℝ, (fun z ↦ logarithmicCuspGauge w A F z i) =O[atImInfty]
      fun z ↦ Real.exp (C * z.im) := by
  obtain ⟨C, hFC⟩ := hFgrowth
  let c : ℍ → ℂ := fun z ↦
    -(2 * Real.pi * Complex.I * (periodStripRepresentative w z : ℂ) / w)
  have hc : c =O[atImInfty] fun z ↦ z.im := isBigO_logarithmicCuspGauge_scalar w hw
  obtain ⟨D, _hD, hcD⟩ := hc.exists_pos
  intro i
  have : Nonempty ι := ⟨i⟩
  -- The scalar series norm estimate controls all entries of the complete matrix exponential.
  have hentry (a : ι) : (fun z ↦ NormedSpace.exp (c z • A) i a) =O[atImInfty]
      fun z ↦ Real.exp ((‖A‖ * D) * z.im) := by
    refine IsBigO.of_bound 1 (hcD.bound.mono fun z hz ↦ ?_)
    rw [one_mul, Real.norm_eq_abs, Real.abs_exp]
    refine (Matrix.norm_apply_le_linfty_opNorm _ i a).trans
      ((norm_exp_smul_le (by simp) A (c z)).trans ?_)
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_of_nonneg z.im_pos.le] using hz)
      (norm_nonneg A)
  -- Combine the matrix bound with the original bound and sum over the finite coordinates.
  refine ⟨‖A‖ * D + C, ?_⟩
  have hterms (a : ι) := (hentry a).mul (hFC a)
  have hsum := IsBigO.fun_sum (s := Finset.univ) (fun a _ha ↦ hterms a)
  refine (hsum.congr_left (fun z ↦ ?_)).congr_right (fun z ↦ ?_)
  · rw [← congrFun (logarithmicCuspGauge_periodStripRepresentative w A F hF z) i,
      logarithmicCuspGauge_def]
    simp only [Matrix.mulVec, dotProduct, c]
  · rw [← Real.exp_add]
    congr 1
    ring

/-- The explicit finite scalar-plus-nilpotent factor recovers the original function from its
logarithmic gauge, at every point of the upper half-plane. -/
theorem exp_smul_sum_mulVec_logarithmicCuspGauge_eq
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0) (z : ℍ) :
    (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
      (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
        (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
      (logarithmicCuspGauge w A F z) = F z := by
  have hnegA : -A = (-r) • (1 : Matrix ι ι ℂ) + -N := by
    simp only [hA, neg_add, _root_.neg_smul]
  have hnegN : (-N) ^ ell = 0 := by rw [neg_pow, hN, mul_zero]
  have hformula := logarithmicCuspGauge_eq_exp_smul_sum_mulVec
    w (-A) (-N) (-r) ell (fun y ↦ logarithmicCuspGauge w A F y) hnegA hnegN z
  have hcancel : logarithmicCuspGauge w (-A) (fun y ↦ logarithmicCuspGauge w A F y) z = F z := by
    rw [logarithmicCuspGauge_def, smul_neg, _root_.neg_smul, neg_neg,
      exp_mulVec_logarithmicCuspGauge]
  rw [hcancel] at hformula
  -- Negating both the scalar and the nilpotent matrix cancels in every polynomial term.
  simpa only [← smul_pow, neg_mul_neg, smul_neg, _root_.neg_smul, neg_neg] using hformula.symm

private theorem tendstoLocallyUniformlyOn_logarithmicCuspCoordinate
    (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (k K : ℕ) (Y : ℝ)
    (R : ENNReal) (i : ι) (hw : 0 < w) (hk : k ≤ K)
    (hper : Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w)
    (hlocal : TendstoLocallyUniformlyOn
      (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)).partialSum n)
      (cuspFunction w fun z ↦ Function.Periodic.qParam w z ^ k *
        logarithmicCuspGauge w A F z i) atTop (Metric.eball 0 R))
    (hY : ∀ z : ℍ, Y ≤ z.im → Function.Periodic.qParam w z ∈ Metric.eball 0 R) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℍ) ↦ Function.Periodic.qParam w z ^ (K - k) *
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)).partialSum n
            (Function.Periodic.qParam w z))
      (fun (z : ℍ) ↦ Function.Periodic.qParam w z ^ K * logarithmicCuspGauge w A F z i)
      atTop {z | Y ≤ z.im} := by
  let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam w z
  let S : Set ℍ := {z | Y ≤ z.im}
  have hqcont : Continuous q :=
    (Function.Periodic.continuous_qParam (h := w)).comp continuous_coe
  have hcomp := hlocal.comp q (fun z (hz : z ∈ S) ↦ hY z hz) hqcont.continuousOn
  have hpow := (TauCeti.tendstoUniformlyOn_const (fun z ↦ q z ^ (K - k))
    (atTop : Filter ℕ) S).tendstoLocallyUniformlyOn
  have hcompcont := hcomp.continuousOn (Filter.Eventually.of_forall fun n ↦ by
    have hp : Continuous fun x : ℂ ↦
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F i).coeff ((m : ℤ) - k)).partialSum n x :=
      FormalMultilinearSeries.partialSum_continuous _ n
    exact (hp.comp hqcont).continuousOn).frequently
  have hmul := hpow.mul₀ hcomp (hqcont.pow _).continuousOn hcompcont
  have hresult := hmul.congr_right fun z _hz ↦ by
    simp only [Pi.mul_apply, Function.comp_apply, q]
    rw [eq_cuspFunction z hw.ne'
      (UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex hper k),
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  exact hresult.congr fun n z _hz ↦ by
    simp only [Pi.mul_apply, Function.comp_apply, q]

private theorem sum_finiteNilpotentFactor_poleCleared
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell K : ℕ) (F : ℍ → ι → ℂ)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0) (z : ℍ) (i : ι) :
    (∑ a ∈ Finset.univ,
      (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))) i a *
        (Function.Periodic.qParam w z ^ K * logarithmicCuspGauge w A F z a)) =
      Function.Periodic.qParam w z ^ K * F z i := by
  -- The displayed coordinate sum is the defining mulVec of the scalar-multiplied vector.
  change ((Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
    (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
      (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
        (Function.Periodic.qParam w z ^ K • logarithmicCuspGauge w A F z)) i = _
  rw [Matrix.mulVec_smul, exp_smul_sum_mulVec_logarithmicCuspGauge_eq w A N r ell F hA hN z]
  rfl

private theorem tendstoLocallyUniformlyOn_finiteNilpotentCoordinateTerm
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ)
    (k : ι → ℕ) (K : ℕ) (Y : ℝ) (i a : ι)
    (hcoord : TendstoLocallyUniformlyOn
      (fun n (z : ℍ) ↦ Function.Periodic.qParam w z ^ (K - k a) *
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n
            (Function.Periodic.qParam w z))
      (fun (z : ℍ) ↦ Function.Periodic.qParam w z ^ K * logarithmicCuspGauge w A F z a)
      atTop {z | Y ≤ z.im}) :
    let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam w z
    let P : ℍ → Matrix ι ι ℂ := fun z ↦
      Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))
    TendstoLocallyUniformlyOn
      (fun n z ↦ P z i a * (q z ^ (K - k a) *
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n (q z)))
      (fun z ↦ P z i a * (q z ^ K * logarithmicCuspGauge w A F z a))
      atTop {z | Y ≤ z.im} := by
  dsimp only
  have hqcont : Continuous fun z : ℍ ↦ Function.Periodic.qParam w z :=
    (Function.Periodic.continuous_qParam (h := w)).comp continuous_coe
  have hPcont : Continuous fun z : ℍ ↦
      Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j)) := by
    fun_prop
  exact ((TauCeti.tendstoUniformlyOn_const
    (fun z : ℍ ↦ (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
      (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
        (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))) i a)
    atTop {z | Y ≤ z.im}).tendstoLocallyUniformlyOn).mul₀ hcoord
      ((continuous_apply a).comp ((continuous_apply i).comp hPcont)).continuousOn
      (hcoord.continuousOn (Filter.Eventually.of_forall fun n ↦ by
        have hp : Continuous fun x : ℂ ↦
            (FormalMultilinearSeries.ofScalars ℂ fun m ↦
              (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n x :=
          FormalMultilinearSeries.partialSum_continuous _ n
        exact ((hqcont.pow _).mul (hp.comp hqcont)).continuousOn).frequently)

/-- On a sufficiently high half-plane, the pole-cleared gauge partial sums, after multiplication
by the full finite nilpotent reconstruction factor, converge locally uniformly to the
correspondingly pole-cleared original function. -/
theorem exists_tendstoLocallyUniformlyOn_poleCleared_mulVec_logarithmicCuspLaurent
    (w : ℝ) (A N : Matrix ι ι ℂ) (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ)
    (hw : 0 < w) (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hper : ∀ a, Periodic ((fun z ↦ logarithmicCuspGauge w A F z a) ∘ ofComplex) w)
    (hmer : ∀ i,
      MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) (i : ι) :
    ∃ (k : ι → ℕ) (K : ℕ) (Y : ℝ),
      TendstoLocallyUniformlyOn
        (fun n (z : ℍ) ↦
          (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
            (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
              (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
            (fun a ↦ Function.Periodic.qParam w z ^ (K - k a) *
              (FormalMultilinearSeries.ofScalars ℂ fun m ↦
                (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n
                  (Function.Periodic.qParam w z)) i)
        (fun (z : ℍ) ↦ Function.Periodic.qParam w z ^ K * F z i) atTop {z | Y ≤ z.im} := by
  classical
  -- Choose coordinate radii, then one half-plane valid for the entire finite family.
  choose k R hR hlocal using fun a ↦
    UpperHalfPlane.exists_tendstoLocallyUniformlyOn_poleCleared_laurentQExpansion
      w (fun z ↦ logarithmicCuspGauge w A F z a) hw (hmer a)
  let K : ℕ := Finset.univ.sup k
  have hk (a : ι) : k a ≤ K := Finset.le_sup (Finset.mem_univ a)
  have hq (a : ι) : ∀ᶠ z : ℍ in atImInfty,
      Function.Periodic.qParam w z ∈ Metric.eball 0 (R a) :=
    (UpperHalfPlane.qParam_tendsto_atImInfty hw).eventually
      (Metric.eball_mem_nhds 0 (hR a))
  have hqall : ∀ᶠ z : ℍ in atImInfty, ∀ a,
      Function.Periodic.qParam w z ∈ Metric.eball 0 (R a) :=
    Filter.eventually_all.2 hq
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp hqall
  refine ⟨k, K, Y, ?_⟩
  let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam w z
  let P : ℍ → Matrix ι ι ℂ := fun z ↦
    Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
      (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
        (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))
  let S : Set ℍ := {z | Y ≤ z.im}
  -- Pull the pole-cleared coordinate series back along qParam with a common cutoff.
  have hcoord (a : ι) : TendstoLocallyUniformlyOn
      (fun n z ↦ q z ^ (K - k a) *
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (logarithmicCuspLaurent w A F a).coeff ((m : ℤ) - k a)).partialSum n (q z))
      (fun z ↦ q z ^ K * logarithmicCuspGauge w A F z a) atTop S := by
    simpa only [q, S] using tendstoLocallyUniformlyOn_logarithmicCuspCoordinate
      w A F (k a) K Y (R a) a hw (hk a) (hper a) (hlocal a) (fun z hz ↦ hY z hz a)
  -- Multiply by the full continuous reconstruction factor before summing coordinates.
  have hterm (a : ι) := tendstoLocallyUniformlyOn_finiteNilpotentCoordinateTerm
    w A N r ell F k K Y i a (by simpa only [q, S] using hcoord a)
  have hsum := TendstoLocallyUniformlyOn.finsetSum Finset.univ (fun a _ha ↦ hterm a)
  refine (hsum.congr (fun n z _hz ↦ ?_)).congr_right fun z _hz ↦ ?_
  · simp only [Matrix.mulVec, dotProduct]
  · simpa only [P, q] using
      sum_finiteNilpotentFactor_poleCleared w A N r ell K F hA hN z i

/-- A supplied decomposition `A = r I + N` and nilpotence exponent give the finite logarithmic
polynomial multiplying the native coordinate Laurent expansions. The equality holds eventually as
`Im z → ∞`. -/
theorem eventually_eq_exp_smul_sum_mulVec_tsum_logarithmicCuspLaurent
    (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hper : ∀ i, Periodic ((fun z ↦ logarithmicCuspGauge w A F z i) ∘ ofComplex) w)
    (hmer : ∀ i,
      MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) :
    ∀ᶠ z : ℍ in atImInfty, F z =
      (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
        (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
          (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
        (fun i ↦ ∑' n : ℤ, (logarithmicCuspLaurent w A F i).coeff n *
          Function.Periodic.qParam w z ^ n) := by
  have hs : ∀ᶠ z : ℍ in atImInfty, ∀ i, HasSum (fun n : ℤ ↦
      (logarithmicCuspLaurent w A F i).coeff n * Function.Periodic.qParam w z ^ n)
      (logarithmicCuspGauge w A F z i) :=
    Filter.eventually_all.2 fun i ↦
      UpperHalfPlane.hasSum_laurentQExpansion hw (hper i) (hmer i)
  filter_upwards [hs] with z hz
  have hgauge : (fun i ↦ ∑' n : ℤ, (logarithmicCuspLaurent w A F i).coeff n *
      Function.Periodic.qParam w z ^ n) = logarithmicCuspGauge w A F z := by
    funext i
    exact (hz i).tsum_eq
  rw [hgauge]
  exact (exp_smul_sum_mulVec_logarithmicCuspGauge_eq
    w A N r ell F hA hN z).symm

/-- For positive width and any matrix logarithm, monodromy, holomorphy near the cusp and
exponential strip growth give meromorphic gauge coordinates and one common finite Laurent cutoff. -/
theorem exists_cutoff_logarithmicCuspLaurent
    (w : ℝ) (A : Matrix ι ι ℂ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (hFhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ F z i) z)
    (hFgrowth : ∃ C : ℝ, ∀ i,
      (fun z ↦ F (periodStripRepresentative w z) i) =O[atImInfty]
        fun z ↦ Real.exp (C * z.im)) :
    ∃ k : ℕ, (∀ i, MeromorphicAt
      (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) ∧
      ∀ i n, n < -(k : ℤ) → (logarithmicCuspLaurent w A F i).coeff n = 0 := by
  have hper := periodic_logarithmicCuspGauge w A F hF
  have hhol := eventually_mdifferentiableAt_logarithmicCuspGauge_of_mdifferentiableAt w A F hFhol
  have hgrowth := exists_isBigO_exp_logarithmicCuspGauge_of_isBigO_periodStripRepresentative
    w A F hw hF hFgrowth
  have hmer (i : ι) :=
    (UpperHalfPlane.meromorphicAt_cuspFunction_iff_exists_isBigO_exp
      hw (hper i) (hhol i)).mpr (hgrowth i)
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_laurentQExpansion_cutoff w
    (fun i z ↦ logarithmicCuspGauge w A F z i)
  exact ⟨k, hmer, hk⟩

/-- Monodromy, coordinate holomorphy, and one uniform exponential bound on canonical period-strip
representatives imply the common Laurent cutoff, coordinate meromorphy, and finite nilpotent
reconstruction. -/
theorem exists_cutoff_and_eventually_eq_exp_smul_sum_mulVec_tsum_logarithmicCuspLaurent
    (w : ℝ) (A N : Matrix ι ι ℂ)
    (r : ℂ) (ell : ℕ) (F : ℍ → ι → ℂ) (hw : 0 < w)
    (hA : A = r • (1 : Matrix ι ι ℂ) + N) (hN : N ^ ell = 0)
    (hF : ∀ z, F (w +ᵥ z) =
      (NormedSpace.exp ((2 * Real.pi * Complex.I) • A)).mulVec (F z))
    (hFhol : ∀ i, ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ F z i) z)
    (hFgrowth : ∃ C : ℝ, ∀ i,
      (fun z ↦ F (periodStripRepresentative w z) i) =O[atImInfty]
        fun z ↦ Real.exp (C * z.im)) :
    ∃ k : ℕ,
      (∀ i, MeromorphicAt (cuspFunction w fun z ↦ logarithmicCuspGauge w A F z i) 0) ∧
      (∀ i n, n < -(k : ℤ) → (logarithmicCuspLaurent w A F i).coeff n = 0) ∧
      ∀ᶠ z : ℍ in atImInfty, F z =
        (Complex.exp ((2 * Real.pi * Complex.I * (z : ℂ) / w) * r) •
          (∑ j ∈ Finset.range ell, (j.factorial : ℚ)⁻¹ •
            (((2 * Real.pi * Complex.I * (z : ℂ) / w) ^ j) • N ^ j))).mulVec
          (fun i ↦ ∑' n : ℤ, (logarithmicCuspLaurent w A F i).coeff n *
            Function.Periodic.qParam w z ^ n) := by
  obtain ⟨k, hmer, hcut⟩ := exists_cutoff_logarithmicCuspLaurent w A F hw hF hFhol hFgrowth
  exact ⟨k, hmer, hcut,
    eventually_eq_exp_smul_sum_mulVec_tsum_logarithmicCuspLaurent
      w A N r ell F hw hA hN (periodic_logarithmicCuspGauge w A F hF) hmer⟩

end TauCeti
