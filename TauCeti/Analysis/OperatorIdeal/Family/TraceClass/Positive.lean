/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# The canonical trace of a positive operator

For a bounded operator `T` on a Hilbert space `E` over `𝕜 = ℝ` or `ℂ`, the **positive trace** is
the extended sum of its diagonal entries along a Hilbert basis `(bᵢ)`,

`Tr T = ∑ᵢ ⟪bᵢ, T bᵢ⟫ ∈ [0, ∞]`.

For a positive operator every diagonal entry is a nonnegative real number, so the sum makes sense
in `ℝ≥0∞` with no summability hypothesis, and it does not depend on the basis: writing
`T = S† S`, the sum is the Hilbert–Schmidt energy `∑ᵢ ‖S bᵢ‖²` of `S`, which is basis
independent. The positive trace is additive, positively homogeneous, monotone and faithful on
positive operators, and tracial: `Tr (A† A) = Tr (A A†)` for every bounded operator
`A : E → F` between Hilbert spaces.

The positive trace detects the trace class. A positive operator is trace class exactly when its
positive trace is finite, and then the positive trace is both the trace norm `‖T‖₁` and the trace
`Tr T`. Applied to the modulus `|T| = √(T† T)` this gives the classical characterization: a
bounded operator `T : E → F` is trace class exactly when `Tr |T| < ∞`, and `Tr |T| = ‖T‖₁`.
Behind it is the identity `‖A† A‖₁ = ‖A‖_HS²` between the trace norm of a Gram operator and the
Hilbert–Schmidt energy, `ContinuousLinearMap.nuclearENorm_adjoint_comp_self`.

On a positive operator that is not trace class the positive trace is `∞`, while
`ContinuousLinearMap.trace` takes its junk value `0`; this is what makes the positive trace the
right functional for positive operators of infinite trace, such as the identity of an
infinite-dimensional space.

The same identity computes the Hilbert–Schmidt energy of the positive square root
`C^{1/2} = cfc Real.sqrt C` of a positive operator `C`: since `C = (C^{1/2})† C^{1/2}`
(`ContinuousLinearMap.IsPositive.adjoint_comp_cfc_sqrt`), the energy
`∑ᵢ ‖C^{1/2} bᵢ‖²` is the trace norm `‖C‖₁`. So `C^{1/2}` is Hilbert–Schmidt exactly when `C`
is trace class, and in that case `C^{1/2}` is compact. For the covariance operator of a Gaussian
measure on a Hilbert space this makes `C^{1/2}` a Hilbert–Schmidt operator whose energy is the
trace of the covariance.

## Main definitions

* `ContinuousLinearMap.positiveTrace`: the positive trace `∑ᵢ ⟪bᵢ, T bᵢ⟫` in `ℝ≥0∞`, computed in a
  Hilbert basis chosen once and for all.

## Main results

* `ContinuousLinearMap.IsPositive.positiveTrace_eq_tsum`: for a positive operator, the positive
  trace may be computed in any Hilbert basis.
* `ContinuousLinearMap.positiveTrace_adjoint_comp_self`: `Tr (A† A)` is the Hilbert–Schmidt energy
  of `A`.
* `ContinuousLinearMap.positiveTrace_adjoint_comp_self_eq_positiveTrace_self_comp_adjoint`:
  `Tr (A† A) = Tr (A A†)`.
* `ContinuousLinearMap.IsPositive.positiveTrace_add`, `ContinuousLinearMap.positiveTrace_smul`,
  `ContinuousLinearMap.positiveTrace_mono`, `ContinuousLinearMap.positiveTrace_monotone` and
  `ContinuousLinearMap.IsPositive.positiveTrace_eq_zero_iff`: additivity, positive homogeneity,
  monotonicity and faithfulness.
* `ContinuousLinearMap.IsPositive.positiveTrace_eq_nuclearENorm` and
  `ContinuousLinearMap.IsPositive.mem_traceClass_iff_positiveTrace_ne_top`: a positive operator is
  trace class exactly when its positive trace is finite, and the positive trace is its trace norm.
* `ContinuousLinearMap.lowerSemicontinuousOn_positiveTrace`: the positive trace is lower
  semicontinuous on the cone of positive operators.
* `ContinuousLinearMap.IsPositive.nuclearENorm_eq_tsum_inner`: the trace norm of a positive operator
  is the sum of its diagonal entries in any Hilbert basis.
* `ContinuousLinearMap.IsPositive.trace_eq_toReal_positiveTrace`: on a positive operator the trace
  is the real value of the positive trace.
* `ContinuousLinearMap.positiveTrace_modulus` and
  `ContinuousLinearMap.mem_traceClass_iff_positiveTrace_modulus_ne_top`: `Tr |T| = ‖T‖₁`, so that
  `T` is trace class exactly when `Tr |T| < ∞`.
* `ContinuousLinearMap.IsPositive.hilbertSchmidtEnergy_cfc_sqrt`: `‖C^{1/2}‖_HS² = ‖C‖₁` for a
  positive operator `C`.
* `ContinuousLinearMap.IsPositive.hilbertSchmidtEnergy_cfc_sqrt_ne_top_iff`: `C^{1/2}` is
  Hilbert–Schmidt exactly when `C` is trace class.
* `ContinuousLinearMap.IsPositive.isCompactOperator_cfc_sqrt`: the square root of a positive
  trace-class operator is compact.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, Section VI.6.
* B. Simon, *Trace Ideals and Their Applications*, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Chapter 2.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics 63,
  Springer, 2015, the remark after Theorem 2.49, p. 27.
-/

public section

open scoped InnerProductSpace ENNReal NNReal ComplexOrder
open RCLike TauCeti.OperatorIdealFamily

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {ι : Type*}

/-- The **positive trace** `Tr T = ∑ᵢ ⟪bᵢ, T bᵢ⟫` of a bounded operator `T`, summed in `ℝ≥0∞`
along a Hilbert basis `(bᵢ)` of `E` chosen once and for all. Each term is the real part of the
diagonal entry, truncated at `0`.

It is meant for positive operators, whose diagonal entries are nonnegative real numbers: then it
does not depend on the basis (`ContinuousLinearMap.IsPositive.positiveTrace_eq_tsum`), and it is
finite exactly on the trace class
(`ContinuousLinearMap.IsPositive.mem_traceClass_iff_positiveTrace_ne_top`). -/
noncomputable def positiveTrace (T : E →L[𝕜] E) : ℝ≥0∞ :=
  ∑' x : (exists_hilbertBasis 𝕜 E).choose, ENNReal.ofReal (re ⟪(x : E), T x⟫_𝕜)

/-- The positive trace is the truncated diagonal sum along some Hilbert basis. Every statement
about the positive trace goes through this basis. -/
private theorem exists_hilbertBasis_positiveTrace_eq :
    ∃ (κ : Type v) (b : HilbertBasis κ 𝕜 E),
      ∀ S : E →L[𝕜] E, S.positiveTrace = ∑' i, ENNReal.ofReal (re ⟪b i, S (b i)⟫_𝕜) := by
  obtain ⟨b, hb⟩ := (exists_hilbertBasis 𝕜 E).choose_spec
  exact ⟨_, b, fun S ↦ by simp only [positiveTrace, hb]⟩

/-! ### Gram operators and basis independence -/

/-- The **positive trace of a Gram operator** `A† A` is the Hilbert–Schmidt energy of `A`,
computed in any Hilbert basis of the source. -/
theorem positiveTrace_adjoint_comp_self (A : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (adjoint A ∘L A).positiveTrace = A.hilbertSchmidtEnergy b := by
  obtain ⟨κ, b₀, hb₀⟩ := exists_hilbertBasis_positiveTrace_eq (𝕜 := 𝕜) (E := E)
  simp only [hb₀, ofReal_re_inner_adjoint_comp_self_apply, ← hilbertSchmidtEnergy_def,
    hilbertSchmidtEnergy_indep A b₀ b]

/-- **The trace property of the positive trace**: `Tr (A† A) = Tr (A A†)` for every bounded
operator `A : E → F` between Hilbert spaces. No finiteness is assumed; both sides are the
squared Hilbert–Schmidt norm of `A`. -/
theorem positiveTrace_adjoint_comp_self_eq_positiveTrace_self_comp_adjoint (A : E →L[𝕜] F) :
    (adjoint A ∘L A).positiveTrace = (A ∘L adjoint A).positiveTrace := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  have h := positiveTrace_adjoint_comp_self (adjoint A) c
  rw [adjoint_adjoint] at h
  rw [positiveTrace_adjoint_comp_self A b, h, hilbertSchmidtEnergy_adjoint A b c]

/-- **Basis independence of the positive trace.** For a positive operator `T`, the truncated
diagonal sum `∑ᵢ ⟪bᵢ, T bᵢ⟫` is the same along every Hilbert basis `(bᵢ)`, and each term is the
diagonal entry itself, a nonnegative real number. -/
theorem IsPositive.positiveTrace_eq_tsum {T : E →L[𝕜] E} (hT : T.IsPositive)
    (b : HilbertBasis ι 𝕜 E) :
    T.positiveTrace = ∑' i, ENNReal.ofReal (re ⟪b i, T (b i)⟫_𝕜) := by
  obtain ⟨S, rfl⟩ := isPositive_iff_exists_eq_adjoint_comp_self.1 hT
  simp only [positiveTrace_adjoint_comp_self S b, ofReal_re_inner_adjoint_comp_self_apply,
    hilbertSchmidtEnergy_def]

/-! ### Additivity, homogeneity, monotonicity and faithfulness -/

/-- The zero operator has positive trace `0`. -/
@[simp]
theorem positiveTrace_zero : (0 : E →L[𝕜] E).positiveTrace = 0 := by
  simp [positiveTrace]

/-- The positive trace of the identity is the cardinality of a Hilbert basis: the Hilbert
dimension, which is infinite exactly for an infinite-dimensional space. -/
theorem positiveTrace_one (b : HilbertBasis ι 𝕜 E) :
    (1 : E →L[𝕜] E).positiveTrace = ENat.card ι := by
  have h := positiveTrace_adjoint_comp_self (ContinuousLinearMap.id 𝕜 E) b
  rwa [adjoint_id, id_comp, hilbertSchmidtEnergy_id] at h

/-- The positive trace is additive on positive operators. -/
theorem IsPositive.positiveTrace_add {S T : E →L[𝕜] E} (hS : S.IsPositive) (hT : T.IsPositive) :
    (S + T).positiveTrace = S.positiveTrace + T.positiveTrace := by
  obtain ⟨κ, b, hb⟩ := exists_hilbertBasis_positiveTrace_eq (𝕜 := 𝕜) (E := E)
  simp only [hb, add_apply, inner_add_right, map_add,
    ENNReal.ofReal_add (hS.re_inner_nonneg_right _) (hT.re_inner_nonneg_right _),
    tsum_add]

/-- The positive trace is positively homogeneous. No positivity of `T` is needed. -/
@[simp]
theorem positiveTrace_smul (c : ℝ≥0) (T : E →L[𝕜] E) :
    (((c : ℝ) : 𝕜) • T).positiveTrace = c * T.positiveTrace := by
  obtain ⟨κ, b, hb⟩ := exists_hilbertBasis_positiveTrace_eq (𝕜 := 𝕜) (E := E)
  simp only [hb, smul_apply, inner_smul_right, re_ofReal_mul,
    ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.tsum_mul_left]

/-- The positive trace is monotone for the Loewner order: `S ≤ T` gives `Tr S ≤ Tr T`. No
positivity is needed: each truncated diagonal entry is monotone. -/
@[gcongr]
theorem positiveTrace_mono {S T : E →L[𝕜] E} (hST : S ≤ T) :
    S.positiveTrace ≤ T.positiveTrace := by
  obtain ⟨κ, b, hb⟩ := exists_hilbertBasis_positiveTrace_eq (𝕜 := 𝕜) (E := E)
  simp only [hb]
  refine tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal ?_
  have := (le_def.1 hST).re_inner_nonneg_right (b i)
  rwa [sub_apply, inner_sub_right, map_sub, sub_nonneg] at this

/-- The positive trace is a monotone function for the Loewner order. -/
theorem positiveTrace_monotone : Monotone (positiveTrace : (E →L[𝕜] E) → ℝ≥0∞) :=
  fun _ _ ↦ positiveTrace_mono

/-- **Faithfulness.** A positive operator has positive trace `0` only if it is `0`. -/
theorem IsPositive.positiveTrace_eq_zero_iff {T : E →L[𝕜] E} (hT : T.IsPositive) :
    T.positiveTrace = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ positiveTrace_zero⟩
  obtain ⟨S, rfl⟩ := isPositive_iff_exists_eq_adjoint_comp_self.1 hT
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hS := S.enorm_sq_le_hilbertSchmidtEnergy b
  rw [← positiveTrace_adjoint_comp_self S b, h, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero]
    at hS
  simp [show S = 0 by simpa using hS]

/-! ### The trace class -/

/-- **The positive trace is the trace norm** on positive operators: `Tr T = ‖T‖₁` in `ℝ≥0∞`. -/
theorem IsPositive.positiveTrace_eq_nuclearENorm {T : E →L[𝕜] E} (hT : T.IsPositive) :
    T.positiveTrace = T.nuclearENorm := by
  obtain ⟨S, rfl⟩ := isPositive_iff_exists_eq_adjoint_comp_self.1 hT
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [positiveTrace_adjoint_comp_self S b, nuclearENorm_adjoint_comp_self S b]

/-- The positive trace is lower semicontinuous on the cone of positive operators for the norm
topology. -/
theorem lowerSemicontinuousOn_positiveTrace :
    LowerSemicontinuousOn (positiveTrace : (E →L[𝕜] E) → ℝ≥0∞) {T | 0 ≤ T} :=
  fun T hT ↦ (lowerSemicontinuous_nuclearENorm.lowerSemicontinuousWithinAt _ T)
    |>.congr_of_eventuallyEq hT <| eventually_mem_nhdsWithin.mono fun _ hS ↦
      (nonneg_iff_isPositive.1 hS).positiveTrace_eq_nuclearENorm.symm

/-- **The trace norm of a positive operator is the sum of its diagonal entries** in any Hilbert
basis: `‖T‖₁ = ∑ᵢ ⟪T bᵢ, bᵢ⟫` in `ℝ≥0∞`. -/
theorem IsPositive.nuclearENorm_eq_tsum_inner {T : E →L[𝕜] E} (hT : T.IsPositive)
    (b : HilbertBasis ι 𝕜 E) :
    T.nuclearENorm = ∑' i, ENNReal.ofReal (re ⟪T (b i), b i⟫_𝕜) := by
  simp only [← hT.positiveTrace_eq_nuclearENorm, hT.positiveTrace_eq_tsum b,
    inner_re_symm (b _) (T _)]

/-- **A positive operator is trace class exactly when its positive trace is finite.** -/
theorem IsPositive.mem_traceClass_iff_positiveTrace_ne_top {T : E →L[𝕜] E}
    (hT : T.IsPositive) :
    T ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule ↔ T.positiveTrace ≠ ∞ := by
  rw [hT.positiveTrace_eq_nuclearENorm, mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top]

/-- **The trace of a positive operator** is the real value of its positive trace. Outside the
trace class both sides are `0`: the trace by its junk value, the real value of `∞` by
convention. -/
theorem IsPositive.trace_eq_toReal_positiveTrace {T : E →L[𝕜] E} (hT : T.IsPositive) :
    T.trace = (T.positiveTrace.toReal : 𝕜) := by
  by_cases hTc : T ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule
  · obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    have hsum := hasSum_inner_apply_trace b hTc
    -- The diagonal entries are real, so the trace is real ...
    have him : im T.trace = 0 := by
      refine (RCLike.hasSum_im _ hsum).unique ?_
      simp [(RCLike.nonneg_iff.1 (hT.inner_nonneg_right _)).2]
    -- ... and its real part is the sum of the nonnegative real parts.
    have hre := RCLike.hasSum_re _ hsum
    rw [hT.positiveTrace_eq_tsum b, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ hT.re_inner_nonneg_right (b i)) hre.summable, hre.tsum_eq,
      ENNReal.toReal_ofReal (hre.nonneg fun i ↦ hT.re_inner_nonneg_right (b i))]
    exact RCLike.ext (by simp) (by simp [him])
  · rw [trace_of_notMem hTc, not_ne_iff.1 (hT.mem_traceClass_iff_positiveTrace_ne_top.not.1 hTc),
      ENNReal.toReal_top, ofReal_zero]

/-- **The trace norm is the positive trace of the modulus**: `‖T‖₁ = Tr |T|` for every bounded
operator `T : E → F`, where `|T| = √(T† T)`. -/
@[simp]
theorem positiveTrace_modulus (T : E →L[𝕜] F) : T.modulus.positiveTrace = T.nuclearENorm := by
  rw [T.isPositive_modulus.positiveTrace_eq_nuclearENorm, nuclearENorm_def, nuclearENorm_def]
  simp only [singularValue_modulus]

/-- **The trace class is the domain of finite `Tr |T|`.** A bounded operator `T : E → F` is trace
class exactly when the positive trace of its modulus `|T| = √(T† T)` is finite. -/
theorem mem_traceClass_iff_positiveTrace_modulus_ne_top (T : E →L[𝕜] F) :
    T ∈ ((traceClass 𝕜).operatorGauge E F).finiteSubmodule ↔ T.modulus.positiveTrace ≠ ∞ := by
  rw [positiveTrace_modulus, mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top]

/-! ### The square root of a positive operator -/

section Sqrt

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **The Hilbert–Schmidt energy of the square root of a positive operator is its trace norm**:
`‖C^{1/2}‖_HS² = ∑ᵢ ‖C^{1/2} bᵢ‖² = ‖C‖₁` in `ℝ≥0∞`, in every Hilbert basis `(bᵢ)`, with no
finiteness hypothesis. Here `C^{1/2} = cfc Real.sqrt C`. -/
theorem IsPositive.hilbertSchmidtEnergy_cfc_sqrt {C : E →L[𝕜] E} (hC : C.IsPositive)
    (b : HilbertBasis ι 𝕜 E) : (cfc Real.sqrt C).hilbertSchmidtEnergy b = C.nuclearENorm := by
  rw [← nuclearENorm_adjoint_comp_self, hC.adjoint_comp_cfc_sqrt]

/-- **The square root of a positive operator is Hilbert–Schmidt exactly when the operator is
trace class**: `C^{1/2}` has finite Hilbert–Schmidt energy if and only if the singular values of
`C` are summable. -/
theorem IsPositive.hilbertSchmidtEnergy_cfc_sqrt_ne_top_iff {C : E →L[𝕜] E} (hC : C.IsPositive)
    (b : HilbertBasis ι 𝕜 E) :
    (cfc Real.sqrt C).hilbertSchmidtEnergy b ≠ ∞ ↔ Summable C.singularValue := by
  rw [hC.hilbertSchmidtEnergy_cfc_sqrt, nuclearENorm_ne_top_iff_summable]

/-- **The square root of a positive trace-class operator is compact**, being Hilbert–Schmidt. -/
theorem IsPositive.isCompactOperator_cfc_sqrt {C : E →L[𝕜] E} (hC : C.IsPositive)
    (htr : Summable C.singularValue) : IsCompactOperator (cfc Real.sqrt C : E →L[𝕜] E) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    ((hC.hilbertSchmidtEnergy_cfc_sqrt_ne_top_iff b).2 htr)

end Sqrt

end ContinuousLinearMap
