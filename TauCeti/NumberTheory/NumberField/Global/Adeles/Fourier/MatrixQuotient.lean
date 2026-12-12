/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Integral.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Algebra.Group.AddChar.Quotient

/-!
# Fourier coefficients on the additive quotient of adelic matrices

The trace pairing gives characters of the quotient of square adelic matrices by the
rational matrices. Testing a Fourier coefficient at a given rational matrix keeps only
terms indexed by that matrix. In a theta expansion the indices are Gram matrices, so
this computation retains all frames with the specified Gram matrix, not just one frame.

This is the Fourier extraction in `New.Space.Splitting.centreCoeff_integral_eq_tsum` in
[lsernau/grh-lean, `Lib/Weil/Periods/DescentVanishing.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/DescentVanishing.lean
-/

public section

open MeasureTheory Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K n : Type*} [Field K] [NumberField K] [Fintype n]

/-- The character of the additive matrix quotient induced by `M ↦ ψ(tr(T M))`. -/
noncomputable def adeleMatrixQuotientChar (T : Matrix n n K) :
    AddChar (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n) Circle :=
  let L := (traceAddMonoidHom n 𝔸[K]).comp
    (mulLeftLinearMap n 𝔸[K] (T.map (algebraMap K 𝔸[K]))).toAddMonoidHom
  ((adeleAddChar K).compAddMonoidHom L).quotientLift _ fun M hM ↦ by
    obtain ⟨S, rfl⟩ := (mem_principalMatrixSubgroup K).mp hM
    have heq : L (S.map (algebraMap K 𝔸[K])) = algebraMap K 𝔸[K] (trace (T * S)) := by
      simp only [L, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, mulLeftLinearMap_apply,
        traceAddMonoidHom_apply]
      rw [AddMonoidHom.map_trace, Matrix.map_mul]
    rw [AddChar.compAddMonoidHom_apply, heq, adeleAddChar_algebraMap]

/-- At a representative, the quotient character is the standard adelic character of the trace. -/
@[simp] theorem adeleMatrixQuotientChar_mk (T : Matrix n n K) (M : Matrix n n 𝔸[K]) :
    adeleMatrixQuotientChar T (M : Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n) =
      adeleAddChar K (trace (T.map (algebraMap K 𝔸[K]) * M)) := by
  rw [adeleMatrixQuotientChar, AddChar.quotientLift_mk]
  simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, mulLeftLinearMap_apply, traceAddMonoidHom_apply]

/-- The zero matrix labels the trivial character. -/
@[simp] theorem adeleMatrixQuotientChar_zero :
    adeleMatrixQuotientChar (0 : Matrix n n K) = 0 := by
  ext q
  induction q using QuotientAddGroup.induction_on
  simp only [adeleMatrixQuotientChar_mk, Matrix.map_zero _ (map_zero _), zero_mul, trace_zero,
    AddChar.map_zero_eq_one, AddChar.zero_apply]

/-- Adding matrix labels adds their characters, whose values multiply pointwise. -/
@[simp] theorem adeleMatrixQuotientChar_add (T S : Matrix n n K) :
    adeleMatrixQuotientChar (T + S) = adeleMatrixQuotientChar T + adeleMatrixQuotientChar S := by
  ext q
  induction q using QuotientAddGroup.induction_on
  simp only [adeleMatrixQuotientChar_mk, AddChar.add_apply, Matrix.map_add _ (map_add _), add_mul,
    trace_add, AddChar.map_add_eq_mul]

/-- Negating the matrix label inverts the trace character. -/
@[simp] theorem adeleMatrixQuotientChar_neg (T : Matrix n n K) :
    adeleMatrixQuotientChar (-T) = -adeleMatrixQuotientChar T := by
  apply eq_neg_of_add_eq_zero_left
  rw [← adeleMatrixQuotientChar_add, neg_add_cancel, adeleMatrixQuotientChar_zero]

/-- Subtracting matrix labels subtracts their characters, whose values divide pointwise. -/
@[simp] theorem adeleMatrixQuotientChar_sub (T S : Matrix n n K) :
    adeleMatrixQuotientChar (T - S) = adeleMatrixQuotientChar T - adeleMatrixQuotientChar S := by
  simp only [sub_eq_add_neg, adeleMatrixQuotientChar_add, adeleMatrixQuotientChar_neg]

/-- The trace characters of the matrix quotient are continuous. -/
theorem continuous_adeleMatrixQuotientChar (T : Matrix n n K) :
    Continuous (adeleMatrixQuotientChar T) := by
  refine (continuous_coinduced_dom (f := fun M : Matrix n n 𝔸[K] ↦
    (M : Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n))).mpr ?_
  simp only [Function.comp_def, adeleMatrixQuotientChar_mk]
  exact continuous_adeleAddChar.comp (continuous_const.matrix_mul continuous_id).matrix_trace

/-- Distinct rational matrices define distinct characters of the additive matrix quotient. -/
theorem adeleMatrixQuotientChar_injective : Function.Injective
    (adeleMatrixQuotientChar (K := K) (n := n)) := by
  intro T S h
  refine adeleAddChar_trace_map_mul_injective (K := K) (funext fun M ↦ ?_)
  simpa only [adeleMatrixQuotientChar_mk] using DFunLike.congr_fun h
    (M : Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n)

/-- Two trace characters of the matrix quotient are equal exactly when their labels are equal. -/
@[simp] theorem adeleMatrixQuotientChar_inj {T S : Matrix n n K} :
    adeleMatrixQuotientChar T = adeleMatrixQuotientChar S ↔ T = S :=
  adeleMatrixQuotientChar_injective.eq_iff

private theorem adeleMatrixQuotientChar_fiber {ι : Type*} (T : ι → Matrix n n K)
    (B : Matrix n n K) :
    {i | adeleMatrixQuotientChar (T i) = adeleMatrixQuotientChar B} = {i | T i = B} :=
  Set.ext fun _ ↦ adeleMatrixQuotientChar_inj

variable [MeasurableSpace (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n)]
  [BorelSpace (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n)]
  {μ : Measure (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n)}

private theorem aestronglyMeasurable_sub_adeleMatrixQuotientChar (T B : Matrix n n K) :
    AEStronglyMeasurable (fun M ↦ ((adeleMatrixQuotientChar T - adeleMatrixQuotientChar B :
      AddChar (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n n) Circle) M : ℂ)) μ := by
  rw [← adeleMatrixQuotientChar_sub]
  exact (Circle.measurable_coe.comp
    (continuous_adeleMatrixQuotientChar (T - B)).measurable).aestronglyMeasurable

variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

/-- Integration of an absolutely convergent matrix character series against the inverse
trace character of `B` selects exactly the summands with matrix label `B`. -/
theorem integral_inv_mul_tsum_adeleMatrixQuotientChar_mul {ι : Type*}
    (T : ι → Matrix n n K) (B : Matrix n n K) (c : ι → ℂ)
    (hc : Summable fun i ↦ ‖c i‖) :
    ∫ M, (adeleMatrixQuotientChar B M : ℂ)⁻¹ *
      (∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * c i) ∂μ =
      ∑' i : ↑({i | T i = B} : Set ι), c i := by
  have h := (adeleMatrixQuotientChar B).integral_inv_smul_tsum_coe_circle_smul
    (fun i ↦ adeleMatrixQuotientChar (T i)) c
    (fun i ↦ aestronglyMeasurable_sub_adeleMatrixQuotientChar (μ := μ) (T i) B) hc
  rw [adeleMatrixQuotientChar_fiber T B] at h
  simpa only [smul_eq_mul] using h

/-- Fourier extraction after integrating an absolutely integrable expansion. The inner integral
is over an arbitrary measure space `X`; only the trace-character factor depends on the matrix
variable. In a Gram-indexed expansion, the right side sums the integrated terms of the chosen
Gram matrix. -/
theorem integral_inv_mul_integral_tsum_adeleMatrixQuotientChar_mul {ι X : Type*}
    [Countable ι] [MeasurableSpace X] {ν : Measure X}
    (T : ι → Matrix n n K) (B : Matrix n n K) (k : ι → X → ℂ)
    (hk : ∀ i, Integrable (k i) ν) (hs : Summable fun i ↦ ∫ x, ‖k i x‖ ∂ν) :
    ∫ M, (adeleMatrixQuotientChar B M : ℂ)⁻¹ *
      (∫ x, ∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * k i x ∂ν) ∂μ =
      ∑' i : ↑({i | T i = B} : Set ι), ∫ x, k i x ∂ν := by
  have h := (adeleMatrixQuotientChar B).integral_inv_smul_integral_tsum_coe_circle_smul
    (fun i ↦ adeleMatrixQuotientChar (T i)) k
    (fun i ↦ aestronglyMeasurable_sub_adeleMatrixQuotientChar (μ := μ) (T i) B) hk hs
  rw [adeleMatrixQuotientChar_fiber T B] at h
  simpa only [smul_eq_mul] using h

end TauCeti.GlobalNumberFields
