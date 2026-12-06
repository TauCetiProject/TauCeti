/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Fourier.Orthogonality
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient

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

variable (K : Type*) [Field K] [NumberField K]

/-- The diagonal copy of the square matrices over `K` inside the adelic matrices. -/
noncomputable def principalMatrixSubgroup (n : Type*) : AddSubgroup (Matrix n n 𝔸[K]) :=
  ((algebraMap K 𝔸[K]).toAddMonoidHom.mapMatrix).range

/-- The principal matrix subgroup consists of the entrywise images of rational matrices. -/
theorem mem_principalMatrixSubgroup {n : Type*} {M : Matrix n n 𝔸[K]} :
    M ∈ principalMatrixSubgroup K n ↔ ∃ T : Matrix n n K, T.map (algebraMap K 𝔸[K]) = M :=
  (Iff.rfl)

/-- The additive adelic matrix quotient is compact. A compact set of scalar representatives
supplies representatives entry by entry in the matrix quotient. -/
instance compactSpace_quotient_principalMatrixSubgroup (n : Type*) :
    CompactSpace (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n) := by
  obtain ⟨D, hD, hcover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  choose a ha using fun (M : Matrix n n 𝔸[K]) i j ↦ hcover (M i j)
  let q := QuotientAddGroup.mk' (principalMatrixSubgroup K n)
  have hsurj : q '' (D.matrix : Set (Matrix n n 𝔸[K])) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨M, rfl⟩ := QuotientAddGroup.mk'_surjective (principalMatrixSubgroup K n) x
    let T : Matrix n n K := Matrix.of (a M)
    have hqT : q (T.map (algebraMap K 𝔸[K])) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ((mem_principalMatrixSubgroup K).mpr ⟨T, rfl⟩)
    refine ⟨M - T.map (algebraMap K 𝔸[K]), fun i j ↦ ?_, ?_⟩
    · simpa only [T, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply] using ha M i j
    · rw [map_sub, hqT, sub_zero]
  exact ⟨hsurj ▸ hD.matrix.image continuous_quot_mk⟩

variable {K} {n : Type*} [Fintype n]

/-- The character of the additive matrix quotient induced by `M ↦ ψ(tr(T M))`. -/
noncomputable def adeleMatrixQuotientChar (T : Matrix n n K) :
    AddChar (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n) Circle :=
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
    adeleMatrixQuotientChar T (M : Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n) =
      adeleAddChar K (trace (T.map (algebraMap K 𝔸[K]) * M)) := by
  rw [adeleMatrixQuotientChar, AddChar.quotientLift_mk]
  rfl

/-- The trace characters of the matrix quotient are continuous. -/
theorem continuous_adeleMatrixQuotientChar (T : Matrix n n K) :
    Continuous (adeleMatrixQuotientChar T) := by
  refine (continuous_coinduced_dom (f := fun M : Matrix n n 𝔸[K] ↦
    (M : Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n))).mpr ?_
  simp only [Function.comp_def, adeleMatrixQuotientChar_mk]
  exact continuous_adeleAddChar.comp (continuous_const.matrix_mul continuous_id).matrix_trace

/-- Distinct rational matrices define distinct characters of the additive matrix quotient. -/
theorem adeleMatrixQuotientChar_injective : Function.Injective
    (adeleMatrixQuotientChar (K := K) (n := n)) := by
  classical
  intro T S h
  ext i j
  apply AdeleRing.algebraMap_injective (R := 𝓞 K)
  let : Nontrivial 𝔸[K] := (AdeleRing.algebraMap_injective (R := 𝓞 K) (K := K)).nontrivial
  apply AddChar.to_mulShift_inj_of_isPrimitive isPrimitive_adeleAddChar
  apply DFunLike.ext
  intro a
  have ha := DFunLike.congr_fun h
    ((Matrix.single j i a : Matrix n n 𝔸[K]) : Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n)
  simpa only [adeleMatrixQuotientChar_mk, trace_mul_single, Matrix.map_apply,
    AddChar.mulShift_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using ha

/-- Integration of an absolutely convergent matrix character series against the inverse
trace character of `B` selects exactly the summands with matrix label `B`. -/
theorem integral_inv_mul_tsum_adeleMatrixQuotientChar_mul {ι : Type*}
    [MeasurableSpace (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n)]
    [BorelSpace (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n)]
    {μ : Measure (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n)}
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (T : ι → Matrix n n K) (B : Matrix n n K) (c : ι → ℂ)
    (hc : Summable fun i ↦ ‖c i‖) :
    ∫ M, (adeleMatrixQuotientChar B M : ℂ)⁻¹ *
      (∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * c i) ∂μ =
      ∑' i : ↑({i | T i = B} : Set ι), c i := by
  have h : ∀ i, Measurable (adeleMatrixQuotientChar (T i) - adeleMatrixQuotientChar B :
      AddChar (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n) Circle) := fun i ↦ by
    have heq : ⇑(adeleMatrixQuotientChar (T i) - adeleMatrixQuotientChar B) =
        fun x ↦ adeleMatrixQuotientChar (T i) x / adeleMatrixQuotientChar B x :=
      funext (AddChar.sub_apply' _ _)
    rw [heq]
    exact ((continuous_adeleMatrixQuotientChar (T i)).div'
      (continuous_adeleMatrixQuotientChar B)).measurable
  have hset : {i | adeleMatrixQuotientChar (T i) = adeleMatrixQuotientChar B} = {i | T i = B} := by
    ext i
    exact adeleMatrixQuotientChar_injective.eq_iff
  rw [AddChar.integral_inv_mul_tsum_coe_circle_mul _ _ _ h hc, hset]

/-- Fourier extraction after integrating an absolutely integrable expansion. The inner integrals
can be over a different quotient: only the trace-character factor depends on the matrix variable.
In a Gram-indexed expansion, the right side is the sum of the integrated terms of the chosen
Gram matrix. -/
theorem integral_inv_mul_integral_tsum_adeleMatrixQuotientChar_mul {ι X : Type*}
    [Countable ι] [MeasurableSpace X] {ν : Measure X}
    [MeasurableSpace (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n)]
    [BorelSpace (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n)]
    {μ : Measure (Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n)}
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (T : ι → Matrix n n K) (B : Matrix n n K) (k : ι → X → ℂ)
    (hk : ∀ i, Integrable (k i) ν) (hs : Summable fun i ↦ ∫ x, ‖k i x‖ ∂ν) :
    ∫ M, (adeleMatrixQuotientChar B M : ℂ)⁻¹ *
      (∫ x, ∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * k i x ∂ν) ∂μ =
      ∑' i : ↑({i | T i = B} : Set ι), ∫ x, k i x ∂ν := by
  have hintegral (M : Matrix n n 𝔸[K] ⧸ principalMatrixSubgroup K n) :
      (∫ x, ∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * k i x ∂ν) =
        ∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * ∫ x, k i x ∂ν := by
    rw [← integral_tsum_of_summable_integral_norm
      (fun i ↦ (hk i).const_mul (adeleMatrixQuotientChar (T i) M : ℂ)) (by simpa using hs)]
    simp only [integral_const_mul]
  simp_rw [hintegral]
  exact integral_inv_mul_tsum_adeleMatrixQuotientChar_mul T B _
    (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _))

end TauCeti.GlobalNumberFields
