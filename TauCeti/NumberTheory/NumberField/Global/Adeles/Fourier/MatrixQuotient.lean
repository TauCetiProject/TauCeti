/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.MeasureTheory.Integral.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Algebra.Group.AddChar.Quotient

/-!
# Fourier coefficients on the additive quotient of adelic matrices

The trace pairing gives characters of the quotient of adelic `m × n` matrices by the
rational matrices, with rational `n × m` matrices as labels. Testing a Fourier coefficient
at a given label keeps only terms indexed by that label. In a theta expansion the labels
are square Gram matrices, so this retains all frames with the specified Gram matrix.

`TauCeti.GlobalNumberFields.quotientMean_inv_mul_tsum_adeleAddChar_trace_mul` is the same
extraction for the mean (`AddSubgroup.quotientMean`) over adelic matrices written by their
archimedean and finite components, the form in which Fourier coefficients along the centre of a
unipotent radical are defined (`TauCeti.IsotropicSplitting.centerCoeff`).

This is the Fourier extraction in `New.Space.Splitting.centreCoeff_integral_eq_tsum` in
[lsernau/grh-lean, `Lib/Weil/Periods/DescentVanishing.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/DescentVanishing.lean
-/

public section

open MeasureTheory Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K m n : Type*} [Field K] [NumberField K] [Fintype m] [Fintype n]

/-- The character of the additive matrix quotient induced by `M ↦ ψ(tr(T M))`, where `T`
has the opposite shape to `M`. -/
noncomputable def adeleMatrixQuotientChar (T : Matrix n m K) :
    AddChar (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n) Circle :=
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
@[simp] theorem adeleMatrixQuotientChar_mk (T : Matrix n m K) (M : Matrix m n 𝔸[K]) :
    adeleMatrixQuotientChar T (M : Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n) =
      adeleAddChar K (trace (T.map (algebraMap K 𝔸[K]) * M)) := by
  rw [adeleMatrixQuotientChar, AddChar.quotientLift_mk]
  simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, mulLeftLinearMap_apply, traceAddMonoidHom_apply]

/-- The zero matrix labels the trivial character. -/
@[simp] theorem adeleMatrixQuotientChar_zero :
    adeleMatrixQuotientChar (0 : Matrix n m K) = 0 := by
  ext q
  induction q using QuotientAddGroup.induction_on
  simp only [adeleMatrixQuotientChar_mk, Matrix.map_zero _ (map_zero _), Matrix.zero_mul,
    trace_zero, AddChar.map_zero_eq_one, AddChar.zero_apply]

/-- Adding matrix labels adds their characters, whose values multiply pointwise. -/
@[simp] theorem adeleMatrixQuotientChar_add (T S : Matrix n m K) :
    adeleMatrixQuotientChar (T + S) = adeleMatrixQuotientChar T + adeleMatrixQuotientChar S := by
  ext q
  induction q using QuotientAddGroup.induction_on
  simp only [adeleMatrixQuotientChar_mk, AddChar.add_apply, Matrix.map_add _ (map_add _),
    Matrix.add_mul, trace_add, AddChar.map_add_eq_mul]

/-- Negating the matrix label inverts the trace character. -/
@[simp] theorem adeleMatrixQuotientChar_neg (T : Matrix n m K) :
    adeleMatrixQuotientChar (-T) = -adeleMatrixQuotientChar T := by
  apply eq_neg_of_add_eq_zero_left
  rw [← adeleMatrixQuotientChar_add, neg_add_cancel, adeleMatrixQuotientChar_zero]

/-- Subtracting matrix labels subtracts their characters, whose values divide pointwise. -/
@[simp] theorem adeleMatrixQuotientChar_sub (T S : Matrix n m K) :
    adeleMatrixQuotientChar (T - S) = adeleMatrixQuotientChar T - adeleMatrixQuotientChar S := by
  simp only [sub_eq_add_neg, adeleMatrixQuotientChar_add, adeleMatrixQuotientChar_neg]

/-- The trace characters of the matrix quotient are continuous. -/
theorem continuous_adeleMatrixQuotientChar (T : Matrix n m K) :
    Continuous (adeleMatrixQuotientChar T) := by
  refine (continuous_coinduced_dom (f := fun M : Matrix m n 𝔸[K] ↦
    (M : Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n))).mpr ?_
  simp only [Function.comp_def, adeleMatrixQuotientChar_mk]
  exact continuous_adeleAddChar.comp (continuous_const.matrix_mul continuous_id).matrix_trace

/-- Distinct rational matrices define distinct characters of the additive matrix quotient. -/
theorem adeleMatrixQuotientChar_injective : Function.Injective
    (adeleMatrixQuotientChar (K := K) (m := m) (n := n)) := by
  intro T S h
  refine adeleAddChar_trace_map_mul_injective (K := K) (funext fun M ↦ ?_)
  simpa only [adeleMatrixQuotientChar_mk] using DFunLike.congr_fun h
    (M : Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)

/-- Two trace characters of the matrix quotient are equal exactly when their labels are equal. -/
@[simp] theorem adeleMatrixQuotientChar_inj {T S : Matrix n m K} :
    adeleMatrixQuotientChar T = adeleMatrixQuotientChar S ↔ T = S :=
  adeleMatrixQuotientChar_injective.eq_iff

private theorem adeleMatrixQuotientChar_fiber {ι : Type*} (T : ι → Matrix n m K)
    (B : Matrix n m K) :
    {i | adeleMatrixQuotientChar (T i) = adeleMatrixQuotientChar B} = {i | T i = B} :=
  Set.ext fun _ ↦ adeleMatrixQuotientChar_inj

variable [MeasurableSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)]
  [BorelSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)]
  {μ : Measure (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)}

private theorem aestronglyMeasurable_sub_adeleMatrixQuotientChar (T B : Matrix n m K) :
    AEStronglyMeasurable (fun M ↦ ((adeleMatrixQuotientChar T - adeleMatrixQuotientChar B :
      AddChar (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n) Circle) M : ℂ)) μ := by
  rw [← adeleMatrixQuotientChar_sub]
  exact (Circle.measurable_coe.comp
    (continuous_adeleMatrixQuotientChar (T - B)).measurable).aestronglyMeasurable

variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

/-- Integration of an absolutely convergent matrix character series against the inverse
trace character of `B` selects exactly the summands with matrix label `B`. -/
theorem integral_inv_mul_tsum_adeleMatrixQuotientChar_mul {ι : Type*}
    (T : ι → Matrix n m K) (B : Matrix n m K) (c : ι → ℂ)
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
    (T : ι → Matrix n m K) (B : Matrix n m K) (k : ι → X → ℂ)
    (hk : ∀ i, Integrable (k i) ν) (hs : Summable fun i ↦ ∫ x, ‖k i x‖ ∂ν) :
    ∫ M, (adeleMatrixQuotientChar B M : ℂ)⁻¹ *
      (∫ x, ∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * k i x ∂ν) ∂μ =
      ∑' i : ↑({i | T i = B} : Set ι), ∫ x, k i x ∂ν := by
  have h := (adeleMatrixQuotientChar B).integral_inv_smul_integral_tsum_coe_circle_smul
    (fun i ↦ adeleMatrixQuotientChar (T i)) k
    (fun i ↦ aestronglyMeasurable_sub_adeleMatrixQuotientChar (μ := μ) (T i) B) hk hs
  rw [adeleMatrixQuotientChar_fiber T B] at h
  simpa only [smul_eq_mul] using h

omit [MeasurableSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)]
  [BorelSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)] in
/-- The trace pairing of a rational `n × m` matrix `L` with an adelic `m × n` matrix `x` has
archimedean and finite components `tr(L x_∞)` and `tr(L x_f)`. -/
theorem trace_map_mul_eq_prodEquiv (L : Matrix n m K) (x : Matrix m n 𝔸[K]) :
    (L.map (algebraMap K 𝔸[K]) * x).trace =
      ((L.map (algebraMap K _) * (Matrix.prodEquiv m n (InfiniteAdeleRing K) 𝔸ᶠ[K] x).1).trace,
        (L.map (algebraMap K _) * (Matrix.prodEquiv m n (InfiniteAdeleRing K) 𝔸ᶠ[K] x).2).trace) :=
  Prod.ext (by simp [Matrix.trace, Matrix.mul_apply, AdeleRing.fst_sum, AdeleRing.fst_mul,
      AdeleRing.algebraMap_fst_def])
    (by simp [Matrix.trace, Matrix.mul_apply, AdeleRing.snd_sum, AdeleRing.snd_mul,
      AdeleRing.algebraMap_snd_def])

omit [MeasurableSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)]
  [BorelSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)] in
/-- **Fourier extraction on the quotient of adelic matrices given by their components.** Let the
adelic `m × n` matrices `M` be written by their archimedean and finite components `M_∞`, `M_f`,
and let `ψ(tr(T M)) = ψ((tr(T M_∞), tr(T M_f)))` for a rational `n × m` matrix `T`. For an
absolutely summable family `c` and rational labels `T i`, the mean over `M` modulo the rational
matrices of `ψ(tr(B M))⁻¹ ∑ᵢ ψ(tr(Tᵢ M)) cᵢ` is the sum of the `cᵢ` with `Tᵢ = B`. -/
theorem quotientMean_inv_mul_tsum_adeleAddChar_trace_mul {ι : Type*} (T : ι → Matrix n m K)
    (B : Matrix n m K) (c : ι → ℂ) (hc : Summable fun i ↦ ‖c i‖) :
    (principalMatrixProdSubgroup K m n).quotientMean (fun M ↦
      (adeleAddChar K ((B.map (algebraMap K _) * M.1).trace,
        (B.map (algebraMap K _) * M.2).trace) : ℂ)⁻¹ *
        ∑' i, (adeleAddChar K (((T i).map (algebraMap K _) * M.1).trace,
          ((T i).map (algebraMap K _) * M.2).trace) : ℂ) * c i) =
      ∑' i : ↑({i | T i = B} : Set ι), c i := by
  let pair (L : Matrix n m K) (M : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) : 𝔸[K] :=
    ((L.map (algebraMap K _) * M.1).trace, (L.map (algebraMap K _) * M.2).trace)
  -- The characters of the quotient, through the quotient of the matrices over `𝔸`.
  have hsymm (M : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
      (Matrix.prodAddEquiv m n _ _).symm.toAddMonoidHom M = (Matrix.prodEquiv m n _ _).symm M := by
    rw [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, ← Matrix.toEquiv_prodAddEquiv,
      AddEquiv.coe_toEquiv_symm]
  let e : (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K m n →+ Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n :=
    QuotientAddGroup.map _ _ (Matrix.prodAddEquiv m n _ _).symm.toAddMonoidHom fun M hM ↦ by
      obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup K).mp hM
      refine (mem_principalMatrixSubgroup K).mpr ⟨q, ?_⟩
      rw [hsymm, ← prodEquiv_map_algebraMap, Equiv.symm_apply_apply]
  let χ (L : Matrix n m K) := (adeleMatrixQuotientChar L).compAddMonoidHom e
  have hχ (L : Matrix n m K) (M : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
      χ L M = adeleAddChar K (pair L M) := by
    rw [AddChar.compAddMonoidHom_apply, QuotientAddGroup.map_mk, adeleMatrixQuotientChar_mk,
      trace_map_mul_eq_prodEquiv, hsymm, Equiv.apply_symm_apply]
  have h_cont (L : Matrix n m K) : Continuous (χ L) := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp ?_
    simp only [Function.comp_def, hχ, pair]
    fun_prop
  -- `χ L` is trivial exactly when `L = 0`, since `e` is onto.
  have hS (i : ι) : χ (T i - B) = 1 ↔ i ∈ ({i | T i = B} : Set ι) := by
    rw [Set.mem_ofPred_eq, ← sub_eq_zero (a := T i)]
    refine ⟨fun h1 ↦ adeleAddChar_trace_map_mul_injective (funext fun x ↦ ?_), fun h0 ↦ ?_⟩
    · simpa [hχ, pair, trace_map_mul_eq_prodEquiv] using DFunLike.congr_fun h1
        (Matrix.prodAddEquiv m n _ _ x :
          (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸ principalMatrixProdSubgroup K m n)
    · refine DFunLike.ext _ _ fun q ↦ ?_
      induction q using QuotientAddGroup.induction_on with | H M => ?_
      simp only [hχ, h0, pair, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, trace_zero,
        one_apply]
      exact AddChar.map_zero_eq_one _
  rw [AddSubgroup.quotientMean_def]
  let : MeasurableSpace ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
    principalMatrixProdSubgroup K m n) := borel _
  have : BorelSpace ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
    principalMatrixProdSubgroup K m n) := ⟨rfl⟩
  rw [AddChar.tsum_eq_integral_tsum_smul (Measure.addHaarMeasure ⊤)
    (fun i ↦ (Circle.measurable_coe.comp (h_cont _).measurable).aestronglyMeasurable) hc hS]
  -- At a coset `q`, the integrand is the series of the characters `χ (T i - B)` at `q`.
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [← tsum_mul_left, smul_eq_mul]
  refine tsum_congr fun i ↦ ?_
  rw [← mul_assoc, ← Circle.coe_inv, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul, show χ (T i - B) q = χ (T i - B) (q.out : _) by
      rw [QuotientAddGroup.out_eq'], hχ]
  congr 3
  refine Prod.ext ?_ ?_ <;>
    simp only [pair, Matrix.map_sub _ (map_sub _), Matrix.sub_mul, trace_sub, AdeleRing.fst_sub,
      AdeleRing.snd_sub, neg_add_eq_sub]

end TauCeti.GlobalNumberFields
