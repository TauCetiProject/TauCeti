/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Integral.AddChar
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Analysis.Fourier.CompactAbelian

/-!
# Fourier coefficients on the additive quotient of adelic matrices

The trace pairing gives characters of the quotient of adelic `m × n` matrices by the
rational matrices, with rational `n × m` matrices as labels. Testing a Fourier coefficient
at a given label keeps only terms indexed by that label. In a theta expansion the labels
are square Gram matrices, so this retains all frames with the specified Gram matrix.

For adelic matrices written by their archimedean and finite components,
`eq_zero_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_zero` is
Fourier uniqueness: a continuous function, invariant under the rational matrices, all of whose
Fourier coefficients `mean over x of ψ(tr(R x)) F(x)` vanish, is zero. Its corollary
`eq_smul_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_smul` says that two
such functions whose Fourier coefficients are proportional, with a common factor `c`, satisfy
`F₁ = c • F₂`.

This is the Fourier extraction in `New.Space.Splitting.centreCoeff_integral_eq_tsum` in
[lsernau/grh-lean, `Lib/Weil/Periods/DescentVanishing.lean` at `72fead1`][short-proof].
Fourier uniqueness is `eq_zero_of_quotMean_mul_eq_zero` in
`src/Lib/General/Analysis/FourierTransforms.lean` of leanprover-community/riemann-hypothesis at
revision `bc0e48a9c6` (Apache 2.0), which descends from grh-lean.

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

/-! ### Fourier uniqueness for adelic matrices by components

Here an adelic `m × n` matrix is written by its archimedean and finite components, and the
rational matrices sit in these pairs diagonally (`principalMatrixProdSubgroup`). -/

section Prod

open MeasureTheory.Measure

/-- The pairing `x ↦ (tr(R x_∞), tr(R x_f))` of a rational `n × m` matrix `R` with an adelic
`m × n` matrix given by its components. -/
noncomputable def matrixProdTracePairing (R : Matrix n m K) :
    Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] →+ 𝔸[K] :=
  AddMonoidHom.mk' (fun x ↦ ((R.map (algebraMap K _) * x.1).trace,
    (R.map (algebraMap K _) * x.2).trace)) fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, trace_add]
      refine Prod.ext ?_ ?_ <;> simp only [AdeleRing.fst_add, AdeleRing.snd_add]

@[simp]
theorem matrixProdTracePairing_apply (R : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    matrixProdTracePairing R x =
      ((R.map (algebraMap K _) * x.1).trace, (R.map (algebraMap K _) * x.2).trace) :=
  (rfl)

/-- The pairing with a fixed rational matrix is continuous. -/
@[fun_prop]
theorem continuous_matrixProdTracePairing (R : Matrix n m K) :
    Continuous (matrixProdTracePairing R) :=
  (((continuous_const.matrix_mul continuous_fst).matrix_trace).prodMk
    (continuous_const.matrix_mul continuous_snd).matrix_trace).congr
    fun x ↦ (matrixProdTracePairing_apply R x).symm

/-- The pairing is odd in the rational matrix. -/
theorem matrixProdTracePairing_neg (R : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    matrixProdTracePairing (-R) x = -matrixProdTracePairing R x := by
  rw [matrixProdTracePairing_apply, matrixProdTracePairing_apply,
    Matrix.map_neg _ (map_neg _), Matrix.map_neg _ (map_neg _), Matrix.neg_mul, Matrix.neg_mul,
    trace_neg, trace_neg, Prod.neg_mk]

theorem matrixProdTracePairing_map_algebraMap (R : Matrix n m K) (q : Matrix m n K) :
    matrixProdTracePairing R (q.map (algebraMap K _), q.map (algebraMap K _)) =
      algebraMap K 𝔸[K] (R * q).trace := by
  refine Prod.ext ?_ ?_ <;>
    simp [trace, Matrix.mul_apply, AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def]

/-- The rational matrices are the adelic matrices on which every trace pairing with a rational
matrix is trivial under `ψ`. -/
theorem mem_principalMatrixProdSubgroup_iff_forall_adeleAddChar_eq_one
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    x ∈ principalMatrixProdSubgroup K m n ↔
      ∀ R : Matrix n m K, adeleAddChar K (matrixProdTracePairing R x) = 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [mem_principalMatrixProdSubgroup]
    rintro ⟨q, rfl⟩ R
    exact (congrArg _ (matrixProdTracePairing_map_algebraMap R q)).trans
      (adeleAddChar_algebraMap _)
  -- read `x` as a matrix over `𝔸[K]` and use self-duality of `M_{m×n}(K)` there
  let X : Matrix m n 𝔸[K] := Matrix.of fun i j ↦ (x.1 i j, x.2 i j)
  have hpair (R : Matrix n m K) :
      (R.map (algebraMap K 𝔸[K]) * X).trace = matrixProdTracePairing R x := by
    refine Prod.ext ?_ ?_ <;>
      simp [X, trace, Matrix.mul_apply, AdeleRing.algebraMap_fst_def,
        AdeleRing.algebraMap_snd_def]
  have hX := (forall_adeleAddChar_trace_map_mul_eq_one_iff X).mp fun R ↦ by rw [hpair, h R]
  choose q hq using hX
  refine (mem_principalMatrixProdSubgroup K).mpr
    ⟨Matrix.of q, Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)⟩
  · simpa [AdeleRing.algebraMap_fst_def, X] using congrArg Prod.fst (hq i j)
  · simpa [AdeleRing.algebraMap_snd_def, X] using congrArg Prod.snd (hq i j)

/-- Translating by a rational matrix does not change `ψ(tr(R x))`. -/
theorem adeleAddChar_matrixProdTracePairing_add_of_mem (R : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K])
    {h : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]}
    (hh : h ∈ principalMatrixProdSubgroup K m n) :
    adeleAddChar K (matrixProdTracePairing R (x + h)) =
      adeleAddChar K (matrixProdTracePairing R x) := by
  rw [map_add, AddChar.map_add_eq_mul,
    (mem_principalMatrixProdSubgroup_iff_forall_adeleAddChar_eq_one h).mp hh R, mul_one]

/-- `x ↦ ψ(tr(R x))`, as a complex-valued function, is continuous. -/
@[fun_prop]
theorem continuous_coe_adeleAddChar_matrixProdTracePairing (R : Matrix n m K) :
    Continuous fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) :=
  continuous_subtypeVal.comp (continuous_adeleAddChar.comp (continuous_matrixProdTracePairing R))

/-- `x ↦ ψ(tr(R x)) • F(x)` is invariant under the rational matrices when `F` is. -/
theorem adeleAddChar_matrixProdTracePairing_smul_add_of_mem {E : Type*} [AddCommGroup E]
    [Module ℂ E] (R : Matrix n m K) {F : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] → E}
    (hper : ∀ x, ∀ h ∈ principalMatrixProdSubgroup K m n, F (x + h) = F x) :
    ∀ x, ∀ h ∈ principalMatrixProdSubgroup K m n,
      (adeleAddChar K (matrixProdTracePairing R (x + h)) : ℂ) • F (x + h) =
        (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F x := fun x _ hh ↦ by
  rw [hper x _ hh, adeleAddChar_matrixProdTracePairing_add_of_mem R x hh]

variable (K m n) in
/-- The trace characters of the quotient of adelic matrices by the rational matrices, labelled
by the rational matrices of the transposed shape. -/
noncomputable def adeleMatrixProdQuotientChar :
    AddChar (Matrix n m K)
      (AddChar ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
        principalMatrixProdSubgroup K m n) Circle) where
  toFun R := ((adeleAddChar K).compAddMonoidHom (matrixProdTracePairing R)).quotientLift _
    fun x hx ↦ by
      rw [AddChar.compAddMonoidHom_apply]
      exact (mem_principalMatrixProdSubgroup_iff_forall_adeleAddChar_eq_one x).mp hx R
  map_zero_eq_one' := by
    refine DFunLike.ext _ _ fun q ↦ ?_
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    rw [AddChar.quotientLift_mk, AddChar.compAddMonoidHom_apply, one_apply]
    simp only [matrixProdTracePairing_apply, Matrix.map_zero _ (map_zero _), Matrix.zero_mul,
      trace_zero, ← Prod.zero_eq_mk, AddChar.map_zero_eq_one]
  map_add_eq_mul' R S := by
    refine DFunLike.ext _ _ fun q ↦ ?_
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    rw [mul_apply, AddChar.quotientLift_mk, AddChar.quotientLift_mk, AddChar.quotientLift_mk]
    simp only [AddChar.compAddMonoidHom_apply,
      matrixProdTracePairing_apply, Matrix.map_add _ (map_add _), Matrix.add_mul, trace_add,
      ← AddChar.map_add_eq_mul]
    refine congrArg (adeleAddChar K) (Prod.ext ?_ ?_) <;>
      simp only [AdeleRing.fst_add, AdeleRing.snd_add]

@[simp]
theorem adeleMatrixProdQuotientChar_mk (R : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    adeleMatrixProdQuotientChar K m n R x = adeleAddChar K (matrixProdTracePairing R x) := by
  simp [adeleMatrixProdQuotientChar, AddChar.quotientLift_mk]

/-- The trace characters of the quotient of adelic matrices by the rational matrices are
continuous. -/
theorem continuous_adeleMatrixProdQuotientChar (R : Matrix n m K) :
    Continuous (adeleMatrixProdQuotientChar K m n R) := by
  refine QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp ?_
  simp only [Function.comp_def, adeleMatrixProdQuotientChar_mk]
  exact continuous_adeleAddChar.comp (continuous_matrixProdTracePairing R)

/-- **Fourier uniqueness on the quotient of adelic matrices by rational matrices.** A continuous
function `F` of adelic `m × n` matrices, invariant under the rational matrices, all of whose
Fourier coefficients `mean over x of ψ(tr(R x)) F(x)`, for `R ∈ M_{n×m}(K)`, vanish, is zero. -/
theorem eq_zero_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ principalMatrixProdSubgroup K m n, F (x + h) = F x)
    (hmean : ∀ R : Matrix n m K, (principalMatrixProdSubgroup K m n).quotientMean
      (fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F x) = 0) :
    F = 0 := by
  set H := principalMatrixProdSubgroup K m n
  let : MeasurableSpace (_ ⧸ H) := borel _
  have : BorelSpace (_ ⧸ H) := ⟨rfl⟩
  have hsep (q : _ ⧸ H) (hq : ∀ R, adeleMatrixProdQuotientChar K m n R q = 1) : q = 0 := by
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    refine (QuotientAddGroup.eq_zero_iff x).mpr
      ((mem_principalMatrixProdSubgroup_iff_forall_adeleAddChar_eq_one x).mpr fun R ↦ ?_)
    have h := hq R
    rwa [adeleMatrixProdQuotientChar_mk] at h
  have hzero : QuotientAddGroup.liftPeriodic H F hper = 0 :=
    AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero (adeleMatrixProdQuotientChar K m n)
      (addHaarMeasure ⊤) continuous_adeleMatrixProdQuotientChar hsep
      (QuotientAddGroup.continuous_liftPeriodic hF hper) fun R _ ↦ by
      rw [← hmean R, AddSubgroup.quotientMean_eq_integral_lift H (addHaarMeasure ⊤)]
      · congr with q
        induction q using QuotientAddGroup.induction_on with | H x => ?_
        rw [adeleMatrixProdQuotientChar_mk, QuotientAddGroup.liftPeriodic_mk,
          QuotientAddGroup.liftPeriodic_mk]
      · exact adeleAddChar_matrixProdTracePairing_smul_add_of_mem R hper
  funext x
  simpa using congrFun hzero (x : _ ⧸ H)

/-- **Fourier coefficients determine a function up to a scalar.** Let `F₁` and `F₂` be continuous
functions of adelic `m × n` matrices, invariant under the rational matrices. If each Fourier
coefficient `mean over x of ψ(tr(R x)) F₁(x)`, for `R ∈ M_{n×m}(K)`, is `c` times the
corresponding coefficient of `F₂`, then `F₁ = c • F₂`. -/
theorem eq_smul_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F₁ F₂ : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] → E}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hper₁ : ∀ x, ∀ h ∈ principalMatrixProdSubgroup K m n, F₁ (x + h) = F₁ x)
    (hper₂ : ∀ x, ∀ h ∈ principalMatrixProdSubgroup K m n, F₂ (x + h) = F₂ x) {c : ℂ}
    (hmean : ∀ R : Matrix n m K, (principalMatrixProdSubgroup K m n).quotientMean
      (fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F₁ x) =
        c • (principalMatrixProdSubgroup K m n).quotientMean
          (fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F₂ x)) :
    F₁ = c • F₂ := by
  refine sub_eq_zero.mp
    (eq_zero_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_zero
      (hF₁.sub (hF₂.const_smul c)) (fun x h hh ↦ by simp [hper₁ x h hh, hper₂ x h hh]) fun R ↦ ?_)
  have hsplit : (fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • (F₁ - c • F₂) x) =
      (fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F₁ x) -
        c • fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F₂ x := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_sub, smul_comm c]
  rw [hsplit, AddSubgroup.quotientMean_sub_of_continuous _
      (F₁ := fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F₁ x)
      (F₂ := c • fun x ↦ (adeleAddChar K (matrixProdTracePairing R x) : ℂ) • F₂ x)
      (adeleAddChar_matrixProdTracePairing_smul_add_of_mem R hper₁)
      (fun x h hh ↦ congrArg (c • ·) (adeleAddChar_matrixProdTracePairing_smul_add_of_mem R hper₂
        x h hh))
      ((continuous_coe_adeleAddChar_matrixProdTracePairing R).smul hF₁)
      (((continuous_coe_adeleAddChar_matrixProdTracePairing R).smul hF₂).const_smul c),
    AddSubgroup.quotientMean_smul, hmean R, sub_self]

end Prod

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

end TauCeti.GlobalNumberFields
