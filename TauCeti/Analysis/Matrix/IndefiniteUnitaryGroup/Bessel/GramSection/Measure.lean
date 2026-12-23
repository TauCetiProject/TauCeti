/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Dual.Frame
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Isometry
public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.MeasureTheory.Measure.FiberMeasure
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Complex
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Fiber
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.Instances.Matrix

/-!
# The Gram section measure

Let `J = splitGram r (middleGram 1)`, let `E` be the Bessel frame, as the matrix of its columns,
and let `U⁰ = TauCeti.besselU0 r (middleGram 1)`, with the measure `μ⁰ = besselU0Volume r κ 1`.
For a measure `μ` on `U(κ)`, `TauCeti.besselGramSectionMeasure k μ` is the law on `U(J)` of
`u ι(h) γ_Z`, where `γ_Z = TauCeti.besselGramSection k Z` is the Gram section on the open cell, for
`Z` in the open cell, `u ∈ U⁰` and `h ∈ U(κ)`, under `dZ du dh` with the density
`2^(-r) π^m g(Z)^(m-1) / (m-1)!`, `m = |κ|`, where `g(Z) = TauCeti.gramDisc 1 Z`.

The main result is that the image of this measure under `g ↦ g E` lies below the fibre measure of
the Gram map `y ↦ yᴴ J y` over the Gram matrix of `E`, for Lebesgue measure on tuples and
`TauCeti.hermitianLebesgue (r + 1)` on Gram matrices. The proof uses the coordinates `(T, Z, u, h)`
on the tuples `y` with `Eᴴ J y = Z`, from
`TauCeti.lintegral_frame_mul_add_mul_eq_lintegral_besselDualFrameOfGram`: at the Gram matrix `T` of
`E`, the tuple with coordinates `(Z, u, h)` is `u ι(h) γ_Z E`, and the density there is the density
above. The criterion `Measurable.isLeFiberMeasure_of_coordinates` then compares the two measures
without computing the fibre measure.

## Main results

* `TauCeti.besselGramSectionMeasure`: the law of `u ι(h) γ_Z`.
* `TauCeti.lintegral_besselGramSectionMeasure`: integration against it.
* `TauCeti.isLeFiberMeasure_besselGramSectionMeasure`: its image under `g ↦ g E` lies below the
  fibre measure of the Gram map over the Gram matrix of `E`.

## References

* Adapted from `New.RealPlace.gramSectionMeasure` and `New.RealPlace.leGramFiber_gramSectionMeasure`
  in `src/New/Spanning/Bessel/MeanValue.lean` of leanprover-community/riemann-hypothesis at
  `bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
  2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the coordinates
  on `U⁰` and on Hermitian matrices are real matrices; here `U⁰` carries the measure of its free
  entries and Gram matrices the measure `TauCeti.hermitianLebesgue (r + 1)`.
-/

public section

open Matrix MeasureTheory Set Fin TauCeti.Matrix
open scoped ENNReal Real Nat

namespace TauCeti

variable {r : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  (Equiv.refl _) (besselFrame (ϱ := r) (κ := κ))
local notation "F" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) id
  (Sum.elim Sum.inl fun i : κ ↦ Sum.inr (Sum.inl (Sum.inl i)))
local notation "gramJ" =>
  IsHermitian.gram (isHermitian_splitGram_middleGram_one (R := ℂ) (ϱ := r) (κ := κ))
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "ℚ₀" => besselU0 r (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ
local notation "ℙ" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ ×
  besselU0 r (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ

/-- The integral over the tuples `J E Z + F p`, for all `Z` and `p`, is the integral over all
tuples. -/
private theorem measurePreserving_frame_mul_add_mul :
    MeasurePreserving fun p : M × Matrix (Fin r ⊕ κ) (Fin (r + 1)) ℂ ↦
      (J).submatrix id besselFrame * p.1 + F * p.2 := by
  have h : (J).submatrix id besselFrame = J * besselFrameMatrix := by
    rw [besselFrameMatrix_eq_submatrix, Matrix.mul_submatrix_one]
    rfl
  rw [h]
  refine measurePreserving_mul_add_mul conjTranspose_mul_self_splitGram_mul_besselFrameMatrix
    conjTranspose_mul_self_submatrix_one_besselComplement
    conjTranspose_splitGram_mul_besselFrameMatrix_mul_besselComplement ?_
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  lia

/-- The congruence `T' = Z⁻¹ᴴ T Z⁻¹` of `T` by `Z⁻¹`. -/
private noncomputable def congrGram (T : selfAdjoint.submodule ℝ M) (Z : M) : M :=
  Z⁻¹ᴴ * (T : M) * Z⁻¹

/-- The Gram matrix of the Bessel frame is `diag(0, …, 0, -1)`. -/
private theorem coe_gram_besselFrame :
    ((gramJ E : selfAdjoint.submodule ℝ M) : M) = single (last r) (last r) (-1) := by
  rw [IsHermitian.coe_gram, besselFrame_selfGram]

/-- The congruence by `Z⁻¹` of the Gram matrix of the Bessel frame is `-āᵀ a`, for the last row
`a` of `Z⁻¹`. -/
private theorem congrGram_gram_besselFrame (Z : M) :
    congrGram (gramJ E) Z = -vecMulVec (star (Z⁻¹ (last r))) (Z⁻¹ (last r)) := by
  rw [congrGram, coe_gram_besselFrame, conjTranspose_mul_single_mul]
  ext i j
  simp [vecMulVec_apply]

/-- At the Gram matrix of the Bessel frame, `1 + T'_{rr} = 1 - ‖(Z⁻¹)_{rr}‖²`. -/
private theorem one_add_re_congrGram_gram_besselFrame (Z : M) :
    1 + (congrGram (gramJ E) Z (last r) (last r)).re = 1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2 := by
  rw [congrGram_gram_besselFrame]
  simp [vecMulVec_apply, Complex.conj_mul', ← Complex.ofReal_pow, sub_eq_add_neg]

/-- On the open cell, `1 - ‖(Z⁻¹)_{rr}‖² > 0`. -/
private theorem one_sub_norm_inv_last_sq_pos {Z : M} (hZ : Z ∈ besselOpenCell ℂ r) :
    0 < 1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2 :=
  sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (mem_besselOpenCell_iff.1 hZ).2 two_ne_zero)

/-- The frame `γ_Z E` is the dual frame of the congruence by `Z⁻¹` of the Gram matrix of `E`,
multiplied by `Z`. -/
private theorem besselDualFrameOfGram_mul_eq_besselGramFrame (k : κ) (Z : M) :
    besselDualFrameOfGram k (congrGram (gramJ E) Z)
      (√(1 + (congrGram (gramJ E) Z (last r) (last r)).re) : ℂ) * Z = besselGramFrame k Z := by
  rw [one_add_re_congrGram_gram_besselFrame, congrGram_gram_besselFrame, besselGramFrame_def,
    besselNormalizedFrame_def]

variable (κ) in
omit [DecidableEq κ] in
/-- The density of the coordinates `(T, Z, u, h)` on the frames. -/
private noncomputable def coordDensity (T : selfAdjoint.submodule ℝ M)
    (Z : M) : ℝ≥0∞ :=
  ‖Z.det‖ₑ ^ (2 * (Fintype.card κ - 1)) * (2 ^ r)⁻¹ *
    {t : ℝ | 0 < t}.indicator (fun t ↦ ENNReal.ofReal
      (π ^ Fintype.card κ * t ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!))
      (1 + (congrGram T Z (last r) (last r)).re)

/-- On the open cell the density at the Gram matrix of the frame is a power of `g(Z)`. -/
private theorem coordDensity_gram_besselFrame {Z : M}
    (hZ : Z ∈ besselOpenCell ℂ r) :
    coordDensity κ (gramJ E) Z =
      ENNReal.ofReal (π ^ Fintype.card κ * gramDisc 1 Z ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)! / 2 ^ r) := by
  have hdet : Z.det ≠ 0 := ((isUnit_iff_isUnit_det Z).1 (mem_besselOpenCell_iff.1 hZ).1).ne_zero
  have hpos := one_sub_norm_inv_last_sq_pos hZ
  have hreal : π ^ Fintype.card κ * gramDisc 1 Z ^ (Fintype.card κ - 1) /
      (Fintype.card κ - 1)! / 2 ^ r = ‖Z.det‖ ^ (2 * (Fintype.card κ - 1)) * (2 ^ r)⁻¹ *
        (π ^ Fintype.card κ * (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) := by
    rw [gramDisc_eq_norm_det_sq_mul Z 1 hdet, one_pow, one_mul, mul_pow, ← pow_mul]
    ring
  rw [coordDensity, one_add_re_congrGram_gram_besselFrame, indicator_of_mem (by exact hpos), hreal,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp [ENNReal.ofReal_pow, ofReal_norm, ENNReal.ofReal_inv_of_pos]

/-- The tuple `u h y(T') Z`, where `T' = Z⁻¹ᴴ T Z⁻¹`; it has the Gram matrix `T` when `Z` is
invertible and `1 + T'_{rr} > 0` (`gram_coordTuple`). -/
private noncomputable def coordTuple (k : κ) (T : selfAdjoint.submodule ℝ M)
    (p : ℙ) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  mat(p.2.1.val * splitInclusion r 1 p.2.2) *
    besselDualFrameOfGram k (congrGram T p.1)
      (√(1 + (congrGram T p.1 (last r) (last r)).re) : ℂ) * p.1

/-- The tuple `coordTuple k T (Z, u, h)` has the Gram matrix `T` where the density is nonzero. -/
private theorem gram_coordTuple (k : κ) {T : selfAdjoint.submodule ℝ M}
    {p : ℙ} (hp : IsUnit p.1)
    (h : coordDensity κ T p.1 ≠ 0) : gramJ (coordTuple k T p) = T := by
  have hpos : 0 < 1 + (congrGram T p.1 (last r) (last r)).re :=
    mem_of_indicator_ne_zero (right_ne_zero_of_mul h)
  have hT : (congrGram T p.1).IsHermitian :=
    isHermitian_conjTranspose_mul_mul _ (selfAdjoint.mem_iff.1 T.property)
  have hinv : p.1⁻¹ * p.1 = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hp)
  rw [coordTuple, Matrix.mul_assoc, isHermitian_splitGram_middleGram_one.gram_mul
    (mem_unitaryGroupOf_iff.1 (Subtype.property _))]
  refine Subtype.ext ?_
  calc
    _ = p.1ᴴ * congrGram T p.1 * p.1 := by
      have h := besselDualFrameOfGram_gram_sqrt k hT hpos.le
      rw [IsHermitian.coe_gram, conjTranspose_mul]
      set D := besselDualFrameOfGram k (congrGram T p.1)
        (√(1 + (congrGram T p.1 (last r) (last r)).re) : ℂ)
      calc
        _ = p.1ᴴ * (Dᴴ * J * D) * p.1 := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h]
    _ = (p.1⁻¹ * p.1)ᴴ * (T : M) * (p.1⁻¹ * p.1) := by
      simp only [congrGram, conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by simp [hinv]

/-- At the Gram matrix of the frame, the tuple with the coordinates `(Z, u, h)` is `u h γ_Z E`. -/
private theorem coordTuple_gram_besselFrame (k : κ)
    {p : ℙ}
    (hp : p.1 ∈ besselOpenCell ℂ r) :
    coordTuple k (gramJ E) p =
      mat(p.2.1.val * splitInclusion r 1 p.2.2 * besselGramSection k p.1) * E := by
  rw [coordTuple, Matrix.mul_assoc, besselDualFrameOfGram_mul_eq_besselGramFrame,
    Subgroup.coe_mul _ _ (besselGramSection k p.1),
    Units.val_mul, coe_besselGramSection k hp, Matrix.mul_assoc,
    besselGramSectionMatrix_mul_frame k hp]

private theorem continuous_coordTuple (k : κ)
    (p : ℙ) :
    Continuous fun T : selfAdjoint.submodule ℝ M ↦ coordTuple k T p := by
  simp only [coordTuple, congrGram]
  fun_prop

/-- The density is continuous in `T` at the Gram matrix of the frame. -/
private theorem continuousAt_coordDensity {Z : M}
    (hZ : Z ∈ besselOpenCell ℂ r) :
    ContinuousAt (fun T ↦ coordDensity κ T Z) (gramJ E) := by
  have hc : Continuous fun T : selfAdjoint.submodule ℝ M ↦
      1 + (congrGram T Z (last r) (last r)).re := by
    simp only [congrGram]
    fun_prop
  have hpos : 0 < 1 + (congrGram (gramJ E) Z (last r) (last r)).re := by
    rw [one_add_re_congrGram_gram_besselFrame]
    exact one_sub_norm_inv_last_sq_pos hZ
  have h : ContinuousAt (fun T : selfAdjoint.submodule ℝ M ↦ {t : ℝ | 0 < t}.indicator (fun t ↦
      ENNReal.ofReal (π ^ Fintype.card κ * t ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!))
        (1 + (congrGram T Z (last r) (last r)).re)) (gramJ E) := by
    refine ContinuousAt.congr (f := fun T ↦ ENNReal.ofReal (π ^ Fintype.card κ *
      (1 + (congrGram T Z (last r) (last r)).re) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!)) (ENNReal.continuous_ofReal.comp
          ((continuous_const.mul (hc.pow _)).div_const _)).continuousAt ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with T hT
    rw [indicator_of_mem (by exact hT)]
  exact ENNReal.Tendsto.const_mul h (.inr (by finiteness))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
private theorem measurable_congrGram :
    Measurable fun q : selfAdjoint.submodule ℝ M × M ↦ congrGram q.1 q.2 := by
  have h : Measurable fun q : selfAdjoint.submodule ℝ M × M ↦ ((q.1 : M), q.2⁻¹) :=
    (measurable_subtypeVal.comp measurable_fst).prodMk (measurable_matrix_inv.comp measurable_snd)
  have h' : Measurable fun q : M × M ↦ q.2ᴴ * q.1 * q.2 := Continuous.measurable (by fun_prop)
  exact h'.comp (g := fun q : M × M ↦ q.2ᴴ * q.1 * q.2)
    (f := fun q : selfAdjoint.submodule ℝ M × M ↦ ((q.1 : M), q.2⁻¹)) h

omit [DecidableEq κ] in
private theorem measurable_coordDensity :
    Measurable fun q : selfAdjoint.submodule ℝ M × M ↦ coordDensity κ q.1 q.2 := by
  have hc : Measurable fun q : selfAdjoint.submodule ℝ M × M ↦
      1 + (congrGram q.1 q.2 (last r) (last r)).re :=
    (Continuous.measurable (f := fun A : M ↦ 1 + (A (last r) (last r)).re) (by fun_prop)).comp
      measurable_congrGram
  have hd : Measurable fun q : selfAdjoint.submodule ℝ M × M ↦ q.2.det :=
    Continuous.measurable (by fun_prop)
  exact ((hd.eNorm.pow_const _).mul_const _).mul
    ((Measurable.indicator (by fun_prop) measurableSet_Ioi).comp hc)

variable [MeasurableSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
private theorem measurable_coordTuple (k : κ) :
    Measurable fun q : selfAdjoint.submodule ℝ M ×
      ℙ ↦
        coordTuple k q.1 q.2 := by
  have hc : Continuous fun q : (M × M) × ℚ₀ ↦
        mat(q.2.1.val * splitInclusion r 1 q.2.2) * besselDualFrameOfGram k q.1.1
          (√(1 + (q.1.1 (last r) (last r)).re) : ℂ) * q.1.2 := by
    fun_prop
  have hg : Measurable fun q : selfAdjoint.submodule ℝ M ×
      ℙ ↦
        ((congrGram q.1 q.2.1, q.2.1), q.2.2) :=
    ((measurable_congrGram.comp (f := fun q : selfAdjoint.submodule ℝ M ×
      ℙ ↦ (q.1, q.2.1))
        (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)
  exact hc.measurable.comp (g := fun q : (M × M) × ℚ₀ ↦
      mat(q.2.1.val * splitInclusion r 1 q.2.2) * besselDualFrameOfGram k q.1.1
        (√(1 + (q.1.1 (last r) (last r)).re) : ℂ) * q.1.2)
    (f := fun q : selfAdjoint.submodule ℝ M × ℙ ↦ ((congrGram q.1 q.2.1, q.2.1), q.2.2)) hg

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
private theorem measurable_coordDensity_mul_coordTuple (k : κ)
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    Measurable fun q : selfAdjoint.submodule ℝ M × ℙ ↦
      coordDensity κ q.1 q.2.1 * K (coordTuple k q.1 q.2) :=
  (measurable_coordDensity.comp (f := fun q : selfAdjoint.submodule ℝ M × ℙ ↦ (q.1, q.2.1))
    (by fun_prop)).mul (hK.comp (measurable_coordTuple k))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For invertible `Z`, `(T, u, h)` are coordinates on the tuples `J E Z + F p`. -/
private theorem lintegral_coordDensity_mul_coordTuple_eq (k : κ) (μ : Measure (unitaryGroup κ ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) {Z : M}
    (hZ : Z.det ≠ 0) :
    ∫⁻ T, ∫⁻ q, coordDensity κ T Z * K (coordTuple k T (Z, q)) ∂(besselU0Volume r κ 1).prod μ
        ∂hermitianLebesgue (r + 1) =
      ∫⁻ p : Matrix (Fin r ⊕ κ) (Fin (r + 1)) ℂ, K ((J).submatrix id besselFrame * Z + F * p) := by
  have hT (T : selfAdjoint.submodule ℝ M) : Measurable fun q : ℚ₀ ↦ K (coordTuple k T (Z, q)) :=
    (hK.comp (measurable_coordTuple k)).comp (f := fun q : ℚ₀ ↦ (T, (Z, q))) (by fun_prop)
  have hS : MeasurableSet {T : selfAdjoint.submodule ℝ M |
      0 < 1 + ((Z⁻¹ᴴ * (T : M) * Z⁻¹) (last r) (last r)).re} :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  rw [lintegral_frame_mul_add_mul_eq_lintegral_besselDualFrameOfGram k μ hZ hK, ← mul_assoc,
    ← lintegral_const_mul' _ _ (by finiteness), ← lintegral_indicator hS]
  refine lintegral_congr fun T ↦ ?_
  rw [lintegral_const_mul _ (hT T), lintegral_prod _ (hT T).aemeasurable]
  simp only [coordDensity, coordTuple, congrGram, indicator_apply, mem_ofPred_eq]
  split_ifs
  · simp only [_root_.mul_assoc]
  · simp only [mul_zero, zero_mul]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The coordinates `(T, Z, u, h)`, with `Z` in the open cell, cover a part of all tuples. -/
private theorem lintegral_coordDensity_mul_coordTuple_le (k : κ) (μ : Measure (unitaryGroup κ ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {K : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ T, ∫⁻ p, coordDensity κ T p.1 * K (coordTuple k T p)
        ∂(volume.restrict (besselOpenCell ℂ r)).prod ((besselU0Volume r κ 1).prod μ)
          ∂hermitianLebesgue (r + 1) ≤ ∫⁻ y, K y := by
  have hI := measurable_coordDensity_mul_coordTuple k hK
  have hT (T : selfAdjoint.submodule ℝ M) : Measurable fun p : ℙ ↦
      coordDensity κ T p.1 * K (coordTuple k T p) :=
    hI.comp (f := fun p : ℙ ↦ (T, p)) (by fun_prop)
  have hJ : Measurable fun q : selfAdjoint.submodule ℝ M × M ↦
      ∫⁻ x, coordDensity κ q.1 q.2 * K (coordTuple k q.1 (q.2, x)) ∂(besselU0Volume r κ 1).prod μ :=
    (hI.comp (f := fun q : (selfAdjoint.submodule ℝ M × M) × ℚ₀ ↦ (q.1.1, (q.1.2, q.2)))
      (by fun_prop)).lintegral_prod_right'
  calc
    _ = ∫⁻ T, (∫⁻ Z in besselOpenCell ℂ r, (∫⁻ q, coordDensity κ T Z * K (coordTuple k T (Z, q))
          ∂(besselU0Volume r κ 1).prod μ)) ∂hermitianLebesgue (r + 1) :=
      lintegral_congr fun T ↦ lintegral_prod _ (hT T).aemeasurable
    _ = ∫⁻ Z in besselOpenCell ℂ r, ∫⁻ p : Matrix (Fin r ⊕ κ) (Fin (r + 1)) ℂ,
          K ((J).submatrix id besselFrame * Z + F * p) := by
      rw [lintegral_lintegral_swap hJ.aemeasurable]
      exact setLIntegral_congr_fun isOpen_besselOpenCell.measurableSet fun Z hZ ↦
        lintegral_coordDensity_mul_coordTuple_eq k μ hK
          ((isUnit_iff_isUnit_det Z).1 (mem_besselOpenCell_iff.1 hZ).1).ne_zero
    _ ≤ ∫⁻ Z : M, ∫⁻ p : Matrix (Fin r ⊕ κ) (Fin (r + 1)) ℂ,
          K ((J).submatrix id besselFrame * Z + F * p) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, K y := by
      have h := measurePreserving_frame_mul_add_mul (r := r) (κ := κ)
      rw [← h.lintegral_comp hK, Measure.volume_eq_prod]
      exact (lintegral_prod _ (hK.comp h.measurable).aemeasurable).symm

variable [MeasurableSpace (unitaryGroupOf (splitGram r (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram r (middleGram (κ := κ) (1 : ℂ))))]

/-- The law of `u ι(h) γ_Z`, for `Z` in the open cell, `u ∈ U⁰` and `h ∈ U(κ)`, under `dZ du dh`
with the density `2^(-r) π^m g(Z)^(m-1) / (m-1)!`, `m = |κ|`, where `dh` is the measure `μ`. -/
noncomputable def besselGramSectionMeasure (k : κ) (μ : Measure (unitaryGroup κ ℂ)) :
    Measure (unitaryGroupOf J) :=
  (((volume.restrict (besselOpenCell ℂ r)).prod ((besselU0Volume r κ 1).prod μ)).withDensity
      fun p ↦ ENNReal.ofReal (π ^ Fintype.card κ * gramDisc 1 p.1 ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)! / 2 ^ r)).map
    fun p ↦ p.2.1.val * splitInclusion r 1 p.2.2 * besselGramSection k p.1

omit [BorelSpace (unitaryGroupOf (splitGram r (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (besselU0 r (middleGram (κ := κ) (1 : ℂ)))] [BorelSpace (unitaryGroup κ ℂ)] in
/-- The defining formula of `TauCeti.besselGramSectionMeasure`. -/
theorem besselGramSectionMeasure_def (k : κ) (μ : Measure (unitaryGroup κ ℂ)) :
    besselGramSectionMeasure k μ =
      (((volume.restrict (besselOpenCell ℂ r)).prod ((besselU0Volume r κ 1).prod μ)).withDensity
          fun p ↦ ENNReal.ofReal (π ^ Fintype.card κ * gramDisc 1 p.1 ^ (Fintype.card κ - 1) /
            (Fintype.card κ - 1)! / 2 ^ r)).map
        fun p ↦ p.2.1.val * splitInclusion r 1 p.2.2 * besselGramSection k p.1 :=
  (rfl)

instance (k : κ) (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ] :
    SFinite (besselGramSectionMeasure (r := r) k μ) := by
  rw [besselGramSectionMeasure_def]
  infer_instance

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Integration against `TauCeti.besselGramSectionMeasure`: the integral over `Z` in the open cell,
with the density `2^(-r) π^m g(Z)^(m-1) / (m-1)!`, of the integral over `(u, h)` of
`f(u ι(h) γ_Z)`. -/
theorem lintegral_besselGramSectionMeasure (k : κ) (μ : Measure (unitaryGroup κ ℂ)) [SFinite μ]
    {f : unitaryGroupOf J → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂besselGramSectionMeasure k μ =
      ∫⁻ Z in besselOpenCell ℂ r, ENNReal.ofReal (π ^ Fintype.card κ *
        gramDisc 1 Z ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)! / 2 ^ r) *
        ∫⁻ q : ℚ₀, f (q.1.val * splitInclusion r 1 q.2 * besselGramSection k Z)
          ∂(besselU0Volume r κ 1).prod μ := by
  have hsec : Measurable fun p : M × ℚ₀ ↦
      p.2.1.val * splitInclusion r 1 p.2.2 * besselGramSection k p.1 :=
    (Continuous.measurable (by fun_prop)).mul ((measurable_besselGramSection k).comp measurable_fst)
  have hdens : Measurable fun p : M × ℚ₀ ↦ ENNReal.ofReal (π ^ Fintype.card κ *
      gramDisc 1 p.1 ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)! / 2 ^ r) :=
    (Continuous.measurable (by simp only [gramDisc_def]; fun_prop)).ennreal_ofReal
  have hcomp : Measurable fun p : M × ℚ₀ ↦
      f (p.2.1.val * splitInclusion r 1 p.2.2 * besselGramSection k p.1) := hf.comp hsec
  rw [besselGramSectionMeasure_def, lintegral_map hf hsec,
    lintegral_withDensity_eq_lintegral_mul _ hdens hcomp,
    lintegral_prod _ (hdens.mul hcomp).aemeasurable]
  refine lintegral_congr fun Z ↦ ?_
  simp only [Pi.mul_apply]
  exact lintegral_const_mul _ (hcomp.comp measurable_prodMk_left)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The image of `besselGramSectionMeasure` under `g ↦ g E`, in the coordinates `(Z, u, h)`. -/
private theorem map_besselGramSectionMeasure (k : κ)
    (μ : Measure (unitaryGroup κ ℂ)) :
    (besselGramSectionMeasure k μ).map (fun g ↦ mat(g) * E) =
      (((volume.restrict (besselOpenCell ℂ r)).prod ((besselU0Volume r κ 1).prod μ)).withDensity
        fun p ↦ coordDensity κ (gramJ E) p.1).map (coordTuple k (gramJ E)) := by
  have h_cell : ∀ᵐ p ∂(volume.restrict (besselOpenCell ℂ r)).prod ((besselU0Volume r κ 1).prod μ),
      p.1 ∈ besselOpenCell ℂ r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem isOpen_besselOpenCell.measurableSet)
  have h_section : Measurable fun p : ℙ ↦
      p.2.1.val * splitInclusion r 1 p.2.2 * besselGramSection k p.1 :=
    (Continuous.measurable (by fun_prop)).mul ((measurable_besselGramSection k).comp measurable_fst)
  rw [besselGramSectionMeasure, Measure.map_map (Continuous.measurable (by fun_prop)) h_section,
    withDensity_congr_ae (h_cell.mono fun p hp ↦ (coordDensity_gram_besselFrame hp).symm)]
  exact Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le
    (h_cell.mono fun p hp ↦ (coordTuple_gram_besselFrame k hp).symm))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- **The Gram section measure is below the fibre of the Gram map at the Bessel frame.** For a
right invariant probability measure `μ` on `U(κ)`, the image of `besselGramSectionMeasure k μ`
under `g ↦ g E` lies below the fibre measure of the Gram map `y ↦ yᴴ J y`, for Lebesgue measure on
tuples and `TauCeti.hermitianLebesgue (r + 1)` on Gram matrices, over the Gram matrix of `E`. -/
theorem isLeFiberMeasure_besselGramSectionMeasure (k : κ)
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    IsLeFiberMeasure volume (hermitianLebesgue (r + 1)) gramJ (gramJ E)
      ((besselGramSectionMeasure k μ).map fun g ↦ mat(g) * E) := by
  have h_cell : ∀ᵐ p ∂(volume.restrict (besselOpenCell ℂ r)).prod ((besselU0Volume r κ 1).prod μ),
      p.1 ∈ besselOpenCell ℂ r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem isOpen_besselOpenCell.measurableSet)
  have hψ (T : selfAdjoint.submodule ℝ M) : Measurable (coordTuple (κ := κ) k T) :=
    (measurable_coordTuple k).comp (f := fun p : ℙ ↦ (T, p)) measurable_prodMk_left
  have hw (T : selfAdjoint.submodule ℝ M) : Measurable fun p : ℙ ↦ coordDensity κ T p.1 :=
    measurable_coordDensity.comp (f := fun p : ℙ ↦ (T, p.1)) (by fun_prop)
  rw [map_besselGramSectionMeasure k μ]
  refine isHermitian_splitGram_middleGram_one.measurable_gram.isLeFiberMeasure_of_coordinates
    (ψ := coordTuple k) (w := fun T p ↦ coordDensity κ T p.1) (Measure.finiteAt_nhds _ _) hψ hw
    Filter.univ_mem (fun T _ ↦ h_cell.mono fun p hp h ↦
      gram_coordTuple k (mem_besselOpenCell_iff.1 hp).1 h)
    (h_cell.mono fun p hp ↦ ⟨(continuous_coordTuple k p).continuousAt,
      (continuousAt_coordDensity hp).lowerSemicontinuousAt⟩) fun K hK ↦ ?_
  rw [Measure.restrict_univ]
  exact lintegral_coordDensity_mul_coordTuple_le k μ hK

end TauCeti
