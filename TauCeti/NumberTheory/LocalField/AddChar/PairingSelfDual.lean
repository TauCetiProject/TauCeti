/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.LocalField.AddChar.CoordinateSpace
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The self-dual measure of a pairing over a nonarchimedean local field

Let `F` be a nonarchimedean local field with an additive character `ψ`, and let `B` be a bilinear
form on a finite-dimensional `F`-vector space `W` with its module topology. In the coordinates of a
basis `b` of `W`, take the product of the scalar self-dual measures `ψ.selfDualMeasure` and scale
it by `|det G_b|^(1/2)`, where `G_b` is the Gram matrix of `B` in `b` and `|·|` is the normalized
absolute value of `F`. The result does not depend on `b`
(`AddChar.pairingSelfDualMeasure_eq_smul_map`); it is the **self-dual measure**
`AddChar.pairingSelfDualMeasure ψ B` of `(W, B)`.

For nondegenerate `B` with `B`-dual basis `c` of `b`, `B x y = ∑ᵢ xᵢ yᵢ` with `xᵢ` the coordinates
of `x` in `c` and `yᵢ` those of `y` in `b` (`LinearMap.BilinForm.apply_eq_sum_equivFun_dualBasis`).
So the transform `f̂ (y) = ∫ ψ (-B x y) f x dx` for the self-dual measure, read in the coordinates
of `b`, is `|det G_b|^(-1/2)` times the dot-product transform on `F^ι` of `f` read in the
coordinates of `c` (`AddChar.fourierIntegral_pairingSelfDualMeasure_equivFun_symm`). With this
constant, for a continuous nontrivial character `ψ : F → Circle`, the transforms for `B` and for
`B.flip` are inverse to each other up to `x ↦ -x` on locally constant compactly supported
functions (`AddChar.fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure`). For the dot
product on `F^ι` the self-dual measure is the product of the scalar ones
(`AddChar.pairingSelfDualMeasure_dotProductBilin`).

## Main definitions

* `AddChar.pairingSelfDualMeasure`: the self-dual measure of a bilinear form for `ψ`.

## Main results

* `AddChar.pairingSelfDualMeasure_eq_smul_map`: in the coordinates of any basis `b`, the self-dual
  measure is `|det G_b|^(1/2)` times the product of the scalar self-dual measures.
* `AddChar.isAddHaarMeasure_pairingSelfDualMeasure`: for nondegenerate `B` it is a Haar measure.
* `AddChar.fourierIntegral_pairingSelfDualMeasure_equivFun_symm`: the transform in the
  coordinates of a basis and its dual basis.
* `AddChar.fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure`: Fourier inversion for a
  continuous nontrivial `ψ : F → Circle`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open MeasureTheory Measure Module TauCeti Matrix
open scoped ENNReal NNReal

namespace LinearMap.BilinForm

variable {F W ι : Type*} [Field F] [AddCommGroup W] [Module F W] [Fintype ι] [DecidableEq ι]

/-- **A nondegenerate form in coordinates**: for a basis `b` and its `B`-dual basis `c`,
`B x y = ∑ᵢ xᵢ yᵢ`, where `xᵢ` are the coordinates of `x` in `c` and `yᵢ` those of `y` in `b`. -/
theorem apply_eq_sum_equivFun_dualBasis {B : LinearMap.BilinForm F W} (hB : B.Nondegenerate)
    (b : Basis ι F W) (x y : W) :
    B x y = ∑ i, (B.dualBasis hB b).equivFun x i * b.equivFun y i := by
  conv_lhs => rw [← (B.dualBasis hB b).sum_equivFun x]
  simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ← repr_apply_eq_apply_dualBasis hB, Basis.equivFun_apply]

/-- **The Gram determinant of the dual basis** is the inverse of that of the basis. -/
theorem det_toMatrix_dualBasis {B : LinearMap.BilinForm F W} (hB : B.Nondegenerate)
    (b : Basis ι F W) :
    (toMatrix (B.dualBasis hB b) B).det = (toMatrix b B).det⁻¹ := by
  set c := B.dualBasis hB b
  have h1 : (b.toMatrix c)ᵀ * toMatrix b B = 1 := by
    have h := LinearMap.toMatrix₂_mul_basis_toMatrix b b c b B
    rw [Basis.toMatrix_self, Matrix.mul_one] at h
    -- On bilinear forms `toMatrix b` is `toMatrix₂ b b`.
    rw [toMatrix, h]
    ext i j
    simp [LinearMap.toMatrix₂_apply, c, apply_dualBasis_left, Matrix.one_apply, eq_comm]
  have hG : toMatrix c B = b.toMatrix c := by
    rw [← toMatrix_mul_basis_toMatrix b, h1, Matrix.one_mul]
  have hdet := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  rw [hG, eq_inv_of_mul_eq_one_left hdet]

end LinearMap.BilinForm

namespace AddChar

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  {W : Type*} [AddCommGroup W] [Module F W] [TopologicalSpace W] [IsModuleTopology F W]
  [MeasurableSpace W] [BorelSpace W] {M : Type*} [Monoid M] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (ψ : AddChar F M) in
/-- **The self-dual measure of a bilinear form** `B` on a finite-dimensional vector space `W` over
a nonarchimedean local field, for the character `ψ`: `|det G|^(1/2)` times the product of the
scalar self-dual measures `ψ.selfDualMeasure` in the coordinates of a basis, where `G` is the Gram
matrix of `B` in that basis. It does not depend on the basis
(`pairingSelfDualMeasure_eq_smul_map`), and for nondegenerate `B` and a continuous nontrivial
character `ψ : F → Circle` the transforms for `B` and `B.flip` are inverse up to `x ↦ -x`
(`fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure`). -/
def pairingSelfDualMeasure [FiniteDimensional F W] (B : LinearMap.BilinForm F W) : Measure W :=
  (NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix (finBasis F W)).det) : ℝ≥0∞) •
    (Measure.pi fun _ ↦ ψ.selfDualMeasure).map (finBasis F W).equivFun.symm

omit [DecidableEq ι] in
/-- The product of the scalar self-dual measures in the coordinates of a basis is an additive Haar
measure. -/
instance isAddHaarMeasure_map_equivFun_symm (ψ : AddChar F M) (b : Basis ι F W) :
    ((Measure.pi fun _ ↦ ψ.selfDualMeasure).map b.equivFun.symm).IsAddHaarMeasure :=
  have := IsModuleTopology.isTopologicalAddGroup F W
  AddEquiv.isAddHaarMeasure_map _ b.equivFun.symm.toAddEquiv
    (TauCeti.ModuleTopology.continuous_equivFun_symm _)
    (TauCeti.ModuleTopology.continuous_equivFun _)

omit [DecidableEq ι] in
/-- Reindexing a basis does not change the product of the scalar self-dual measures in its
coordinates. -/
theorem map_equivFun_symm_reindex {ι' : Type*} [Fintype ι'] (ψ : AddChar F M)
    (b : Basis ι F W) (e : ι ≃ ι') :
    (Measure.pi fun _ ↦ ψ.selfDualMeasure).map (b.reindex e).equivFun.symm =
      (Measure.pi fun _ ↦ ψ.selfDualMeasure).map b.equivFun.symm := by
  have he : ⇑(b.reindex e).equivFun.symm =
      b.equivFun.symm ∘ MeasurableEquiv.piCongrLeft (fun _ : ι ↦ F) e.symm := by
    funext t
    simp only [Function.comp_apply, Basis.equivFun_symm_apply, Basis.reindex_apply]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [he, ← map_map (TauCeti.ModuleTopology.continuous_equivFun_symm b).measurable
    (MeasurableEquiv.measurable _),
    (measurePreserving_piCongrLeft (fun _ : ι ↦ ψ.selfDualMeasure) e.symm).map_eq]

variable [FiniteDimensional F W]

/-- **The self-dual measure in coordinates**: for every basis `b` of `W`, the self-dual measure of
`B` is `|det G_b|^(1/2)` times the product of the scalar self-dual measures in the coordinates of
`b`, where `G_b` is the Gram matrix of `B` in `b`. -/
theorem pairingSelfDualMeasure_eq_smul_map (ψ : AddChar F M) (B : LinearMap.BilinForm F W)
    (b : Basis ι F W) :
    pairingSelfDualMeasure ψ B =
      (NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix b).det) : ℝ≥0∞) •
        (Measure.pi fun _ ↦ ψ.selfDualMeasure).map b.equivFun.symm := by
  have := IsModuleTopology.isTopologicalAddGroup F W
  -- Replace `finBasis F W` by its reindexing `c` along `ι`.
  set c := (finBasis F W).reindex (b.indexEquiv (finBasis F W)).symm
  have hG : (B.toMatrix c).det = (B.toMatrix (finBasis F W)).det := by
    have : B.toMatrix c = (B.toMatrix (finBasis F W)).submatrix
        (b.indexEquiv (finBasis F W)) (b.indexEquiv (finBasis F W)) := by
      ext i j
      simp [c, LinearMap.BilinForm.toMatrix_apply]
    rw [this, Matrix.det_submatrix_equiv_self]
  rw [pairingSelfDualMeasure, ← map_equivFun_symm_reindex ψ _ (b.indexEquiv (finBasis F W)).symm,
    ← hG]
  -- Compare the measures in the coordinates of `b` and of `c` by the linear map `b i ↦ c i`.
  set T : W ≃ₗ[F] W := b.equivFun.trans c.equivFun.symm
  set P := b.toMatrix c
  have hT : (Measure.pi fun _ ↦ ψ.selfDualMeasure).map c.equivFun.symm =
      ((Measure.pi fun _ ↦ ψ.selfDualMeasure).map b.equivFun.symm).map T := by
    rw [map_map (show Measurable T from
      (IsModuleTopology.continuous_of_linearMap T.toLinearMap).measurable)
      (TauCeti.ModuleTopology.continuous_equivFun_symm _).measurable]
    congr 1
    funext t
    simp only [T, Function.comp_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hdetT : (T.det : F) = P.det := by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [T, P, Basis.toMatrix_apply, Finsupp.single_apply]
  have hP : P.det ≠ 0 := by
    rw [← hdetT]
    exact T.det.ne_zero
  have hx : (normalizedAbsoluteValue F P.det : ℝ≥0) ≠ 0 := coe_normalizedAbsoluteValue_ne_zero hP
  rw [hT, T.map_addHaar_eq_smul, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_inv,
    distribHaarChar_eq_normalizedAbsoluteValue, hdetT, ENNReal.smul_def, smul_smul,
    ← ENNReal.coe_mul]
  congr 2
  rw [map_mul, map_mul, NNRat.cast_mul, NNRat.cast_mul, mul_right_comm, NNReal.sqrt_mul,
    NNReal.sqrt_mul_self, mul_right_comm, mul_inv_cancel₀ hx, one_mul]

/-- **The self-dual measure of a nondegenerate form is an additive Haar measure.** -/
theorem isAddHaarMeasure_pairingSelfDualMeasure (ψ : AddChar F M) {B : LinearMap.BilinForm F W}
    (hB : B.Nondegenerate) : (pairingSelfDualMeasure ψ B).IsAddHaarMeasure := by
  have := IsModuleTopology.isTopologicalAddGroup F W
  refine IsAddHaarMeasure.smul _ ?_ ENNReal.coe_ne_top
  simpa using (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (finBasis F W)).1 hB

omit [TopologicalSpace W] [IsModuleTopology F W] [BorelSpace W] in
/-- A bilinear form and its flip have the same self-dual measure. -/
theorem pairingSelfDualMeasure_flip (ψ : AddChar F M) (B : LinearMap.BilinForm F W) :
    pairingSelfDualMeasure ψ B.flip = pairingSelfDualMeasure ψ B := by
  have h : LinearMap.BilinForm.toMatrix (finBasis F W) B.flip =
      (LinearMap.BilinForm.toMatrix (finBasis F W) B)ᵀ := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  rw [pairingSelfDualMeasure, pairingSelfDualMeasure, h, Matrix.det_transpose]

omit [FiniteDimensional F W] [DecidableEq ι] in
/-- **The self-dual measure of the dot product** on `F^ι` is the product of the scalar self-dual
measures. -/
theorem pairingSelfDualMeasure_dotProductBilin (ψ : AddChar F M) :
    pairingSelfDualMeasure ψ (dotProductBilin F F : LinearMap.BilinForm F (ι → F)) =
      Measure.pi fun _ ↦ ψ.selfDualMeasure := by
  classical
  have h1 : LinearMap.BilinForm.toMatrix (Pi.basisFun F ι) (dotProductBilin F F) = 1 := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [pairingSelfDualMeasure_eq_smul_map ψ _ (Pi.basisFun F ι), h1]
  have hrefl : ⇑(LinearEquiv.refl F (ι → F)) = id := funext (LinearEquiv.refl_apply (R := F))
  simp [hrefl]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [FiniteDimensional F W] [DecidableEq ι] in
/-- **A transform in coordinates**: if `B x y = ∑ᵢ xᵢ yᵢ`, where `xᵢ` are the coordinates of `x` in
a basis `c` and `yᵢ` those of `y` in a basis `b`, then the transform for `ψ (B (·, ·))` and `r`
times the product of the scalar self-dual measures in the coordinates of `c`, read in the
coordinates of `b`, is `r` times the dot-product transform on `F^ι` of `f` read in the coordinates
of `c`. -/
theorem fourierIntegral_smul_map_equivFun_symm (ψ : AddChar F Circle)
    (B : LinearMap.BilinForm F W) {b c : Basis ι F W}
    (hB : ∀ x y, B x y = ∑ i, c.equivFun x i * b.equivFun y i) (r : ℝ≥0) (f : W → E)
    (t : ι → F) :
    VectorFourier.fourierIntegral ψ
        ((r : ℝ≥0∞) • (Measure.pi fun _ ↦ ψ.selfDualMeasure).map c.equivFun.symm) B f
        (b.equivFun.symm t) =
      (r : ℝ) • VectorFourier.fourierIntegral ψ (Measure.pi fun _ ↦ ψ.selfDualMeasure)
        (dotProductBilin F F) (f ∘ c.equivFun.symm) t := by
  have he : MeasurableEmbedding (c.equivFun.symm : (ι → F) → W) := by
    convert (TauCeti.ModuleTopology.equivFunHomeomorph c).symm.measurableEmbedding using 1
    exact (funext (TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply c)).symm
  simp only [VectorFourier.fourierIntegral, integral_smul_measure, ENNReal.coe_toReal,
    he.integral_map, hB, LinearEquiv.apply_symm_apply, dotProductBilin_apply_apply, dotProduct,
    Function.comp_apply]

/-- **The transform in the coordinates of a basis and its dual basis**: for nondegenerate `B`, a
basis `b` and its `B`-dual basis `c`, the transform for `ψ (B (·, ·))` and the self-dual measure,
read in the coordinates of `b`, is `|det G_b|^(-1/2)` times the dot-product transform on `F^ι` of
`f` read in the coordinates of `c`, where `G_b` is the Gram matrix of `B` in `b`. -/
theorem fourierIntegral_pairingSelfDualMeasure_equivFun_symm (ψ : AddChar F Circle)
    {B : LinearMap.BilinForm F W} (hB : B.Nondegenerate) (b : Basis ι F W) (f : W → E)
    (t : ι → F) :
    VectorFourier.fourierIntegral ψ (pairingSelfDualMeasure ψ B) B f (b.equivFun.symm t) =
      (NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix b).det) : ℝ)⁻¹ •
        VectorFourier.fourierIntegral ψ (Measure.pi fun _ ↦ ψ.selfDualMeasure)
          (dotProductBilin F F) (f ∘ (B.dualBasis hB b).equivFun.symm) t := by
  rw [pairingSelfDualMeasure_eq_smul_map ψ B (B.dualBasis hB b),
    fourierIntegral_smul_map_equivFun_symm ψ B
      (LinearMap.BilinForm.apply_eq_sum_equivFun_dualBasis hB b),
    LinearMap.BilinForm.det_toMatrix_dualBasis, map_inv₀, NNRat.cast_inv, NNReal.sqrt_inv,
    NNReal.coe_inv]

/-- **Fourier inversion for the self-dual measure of a pairing**: for a nontrivial continuous `ψ`
and nondegenerate `B`, the transform for `ψ (B.flip (·, ·))` of the transform for `ψ (B (·, ·))`
of a locally constant compactly supported `f`, both for the self-dual measure of `B`, is
`x ↦ f (-x)`. -/
theorem fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure [CompleteSpace E]
    {ψ : AddChar F Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1) {B : LinearMap.BilinForm F W}
    (hB : B.Nondegenerate) {f : W → E} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f)
    (x : W) :
    VectorFourier.fourierIntegral ψ (pairingSelfDualMeasure ψ B) B.flip
      (VectorFourier.fourierIntegral ψ (pairingSelfDualMeasure ψ B) B f) x = f (-x) := by
  -- In the coordinates of `b = finBasis F W` and its dual basis `c`, the flipped form is again
  -- the dot product, with the roles of the two bases exchanged.
  have hflip (y x : W) : B.flip y x =
      ∑ i, (finBasis F W).equivFun y i * (B.dualBasis hB (finBasis F W)).equivFun x i := by
    rw [LinearMap.BilinForm.flip_apply,
      LinearMap.BilinForm.apply_eq_sum_equivFun_dualBasis hB (finBasis F W)]
    simp only [mul_comm]
  have hκ : (NNReal.sqrt (normalizedAbsoluteValue F
      (B.toMatrix (finBasis F W)).det) : ℝ) ≠ 0 := by
    simpa using (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (finBasis F W)).1 hB
  have hinner : VectorFourier.fourierIntegral ψ (pairingSelfDualMeasure ψ B) B f ∘
      (finBasis F W).equivFun.symm =
      (((NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix (finBasis F W)).det) : ℝ)⁻¹ : ℝ) :
        ℂ) • VectorFourier.fourierIntegral ψ (Measure.pi fun _ ↦ ψ.selfDualMeasure)
          (dotProductBilin F F) (f ∘ (B.dualBasis hB (finBasis F W)).equivFun.symm) := by
    funext t
    rw [Function.comp_apply, fourierIntegral_pairingSelfDualMeasure_equivFun_symm ψ hB,
      Pi.smul_apply, Complex.coe_smul]
  let g : LocallyConstant.compactlySupported ℂ (Fin (finrank F W) → F) E :=
    ⟨⟨f ∘ (B.dualBasis hB (finBasis F W)).equivFun.symm,
        hf.comp_continuous (TauCeti.ModuleTopology.continuous_equivFun_symm _)⟩,
      LocallyConstant.mem_compactlySupported.2 <| by
        simpa only [LocallyConstant.coe_mk, Function.comp_def,
          TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply] using hfc.comp_homeomorph
            (TauCeti.ModuleTopology.equivFunHomeomorph (B.dualBasis hB (finBasis F W))).symm⟩
  conv_lhs => rw [← (B.dualBasis hB (finBasis F W)).equivFun.symm_apply_apply x]
  rw [pairingSelfDualMeasure_eq_smul_map ψ B (finBasis F W),
    fourierIntegral_smul_map_equivFun_symm ψ B.flip hflip,
    ← pairingSelfDualMeasure_eq_smul_map ψ B (finBasis F W), hinner,
    VectorFourier.fourierIntegral_const_smul, Pi.smul_apply,
    ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hκ, Complex.ofReal_one, one_smul]
  simpa [g, map_neg] using
    fourierIntegral_fourierIntegral_dotProductBilin hψ h1 g
      ((B.dualBasis hB (finBasis F W)).equivFun x)

end AddChar
