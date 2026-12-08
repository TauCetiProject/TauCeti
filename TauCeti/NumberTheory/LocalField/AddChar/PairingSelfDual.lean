/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.LocalField.AddChar.CoordinateSpace
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.LinearAlgebra.BilinearForm.Dual.Coordinates
import TauCeti.LinearAlgebra.Matrix.BilinearForm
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
(`AddChar.pairingSelfDualMeasure_eq_smul_map`): changing the basis by a matrix `P` scales the
product of copies of a Haar measure on `F` in the coordinates by `|det P|⁻¹`
(`AddChar.map_equivFun_symm_eq_smul`) and the Gram determinant by `det P ^ 2`. It is the
**self-dual measure** `AddChar.pairingSelfDualMeasure ψ B` of `(W, B)`.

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

* `AddChar.map_equivFun_symm_eq_smul`: the product of copies of a Haar measure on `F` in the
  coordinates of a basis `c` is `|det P|⁻¹` times that in the coordinates of `b`, for
  `P = b.toMatrix c`.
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
character `ψ : F → Circle` the transforms for `B` and `B.flip` are inverse up to `x ↦ -x` on
locally constant compactly supported functions
(`fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure`). -/
def pairingSelfDualMeasure [FiniteDimensional F W] (B : LinearMap.BilinForm F W) : Measure W :=
  (NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix (finBasis F W)).det) : ℝ≥0∞) •
    (Measure.pi fun _ ↦ ψ.selfDualMeasure).map (finBasis F W).equivFun.symm

omit [DecidableEq ι] in
/-- The product of copies of an additive Haar measure on `F` in the coordinates of a basis is an
additive Haar measure. -/
instance isAddHaarMeasure_map_equivFun_symm (μ : Measure F) [μ.IsAddHaarMeasure]
    (b : Basis ι F W) : ((Measure.pi fun _ ↦ μ).map b.equivFun.symm).IsAddHaarMeasure :=
  have := IsModuleTopology.isTopologicalAddGroup F W
  AddEquiv.isAddHaarMeasure_map _ b.equivFun.symm.toAddEquiv
    (TauCeti.ModuleTopology.continuous_equivFun_symm _)
    (TauCeti.ModuleTopology.continuous_equivFun _)

omit [DecidableEq ι] in
/-- Reindexing a basis does not change the product of copies of a measure on `F` in its
coordinates. -/
theorem map_equivFun_symm_reindex {ι' : Type*} [Fintype ι'] (μ : Measure F) [SigmaFinite μ]
    (b : Basis ι F W) (e : ι ≃ ι') :
    (Measure.pi fun _ ↦ μ).map (b.reindex e).equivFun.symm =
      (Measure.pi fun _ ↦ μ).map b.equivFun.symm := by
  have he : ⇑(b.reindex e).equivFun.symm =
      b.equivFun.symm ∘ MeasurableEquiv.piCongrLeft (fun _ : ι ↦ F) e.symm := by
    funext t
    simp only [Function.comp_apply, Basis.equivFun_symm_apply, Basis.reindex_apply]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [he, ← map_map (TauCeti.ModuleTopology.continuous_equivFun_symm b).measurable
    (MeasurableEquiv.measurable _),
    (measurePreserving_piCongrLeft (fun _ : ι ↦ μ) e.symm).map_eq]

omit [MeasurableSpace F] [BorelSpace F] [TopologicalSpace W] [IsModuleTopology F W]
  [MeasurableSpace W] [BorelSpace W] in
/-- **For a nondegenerate form the square root of the absolute Gram determinant is nonzero.** -/
theorem _root_.LinearMap.BilinForm.Nondegenerate.sqrt_normalizedAbsoluteValue_det_toMatrix_ne_zero
    {B : LinearMap.BilinForm F W} (hB : B.Nondegenerate) (b : Basis ι F W) :
    NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix b).det) ≠ 0 :=
  mt NNReal.sqrt_eq_zero.1 <| coe_normalizedAbsoluteValue_ne_zero <|
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB

variable [FiniteDimensional F W]

/-- **Changing the basis of a coordinate Haar measure**: for bases `b` and `c` of `W` and an
additive Haar measure `μ` on `F`, the product of copies of `μ` in the coordinates of `c` is
`|det P|⁻¹` times that in the coordinates of `b`, where `P = b.toMatrix c` is the change of basis
matrix and `|·|` is the normalized absolute value of `F`. -/
theorem map_equivFun_symm_eq_smul (μ : Measure F) [μ.IsAddHaarMeasure] (b c : Basis ι F W) :
    (Measure.pi fun _ ↦ μ).map c.equivFun.symm =
      (normalizedAbsoluteValue F (b.toMatrix c).det : ℝ≥0)⁻¹ •
        (Measure.pi fun _ ↦ μ).map b.equivFun.symm := by
  have := IsModuleTopology.isTopologicalAddGroup F W
  -- The linear automorphism `T : b i ↦ c i` carries the coordinate measure of `b` to that of `c`.
  set T : W ≃ₗ[F] W := b.equivFun.trans c.equivFun.symm
  have hT : (Measure.pi fun _ ↦ μ).map c.equivFun.symm =
      ((Measure.pi fun _ ↦ μ).map b.equivFun.symm).map T := by
    rw [map_map (show Measurable T from
      (IsModuleTopology.continuous_of_linearMap T.toLinearMap).measurable)
      (TauCeti.ModuleTopology.continuous_equivFun_symm _).measurable]
    congr 1
    funext t
    simp only [T, Function.comp_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hdetT : (T.det : F) = (b.toMatrix c).det := by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [T, Basis.toMatrix_apply, Finsupp.single_apply]
  rw [hT, T.map_addHaar_eq_smul, map_inv, distribHaarChar_eq_normalizedAbsoluteValue, hdetT]

/-- **The self-dual measure in coordinates**: for every basis `b` of `W`, the self-dual measure of
`B` is `|det G_b|^(1/2)` times the product of the scalar self-dual measures in the coordinates of
`b`, where `G_b` is the Gram matrix of `B` in `b`. -/
theorem pairingSelfDualMeasure_eq_smul_map (ψ : AddChar F M) (B : LinearMap.BilinForm F W)
    (b : Basis ι F W) :
    pairingSelfDualMeasure ψ B =
      (NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix b).det) : ℝ≥0∞) •
        (Measure.pi fun _ ↦ ψ.selfDualMeasure).map b.equivFun.symm := by
  -- Replace `finBasis F W` by its reindexing `c` along `ι`.
  set c := (finBasis F W).reindex (b.indexEquiv (finBasis F W)).symm
  have hG : (B.toMatrix c).det = (B.toMatrix (finBasis F W)).det := by
    have : B.toMatrix c = (B.toMatrix (finBasis F W)).submatrix
        (b.indexEquiv (finBasis F W)) (b.indexEquiv (finBasis F W)) := by
      ext i j
      simp [c, LinearMap.BilinForm.toMatrix_apply]
    rw [this, Matrix.det_submatrix_equiv_self]
  have hP : normalizedAbsoluteValue F (b.toMatrix c).det ≠ 0 := by
    simpa using (b.toMatrix c).isUnit_det_of_left_inverse
      (Basis.toMatrix_mul_toMatrix_flip c b) |>.ne_zero
  -- The Gram determinant changes by `det P ^ 2` and the coordinate measure by `|det P|⁻¹`.
  rw [pairingSelfDualMeasure, ← map_equivFun_symm_reindex _ _ (b.indexEquiv (finBasis F W)).symm,
    ← hG, map_equivFun_symm_eq_smul _ b c, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c,
    ENNReal.smul_def, smul_smul, ← ENNReal.coe_mul]
  congr 2
  simp only [Matrix.det_mul, Matrix.det_transpose, map_mul, NNRat.cast_mul, NNReal.sqrt_mul]
  field_simp
  rw [NNReal.sq_sqrt]
  ring

/-- **The self-dual measure of a nondegenerate form is an additive Haar measure.** -/
theorem isAddHaarMeasure_pairingSelfDualMeasure (ψ : AddChar F M) {B : LinearMap.BilinForm F W}
    (hB : B.Nondegenerate) : (pairingSelfDualMeasure ψ B).IsAddHaarMeasure :=
  have := IsModuleTopology.isTopologicalAddGroup F W
  IsAddHaarMeasure.smul _
    (ENNReal.coe_ne_zero.2 (hB.sqrt_normalizedAbsoluteValue_det_toMatrix_ne_zero _))
    ENNReal.coe_ne_top

omit [TopologicalSpace W] [IsModuleTopology F W] [BorelSpace W] in
/-- A bilinear form and its flip have the same self-dual measure. -/
@[simp]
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
@[simp]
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
a basis `c` and `yᵢ` those of `y` in a basis `b`, then for a measure `μ` on `F` the transform for
`ψ (B (·, ·))` and `r` times the product of copies of `μ` in the coordinates of `c`, read in the
coordinates of `b`, is `r` times the dot-product transform on `F^ι` for the product of copies of
`μ` of `f` read in the coordinates of `c`. -/
theorem fourierIntegral_smul_map_equivFun_symm (ψ : AddChar F Circle) (μ : Measure F)
    (B : LinearMap.BilinForm F W) {b c : Basis ι F W}
    (hB : ∀ x y, B x y = ∑ i, c.equivFun x i * b.equivFun y i) (r : ℝ≥0) (f : W → E)
    (t : ι → F) :
    VectorFourier.fourierIntegral ψ ((r : ℝ≥0∞) • (Measure.pi fun _ ↦ μ).map c.equivFun.symm) B f
        (b.equivFun.symm t) =
      (r : ℝ) • VectorFourier.fourierIntegral ψ (Measure.pi fun _ ↦ μ) (dotProductBilin F F)
        (f ∘ c.equivFun.symm) t := by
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
    fourierIntegral_smul_map_equivFun_symm ψ _ B
      (LinearMap.BilinForm.apply_eq_sum_equivFun_dualBasis hB b),
    eq_inv_of_mul_eq_one_left (B.det_toMatrix_dualBasis_mul_det_toMatrix hB b), map_inv₀,
    NNRat.cast_inv, NNReal.sqrt_inv, NNReal.coe_inv]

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
  set b := finBasis F W
  set c := B.dualBasis hB b
  -- In the coordinates of `b` and its dual basis `c`, the flipped form is again the dot product,
  -- with the roles of the two bases exchanged.
  have hflip (y x : W) : B.flip y x = ∑ i, b.equivFun y i * c.equivFun x i := by
    rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.apply_eq_sum_equivFun_dualBasis hB b]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hκ := hB.sqrt_normalizedAbsoluteValue_det_toMatrix_ne_zero b
  have hinner : VectorFourier.fourierIntegral ψ (pairingSelfDualMeasure ψ B) B f ∘ b.equivFun.symm =
      (((NNReal.sqrt (normalizedAbsoluteValue F (B.toMatrix b).det) : ℝ)⁻¹ : ℝ) : ℂ) •
        VectorFourier.fourierIntegral ψ (Measure.pi fun _ ↦ ψ.selfDualMeasure)
          (dotProductBilin F F) (f ∘ c.equivFun.symm) := by
    funext t
    rw [Function.comp_apply, fourierIntegral_pairingSelfDualMeasure_equivFun_symm ψ hB,
      Pi.smul_apply, Complex.coe_smul]
  -- `f` read in the coordinates of `c`, as a locally constant compactly supported function.
  let g : LocallyConstant.compactlySupported ℂ (Fin (finrank F W) → F) E :=
    ⟨⟨f ∘ c.equivFun.symm, hf.comp_continuous (TauCeti.ModuleTopology.continuous_equivFun_symm _)⟩,
      LocallyConstant.mem_compactlySupported.2 <| by
        simpa only [LocallyConstant.coe_mk, Function.comp_def,
          TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply] using
            hfc.comp_homeomorph (TauCeti.ModuleTopology.equivFunHomeomorph c).symm⟩
  have hg : ⇑(g : LocallyConstant (Fin (finrank F W) → F) E) = f ∘ c.equivFun.symm := rfl
  have hinv := fourierIntegral_fourierIntegral_dotProductBilin hψ h1 g (c.equivFun x)
  rw [hg, Function.comp_apply, map_neg, LinearEquiv.symm_apply_apply] at hinv
  conv_lhs => rw [← c.equivFun.symm_apply_apply x]
  rw [pairingSelfDualMeasure_eq_smul_map ψ B b, fourierIntegral_smul_map_equivFun_symm ψ _ B.flip
    hflip, ← pairingSelfDualMeasure_eq_smul_map ψ B b, hinner,
    VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, hinv, Complex.coe_smul,
    smul_inv_smul₀ (NNReal.coe_ne_zero.2 hκ)]

end AddChar
