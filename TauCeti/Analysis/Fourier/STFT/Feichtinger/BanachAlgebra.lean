/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Products

/-!
# Banach algebra norms on Feichtinger's algebra

Multiplying the STFT norm by the L¹ norm of the unit Gaussian makes both convolution
and pointwise multiplication submultiplicative. The type synonym `WithProduct p E`
selects one product and carries the rescaled norm. The continuous linear equivalence
`WithProduct.toSignal` forgets the product and restores the original STFT norm.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

/-- The two products giving Feichtinger's algebra a commutative Banach algebra structure. -/
inductive ProductKind
  /-- Multiplication of continuous representatives. -/
  | pointwise
  /-- Convolution with respect to volume. -/
  | convolution

/-- Feichtinger's algebra with the selected product and a submultiplicative norm. -/
def WithProduct (_p : ProductKind) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  FeichtingerAlgebra E

namespace WithProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "S₀" => FeichtingerAlgebra E
local notation "γ" => SchwartzMap.toLp (TimeFrequencyAnalysis.unitGaussian E) 1 (volume : Measure E)

private theorem norm_gaussian_pos : 0 < ‖γ‖ := by
  rw [← reprL1_unitGaussian, norm_pos_iff]
  exact fun h ↦ unitGaussian_ne_zero E (reprL1_injective (h.trans (map_zero _).symm))

variable (p : ProductKind)

instance : AddCommGroup (WithProduct p E) := inferInstanceAs (AddCommGroup S₀)
instance : Module ℂ (WithProduct p E) := inferInstanceAs (Module ℂ S₀)

private def forget : WithProduct p E ≃ₗ[ℂ] S₀ := LinearEquiv.refl _ _

@[no_expose] instance : Norm (WithProduct p E) := ⟨fun f ↦ ‖γ‖ * ‖forget p f‖⟩

private theorem norm_def (x : WithProduct p E) : ‖x‖ = ‖γ‖ * ‖forget p x‖ := (rfl)

private theorem normedSpaceCore : NormedSpace.Core ℂ (WithProduct p E) where
  norm_nonneg f := by rw [norm_def]; positivity
  norm_smul c f := by rw [norm_def, map_smul, norm_smul, norm_def p f, mul_left_comm]
  norm_triangle f g := by
    rw [norm_def, map_add, norm_def p f, norm_def p g, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  norm_eq_zero_iff f := by simp [norm_def, norm_gaussian_pos.ne']

instance : NormedAddCommGroup (WithProduct p E) :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ) (by apply normedSpaceCore)

instance : NormedSpace ℂ (WithProduct p E) := NormedSpace.ofCore (by apply normedSpaceCore)

/-- Forget the product and return to the STFT norm. -/
def toSignal : WithProduct p E ≃L[ℂ] S₀ :=
  (forget (E := E) p).toContinuousLinearEquivOfBounds ‖γ‖⁻¹ ‖γ‖
    (fun x ↦ by rw [norm_def, inv_mul_cancel_left₀ norm_gaussian_pos.ne'])
    (fun x ↦ by rw [norm_def, LinearEquiv.apply_symm_apply])

instance : Nontrivial (WithProduct p E) := (toSignal (E := E) p).toEquiv.nontrivial

/-- The norm on either algebra is the STFT norm times the L¹ norm of the Gaussian. -/
theorem norm_eq (x : WithProduct p E) : ‖x‖ = ‖γ‖ * ‖toSignal p x‖ := norm_def p x

@[simp] theorem norm_toSignal_symm (f : S₀) :
    ‖(toSignal p).symm f‖ = ‖γ‖ * ‖f‖ := by
  rw [norm_eq, ContinuousLinearEquiv.apply_symm_apply]

instance : CompleteSpace (WithProduct p E) :=
  let e := toSignal (E := E) p
  (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance

@[ext] theorem ext {p : ProductKind} {f g : WithProduct p E}
    (h : toSignal p f = toSignal p g) : f = g :=
  (toSignal p).injective h

/-- The selected product as a continuous bilinear map in the original norm. -/
private def mulMap : S₀ →L[ℂ] S₀ →L[ℂ] S₀ :=
  match p with
  | .pointwise => pointwiseMul
  | .convolution => convolution

@[no_expose] instance : Mul (WithProduct p E) :=
  ⟨fun f g ↦ (toSignal p).symm (mulMap p (toSignal p f) (toSignal p g))⟩

private theorem toSignal_mul (f g : WithProduct p E) :
    toSignal p (f * g) = mulMap p (toSignal p f) (toSignal p g) :=
  (toSignal p).apply_symm_apply _

@[simp] theorem toSignal_mul_pointwiseMul (f g : WithProduct .pointwise E) :
    toSignal .pointwise (f * g) = pointwiseMul (toSignal .pointwise f) (toSignal .pointwise g) :=
  toSignal_mul _ _ _

@[simp] theorem toSignal_mul_convolution (f g : WithProduct .convolution E) :
    toSignal .convolution (f * g) =
      convolution (toSignal .convolution f) (toSignal .convolution g) :=
  toSignal_mul _ _ _

@[simp] theorem toSignal_symm_pointwiseMul (f g : S₀) :
    (toSignal .pointwise).symm (pointwiseMul f g) =
      (toSignal .pointwise).symm f * (toSignal .pointwise).symm g := by
  apply (toSignal .pointwise).injective
  simp

@[simp] theorem toSignal_symm_convolution (f g : S₀) :
    (toSignal .convolution).symm (convolution f g) =
      (toSignal .convolution).symm f * (toSignal .convolution).symm g := by
  apply (toSignal .convolution).injective
  simp

instance : NonUnitalNormedCommRing (WithProduct p E) where
  dist_eq f g := dist_eq_norm_neg_add f g
  zero_mul f := by
    apply (toSignal p).injective
    simp [toSignal_mul]
  mul_zero f := by
    apply (toSignal p).injective
    simp [toSignal_mul]
  left_distrib f g h := by
    apply (toSignal p).injective
    simp [toSignal_mul]
  right_distrib f g h := by
    apply (toSignal p).injective
    simp [toSignal_mul]
  mul_assoc f g h := by
    apply (toSignal p).injective
    simp only [toSignal_mul]
    cases p
    · exact pointwiseMul_assoc _ _ _
    · exact convolution_assoc _ _ _
  mul_comm f g := by
    apply (toSignal p).injective
    simp only [toSignal_mul]
    cases p
    · exact pointwiseMul_comm _ _
    · exact convolution_comm _ _
  norm_mul_le f g := by
    rw [norm_eq, norm_eq p f, norm_eq p g, toSignal_mul]
    calc
      _ ≤ ‖γ‖ * (‖γ‖ * ‖toSignal p f‖ * ‖toSignal p g‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        cases p
        · exact norm_pointwiseMul_le _ _
        · exact norm_convolution_le _ _
      _ = _ := by ring

instance : IsScalarTower ℂ (WithProduct p E) (WithProduct p E) where
  smul_assoc c f g := by
    apply (toSignal p).injective
    simp [smul_eq_mul, toSignal_mul]

instance : SMulCommClass ℂ (WithProduct p E) (WithProduct p E) where
  smul_comm c f g := by
    apply (toSignal p).injective
    simp [smul_eq_mul, toSignal_mul]

end WithProduct

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra
