/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.TestFunction
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Basic
public import TauCeti.MeasureTheory.Group.Height
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.InvariantVectorField.Convolution
import TauCeti.MeasureTheory.Group.Convolution.Bilinear

/-!
# Integrability and convolution of Schwartz functions on a Lie group

Let `G` be a real Lie group with a height `H` and a measure `μ` for which some negative power of
`H` is integrable (`TauCeti.GroupHeight.HasIntegrableInvPow`). Then every invariant derivative of a
Schwartz function `f` is integrable against every power of `H`, and
`∫ H g ^ r * ‖L_w R_v f g‖ ∂μ` is bounded by a Schwartz seminorm of `f`.

If `μ` is left invariant, the convolution `(a * b) g = ∫ x, a x * b (x⁻¹ * g) ∂μ` of two Schwartz
functions is a Schwartz function, and convolution is a jointly continuous bilinear map. So the
Schwartz functions form a topological algebra. The estimate is
`p_{r, w, v} (a * b) ≤ C * p_{r + N, w, ∅} a * p_{r, ∅, v} b`
for the Schwartz seminorms `p_{r, w, v} f = sup_g H g ^ r * ‖L_w R_v f g‖`, if `H ^ (-N)` is
integrable: left derivatives fall on `a`, right derivatives on `b`, and `H` is submultiplicative up
to a constant.

## Main definitions

* `TauCeti.LieSchwartzFunction.convolution`: the convolution of Schwartz functions, a bilinear map.

## Main results

* `TauCeti.LieSchwartzFunction.integrable_pow_mul_invariantDeriv`: weighted integrability of
  the derivatives.
* `TauCeti.LieSchwartzFunction.integral_pow_mul_invariantDeriv_le`: the bound by a Schwartz
  seminorm.
* `TauCeti.LieSchwartzFunction.integrable_smul_of_hasModerateGrowth`: the product with a
  vector-valued function of moderate growth is integrable.
* `TauCeti.LieSchwartzFunction.exists_forall_seminorm_convolution_le`: the seminorms of a
  convolution.
* `TauCeti.LieSchwartzFunction.continuous_convolution`: convolution is jointly continuous.
* `TauCeti.LieSchwartzFunction.invariantDeriv_convolution`: iterated derivatives of a convolution,
  with the special cases `TauCeti.LieSchwartzFunction.leftDeriv_convolution` and
  `TauCeti.LieSchwartzFunction.rightDeriv_convolution` of one derivative.
* `TauCeti.LieSchwartzFunction.convolution_assoc`: associativity.
* `TauCeti.LieSchwartzFunction.integral_convolution`: the integral is multiplicative.
* `TauCeti.LieSchwartzFunction.involution_convolution`: the involution reverses products.
* `TauCeti.LieSchwartzFunction.ofTestFunction_convolution`: the inclusion of the test functions is
  multiplicative.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.LieSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H H' : GroupHeight G} [MeasurableSpace G]

/-! ### Weighted integrability -/

section Weighted

variable [OpensMeasurableSpace G] {μ : Measure G}

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The weighted derivatives of a Schwartz function are bounded by a multiple of `H ^ (-N)`. -/
private theorem pow_mul_invariantDeriv_le (N r : ℕ) (w v : List (GroupLieAlgebra I G))
    (f : LieSchwartzFunction I H) (g : G) :
    H g ^ r * ‖invariantDeriv w v f g‖ ≤ seminorm (r + N) w v f * (H g ^ N)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (H.pos g) N), mul_right_comm, ← pow_add]
  exact le_seminorm (r + N) w v f g

/-- **Weighted integrability of derivatives.** If some negative power of the height is integrable,
every invariant derivative of a Schwartz function is integrable against every power of the
height. -/
theorem integrable_pow_mul_invariantDeriv (hH : H.HasIntegrableInvPow μ) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    Integrable (fun g ↦ H g ^ r * ‖invariantDeriv w v f g‖) μ := by
  obtain ⟨N, hN⟩ := GroupHeight.hasIntegrableInvPow_def.1 hH
  refine (hN.const_mul (seminorm (r + N) w v f)).mono'
    ((H.continuous.pow r).mul (f.contMDiff.invariantDeriv w v).continuous.norm).aestronglyMeasurable
    (.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (H.nonneg g) r) (norm_nonneg _))]
  exact pow_mul_invariantDeriv_le N r w v f g

/-- The weighted integrals of the derivatives of a Schwartz function are bounded by a Schwartz
seminorm. -/
theorem integral_pow_mul_invariantDeriv_le {N : ℕ} (hN : Integrable (fun g ↦ (H g ^ N)⁻¹) μ) (r : ℕ)
    (w v : List (GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    ∫ g, H g ^ r * ‖invariantDeriv w v f g‖ ∂μ ≤
      seminorm (r + N) w v f * ∫ g, (H g ^ N)⁻¹ ∂μ := by
  rw [← integral_const_mul]
  have hH := GroupHeight.hasIntegrableInvPow_def.2 ⟨N, hN⟩
  exact integral_mono (integrable_pow_mul_invariantDeriv hH r w v f) (hN.const_mul _)
    (pow_mul_invariantDeriv_le N r w v f)

/-- A Schwartz function is integrable if some negative power of the height is. -/
protected theorem integrable (hH : H.HasIntegrableInvPow μ) (f : LieSchwartzFunction I H) :
    Integrable f μ :=
  (integrable_norm_iff f.continuous.aestronglyMeasurable).1 <| by
    simpa using integrable_pow_mul_invariantDeriv hH 0 [] [] f

/-- The product of a Schwartz function and a function of moderate growth with values in a normed
space is integrable. -/
theorem integrable_smul_of_hasModerateGrowth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hH : H.HasIntegrableInvPow μ) (f : LieSchwartzFunction I H) {φ : G → F}
    (hφ : AEStronglyMeasurable φ μ) (h : HasModerateGrowth ⇑H φ) :
    Integrable (fun g ↦ f g • φ g) μ := by
  obtain ⟨C, n, hle⟩ := (HasModerateGrowth.iff_nat H.one_le).1 h
  have hi : Integrable (fun g ↦ C * (H g ^ n * ‖f g‖)) μ := by
    simpa using (integrable_pow_mul_invariantDeriv hH n [] [] f).const_mul C
  refine hi.mono' (f.continuous.aestronglyMeasurable.smul hφ) (.of_forall fun g ↦ ?_)
  calc ‖f g • φ g‖ ≤ ‖f g‖ * (C * H g ^ n) := by rw [norm_smul]; gcongr; exact hle g
    _ = C * (H g ^ n * ‖f g‖) := by ring

/-- The integrand of the convolution of two Schwartz functions is integrable. -/
theorem integrable_mul_inv_mul [SecondCountableTopology G] (hH : H.HasIntegrableInvPow μ)
    (a b : LieSchwartzFunction I H) (g : G) : Integrable (fun x ↦ a x * b (x⁻¹ * g)) μ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact (ContinuousLinearMap.mul ℝ ℂ).integrable_apply_apply_inv_mul (a.integrable hH)
    b.continuous (fun x ↦ by simpa using norm_apply_le 0 b x) g

end Weighted

/-! ### The convolution of two Schwartz functions as a function -/

section Aux

variable [FiniteDimensional ℝ E] {μ : Measure G}

variable [I.Boundaryless] [SecondCountableTopology G] [BorelSpace G]

/-- The convolution of two Schwartz functions is smooth, and right derivatives fall on the second
factor. -/
private theorem contMDiff_mconvolution (hH : H.HasIntegrableInvPow μ)
    (a b : LieSchwartzFunction I H) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (⇑a ⋆ₘ[μ] ⇑b) ∧ ∀ v : List (GroupLieAlgebra I G),
      invariantDeriv [] v (⇑a ⋆ₘ[μ] ⇑b) = ⇑a ⋆ₘ[μ] invariantDeriv [] v b := by
  have := hH.isLocallyFiniteMeasure
  have hB (v : List (GroupLieAlgebra I G)) : ∃ B : ℝ, ∀ x,
      ‖frameDerivWord I mulInvariantVectorField v b x‖ ≤ B :=
    ⟨seminorm 0 [] v b, fun x ↦ by simpa [invariantDeriv_def] using le_seminorm 0 [] v b x⟩
  have h₁ := (ContinuousLinearMap.mul ℝ ℂ).contMDiff_integral_inv_mul_of_integrable
    (a.integrable hH) b.contMDiff hB
  have h₂ := (ContinuousLinearMap.mul ℝ ℂ).frameDerivWord_integral_inv_mul_of_integrable
    (a.integrable hH) b.contMDiff hB
  simp only [ContinuousLinearMap.mul_apply'] at h₁ h₂
  have he (f : G → ℂ) : ⇑a ⋆ₘ[μ] f = fun x ↦ ∫ y, a y * f (y⁻¹ * x) ∂μ :=
    funext mconvolution_def
  simp only [he, invariantDeriv_def, frameDerivWord_nil]
  exact ⟨h₁, h₂⟩

variable [μ.IsMulLeftInvariant]

/-- **Derivatives of a convolution**: left derivatives fall on the first factor and right
derivatives on the second. -/
private theorem invariantDeriv_mconvolution (hH : H.HasIntegrableInvPow μ)
    (a b : LieSchwartzFunction I H) (w v : List (GroupLieAlgebra I G)) :
    invariantDeriv w v (⇑a ⋆ₘ[μ] ⇑b) = invariantDeriv w [] a ⋆ₘ[μ] invariantDeriv [] v b := by
  have := FiniteDimensional.completeSpace ℝ E
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨b', hb'⟩ := exists_coe_eq_invariantDeriv [] v b
  have hv : invariantDeriv w v (⇑a ⋆ₘ[μ] ⇑b) = invariantDeriv w [] (⇑a ⋆ₘ[μ] ⇑b') := by
    rw [hb', ← (contMDiff_mconvolution hH a b).2 v]
    simp only [invariantDeriv_def, frameDerivWord_nil]
  -- Write `a * b'` as the inversion of a convolution whose second factor is made from `a`.
  have hinv (c : LieSchwartzFunction I H) :
      ⇑c ⋆ₘ[μ] ⇑b' = fun x ↦ (⇑(inversion b') ⋆ₘ[μ] ⇑(inversion c)) x⁻¹ := by
    funext x
    rw [mconvolution_apply_inv]
    simp only [inversion_apply, inv_inv]
  obtain ⟨a', ha'⟩ := exists_coe_eq_invariantDeriv w [] a
  have ha : invariantDeriv [] (w.map (-·)) ⇑(inversion a) = ⇑(inversion a') := by
    rw [funext (inversion_apply a), invariantDeriv_comp_inv a.contMDiff,
      funext (inversion_apply a'), ha']
    simp
  rw [hv, ← hb', ← ha', hinv a, hinv a',
    invariantDeriv_comp_inv (contMDiff_mconvolution hH (inversion b') (inversion a)).1,
    List.map_nil, (contMDiff_mconvolution hH (inversion b') (inversion a)).2, ha]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
/-- The decay of the convolution of two Schwartz functions. The constant only depends on the height
and the exponent. -/
private theorem exists_forall_pow_mul_mconvolution_le (H : GroupHeight G) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure G), H.HasIntegrableInvPow μ →
      ∀ (a b : LieSchwartzFunction I H) (x : G),
        H x ^ r * ‖(⇑a ⋆ₘ[μ] ⇑b) x‖ ≤ C * (∫ y, H y ^ r * ‖a y‖ ∂μ) * seminorm r [] [] b := by
  obtain ⟨C, hC, hmul⟩ := H.exists_mul_le
  refine ⟨C ^ r, by positivity, fun μ hH a b x ↦ ?_⟩
  have hi : Integrable (fun y ↦ H y ^ r * ‖a y‖) μ := by
    simpa using integrable_pow_mul_invariantDeriv hH r [] [] a
  calc
    H x ^ r * ‖(⇑a ⋆ₘ[μ] ⇑b) x‖ = ‖∫ y, (H x ^ r) • (a y * b (y⁻¹ * x)) ∂μ‖ := by
      rw [integral_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (H.nonneg x) r),
        mconvolution_def]
    _ ≤ ∫ y, C ^ r * (H y ^ r * ‖a y‖) * seminorm r [] [] b ∂μ := by
      refine norm_integral_le_of_norm_le ((hi.const_mul _).mul_const _) (.of_forall fun y ↦ ?_)
      have hb : H (y⁻¹ * x) ^ r * ‖b (y⁻¹ * x)‖ ≤ seminorm r [] [] b := by
        simpa using le_seminorm r [] [] b (y⁻¹ * x)
      have hx : H x ^ r ≤ C ^ r * H y ^ r * H (y⁻¹ * x) ^ r := by
        rw [← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (H.nonneg x) (by simpa [mul_assoc] using hmul y (y⁻¹ * x)) r
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (H.nonneg x) r), norm_mul]
      calc
        H x ^ r * (‖a y‖ * ‖b (y⁻¹ * x)‖)
          ≤ C ^ r * H y ^ r * H (y⁻¹ * x) ^ r * (‖a y‖ * ‖b (y⁻¹ * x)‖) := by gcongr
        _ = C ^ r * (H y ^ r * ‖a y‖) * (H (y⁻¹ * x) ^ r * ‖b (y⁻¹ * x)‖) := by ring
        _ ≤ C ^ r * (H y ^ r * ‖a y‖) * seminorm r [] [] b := by
          have := H.nonneg y
          gcongr
    _ = C ^ r * (∫ y, H y ^ r * ‖a y‖ ∂μ) * seminorm r [] [] b := by
      rw [integral_mul_const, integral_const_mul]

/-- The Schwartz seminorms of a convolution. The constant only depends on the height, the measure
and the exponent. -/
private theorem exists_forall_pow_mul_invariantDeriv_mconvolution_le
    (hH : H.HasIntegrableInvPow μ) (r : ℕ) : ∃ (C : ℝ) (N : ℕ),
      ∀ (w v : List (GroupLieAlgebra I G)) (a b : LieSchwartzFunction I H) (x : G),
        H x ^ r * ‖invariantDeriv w v (⇑a ⋆ₘ[μ] ⇑b) x‖ ≤
          C * seminorm (r + N) w [] a * seminorm r [] v b := by
  obtain ⟨C, hC, hle⟩ := exists_forall_pow_mul_mconvolution_le (I := I) H r
  obtain ⟨N, hN⟩ := GroupHeight.hasIntegrableInvPow_def.1 hH
  refine ⟨C * ∫ g, (H g ^ N)⁻¹ ∂μ, N, fun w v a b x ↦ ?_⟩
  obtain ⟨a', ha'⟩ := exists_coe_eq_invariantDeriv w [] a
  obtain ⟨b', hb'⟩ := exists_coe_eq_invariantDeriv [] v b
  have hb : seminorm r [] [] b' = seminorm r [] v b := by
    simp only [seminorm_apply, invariantDeriv_nil_nil, hb']
  have ha : ∫ y, H y ^ r * ‖a' y‖ ∂μ ≤ seminorm (r + N) w [] a * ∫ g, (H g ^ N)⁻¹ ∂μ := by
    simpa only [ha'] using integral_pow_mul_invariantDeriv_le hN r w [] a
  rw [invariantDeriv_mconvolution hH, ← ha', ← hb']
  refine (hle μ hH a' b' x).trans ?_
  rw [hb]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hC)
    (apply_nonneg _ _)).trans_eq ?_
  ring

end Aux

/-! ### The convolution of Schwartz functions -/

section Convolution

variable [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology G] [BorelSpace G]
  {μ : Measure G}

variable [μ.IsMulLeftInvariant]

/-- The convolution of two Schwartz functions as a Schwartz function: auxiliary to the bilinear map
`TauCeti.LieSchwartzFunction.convolution`. -/
private def convolutionAux (hH : H.HasIntegrableInvPow μ) (a b : LieSchwartzFunction I H) :
    LieSchwartzFunction I H :=
  ofContMDiffMap ⟨⇑a ⋆ₘ[μ] ⇑b, (contMDiff_mconvolution hH a b).1⟩ <|
    mem_schwartzSubmodule.2 fun r w v ↦
      let ⟨_, _, h⟩ := exists_forall_pow_mul_invariantDeriv_mconvolution_le hH r
      ⟨_, h w v a b⟩

private theorem coe_convolutionAux (hH : H.HasIntegrableInvPow μ) (a b : LieSchwartzFunction I H) :
    ⇑(convolutionAux hH a b) = ⇑a ⋆ₘ[μ] ⇑b :=
  coe_ofContMDiffMap _ _

/-- The **convolution** `(a * b) g = ∫ x, a x * b (x⁻¹ * g) ∂μ` of Schwartz functions on a Lie
group, as a `ℂ`-bilinear map. The hypothesis `hH`, that some negative power of the height is
integrable, makes Schwartz functions integrable. -/
def convolution (hH : H.HasIntegrableInvPow μ) :
    LieSchwartzFunction I H →ₗ[ℂ] LieSchwartzFunction I H →ₗ[ℂ] LieSchwartzFunction I H :=
  LinearMap.mk₂ ℂ (convolutionAux hH)
    (fun a₁ a₂ b ↦ ext fun g ↦ by
      simpa only [coe_convolutionAux, FunLike.coe_add, Pi.add_apply] using add_mconvolution_apply
        (integrable_mul_inv_mul hH a₁ b g) (integrable_mul_inv_mul hH a₂ b g))
    (fun c a b ↦ DFunLike.coe_injective <| by
      simp only [coe_convolutionAux, FunLike.coe_smul, smul_mconvolution])
    (fun a b₁ b₂ ↦ ext fun g ↦ by
      simpa only [coe_convolutionAux, FunLike.coe_add, Pi.add_apply] using mconvolution_add_apply
        (integrable_mul_inv_mul hH a b₁ g) (integrable_mul_inv_mul hH a b₂ g))
    (fun c a b ↦ DFunLike.coe_injective <| by
      simp only [coe_convolutionAux, FunLike.coe_smul, mconvolution_smul])

variable (hH : H.HasIntegrableInvPow μ)

/-- The function underlying a convolution of Schwartz functions is the convolution of the
functions. -/
theorem coe_convolution (a b : LieSchwartzFunction I H) :
    ⇑(convolution hH a b) = ⇑a ⋆ₘ[μ] ⇑b := by
  rw [convolution, LinearMap.mk₂_apply, coe_convolutionAux]

/-- The value of a convolution of Schwartz functions. -/
@[simp]
theorem convolution_apply (a b : LieSchwartzFunction I H) (g : G) :
    convolution hH a b g = ∫ x, a x * b (x⁻¹ * g) ∂μ := by
  rw [coe_convolution, mconvolution_def]

/-- **The Schwartz seminorms of a convolution**: left derivatives fall on the first factor, right
derivatives on the second, and the weight is shared between both. The constants only depend on the
height, the measure and the exponent `r`. -/
theorem exists_forall_seminorm_convolution_le (r : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ (w v : List (GroupLieAlgebra I G)) (a b : LieSchwartzFunction I H),
      seminorm r w v (convolution hH a b) ≤ C * seminorm (r + N) w [] a * seminorm r [] v b := by
  obtain ⟨C, N, h⟩ := exists_forall_pow_mul_invariantDeriv_mconvolution_le (I := I) hH r
  refine ⟨C, N, fun w v a b ↦ (seminorm_le_iff r w v _).2 fun g ↦ ?_⟩
  rw [coe_convolution]
  exact h w v a b g

/-- **Convolution of Schwartz functions is jointly continuous.** -/
theorem continuous_convolution :
    Continuous fun p : LieSchwartzFunction I H × LieSchwartzFunction I H ↦
      convolution hH p.1 p.2 :=
  (withSeminorms I H).continuous_bilinear_of_seminorm_le (withSeminorms I H) (withSeminorms I H)
    (convolution hH) fun i ↦ by
      obtain ⟨C, N, h⟩ := exists_forall_seminorm_convolution_le (I := I) hH i.1
      exact ⟨{(i.1 + N, i.2.1, [])}, {(i.1, [], i.2.2)}, C, fun a b ↦ by
        simpa only [Finset.sum_singleton, seminormFamily_apply] using h i.2.1 i.2.2 a b⟩

/-- **Iterated derivatives of a convolution**: left derivatives fall on the first factor and right
derivatives on the second, `L_w R_v (a * b) = L_w a * R_v b`. -/
theorem invariantDeriv_convolution (w v : List (GroupLieAlgebra I G))
    (a b : LieSchwartzFunction I H) :
    invariantDeriv w v (convolution hH a b) =
      invariantDeriv w [] a ⋆ₘ[μ] invariantDeriv [] v b := by
  rw [coe_convolution, invariantDeriv_mconvolution hH]

/-- **Right derivatives of a convolution** fall on the second factor: `R_X (a * b) = a * R_X b`. -/
theorem rightDeriv_convolution (X : GroupLieAlgebra I G) (a b : LieSchwartzFunction I H) :
    rightDeriv X (convolution hH a b) = convolution hH a (rightDeriv X b) := by
  have h (f : LieSchwartzFunction I H) : ⇑(rightDeriv X f) = invariantDeriv [] [X] f := by
    rw [coe_rightDeriv, invariantDeriv_cons_right f.contMDiff, invariantDeriv_nil_nil]
  rw [← DFunLike.coe_fn_eq, h, invariantDeriv_convolution, invariantDeriv_nil_nil,
    coe_convolution, h]

/-- **Left derivatives of a convolution** fall on the first factor: `L_X (a * b) = L_X a * b`. -/
theorem leftDeriv_convolution [CompleteSpace E] (X : GroupLieAlgebra I G)
    (a b : LieSchwartzFunction I H) :
    leftDeriv X (convolution hH a b) = convolution hH (leftDeriv X a) b := by
  have h (f : LieSchwartzFunction I H) : ⇑(leftDeriv X f) = invariantDeriv [X] [] f := by
    rw [coe_leftDeriv, invariantDeriv_cons_left, invariantDeriv_nil_nil]
  rw [← DFunLike.coe_fn_eq, h, invariantDeriv_convolution, invariantDeriv_nil_nil,
    coe_convolution, h]

/-- Right translation of a convolution translates the second factor. -/
theorem rightTranslate_convolution (y : G) (a b : LieSchwartzFunction I H) :
    rightTranslate y (convolution hH a b) = convolution hH a (rightTranslate y b) :=
  ext fun g ↦ by
    simpa only [rightTranslate_apply, coe_convolution, funext (rightTranslate_apply y b)] using
      congrFun (mconvolution_comp_mul_right y) g

/-- Left translation of a convolution translates the first factor. -/
theorem leftTranslate_convolution (y : G) (a b : LieSchwartzFunction I H) :
    leftTranslate y (convolution hH a b) = convolution hH (leftTranslate y a) b := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  ext g
  simpa only [leftTranslate_apply, coe_convolution, funext (leftTranslate_apply y a)] using
    congrFun (mconvolution_comp_mul_left y⁻¹) g

/-- Complex conjugation distributes over convolution: `conj (a * b) = conj a * conj b`. -/
theorem conj_convolution (a b : LieSchwartzFunction I H) :
    conj (convolution hH a b) = convolution hH (conj a) (conj b) := by
  ext g
  simp only [conj_apply, convolution_apply, ← integral_conj, map_mul]

/-- Inversion reverses convolution. -/
theorem inversion_convolution [CompleteSpace E] (a b : LieSchwartzFunction I H) :
    inversion (convolution hH a b) = convolution hH (inversion b) (inversion a) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  ext g
  rw [inversion_apply, coe_convolution, coe_convolution, mconvolution_apply_inv,
    funext (inversion_apply a), funext (inversion_apply b)]

/-- **The involution reverses convolution**: `(a * b)^* = b^* * a^*`. -/
theorem involution_convolution [CompleteSpace E] (a b : LieSchwartzFunction I H) :
    involution (convolution hH a b) = convolution hH (involution b) (involution a) := by
  simp only [involution_eq_conj_inversion, inversion_convolution, conj_convolution]

/-- Convolution commutes with the change of the height. If `H'` is polynomially dominated by `H`
and has an integrable negative power, then so has `H`. -/
theorem changeHeight_convolution (hH' : H'.HasIntegrableInvPow μ) (h : HasModerateGrowth ⇑H ⇑H')
    (a b : LieSchwartzFunction I H) :
    changeHeight h (convolution (hH'.of_hasModerateGrowth h) a b) =
      convolution hH' (changeHeight h a) (changeHeight h b) := by
  ext g
  simp only [changeHeight_apply, convolution_apply]

/-- **Convolution of Schwartz functions is associative.** -/
theorem convolution_assoc (a b c : LieSchwartzFunction I H) :
    convolution hH (convolution hH a b) c = convolution hH a (convolution hH b c) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := hH.sigmaFinite
  ext g
  simp only [coe_convolution]
  refine mconvolution_assoc_apply <| ((a.integrable hH).mul_prod (b.integrable hH)).mul_bdd
    (c := seminorm 0 [] [] c) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun p ↦ by simpa using norm_apply_le 0 c _)

/-- The integral is multiplicative on convolutions of Schwartz functions. -/
theorem integral_convolution (a b : LieSchwartzFunction I H) :
    ∫ g, convolution hH a b g ∂μ = (∫ g, a g ∂μ) * ∫ g, b g ∂μ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := hH.sigmaFinite
  rw [coe_convolution]
  exact integral_mconvolution (a.integrable hH) (b.integrable hH)

/-- **The inclusion of the test functions is multiplicative.** -/
theorem ofTestFunction_convolution [IsFiniteMeasureOnCompacts μ] (a b : LieTestFunction I G) :
    ofTestFunction I H (LieTestFunction.convolution μ a b) =
      convolution hH (ofTestFunction I H a) (ofTestFunction I H b) := by
  ext g
  simp only [ofTestFunction_apply, convolution_apply, LieTestFunction.convolution_apply]

end Convolution

end TauCeti.LieSchwartzFunction
