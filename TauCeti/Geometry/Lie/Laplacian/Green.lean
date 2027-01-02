/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Laplacian.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Constancy
import TauCeti.Geometry.Lie.InvariantVectorField.Integral
import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Green's identity for the Laplacian of a compact Lie group

Let `G` be a compact Lie group, connected or not, with an `Ad`-invariant inner product `B` on its
Lie algebra (`TauCeti.AdInvariantInner`), let `Δ` be its Laplacian and `(Xᵢ)` a `B`-orthonormal
basis. Write `R_X f` for the derivative of `f` along the left-invariant vector field of `X`.
Integrating by parts against a right-invariant measure `μ`, such as the Haar probability measure,
gives **Green's identity**
`∫ ⟪f, Δ h⟫ dμ = -∑ᵢ ∫ ⟪R_{Xᵢ} f, R_{Xᵢ} h⟫ dμ`.
So `Δ` is symmetric and nonpositive on `C²` functions, and `Δ f = 0` exactly when `f` is locally
constant. On a disconnected group the kernel of `Δ` contains functions which are not constant, such
as the determinant on `O(2)`.

## Main results

* `TauCeti.AdInvariantInner.integral_bilinear_laplacian_right`: Green's identity for a continuous
  bilinear map in place of the inner product.
* `TauCeti.AdInvariantInner.integral_bilinear_laplacian_left_eq_right`: `Δ` is symmetric with
  respect to every continuous bilinear map.
* `TauCeti.AdInvariantInner.integral_inner_laplacian_right`,
  `TauCeti.AdInvariantInner.integral_conj_mul_laplacian`: Green's identity for functions with values
  in an inner product space, and for scalar functions.
* `TauCeti.AdInvariantInner.integral_inner_laplacian_left_eq_right`: `Δ` is symmetric.
* `TauCeti.AdInvariantInner.integral_inner_laplacian_self`,
  `TauCeti.AdInvariantInner.re_integral_inner_laplacian_self_nonpos`: `-Δ` is nonnegative.
* `TauCeti.AdInvariantInner.laplacian_eq_zero_iff`: the kernel of `Δ` on `C²` functions consists of
  the locally constant functions.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics 222, Springer, 2015, §10.2, for the Casimir element, whose action on functions is `Δ`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Pointwise

namespace TauCeti

namespace AdInvariantInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  (B : AdInvariantInner I G)

section Integral

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulRightInvariant]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Basis ι ℝ (GroupLieAlgebra I G)) (hb : ∀ i j, B.form (b i) (b j) = if i = j then 1 else 0)

/-- For an infinite right-invariant measure on a compact group, no continuous function other than
zero is integrable, so the Bochner integral of every continuous function is zero. -/
private theorem integral_eq_zero_of_not_isFiniteMeasure [IsTopologicalGroup G] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hμ : ¬IsFiniteMeasure μ) {u : G → F}
    (hu : Continuous u) : ∫ g, u g ∂μ = 0 := by
  by_contra h
  have hui : Integrable u μ := .of_integral_ne_zero h
  obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h0
    exact h (by simp [h0])
  have hx' : 0 < ‖u x‖ / 2 := half_pos (norm_pos_iff.2 hx)
  let V : Set G := {y | ‖u x‖ / 2 < ‖u y‖}
  have hV : IsOpen V := isOpen_lt continuous_const hu.norm
  have hVμ : μ.inv V⁻¹ ≠ ⊤ := by
    rw [Measure.inv_apply, inv_inv]
    exact (hui.measure_norm_gt_lt_top hx').ne
  have htop := measure_lt_top_of_isCompact_of_isMulLeftInvariant V⁻¹ hV.inv
    ⟨x⁻¹, Set.inv_mem_inv.2 (half_lt_self (norm_pos_iff.2 hx))⟩ hVμ isCompact_univ
  rw [Measure.inv_apply, Set.inv_univ] at htop
  exact hμ ⟨htop⟩

section Bilinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  (L : F →L[ℝ] F' →L[ℝ] F'') {f : G → F} {h : G → F'}

include hb in
/-- **Green's identity** for a continuous bilinear map `L`:
`∫ L(f, Δ h) dμ = -∑ᵢ ∫ L(R_{Xᵢ} f, R_{Xᵢ} h) dμ` for a `B`-orthonormal basis `(Xᵢ)`, a
right-invariant measure `μ` on a compact Lie group, a `C¹` function `f` and a `C²` function `h`. -/
theorem integral_bilinear_laplacian_right (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    (hh : ContMDiff I 𝓘(ℝ, F') 2 h) :
    ∫ g, L (f g) (B.laplacian h g) ∂μ =
      -∑ i, ∫ g, L (frameDeriv I mulInvariantVectorField (b i) f g)
        (frameDeriv I mulInvariantVectorField (b i) h g) ∂μ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have hV {k : WithTop ℕ∞} (hk : k ≤ ∞) (X : GroupLieAlgebra I G) :
      ContMDiff I I.tangent k (fun g : G ↦ (mulInvariantVectorField X g : TangentBundle I G)) :=
    (contMDiff_mulInvariantVectorField_infty X).of_le hk
  have hf' (i : ι) : Continuous (frameDeriv I mulInvariantVectorField (b i) f) :=
    (hf.frameDeriv_of_add_one_le (m := 0) (hV (by simp) _) (by simp)).continuous
  have hh' (i : ι) :
      ContMDiff I 𝓘(ℝ, F') 1 (frameDeriv I mulInvariantVectorField (b i) h) :=
    hh.frameDeriv_of_add_one_le (hV (by simp) _) (by norm_num)
  have hh'' (i : ι) : Continuous (frameDeriv I mulInvariantVectorField (b i)
      (frameDeriv I mulInvariantVectorField (b i) h)) :=
    ((hh' i).frameDeriv_of_add_one_le (m := 0) (hV (by simp) _) (by simp)).continuous
  by_cases hμ : IsFiniteMeasure μ
  swap
  · have hzero {u : G → F} {v : G → F'} (hu : Continuous u) (hv : Continuous v) :
        ∫ g, L (u g) (v g) ∂μ = 0 :=
      integral_eq_zero_of_not_isFiniteMeasure hμ ((L.continuous.comp hu).clm_apply hv)
    have hΔh := (B.contMDiff_laplacian hh (m := 0) (by simp) (by simp)).continuous
    simp only [hzero hf.continuous hΔh, hzero (hf' _) (hh' _).continuous,
      Finset.sum_const_zero, neg_zero]
  have hint {u : G → F} {v : G → F'} (hu : Continuous u) (hv : Continuous v) :
      Integrable (fun g ↦ L (u g) (v g)) μ :=
    ((L.continuous.comp hu).clm_apply hv).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [B.laplacian_eq_sum b hb hh, Finset.sum_apply, map_sum]
  rw [integral_finsetSum _ fun i _ ↦ hint hf.continuous (hh'' i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_bilinear_frameDeriv_mulInvariantVectorField_right_eq_neg_left L
      (hint (hf' i) (hh' i).continuous) (hint hf.continuous (hh'' i))
      (hint hf.continuous (hh' i).continuous) (hf.mdifferentiable one_ne_zero)
      ((hh' i).mdifferentiable one_ne_zero)

/-- **The Laplacian is symmetric** with respect to every continuous bilinear map `L`:
`∫ L(Δ f, h) dμ = ∫ L(f, Δ h) dμ` for `C²` functions `f` and `h` on a compact Lie group. -/
theorem integral_bilinear_laplacian_left_eq_right (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hh : ContMDiff I 𝓘(ℝ, F') 2 h) :
    ∫ g, L (B.laplacian f g) (h g) ∂μ = ∫ g, L (f g) (B.laplacian h g) ∂μ := by
  obtain ⟨b, hb⟩ := B.exists_basis_orthonormal
  have hflip := B.integral_bilinear_laplacian_right (μ := μ) b hb L.flip
    (hh.of_le one_le_two) hf
  simp only [ContinuousLinearMap.flip_apply] at hflip
  rw [hflip, B.integral_bilinear_laplacian_right b hb L (hf.of_le one_le_two) hh]

end Bilinear

section Inner

variable {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedSpace ℝ F] {f h : G → F}

include hb in
/-- **Green's identity**: `∫ ⟪f, Δ h⟫ dμ = -∑ᵢ ∫ ⟪R_{Xᵢ} f, R_{Xᵢ} h⟫ dμ` for a `B`-orthonormal
basis `(Xᵢ)`, a right-invariant measure `μ` on a compact Lie group, a `C¹` function `f` and a `C²`
function `h` with values in a real or complex inner product space. -/
theorem integral_inner_laplacian_right (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    (hh : ContMDiff I 𝓘(ℝ, F) 2 h) :
    ∫ g, ⟪f g, B.laplacian h g⟫_𝕜 ∂μ =
      -∑ i, ∫ g, ⟪frameDeriv I mulInvariantVectorField (b i) f g,
        frameDeriv I mulInvariantVectorField (b i) h g⟫_𝕜 ∂μ := by
  simpa only [IsBoundedBilinearMap.toContinuousLinearMap_apply] using
    B.integral_bilinear_laplacian_right (μ := μ) b hb
      (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := F)).toContinuousLinearMap hf hh

/-- **The Laplacian is symmetric**: `∫ ⟪Δ f, h⟫ dμ = ∫ ⟪f, Δ h⟫ dμ` for `C²` functions `f` and `h`
on a compact Lie group with values in a real or complex inner product space. -/
theorem integral_inner_laplacian_left_eq_right (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hh : ContMDiff I 𝓘(ℝ, F) 2 h) :
    ∫ g, ⟪B.laplacian f g, h g⟫_𝕜 ∂μ = ∫ g, ⟪f g, B.laplacian h g⟫_𝕜 ∂μ := by
  simpa only [IsBoundedBilinearMap.toContinuousLinearMap_apply] using
    B.integral_bilinear_laplacian_left_eq_right (μ := μ)
      (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := F)).toContinuousLinearMap hf hh

include hb in
/-- **The Dirichlet form of the Laplacian**: `∫ ⟪f, Δ f⟫ dμ = -∑ᵢ ∫ ‖R_{Xᵢ} f‖² dμ` for a
`B`-orthonormal basis `(Xᵢ)` and a `C²` function `f` on a compact Lie group. -/
theorem integral_inner_laplacian_self (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    ∫ g, ⟪f g, B.laplacian f g⟫_𝕜 ∂μ =
      -((∑ i, ∫ g, ‖frameDeriv I mulInvariantVectorField (b i) f g‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  rw [B.integral_inner_laplacian_right b hb (hf.of_le one_le_two) hf, RCLike.ofReal_sum]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal]

/-- **`-Δ` is nonnegative**: `Re ∫ ⟪f, Δ f⟫ dμ ≤ 0` for a `C²` function `f` on a compact Lie group
with values in a real or complex inner product space. -/
theorem re_integral_inner_laplacian_self_nonpos (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    RCLike.re (∫ g, ⟪f g, B.laplacian f g⟫_𝕜 ∂μ) ≤ 0 := by
  obtain ⟨b, hb⟩ := B.exists_basis_orthonormal
  rw [B.integral_inner_laplacian_self b hb hf, map_neg, RCLike.ofReal_re, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun g ↦ sq_nonneg _

include hb in
/-- **Green's identity for scalar functions**:
`∫ conj(f) Δ h dμ = -∑ᵢ ∫ conj(R_{Xᵢ} f) (R_{Xᵢ} h) dμ` for a `B`-orthonormal basis `(Xᵢ)`, a
right-invariant measure `μ` on a compact Lie group, a `C¹` function `f` and a `C²` function `h`. -/
theorem integral_conj_mul_laplacian {f h : G → 𝕜} (hf : ContMDiff I 𝓘(ℝ, 𝕜) 1 f)
    (hh : ContMDiff I 𝓘(ℝ, 𝕜) 2 h) :
    ∫ g, conj (f g) * B.laplacian h g ∂μ =
      -∑ i, ∫ g, conj (frameDeriv I mulInvariantVectorField (b i) f g) *
        frameDeriv I mulInvariantVectorField (b i) h g ∂μ := by
  simpa only [RCLike.inner_apply'] using
    B.integral_inner_laplacian_right (𝕜 := 𝕜) (μ := μ) b hb hf hh

end Inner

end Integral

/-! ### The kernel -/

section Kernel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The invariant derivatives of a real harmonic function vanish, by Green's identity. -/
private theorem frameDeriv_eq_zero_of_laplacian_eq_zero {f : G → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (h : B.laplacian f = 0) (X : GroupLieAlgebra I G) :
    frameDeriv I mulInvariantVectorField X f = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨b, hb⟩ := B.exists_basis_orthonormal
  have hcont (i) : Continuous (frameDeriv I mulInvariantVectorField (b i) f) :=
    (hf.frameDeriv_of_add_one_le (m := 0)
      ((contMDiff_mulInvariantVectorField_infty (b i)).of_le (by simp)) (by simp)).continuous
  have hsum : ∑ i, ∫ g, ‖frameDeriv I mulInvariantVectorField (b i) f g‖ ^ 2 ∂haarProb G = 0 := by
    simpa [h] using B.integral_inner_laplacian_self (𝕜 := ℝ) (μ := haarProb G) b hb hf
  have hzero (i) : frameDeriv I mulInvariantVectorField (b i) f = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      integral_nonneg fun g ↦ sq_nonneg _).1 hsum i (Finset.mem_univ i)
    have hsq : Continuous fun g ↦ ‖frameDeriv I mulInvariantVectorField (b i) f g‖ ^ 2 :=
      (hcont i).norm.pow 2
    have hae := (integral_eq_zero_iff_of_nonneg (fun g ↦ sq_nonneg _)
      (hsq.integrable_of_hasCompactSupport (.of_compactSpace _))).1 hi
    funext g
    simpa using congrFun (hsq.ae_eq_iff_eq (haarProb G) continuous_zero |>.1 hae) g
  rw [frameDeriv_mulInvariantVectorField_eq_sum_basis b]
  simp only [hzero, smul_zero, Finset.sum_const_zero]

/-- **The kernel of the Laplacian**: on a compact Lie group, connected or not, a `C²` function with
values in a real normed space satisfies `Δ f = 0` if and only if it is locally constant. -/
theorem laplacian_eq_zero_iff {f : G → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) :
    B.laplacian f = 0 ↔ IsLocallyConstant f := by
  refine ⟨fun h ↦ ?_, B.laplacian_eq_zero_of_isLocallyConstant⟩
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  have hfd := hf.mdifferentiable two_ne_zero
  refine (isLocallyConstant_iff_frameDeriv_mulInvariantVectorField_eq_zero hfd).2 fun X ↦
    funext fun g ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  have hφ : B.laplacian (φ ∘ f) = 0 := by
    rw [B.laplacian_clm_comp φ hf, h]
    exact funext fun _ ↦ map_zero φ
  have hX := B.frameDeriv_eq_zero_of_laplacian_eq_zero (φ.contMDiff.comp hf) hφ X
  rw [frameDeriv_clm_comp _ X φ hfd] at hX
  exact congrFun hX g

end Kernel

end AdInvariantInner

end TauCeti
