/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Analysis.Complex.Euclidean.Four
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The cuspidal minimal surface `z ↦ (z², z³)`

Identify `ℂ²` with `ℝ⁴` by `TauCeti.complexProdToEuclideanFour`. The map `cusp z = (z², z³)` is
a proper closed embedding of `ℂ` into `ℝ⁴` whose image is the complex cuspidal curve
`{(a, b) : a³ = b²}`. Removing the origin, it is a proper closed embedding of the punctured plane
into the punctured space, and the closure of the image of the punctured plane is the whole
cuspidal curve: it adds exactly the origin. Its coordinates are harmonic, and it is conformal
with `⟨d cusp v, d cusp w⟩ = (4|z|² + 9|z|⁴) ⟨v, w⟩`, so the induced metric is
`(4|z|² + 9|z|⁴)|dz|²`, nondegenerate away from the origin.

The cusp is the standard example showing that the removable-singularity theorem for minimal
surfaces needs codimension one: the punctured surface is a properly embedded minimal surface in a
punctured ball of `ℝ⁴`, but its closure is not a smooth surface at the origin.

## Main definitions

* `TauCeti.Manifold.Cusp.cusp`: the map `z ↦ (z², z³)` into `ℝ⁴`.
* `TauCeti.Manifold.Cusp.cuspCurve`: the cuspidal curve `{a³ = b²}` in `ℝ⁴`.

## Main results

* `TauCeti.Manifold.Cusp.isClosedEmbedding_cusp`, `TauCeti.Manifold.Cusp.isProperMap_cusp`: the
  map is a proper closed embedding of `ℂ`.
* `TauCeti.Manifold.Cusp.isClosedEmbedding_restrictPreimage_cusp`: it is a closed embedding of
  the punctured plane into the punctured space.
* `TauCeti.Manifold.Cusp.range_cusp`, `TauCeti.Manifold.Cusp.closure_image_cusp_compl_zero`: the
  closure of the punctured image is the cuspidal curve.
* `TauCeti.Manifold.Cusp.inner_fderiv_cusp`: the induced metric `(4|z|² + 9|z|⁴)|dz|²`.
* `TauCeti.Manifold.Cusp.injective_fderiv_cusp`: the map is an immersion away from the origin.
* `TauCeti.Manifold.Cusp.harmonicAt_cusp`: the coordinates are harmonic.

## References

* T. H. Colding and W. P. Minicozzi II, *A course in minimal surfaces*, Chapter 1.
-/

public noncomputable section

open Complex Filter Function InnerProductSpace Metric Set Topology WithLp
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.Manifold.Cusp

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-- The cuspidal map `z ↦ (z², z³)`, in the real coordinates of `ℂ² = ℝ⁴`. -/
@[expose] def cusp (z : ℂ) : E₄ := complexProdToEuclideanFour (toLp 2 (z ^ 2, z ^ 3))

/-- The defining formula of `cusp`. -/
theorem cusp_def (z : ℂ) : cusp z = complexProdToEuclideanFour (toLp 2 (z ^ 2, z ^ 3)) := rfl

/-- `|cusp z|² = |z|⁴ + |z|⁶`. -/
theorem norm_cusp_sq (z : ℂ) : ‖cusp z‖ ^ 2 = ‖z‖ ^ 4 + ‖z‖ ^ 6 := by
  rw [cusp, LinearIsometryEquiv.norm_map, prod_norm_sq_eq_of_L2, toLp_fst, toLp_snd, norm_pow,
    norm_pow]
  ring

/-- The cuspidal map vanishes only at the origin. -/
theorem cusp_eq_zero_iff {z : ℂ} : cusp z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖cusp z‖), norm_cusp_sq]
  constructor
  · intro h
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (by
      nlinarith [pow_nonneg (norm_nonneg z) 4, pow_nonneg (norm_nonneg z) 6]))
  · rintro rfl
    simp

/-- The cuspidal map is injective: `z = z³ / z²` away from the origin. -/
theorem injective_cusp : Injective cusp := by
  intro z w h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((toLp_injective 2).eq_iff.1
    (complexProdToEuclideanFour.injective h))
  by_cases hz : z = 0
  · subst hz
    exact (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by simpa using h2.symm)).symm
  have hw : w ≠ 0 := by
    rintro rfl
    exact hz (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by simpa using h2))
  calc
    z = z ^ 3 / z ^ 2 := by field_simp
    _ = w ^ 3 / w ^ 2 := by simp only at h2 h3; rw [h2, h3]
    _ = w := by field_simp

/-- The real-linear map `ℂ × ℂ → ℝ⁴` underlying `complexProdToEuclideanFour`. -/
private def complexProdL : ℂ × ℂ →L[ℝ] E₄ :=
  complexProdToEuclideanFour.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap

private theorem complexProdL_apply (p : ℂ × ℂ) :
    complexProdL p = complexProdToEuclideanFour (toLp 2 p) := rfl

private theorem cusp_eq_comp : cusp = complexProdL ∘ fun z : ℂ ↦ (z ^ 2, z ^ 3) := rfl

/-- The cuspidal map is smooth. -/
theorem contDiff_cusp {n : WithTop ℕ∞} : ContDiff ℝ n cusp := by
  rw [cusp_eq_comp]
  exact complexProdL.contDiff.comp
    (((contDiff_id.pow 2).prodMk (contDiff_id.pow 3) :
      ContDiff ℂ n fun z : ℂ ↦ (z ^ 2, z ^ 3)).restrict_scalars ℝ)

/-- The cuspidal map is continuous. -/
theorem continuous_cusp : Continuous cusp :=
  contDiff_cusp (n := 0).continuous

/-- The cuspidal map is proper: `|cusp z| ≥ |z|²`. -/
theorem isProperMap_cusp : IsProperMap cusp := by
  refine isProperMap_iff_tendsto_cocompact.2 ⟨continuous_cusp, ?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := E₄), ← comap_norm_atTop, tendsto_comap_iff]
  refine tendsto_atTop_mono (fun z ↦ ?_)
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  have h := norm_cusp_sq z
  simp only [Function.comp_apply]
  nlinarith [norm_nonneg (cusp z), norm_nonneg z, pow_nonneg (norm_nonneg z) 6,
    sq_nonneg (‖cusp z‖ - ‖z‖ ^ 2)]

/-- The cuspidal map is a closed embedding of `ℂ` into `ℝ⁴`. -/
theorem isClosedEmbedding_cusp : IsClosedEmbedding cusp :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_cusp injective_cusp
    isProperMap_cusp.isClosedMap

/-- The cuspidal map sends exactly the punctured plane to the punctured space. -/
theorem preimage_cusp_compl_zero : cusp ⁻¹' {0}ᶜ = {0}ᶜ := by
  ext z
  simp [cusp_eq_zero_iff]

/-- **A proper embedding of the punctured plane into the punctured space.** Restricted to the
complement of the origin, the cuspidal map is a closed embedding of `ℂ ∖ {0}` into `ℝ⁴ ∖ {0}`. -/
theorem isClosedEmbedding_restrictPreimage_cusp :
    IsClosedEmbedding (({0}ᶜ : Set E₄).restrictPreimage cusp) :=
  isClosedEmbedding_cusp.restrictPreimage _

/-- Restricted to the complement of the origin, the cuspidal map is proper. -/
theorem isProperMap_restrictPreimage_cusp :
    IsProperMap (({0}ᶜ : Set E₄).restrictPreimage cusp) :=
  isClosedEmbedding_restrictPreimage_cusp.isProperMap

/-- A point of the cusp lies in the ball of radius `ρ ≥ 0` iff `|z|⁴ + |z|⁶ < ρ²`. -/
theorem cusp_mem_ball_zero_iff {z : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cusp z ∈ ball (0 : E₄) ρ ↔ ‖z‖ ^ 4 + ‖z‖ ^ 6 < ρ ^ 2 := by
  rw [mem_ball_zero_iff, ← norm_cusp_sq, sq_lt_sq₀ (norm_nonneg _) hρ]

/-- The complex cuspidal curve `{(a, b) ∈ ℂ² : a³ = b²}`, as a subset of `ℝ⁴`. -/
@[expose] def cuspCurve : Set E₄ :=
  {x | (ofLp (complexProdToEuclideanFour.symm x)).1 ^ 3 =
    (ofLp (complexProdToEuclideanFour.symm x)).2 ^ 2}

/-- The cuspidal map parametrizes the cuspidal curve. -/
theorem range_cusp : range cusp = cuspCurve := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ℂ × ℂ, complexProdToEuclideanFour (toLp 2 p) = x :=
    ⟨ofLp (complexProdToEuclideanFour.symm x), by
      rw [toLp_ofLp, LinearIsometryEquiv.apply_symm_apply]⟩
  simp only [cuspCurve, mem_ofPred_eq, LinearIsometryEquiv.symm_apply_apply, mem_range, cusp,
    complexProdToEuclideanFour.injective.eq_iff, (toLp_injective 2).eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    ring
  · intro hx
    by_cases ha : a = 0
    · subst ha
      have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by simpa using hx.symm)
      exact ⟨0, by simp, by simp [hb]⟩
    · refine ⟨b / a, ?_, ?_⟩
      · field_simp
        rw [← hx]
      · field_simp
        rw [show b ^ 3 = b * b ^ 2 by ring, ← hx]

/-- **The closure of the punctured cusp is the cuspidal curve.** The closure of the image of
`ℂ ∖ {0}` is the image of `ℂ`, which adds exactly the origin. -/
theorem closure_image_cusp_compl_zero : closure (cusp '' {0}ᶜ) = cuspCurve := by
  rw [← range_cusp]
  apply subset_antisymm
  · exact closure_minimal (image_subset_range _ _) isClosedEmbedding_cusp.isClosed_range
  · rw [← image_univ, ← closure_compl_singleton (0 : ℂ)]
    exact image_closure_subset_closure_image continuous_cusp

/-- The real inner product of `ℂ` rescales by `|α|²` under multiplication by `α`. -/
private theorem inner_mul_mul (α v w : ℂ) : ⟪α * v, α * w⟫_ℝ = ‖α‖ ^ 2 * ⟪v, w⟫_ℝ := by
  have h : α * w * conj (α * v) = (Complex.normSq α : ℂ) * (w * conj v) := by
    rw [map_mul, ← Complex.mul_conj]
    ring
  rw [Complex.inner, Complex.inner, h, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

private theorem hasFDerivAt_cusp (z : ℂ) : HasFDerivAt cusp (complexProdL.comp
    (((2 * z) • (1 : ℂ →L[ℝ] ℂ)).prod ((3 * z ^ 2) • (1 : ℂ →L[ℝ] ℂ)))) z := by
  have h2 := (hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ
  have h3 := (hasDerivAt_pow 3 z).hasFDerivAt.restrictScalars ℝ
  rw [cusp_eq_comp]
  refine (complexProdL.hasFDerivAt.comp z (h2.prodMk h3)).congr_fderiv ?_
  ext v
  simp [mul_comm]

/-- The derivative of the cuspidal map: `d cusp(z) v = (2 z v, 3 z² v)`. -/
theorem fderiv_cusp_apply (z v : ℂ) :
    fderiv ℝ cusp z v = complexProdToEuclideanFour (toLp 2 (2 * z * v, 3 * z ^ 2 * v)) := by
  rw [(hasFDerivAt_cusp z).fderiv]
  simp [complexProdL_apply]

/-- **The induced metric is `(4|z|² + 9|z|⁴)|dz|²`.** The cuspidal map is conformal. -/
theorem inner_fderiv_cusp (z v w : ℂ) :
    ⟪fderiv ℝ cusp z v, fderiv ℝ cusp z w⟫_ℝ = (4 * ‖z‖ ^ 2 + 9 * ‖z‖ ^ 4) * ⟪v, w⟫_ℝ := by
  rw [fderiv_cusp_apply, fderiv_cusp_apply, LinearIsometryEquiv.inner_map_map, prod_inner_apply,
    ofLp_toLp, ofLp_toLp, inner_mul_mul, inner_mul_mul, norm_mul, norm_mul, norm_pow]
  norm_num
  ring

/-- Away from the origin the cuspidal map is an immersion. -/
theorem injective_fderiv_cusp {z : ℂ} (hz : z ≠ 0) : Injective (fderiv ℝ cusp z) := by
  intro v w h
  simp only [fderiv_cusp_apply, complexProdToEuclideanFour.injective.eq_iff,
    (toLp_injective 2).eq_iff, Prod.mk.injEq] at h
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hz) h.1

/-- The coordinates of the cuspidal map are harmonic: they are real and imaginary parts of the
holomorphic functions `z²` and `z³`. -/
theorem harmonicAt_cusp (z : ℂ) : HarmonicAt cusp z := by
  rw [cusp_eq_comp]
  exact ((((contDiff_id.pow 2).prodMk (contDiff_id.pow 3) :
    ContDiff ℂ 2 fun z : ℂ ↦ (z ^ 2, z ^ 3)).contDiffAt).harmonicAt).comp_CLM complexProdL

end TauCeti.Manifold.Cusp
