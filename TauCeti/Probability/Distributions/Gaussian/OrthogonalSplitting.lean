/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Projection
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.SecondOrder

/-!
# Orthogonal splitting of the standard Gaussian measure

For a subspace `F` of a finite-dimensional real inner product space `E`, the standard Gaussian
`stdGaussian E` is the image of the product `stdGaussian F ⊗ stdGaussian Fᗮ` under the addition
map `F × Fᗮ → E`, `(y, z) ↦ y + z`. Equivalently, the pair of orthogonal projections onto `F`
and `Fᗮ` has the product law. This is the form in which Fubini over `Fᗮ` is applied to `γ_E`.

In one dimension: the coordinate `⟪x, ν⟫` along a vector `ν` has law `gaussianReal 0 ‖ν‖²`
under `stdGaussian E`, so for a unit vector `ν` the half-space `{x | ⟪x, ν⟫ < s}` has measure
`Φ(s) = cdf (gaussianReal 0 1) s`, and for `ν ≠ 0` the hyperplane `{x | ⟪x, ν⟫ = 0}` is null.
More generally, the coordinates along an orthonormal family are independent standard Gaussians.

Over `𝕜 = ℝ` or `ℂ`, two vectors of equal norm are related by a `𝕜`-linear isometry, which is a
real isometry and so preserves `stdGaussian E`. Hence the law of the scalar `⟪g, v⟫_𝕜` depends on
`v` only through `‖v‖`; over `ℂ` this says that a circular complex Gaussian coordinate is rotation
invariant. Consequently, for every real `r`, the integral of `‖⟪g, v⟫_𝕜‖ₑ ^ r` is `‖v‖ₑ ^ r` times
the same integral for a unit vector, a constant that is positive and, for `r ≥ 0`, finite. These
identities turn a norm into an average of scalar moduli.

## Main declarations

* `Submodule.map_orthogonalProjectionOnto_prod_stdGaussian`: the joint law of the projections
  onto `F` and `Fᗮ` is `stdGaussian F ⊗ stdGaussian Fᗮ`.
* `Submodule.map_add_prod_stdGaussian`: the addition map carries
  `stdGaussian F ⊗ stdGaussian Fᗮ` to `stdGaussian E`.
* `Submodule.stdGaussian_preimage_orthogonalProjectionOnto`: for any `U ⊆ F`, the cylinder
  `U ⊕ Fᗮ`, the preimage of `U` under the orthogonal projection onto `F` (see
  `Submodule.preimage_orthogonalProjectionOnto_eq`), has Gaussian measure `γ_F(U)`.
* `LinearIsometry.stdGaussian_preimage_adjoint`: more generally, for a linear isometric embedding
  `ι : F → E` and any `S ⊆ F`, the preimage of `S` under the adjoint of `ι` has Gaussian measure
  `γ_F(S)`.
* `TauCeti.Probability.map_inner_stdGaussian`: the law of `⟪x, ν⟫` is `gaussianReal 0 ‖ν‖²`,
  and `gaussianReal 0 1` for a unit vector (`map_inner_stdGaussian_of_norm_eq_one`).
* `TauCeti.Probability.stdGaussian_real`: the standard Gaussian on `ℝ` is `gaussianReal 0 1`.
* `TauCeti.Probability.map_const_mul_stdGaussian_real`: scaling it by `c` gives
  `gaussianReal 0 (c ^ 2)`.
* `TauCeti.Probability.map_cdf_inner_stdGaussian_of_norm_eq_one`: for a unit vector `ν`, the
  level `Φ ⟪x, ν⟫` is uniform on `[0, 1]`.
* `TauCeti.Probability.map_inner_stdGaussian_eq_of_norm_eq`: the law of `⟪g, v⟫_𝕜` depends only
  on `‖v‖`, and `TauCeti.Probability.lintegral_eNorm_inner_rpow_stdGaussian` gives its absolute
  moments as `‖v‖ₑ ^ r` times those for a unit vector.
* `TauCeti.Probability.stdGaussian_setOf_inner_eq`: affine hyperplanes `{x | ⟪x, ν⟫ = a}` are
  null.
* `Orthonormal.map_inner_stdGaussian`: the coordinates `⟪x, e i⟫` along an orthonormal family `e`
  have the standard Gaussian law of `EuclideanSpace ℝ ι`.
* `TauCeti.Probability.measureReal_stdGaussian_setOf_inner_lt`,
  `TauCeti.Probability.measureReal_stdGaussian_setOf_inner_le`: for a unit vector `ν`, the open
  and the closed half-spaces `{x | ⟪x, ν⟫ < s}` and `{x | ⟪x, ν⟫ ≤ s}` have measure `Φ(s)`.
* `TauCeti.Probability.measureReal_stdGaussian_setOf_inner_add_smul_le`: for `σ ≠ 0`, the
  shifted and scaled half-space `{z | ⟪x + σ • z, ν⟫ ≤ s}` has measure `Φ ((s - ⟪x, ν⟫) / |σ|)`.

## References

* E. Milman and J. Neeman, *The Gaussian double-bubble and multi-bubble conjectures*,
  Ann. of Math. 195 (2022), Section 2.
* M. Ledoux, *Isoperimetry and Gaussian analysis*, Lectures on probability theory and
  statistics (Saint-Flour, 1994), Lecture Notes in Math. 1648, Springer, 1996.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Submodule

/-- The orthogonal projections of a standard Gaussian onto a subspace `F` and onto its
orthogonal complement have the product law `stdGaussian F ⊗ stdGaussian Fᗮ`. -/
@[simp]
theorem map_orthogonalProjectionOnto_prod_stdGaussian (F : Submodule ℝ E) :
    (stdGaussian E).map (fun x ↦ (F.orthogonalProjectionOnto x, Fᗮ.orthogonalProjectionOnto x)) =
      (stdGaussian F).prod (stdGaussian Fᗮ) := by
  let K : Fin 2 → Submodule ℝ E := ![F, Fᗮ]
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact F.isOrtho_orthogonal_right
    · exact F.isOrtho_orthogonal_left
    · exact absurd rfl hij
  have hind : IndepFun (fun x ↦ F.orthogonalProjectionOnto x)
      (fun x ↦ Fᗮ.orthogonalProjectionOnto x) (stdGaussian E) :=
    (TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).indepFun
      (i := 0) (j := 1) (by decide)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind,
    F.map_orthogonalProjectionOnto_stdGaussian, Fᗮ.map_orthogonalProjectionOnto_stdGaussian]

/-- **Orthogonal splitting of the standard Gaussian.** For a subspace `F`, the addition map
`F × Fᗮ → E`, `(y, z) ↦ y + z`, carries `stdGaussian F ⊗ stdGaussian Fᗮ` to `stdGaussian E`. -/
@[simp]
theorem map_add_prod_stdGaussian (F : Submodule ℝ E) :
    ((stdGaussian F).prod (stdGaussian Fᗮ)).map (fun p ↦ (p.1 : E) + p.2) = stdGaussian E := by
  rw [← F.map_orthogonalProjectionOnto_prod_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  funext x
  exact F.starProjection_add_starProjection_orthogonal x

/-- **The Gaussian measure of a cylinder.** For any `U ⊆ F`, the cylinder `U ⊕ Fᗮ`, the
preimage of `U` under the orthogonal projection onto `F`, has standard Gaussian measure
`γ_E(U ⊕ Fᗮ) = γ_F(U)`. No measurability of `U` is needed, since the addition map
`F × Fᗮ → E` is a measurable embedding. -/
theorem stdGaussian_preimage_orthogonalProjectionOnto (F : Submodule ℝ E) (U : Set F) :
    stdGaussian E (F.orthogonalProjectionOnto ⁻¹' U) = stdGaussian F U := by
  have he : MeasurableEmbedding (fun p : F × Fᗮ ↦ (p.1 : E) + p.2) := by
    convert (F.prodEquivOfIsCompl Fᗮ F.isCompl_orthogonal).toContinuousLinearEquiv.toHomeomorph
      |>.measurableEmbedding using 1
    funext p
    simp [Submodule.coe_prodEquivOfIsCompl']
  have hpre : (fun p : F × Fᗮ ↦ (p.1 : E) + p.2) ⁻¹' (F.orthogonalProjectionOnto ⁻¹' U) =
      U ×ˢ univ := by
    ext ⟨y, z⟩
    simp [F.orthogonalProjectionOnto_eq_zero_iff.2 z.property]
  rw [← F.map_add_prod_stdGaussian, he.map_apply, hpre, Measure.prod_prod, measure_univ, mul_one]

end Submodule

/-- **The Gaussian measure of a cylinder over an isometrically embedded set.** For a linear
isometric embedding `ι : F → E` and any `S ⊆ F`, the preimage of `S` under the adjoint of `ι`, the
cylinder `ι(S) ⊕ (range ι)ᗮ`, has standard Gaussian measure `γ_E(ι(S) ⊕ (range ι)ᗮ) = γ_F(S)`. -/
@[simp]
theorem LinearIsometry.stdGaussian_preimage_adjoint {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (ι : F →ₗᵢ[ℝ] E) (S : Set F) :
    stdGaussian E (LinearMap.adjoint ι.toLinearMap ⁻¹' S) = stdGaussian F S := by
  have he : MeasurableEmbedding ι.equivRange.symm :=
    ι.equivRange.symm.toHomeomorph.measurableEmbedding
  rw [ι.coe_adjoint_toLinearMap, Set.preimage_comp,
    Submodule.stdGaussian_preimage_orthogonalProjectionOnto, ← he.map_apply,
    stdGaussian_map]

namespace TauCeti.Probability

/-- Under the standard Gaussian, the coordinate `⟪x, ν⟫` along a vector `ν` has law
`gaussianReal 0 ‖ν‖²`. -/
@[simp]
theorem map_inner_stdGaussian (ν : E) :
    (stdGaussian E).map (fun x ↦ ⟪x, ν⟫) = gaussianReal 0 (‖ν‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ ν)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have hfun : (fun x ↦ ⟪x, ν⟫) = innerSL ℝ ν := by
    funext x
    simp [real_inner_comm]
  rw [hfun, h]
  congr 1
  ext
  simp

/-- Under the standard Gaussian, the coordinate `⟪x, ν⟫` along a unit vector `ν` has the
standard normal law. -/
theorem map_inner_stdGaussian_of_norm_eq_one {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x ↦ ⟪x, ν⟫) = gaussianReal 0 1 := by
  have hν' : ‖ν‖₊ ^ 2 = 1 := by simp [← NNReal.coe_inj, hν]
  rw [map_inner_stdGaussian, hν']

/-- The standard Gaussian measure on `ℝ` is the standard normal law `gaussianReal 0 1`: it is
the law of the coordinate along the unit vector `1`. -/
theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  simpa using map_inner_stdGaussian_of_norm_eq_one (E := ℝ) norm_one

/-- Scaling the standard Gaussian measure on `ℝ` by `c` gives the centered normal law of
variance `c ^ 2`. -/
theorem map_const_mul_stdGaussian_real (c : ℝ) :
    (stdGaussian ℝ).map (c * ·) = gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c)) := by
  rw [stdGaussian_real, gaussianReal_map_const_mul, mul_zero, mul_one]

/-- **Probability integral transform along a unit vector.** Under the standard Gaussian, the
level `Φ ⟪x, ν⟫` along a unit vector `ν` is uniformly distributed on `[0, 1]`. -/
theorem map_cdf_inner_stdGaussian_of_norm_eq_one {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x ↦ cdf (gaussianReal 0 1) ⟪x, ν⟫) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmap := Measure.map_map (μ := stdGaussian E) (cdf (gaussianReal 0 1)).mono.measurable
    (by fun_prop : Measurable fun x : E ↦ ⟪x, ν⟫)
  rw [map_inner_stdGaussian_of_norm_eq_one hν, Measure.cdf_map_eq_volume_restrict] at hmap
  exact hmap.symm

/-- Under the standard Gaussian, an affine hyperplane `{x | ⟪x, ν⟫ = a}` orthogonal to a nonzero
vector `ν` is a null set. -/
theorem stdGaussian_setOf_inner_eq {ν : E} (hν : ν ≠ 0) (a : ℝ) :
    stdGaussian E {x | ⟪x, ν⟫ = a} = 0 := by
  have : NullSingletonClass (gaussianReal 0 (‖ν‖₊ ^ 2)) :=
    nullSingletonClass_gaussianReal (pow_ne_zero 2 (nnNorm_ne_zero_iff.2 hν))
  have hset : {x : E | ⟪x, ν⟫ = a} = (fun x ↦ ⟪x, ν⟫) ⁻¹' {a} := by
    ext
    simp
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton a), map_inner_stdGaussian,
    measure_singleton]

/-- **Coordinates along an orthonormal family.** Under the standard Gaussian, the coordinates
`⟪x, e i⟫` along an orthonormal family `e` are independent standard Gaussians: the vector of
coordinates has the standard Gaussian law of `EuclideanSpace ℝ ι`. -/
theorem _root_.Orthonormal.map_inner_stdGaussian {ι : Type*} [Fintype ι] {e : ι → E}
    (he : Orthonormal ℝ e) :
    (stdGaussian E).map (fun x ↦ WithLp.toLp 2 fun i ↦ ⟪x, e i⟫) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  have hinner (x : E) (t : EuclideanSpace ℝ ι) :
      ⟪WithLp.toLp 2 (fun i ↦ ⟪x, e i⟫), t⟫ = ⟪x, ∑ i, t i • e i⟫ := by
    simp [PiLp.inner_apply, inner_sum, real_inner_smul_right, mul_comm]
  have hnorm (t : EuclideanSpace ℝ ι) : ‖∑ i, t i • e i‖ = ‖t‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      he.inner_sum, EuclideanSpace.norm_sq_eq]
    simp [sq]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_stdGaussian]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, hnorm]

/-- **Gaussian measure of a closed half-space.** For a unit vector `ν` and a real `s`, the
standard Gaussian measure of `{x | ⟪x, ν⟫ ≤ s}` is `Φ(s)`, the standard normal distribution
function at `s`. -/
theorem measureReal_stdGaussian_setOf_inner_le {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    (stdGaussian E).real {x | ⟪x, ν⟫ ≤ s} = cdf (gaussianReal 0 1) s := by
  rw [← preimage_ofPred_eq (p := (· ≤ s)) (f := fun x ↦ ⟪x, ν⟫), Iic_def,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_inner_stdGaussian_of_norm_eq_one hν, cdf_eq_real]

/-- **Gaussian measure of an open half-space.** For a unit vector `ν` and a real `s`, the
standard Gaussian measure of `{x | ⟪x, ν⟫ < s}` is `Φ(s)`. -/
theorem measureReal_stdGaussian_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (s : ℝ) :
    (stdGaussian E).real {x | ⟪x, ν⟫ < s} = cdf (gaussianReal 0 1) s := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← preimage_ofPred_eq (p := (· < s)) (f := fun x ↦ ⟪x, ν⟫), Iio_def,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
    map_inner_stdGaussian_of_norm_eq_one hν, cdf_eq_real]
  exact measureReal_congr Iio_ae_eq_Iic

/-- **Gaussian measure of a shifted and scaled closed half-space.** For a unit vector `ν`, a real
`s`, `σ ≠ 0` and `x : E`, the point `x + σ • z` lies in the closed half-space `{y | ⟪y, ν⟫ ≤ s}`
with standard Gaussian probability `Φ ((s - ⟪x, ν⟫) / |σ|)`. -/
theorem measureReal_stdGaussian_setOf_inner_add_smul_le {σ : ℝ} {ν : E} (hν : ‖ν‖ = 1) (s : ℝ)
    (hσ : σ ≠ 0) (x : E) :
    (stdGaussian E).real {z | ⟪x + σ • z, ν⟫ ≤ s} =
      cdf (gaussianReal 0 1) ((s - ⟪x, ν⟫) / |σ|) := by
  have hσ' : 0 < |σ| := abs_pos.2 hσ
  -- `x + σ • z` lies in the half-space exactly when `z` lies in the half-space with unit normal
  -- `(|σ|⁻¹ * σ) • ν` and threshold `(s - ⟪x, ν⟫) / |σ|`.
  have hset : {z : E | ⟪x + σ • z, ν⟫ ≤ s} =
      {z : E | ⟪z, (|σ|⁻¹ * σ) • ν⟫ ≤ (s - ⟪x, ν⟫) / |σ|} := by
    ext z
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    -- Put the scaled inner product over `|σ|`, so both sides share the positive denominator.
    have hdiv : |σ|⁻¹ * σ * ⟪z, ν⟫ = σ * ⟪z, ν⟫ / |σ| := by ring
    rw [hdiv, div_le_div_iff_of_pos_right hσ']
    constructor <;> intro h <;> linarith
  have hnorm : ‖(|σ|⁻¹ * σ) • ν‖ = 1 := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
      inv_mul_cancel₀ hσ'.ne']
  rw [hset, measureReal_stdGaussian_setOf_inner_le hnorm]


section RCLike

/-! ### Inner products over `ℝ` or `ℂ`

Here `E` is also an inner product space over `𝕜 = ℝ` or `ℂ`, and its real structure is the
restriction of scalars (`IsScalarTower ℝ 𝕜 E`). -/

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [InnerProductSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E]

/-- Under the standard Gaussian, the law of the scalar `⟪g, v⟫_𝕜` depends on `v` only through
its norm. -/
theorem map_inner_stdGaussian_eq_of_norm_eq {v w : E} (h : ‖v‖ = ‖w‖) :
    (stdGaussian E).map (fun g ↦ ⟪g, v⟫_𝕜) = (stdGaussian E).map (fun g ↦ ⟪g, w⟫_𝕜) := by
  obtain ⟨U, rfl⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq 𝕜 h
  -- `U⁻¹` is also a real linear isometry, so it preserves the standard Gaussian measure.
  have hU : (stdGaussian E).map U.symm = stdGaussian E :=
    stdGaussian_map { U.symm.toLinearEquiv.restrictScalars ℝ with norm_map' := U.symm.norm_map }
  have hcomp : (fun g ↦ ⟪g, U v⟫_𝕜) = (fun g ↦ ⟪g, v⟫_𝕜) ∘ U.symm := by
    ext g
    simpa using U.inner_map_map (U.symm g) v
  rw [hcomp, ← Measure.map_map (by fun_prop) U.symm.continuous.measurable, hU]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- For a nonzero vector `e`, every real power of `‖⟪g, e⟫_𝕜‖ₑ` has positive integral under the
standard Gaussian: `⟪g, e⟫_𝕜` does not vanish almost surely. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian_pos {e : E} (he : e ≠ 0) (r : ℝ) :
    0 < ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian E := by
  refine pos_iff_ne_zero.2 fun h ↦ he ?_
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  -- The real functional `L g = re ⟪e, g⟫_𝕜` would vanish almost surely, hence so would its
  -- variance `‖L‖ ^ 2`. But `L e = ‖e‖ ^ 2`.
  let L : StrongDual ℝ E := RCLike.reCLM.comp ((innerSL 𝕜 e).restrictScalars ℝ)
  have hL : L =ᵐ[stdGaussian E] 0 := by
    filter_upwards [h] with g hg
    have hg' : ‖⟪g, e⟫_𝕜‖ₑ ^ r = 0 := hg
    simp only [ENNReal.rpow_eq_zero_iff, eNorm_ne_top, false_and, or_false, eNorm_eq_zero] at hg'
    simp [L, ← inner_conj_symm e g, hg'.1]
  have hnorm : ‖L‖ ^ 2 = 0 := by
    rw [← variance_dual_stdGaussian L, variance_congr hL, variance_zero]
  have hLe : L e = ‖e‖ ^ 2 := by simp [L]
  simpa [show L = 0 by simpa using hnorm, eq_comm] using hLe

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [IsScalarTower ℝ 𝕜 E] in
/-- Every nonnegative absolute moment of `⟪g, e⟫_𝕜` under the standard Gaussian is finite. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian_lt_top (e : E) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian E < ∞ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hm : MemLp (fun g : E ↦ ⟪g, e⟫_𝕜) (ENNReal.ofReal r) (stdGaussian E) :=
    (IsGaussian.memLp_id _ _ ENNReal.ofReal_ne_top).inner_const e
  simpa [ENNReal.toReal_ofReal hr.le] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top hm.eLpNorm_lt_top

/-- Every real power of `‖⟪g, v⟫_𝕜‖ₑ` has, under the standard Gaussian, integral `‖v‖ₑ ^ r` times
that for any fixed unit vector `e`. -/
theorem lintegral_eNorm_inner_rpow_stdGaussian {e : E} (he : ‖e‖ = 1) (v : E) (r : ℝ) :
    ∫⁻ g, ‖⟪g, v⟫_𝕜‖ₑ ^ r ∂stdGaussian E =
      ‖v‖ₑ ^ r * ∫⁻ g, ‖⟪g, e⟫_𝕜‖ₑ ^ r ∂stdGaussian E := by
  rcases eq_or_ne v 0 with rfl | hv
  · rcases lt_trichotomy r 0 with hr | rfl | hr
    · have he0 : e ≠ 0 := ne_zero_of_norm_ne_zero (by simp [he])
      simp [ENNReal.zero_rpow_of_neg hr,
        ENNReal.top_mul (lintegral_eNorm_inner_rpow_stdGaussian_pos (𝕜 := 𝕜) he0 r).ne']
    · simp
    · simp [ENNReal.zero_rpow_of_pos hr]
  -- Write `v` as its norm times the unit vector `u`, which has the same law as `e`.
  set u : E := (‖v‖⁻¹ : 𝕜) • v
  have hu : ‖u‖ = ‖e‖ := by
    rw [he]
    exact norm_smul_inv_norm hv
  have hvu : v = (‖v‖ : 𝕜) • u := by
    rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)), one_smul]
  have hmeas (w : E) : Measurable fun g : E ↦ ⟪g, w⟫_𝕜 := by fun_prop
  calc ∫⁻ g, ‖⟪g, v⟫_𝕜‖ₑ ^ r ∂stdGaussian E
      = ∫⁻ g, ‖v‖ₑ ^ r * ‖⟪g, u⟫_𝕜‖ₑ ^ r ∂stdGaussian E := by
        refine lintegral_congr fun g ↦ ?_
        conv_lhs => rw [hvu, inner_smul_right, eNorm_mul,
          ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top]
        simp
    _ = ‖v‖ₑ ^ r * ∫⁻ z, ‖z‖ₑ ^ r ∂(stdGaussian E).map (fun g ↦ ⟪g, u⟫_𝕜) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero (by simpa using hv)
          eNorm_ne_top), lintegral_map (by fun_prop) (hmeas u)]
    _ = _ := by
        rw [map_inner_stdGaussian_eq_of_norm_eq hu, lintegral_map (by fun_prop) (hmeas e)]

end RCLike

end TauCeti.Probability

/-! ### Affine observations and complementary projections -/

namespace ProbabilityTheory

open TauCeti.Probability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → F}
  [MeasurableSpace F] [BorelSpace F]

/-- **Independence of fitted value and residual.** For a standard Gaussian vector `Z`, any
subspace `L`, any mean `μ : F`, and any real `σ`, the fitted value `P_L (μ + σ • Z)` and the
residual `(μ + σ • Z) - P_L (μ + σ • Z)` are independent. -/
theorem HasLaw.indepFun_starProjection_sub_starProjection
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    IndepFun (fun ω ↦ L.starProjection (μ + σ • Z ω))
      (fun ω ↦ μ + σ • Z ω - L.starProjection (μ + σ • Z ω)) P := by
  have h := (hZ.indepFun_orthogonalProjectionOnto_stdGaussian L.isOrtho_orthogonal_right).comp
    (φ := fun y : L ↦ L.starProjection μ + σ • (y : F))
    (ψ := fun y : Lᗮ ↦ Lᗮ.starProjection μ + σ • (y : F))
    (by fun_prop) (by fun_prop)
  convert h using 2 with ω
  · simp only [Function.comp_apply, map_add, map_smul, Submodule.starProjection_apply]
  · rw [← Submodule.starProjection_orthogonal_val]
    simp only [Function.comp_apply, map_add, map_smul, Submodule.starProjection_apply]

/-- **Independence of fitted value and residual sum of squares.** For a standard Gaussian vector
`Z`, any subspace `L`, any `μ : F`, and any `σ : ℝ`, the fitted value `P_L (μ + σ • Z)` and the
residual sum of squares `‖(μ + σ • Z) - P_L (μ + σ • Z)‖²` are independent. -/
theorem HasLaw.indepFun_starProjection_norm_sub_starProjection_sq
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    IndepFun (fun ω ↦ L.starProjection (μ + σ • Z ω))
      (fun ω ↦ ‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2) P :=
  (hZ.indepFun_starProjection_sub_starProjection L μ σ).comp
    (φ := id) (ψ := fun y : F ↦ ‖y‖ ^ 2) measurable_id (by fun_prop)

/-- The fitted value `P_L (μ + σ • Z)` has a Gaussian law on `F`. -/
theorem HasLaw.hasGaussianLaw_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    HasGaussianLaw (fun ω ↦ L.starProjection (μ + σ • Z ω)) P := by
  have h := (hZ.hasGaussianLaw.map_fun (σ • L.starProjection)).add_const (L.starProjection μ)
  refine h.congr (.of_forall fun ω ↦ ?_)
  simp [map_add, map_smul, add_comm]

/-- The residual `(μ + σ • Z) - P_L (μ + σ • Z)` has a Gaussian law on `F`. -/
theorem HasLaw.hasGaussianLaw_sub_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    HasGaussianLaw (fun ω ↦ μ + σ • Z ω - L.starProjection (μ + σ • Z ω)) P := by
  simpa only [Submodule.starProjection_orthogonal_val] using
    hZ.hasGaussianLaw_starProjection_add_smul Lᗮ μ σ

/-- The fitted value `P_L (μ + σ • Z)` has mean `P_L μ`. When `μ ∈ L`, this equals `μ`. -/
theorem HasLaw.integral_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) :
    ∫ ω, L.starProjection (μ + σ • Z ω) ∂P = L.starProjection μ := by
  have := hZ.isProbabilityMeasure
  exact (hZ.isCenteredWithCovariance_smul_stdGaussian σ).integral_starProjection_add L μ

/-- The fitted value `P_L (μ + σ • Z)` has covariance bilinear form
`(u, v) ↦ σ² ⟪u, P_L v⟫`. -/
theorem HasLaw.covarianceBilin_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ : F) (σ : ℝ) (u v : F) :
    covarianceBilin (P.map fun ω ↦ L.starProjection (μ + σ • Z ω)) u v =
      σ ^ 2 * ⟪u, L.starProjection v⟫ := by
  have := hZ.isProbabilityMeasure
  exact (hZ.isCenteredWithCovariance_smul_stdGaussian σ).covarianceBilin_starProjection_add
    L μ u v

/-- Every linear functional of an affine standard Gaussian vector is real Gaussian.
The scale may be negative or zero. -/
theorem HasLaw.gaussianReal_inner_add_smul (hZ : HasLaw Z (stdGaussian F) P) (μ b : F) (σ : ℝ) :
    HasLaw (fun ω ↦ ⟪b, μ + σ • Z ω⟫)
      (gaussianReal ⟪b, μ⟫ (‖σ‖₊ ^ 2 * ‖b‖₊ ^ 2)) P := by
  have hcoord : HasLaw (fun ω ↦ ⟪Z ω, b⟫)
      (gaussianReal 0 (‖b‖₊ ^ 2)) P :=
    (HasLaw.mk (by fun_prop) (map_inner_stdGaussian b)).comp hZ
  have haff : HasLaw (fun ω ↦ ⟪b, μ⟫ + σ * ⟪Z ω, b⟫)
      (gaussianReal (⟪b, μ⟫ + σ * 0)
        (NNReal.mk (σ ^ 2) (sq_nonneg σ) * ‖b‖₊ ^ 2)) P :=
    (HasLaw.mk (by fun_prop) (gaussianReal_map_const_add_const_mul 0
      (‖b‖₊ ^ 2) ⟪b, μ⟫ σ)).comp hcoord
  have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) = ‖σ‖₊ ^ 2 := by
    ext
    simp
  rw [mul_zero, add_zero, hvar] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_add_right, inner_smul_right, real_inner_comm b (Z ω)]

/-- **Gaussian law of a fitted linear functional.** For a standard Gaussian vector `Z`, a
subspace `L`, vectors `μ, a : F`, and a real `σ`, the fitted functional `⟪a, P_L (μ + σ • Z)⟫`
has the real Gaussian law `N(⟪a, P_L μ⟫, σ² ‖P_L a‖²)`. -/
theorem HasLaw.gaussianReal_inner_starProjection_add_smul
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ a : F) (σ : ℝ) :
    HasLaw (fun ω ↦ ⟪a, L.starProjection (μ + σ • Z ω)⟫)
      (gaussianReal ⟪a, L.starProjection μ⟫ (‖σ‖₊ ^ 2 * ‖L.starProjection a‖₊ ^ 2)) P := by
  simpa only [Submodule.inner_starProjection_left_eq_right] using
    hZ.gaussianReal_inner_add_smul μ (L.starProjection a) σ

/-- **Gaussian law of a fitted linear functional when `μ ∈ L`.** For a standard Gaussian vector
`Z`, a mean `μ ∈ L`, a vector `a : F`, and a real `σ`, `⟪a, P_L (μ + σ • Z)⟫` has the real
Gaussian law `N(⟪a, μ⟫, σ² ‖P_L a‖²)`. -/
theorem HasLaw.gaussianReal_inner_starProjection_add_smul_of_mem
    (hZ : HasLaw Z (stdGaussian F) P) {L : Submodule ℝ F} {μ : F} (hμ : μ ∈ L)
    (a : F) (σ : ℝ) :
    HasLaw (fun ω ↦ ⟪a, L.starProjection (μ + σ • Z ω)⟫)
      (gaussianReal ⟪a, μ⟫ (‖σ‖₊ ^ 2 * ‖L.starProjection a‖₊ ^ 2)) P := by
  simpa [L.starProjection_eq_self_iff.2 hμ] using
    hZ.gaussianReal_inner_starProjection_add_smul L μ a σ

/-- **Independence of a fitted linear functional from `RSS(Y)`.** For a standard Gaussian vector
`Z`, any subspace `L`, any `μ, a : F`, and any `σ : ℝ`, `⟪a, P_L (μ + σ • Z)⟫` is independent
of the residual sum of squares `‖(μ + σ • Z) - P_L (μ + σ • Z)‖²`. -/
theorem HasLaw.indepFun_inner_starProjection_norm_sub_starProjection_sq
    (hZ : HasLaw Z (stdGaussian F) P) (L : Submodule ℝ F) (μ a : F) (σ : ℝ) :
    IndepFun (fun ω ↦ ⟪a, L.starProjection (μ + σ • Z ω)⟫)
      (fun ω ↦ ‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2) P :=
  (hZ.indepFun_starProjection_norm_sub_starProjection_sq L μ σ).comp
    (φ := fun y ↦ ⟪a, y⟫) (by fun_prop) measurable_id

end ProbabilityTheory
