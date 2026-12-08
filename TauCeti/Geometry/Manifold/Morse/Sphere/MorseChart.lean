/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Morse.Lemma
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import TauCeti.Analysis.Normed.Module.Ball.UnivUnitBall
import TauCeti.Geometry.Diffeomorphism.Sphere

/-!
# Explicit Morse charts of the height function on the sphere

Let `Sⁿ` be the unit sphere of a real inner product space `E` of dimension `n + 1` and `c` a point
of `Sⁿ`. This file writes down a chart of `Sⁿ` centred at `c` in which the height function
`h = ⟪·, c⟫` (`TauCeti.sphereHeight c`) is exactly quadratic, and which is equivariant under
every linear isometry of `E` fixing `c`.

The chart (`TauCeti.sphereHeightChart c`) is the stereographic projection `y` from the antipode
`-c`, followed by the radial map `y ↦ (y / 2) / √(1 + ‖y / 2‖²)` of `ℝⁿ` onto the unit ball. A point
with stereographic coordinate `y` has height `(4 - ‖y‖²) / (4 + ‖y‖²)`, while its chart coordinate
`z` has `‖z‖² = ‖y‖² / (4 + ‖y‖²)`, so on the whole complement of `-c`

`h = 1 - 2 ‖z‖²`

(`TauCeti.sphereHeight_eq_one_sub_two_mul_norm_sphereHeightChart_sq`). With the coordinates `2 z`
read in an orthonormal basis (`TauCeti.sphereHeightCoord`) this is the normal form
`h = 1 + (1/2) Σᵢ (-1) (2 zᵢ)²` of a Morse chart at the maximum `c`
(`TauCeti.sphereHeightMorseChartSelf`), and the chart centred at `-c` is a Morse chart at the
minimum `-c`, with all weights `+1` (`TauCeti.sphereHeightMorseChartNeg`). Up to the factor `2`,
the chart is Lambert's azimuthal equal-area projection.

Both the stereographic projection and the radial map commute with linear isometries, so a linear
isometry `σ` of `E` fixing `c` acts in the chart by a linear isometry of `ℝⁿ`, the one by which it
acts in the stereographic coordinates (`LinearIsometry.stereographicModelMap`)
(`TauCeti.sphereHeightChart_unitSphereEquiv`). Consequently its differential preserves the
Euclidean inner product of chart coordinates
(`TauCeti.inner_mfderiv_sphereHeightChart_unitSphereEquiv`). This is what allows a metric which is
Euclidean in these Morse charts near the poles to be chosen invariant under all the symmetries of
the height function, in `TauCeti.Geometry.Manifold.Morse.Sphere.StandardMetric`.

## Main definitions

* `TauCeti.sphereHeightChart c`: the chart centred at `c` in which `h = 1 - 2 ‖z‖²`.
* `TauCeti.sphereHeightCoord`: the linear coordinates `2 z` in an orthonormal basis.
* `TauCeti.sphereHeightMorseChartSelf c`, `TauCeti.sphereHeightMorseChartNeg c`: the resulting
  Morse charts of `TauCeti.sphereHeight c` at its maximum `c` and at its minimum `-c`.

## Main results

* `TauCeti.sphereHeight_eq_one_sub_two_mul_norm_sphereHeightChart_sq`: `h = 1 - 2 ‖z‖²` on the
  source of the chart.
* `TauCeti.sphereHeightChart_mem_maximalAtlas`: the chart belongs to the smooth atlas.
* `TauCeti.sphereHeightChart_unitSphereEquiv`: a linear isometry fixing `c` acts linearly and
  isometrically in the chart.
* `TauCeti.inner_mfderiv_sphereHeightChart_unitSphereEquiv`: its differential preserves the
  Euclidean inner product of the chart coordinates.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2 (Morse charts and adapted pseudo-gradients).
-/

public section

noncomputable section

open Metric Module Set Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-! ### The chart -/

/-- The chart of the unit sphere centred at `c` in which the height `⟪·, c⟫` is `1 - 2 ‖z‖²`:
the stereographic projection from the antipode `-c`, followed by the radial map
`y ↦ (y / 2) / √(1 + ‖y / 2‖²)` onto the unit ball. -/
def sphereHeightChart (c : sphere (0 : E) 1) :
    OpenPartialHomeomorph (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) :=
  (stereographic' n (-c)).trans
    (((Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)).toOpenPartialHomeomorph).trans
      OpenPartialHomeomorph.univUnitBall)

theorem sphereHeightChart_apply (c x : sphere (0 : E) 1) :
    sphereHeightChart c x =
      OpenPartialHomeomorph.univUnitBall ((2⁻¹ : ℝ) • stereographic' n (-c) x) :=
  (rfl)

theorem sphereHeightChart_symm_apply (c : sphere (0 : E) 1) (z : EuclideanSpace ℝ (Fin n)) :
    (sphereHeightChart c).symm z =
      (stereographic' n (-c)).symm ((2 : ℝ) • OpenPartialHomeomorph.univUnitBall.symm z) := by
  simp [sphereHeightChart]

/-- The chart centred at `c` is defined away from the antipode `-c`. -/
@[simp]
theorem sphereHeightChart_source (c : sphere (0 : E) 1) :
    (sphereHeightChart (n := n) c).source = {-c}ᶜ := by
  simp [sphereHeightChart, OpenPartialHomeomorph.univUnitBall_source]

/-- The chart takes values in the unit ball. -/
@[simp]
theorem sphereHeightChart_target (c : sphere (0 : E) 1) :
    (sphereHeightChart (n := n) c).target = ball 0 1 := by
  simp [sphereHeightChart, OpenPartialHomeomorph.univUnitBall_target]

/-- The chart is centred at `c`. -/
@[simp]
theorem sphereHeightChart_self (c : sphere (0 : E) 1) : sphereHeightChart (n := n) c c = 0 := by
  have h : stereographic' n (-c) c = 0 := by
    simpa using stereographic'_apply_neg (n := n) (-c)
  rw [sphereHeightChart_apply, h, smul_zero, OpenPartialHomeomorph.univUnitBall_apply_zero]

/-- The chart belongs to the maximal smooth atlas of the sphere: it is a stereographic chart
followed by a diffeomorphism of `ℝⁿ` onto the unit ball. -/
theorem sphereHeightChart_mem_maximalAtlas (c : sphere (0 : E) 1) :
    sphereHeightChart c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (sphere (0 : E) 1) := by
  have hA : stereographic' n (-c) ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (sphere (0 : E) 1) :=
    IsManifold.subset_maximalAtlas ⟨-c, rfl⟩
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · have hψ : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin n) ↦
        OpenPartialHomeomorph.univUnitBall ((2⁻¹ : ℝ) • y) :=
      OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_const_smul _)
    refine (hψ.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hA).mono ?_)).congr
      fun x _ ↦ sphereHeightChart_apply c x
    simp
  · have hψ : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
        (2 : ℝ) • OpenPartialHomeomorph.univUnitBall.symm z) (ball 0 1) :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.const_smul _
    rw [sphereHeightChart_target]
    refine ((contMDiffOn_symm_of_mem_maximalAtlas hA).comp hψ.contMDiffOn ?_).congr ?_
    · intro z _
      simp
    · intro z _
      exact sphereHeightChart_symm_apply c z

/-- The squared norm of the chart coordinate `z` of a point with stereographic coordinate `y`
from `-c` is `‖y‖² / (4 + ‖y‖²)`. -/
theorem norm_sphereHeightChart_sq (c x : sphere (0 : E) 1) :
    ‖sphereHeightChart (n := n) c x‖ ^ 2 =
      ‖stereographic' n (-c) x‖ ^ 2 / (4 + ‖stereographic' n (-c) x‖ ^ 2) := by
  rw [sphereHeightChart_apply, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul,
    mul_pow, mul_pow, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, inv_pow, inv_pow,
    sq_abs, Real.sq_sqrt (by positivity)]
  have : (0 : ℝ) < 4 + ‖stereographic' n (-c) x‖ ^ 2 := by positivity
  field_simp
  ring

/-- **The height is quadratic in the chart.** On the source of the chart centred at `c`, the
height `⟪·, c⟫` is `1 - 2 ‖z‖²` in the chart coordinate `z`. -/
theorem sphereHeight_eq_one_sub_two_mul_norm_sphereHeightChart_sq (c : sphere (0 : E) 1)
    {x : sphere (0 : E) 1} (hx : x ∈ (sphereHeightChart (n := n) c).source) :
    sphereHeight c x = 1 - 2 * ‖sphereHeightChart (n := n) c x‖ ^ 2 := by
  rw [sphereHeightChart_source, mem_compl_iff, mem_singleton_iff] at hx
  have hx' : x ∈ (stereographic' n (-c)).source := by simpa using hx
  -- In the stereographic chart from `-c`, the inner product with `-c` is
  -- `(‖y‖² - 4) / (‖y‖² + 4)`.
  have h := inner_coe_stereographic'_symm_apply (-c) (stereographic' n (-c) x)
  rw [(stereographic' n (-c)).left_inv hx', coe_neg_sphere, inner_neg_right] at h
  rw [sphereHeight_apply, norm_sphereHeightChart_sq, ← neg_neg ⟪(x : E), (c : E)⟫, h]
  have : (0 : ℝ) < 4 + ‖stereographic' n (-c) x‖ ^ 2 := by positivity
  field_simp
  ring

/-! ### The Morse charts -/

/-- The linear coordinates of the Morse charts: twice the coordinates in the standard orthonormal
basis of `ℝⁿ`, so that `2 ‖z‖² = (1/2) Σᵢ (2 zᵢ)²`. -/
def sphereHeightCoord :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ) :=
  ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).repr.toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ _)).trans (LinearEquiv.smulOfNeZero ℝ _ 2 two_ne_zero)

theorem sphereHeightCoord_apply (z : EuclideanSpace ℝ (Fin n))
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    sphereHeightCoord z i = 2 * ⟪stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i, z⟫ := by
  simp [sphereHeightCoord, OrthonormalBasis.repr_apply_apply]

/-- The sum of the squares of the coordinates is four times the squared norm. -/
theorem sum_sphereHeightCoord_sq (z : EuclideanSpace ℝ (Fin n)) :
    ∑ i, sphereHeightCoord z i ^ 2 = 4 * ‖z‖ ^ 2 := by
  simp_rw [sphereHeightCoord_apply, mul_pow, ← Finset.mul_sum,
    OrthonormalBasis.sum_sq_inner_right]
  norm_num

/-- The dot product of the coordinates is four times the inner product. -/
theorem sphereHeightCoord_dotProduct (z w : EuclideanSpace ℝ (Fin n)) :
    sphereHeightCoord z ⬝ᵥ sphereHeightCoord w = 4 * ⟪z, w⟫ := by
  simp only [dotProduct, sphereHeightCoord_apply]
  rw [← OrthonormalBasis.sum_inner_mul_inner (stdOrthonormalBasis ℝ _) z w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm z]
  ring

/-- **A Morse chart of the height at its maximum.** The chart `TauCeti.sphereHeightChart c` with
the coordinates `TauCeti.sphereHeightCoord` and all weights `-1` is a Morse chart of
`TauCeti.sphereHeight c` at `c`: there `h = 1 - (1/2) Σᵢ (2 zᵢ)²`. -/
def sphereHeightMorseChartSelf (c : sphere (0 : E) 1) :
    MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight c) c where
  toChart := sphereHeightChart c
  mem_maximalAtlas := sphereHeightChart_mem_maximalAtlas c
  mem_source := by simpa using ne_neg_of_mem_unit_sphere ℝ c
  apply_self := sphereHeightChart_self c
  coord := sphereHeightCoord
  weight _ := -1
  weight_eq_neg_one_or_eq_one _ := Or.inl rfl
  ncard_weight_neg := by
    simp [Set.ncard_univ]
  eq_quadratic y hy := by
    rw [sphereHeight_eq_one_sub_two_mul_norm_sphereHeightChart_sq c hy]
    simp only [neg_one_mul, Finset.sum_neg_distrib, sum_sphereHeightCoord_sq, sphereHeight_self]
    ring

@[simp]
theorem sphereHeightMorseChartSelf_toChart (c : sphere (0 : E) 1) :
    (sphereHeightMorseChartSelf (n := n) c).toChart = sphereHeightChart c :=
  (rfl)

@[simp]
theorem sphereHeightMorseChartSelf_coord (c : sphere (0 : E) 1) :
    (sphereHeightMorseChartSelf (n := n) c).coord = sphereHeightCoord :=
  (rfl)

@[simp]
theorem sphereHeightMorseChartSelf_weight (c : sphere (0 : E) 1) :
    (sphereHeightMorseChartSelf (n := n) c).weight = fun _ ↦ -1 :=
  (rfl)

/-- **A Morse chart of the height at its minimum.** The chart `TauCeti.sphereHeightChart (-c)`
with the coordinates `TauCeti.sphereHeightCoord` and all weights `1` is a Morse chart of
`TauCeti.sphereHeight c` at `-c`: there `h = -1 + (1/2) Σᵢ (2 zᵢ)²`. -/
def sphereHeightMorseChartNeg (c : sphere (0 : E) 1) :
    MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight c) (-c) where
  toChart := sphereHeightChart (-c)
  mem_maximalAtlas := sphereHeightChart_mem_maximalAtlas (-c)
  mem_source := by simpa using ne_neg_of_mem_unit_sphere ℝ (-c)
  apply_self := sphereHeightChart_self (-c)
  coord := sphereHeightCoord
  weight _ := 1
  weight_eq_neg_one_or_eq_one _ := Or.inr rfl
  ncard_weight_neg := by
    simp only [manifoldMorseIndex_sphereHeight_neg]
    rw [show {_i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) | (1 : ℝ) < 0} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hi ↦ by norm_num at hi, Set.ncard_empty]
  eq_quadratic y hy := by
    have h := sphereHeight_eq_one_sub_two_mul_norm_sphereHeightChart_sq (-c) hy
    rw [sphereHeight_neg, Pi.neg_apply, neg_eq_iff_eq_neg] at h
    rw [h]
    simp only [one_mul, sum_sphereHeightCoord_sq, sphereHeight_neg_self]
    ring

@[simp]
theorem sphereHeightMorseChartNeg_toChart (c : sphere (0 : E) 1) :
    (sphereHeightMorseChartNeg (n := n) c).toChart = sphereHeightChart (-c) :=
  (rfl)

@[simp]
theorem sphereHeightMorseChartNeg_coord (c : sphere (0 : E) 1) :
    (sphereHeightMorseChartNeg (n := n) c).coord = sphereHeightCoord :=
  (rfl)

@[simp]
theorem sphereHeightMorseChartNeg_weight (c : sphere (0 : E) 1) :
    (sphereHeightMorseChartNeg (n := n) c).weight = fun _ ↦ 1 :=
  (rfl)

/-! ### Equivariance under the linear isometries fixing the centre -/

section Equivariance

variable {σ : E ≃ₗᵢ[ℝ] E}

/-- A linear isometry fixing `c` also fixes `-c` as a point of the sphere. -/
private theorem toLinearIsometry_unitSphereMap_neg (c : sphere (0 : E) 1) (hσ : σ c = c) :
    σ.toLinearIsometry.unitSphereMap (-c) = -c := by
  apply Subtype.ext
  rw [LinearIsometry.coe_unitSphereMap_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    coe_neg_sphere, map_neg, hσ]

/-- **The chart is equivariant.** A linear isometry `σ` of `E` fixing `c` acts in the chart
centred at `c` by the linear isometry of `ℝⁿ` by which it acts in the stereographic coordinates
from `-c`. -/
theorem sphereHeightChart_unitSphereEquiv (c : sphere (0 : E) 1) (hσ : σ c = c)
    (x : sphere (0 : E) 1) :
    sphereHeightChart (n := n) c (σ.unitSphereEquiv x) =
      σ.toLinearIsometry.stereographicModelMap (n := n) (m := n) (-c)
        (sphereHeightChart c x) := by
  have hx : σ.unitSphereEquiv x = σ.toLinearIsometry.unitSphereMap x := Subtype.ext (by simp)
  have h := σ.toLinearIsometry.stereographic'_unitSphereMap (n := n) (m := n) (-c) x
  rw [toLinearIsometry_unitSphereMap_neg c hσ] at h
  rw [sphereHeightChart_apply, sphereHeightChart_apply, hx, h, ← LinearIsometry.map_smul,
    OpenPartialHomeomorph.univUnitBall_linearIsometry_apply]

/-- The differential of a linear isometry `σ` fixing `c`, read in the chart centred at `c`, is the
linear isometry by which `σ` acts in the chart. -/
theorem mfderiv_sphereHeightChart_unitSphereEquiv (c : sphere (0 : E) 1) (hσ : σ c = c)
    {x : sphere (0 : E) 1} (hx : x ∈ (sphereHeightChart (n := n) c).source)
    (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) (σ.unitSphereEquiv x)
        (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v) =
      σ.toLinearIsometry.stereographicModelMap (n := n) (m := n) (-c)
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) x v) := by
  set T := σ.toLinearIsometry.stereographicModelMap (n := n) (m := n) (-c)
  have hA := contMDiffOn_of_mem_maximalAtlas (sphereHeightChart_mem_maximalAtlas (n := n) c)
  have hopen := (sphereHeightChart (n := n) c).open_source
  have hdx : MDifferentiableAt (𝓡 n) (𝓡 n) (sphereHeightChart c) x :=
    (hA.contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hσx : σ.unitSphereEquiv x ∈ (sphereHeightChart (n := n) c).source := by
    have hx' : x ≠ -c := by simpa using hx
    simp only [sphereHeightChart_source, mem_compl_iff, mem_singleton_iff]
    intro h
    apply hx'
    apply Subtype.ext
    apply σ.injective
    rw [← LinearIsometryEquiv.coe_unitSphereEquiv_apply, h, coe_neg_sphere, map_neg, hσ]
  have hdσx : MDifferentiableAt (𝓡 n) (𝓡 n) (sphereHeightChart c) (σ.unitSphereEquiv x) :=
    (hA.contMDiffAt (hopen.mem_nhds hσx)).mdifferentiableAt (by simp)
  have hdσ : MDifferentiableAt (𝓡 n) (𝓡 n) σ.unitSphereEquiv x :=
    (LinearIsometryEquiv.contMDiff_unitSphereEquiv (m := 1) σ).mdifferentiableAt one_ne_zero
  have heq : sphereHeightChart c ∘ σ.unitSphereEquiv =
      T.toContinuousLinearMap ∘ sphereHeightChart c :=
    funext fun y ↦ sphereHeightChart_unitSphereEquiv c hσ y
  have hT : MDifferentiableAt (𝓡 n) (𝓡 n) T.toContinuousLinearMap (sphereHeightChart c x) :=
    T.toContinuousLinearMap.mdifferentiableAt
  have h : mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c ∘ σ.unitSphereEquiv) x =
      mfderiv (𝓡 n) (𝓡 n) (T.toContinuousLinearMap ∘ sphereHeightChart (n := n) c) x := by
    rw [heq]
  rw [mfderiv_comp x hdσx hdσ, mfderiv_comp x hT hdx, ContinuousLinearMap.mfderiv_eq] at h
  exact congrArg (fun L ↦ L v) h

/-- **Linear isometries fixing the centre preserve the Euclidean metric of the chart.** The
differential of a linear isometry `σ` of `E` fixing `c` preserves the Euclidean inner product of
the coordinates of the chart centred at `c`. -/
theorem inner_mfderiv_sphereHeightChart_unitSphereEquiv (c : sphere (0 : E) 1) (hσ : σ c = c)
    {x : sphere (0 : E) 1} (hx : x ∈ (sphereHeightChart (n := n) c).source)
    (v w : TangentSpace (𝓡 n) x) :
    @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) (σ.unitSphereEquiv x)
          (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v))
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) (σ.unitSphereEquiv x)
          (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x w)) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) x v)
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) x w) := by
  rw [mfderiv_sphereHeightChart_unitSphereEquiv c hσ hx,
    mfderiv_sphereHeightChart_unitSphereEquiv c hσ hx]
  exact (σ.toLinearIsometry.stereographicModelMap (n := n) (m := n) (-c)).inner_map_map _ _

end Equivariance

end TauCeti
