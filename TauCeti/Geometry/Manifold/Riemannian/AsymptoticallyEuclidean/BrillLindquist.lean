/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import TauCeti.Analysis.PDE.Yamabe.ConformallyFlat
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.NormPow
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ConformallyFlat
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Brill–Lindquist initial data

Let `n ≥ 3`, let `cᵢ` be finitely many distinct points of `ℝⁿ` and let `mᵢ > 0`. The
**Brill–Lindquist factor** is the function

`φ(x) = 1 + Σᵢ mᵢ / (2 ‖x - cᵢ‖ ^ (n - 2))`

(`TauCeti.brillLindquist`), and the **Brill–Lindquist metric** is `φ ^ (4 / (n - 2)) δ_ij` on the
complement of the points `cᵢ` (`TauCeti.brillLindquistMetric`). It is the metric of a
time-symmetric initial data set of the Einstein equations describing several black holes at a
moment of rest: since `φ` is harmonic (`TauCeti.harmonicOnNhd_brillLindquist`), its scalar curvature
vanishes (`TauCeti.scalarCurvature_brillLindquistMetric`), which is the constraint equation for
vacuum data with zero second fundamental form. A single point gives the spatial Schwarzschild
metric in isotropic coordinates.

If there are `N` points, the metric has `N + 1` asymptotically Euclidean ends of order `n - 2`, one
at infinity and one at each `cᵢ`
(`TauCeti.eventually_isFiniteEndedAsymptoticallyEuclidean_brillLindquistEnd`). The end at infinity
is parametrized by the identity. The end at `cᵢ` is parametrized by `y ↦ cᵢ + aᵢ² y / ‖y‖²`, the
inversion of radius `aᵢ = (mᵢ / 2) ^ (1 / (n - 2))` followed by the translation by `cᵢ`; this
choice of the radius makes the metric coefficients tend to `δ_ij`. The ends are indexed by
`Option ι`, where `none` is the end at infinity and `some i` the end at `cᵢ`. The parametrizations
are conformal (`TauCeti.inner_fderiv_brillLindquistEndMap`), which gives the metric coefficients in
the coordinates of an end (`TauCeti.pullbackMetricCoeff_brillLindquistEnd`). They map the exterior
of a large ball onto itself for the end at infinity
(`TauCeti.image_brillLindquistEnd_none_compl_closedBall`) and onto a punctured ball about `cᵢ` for
the end at `cᵢ` (`TauCeti.image_brillLindquistEnd_some_compl_closedBall`).

The mass of the end at infinity is `Σᵢ mᵢ`, and the mass of the end at `cᵢ` is

`mᵢ (1 + Σ_{j ≠ i} mⱼ / (2 ‖cᵢ - cⱼ‖ ^ (n - 2)))`

(`TauCeti.brillLindquistMass`, `TauCeti.tendsto_normalizedCoordinateFlux_brillLindquistEnd`). So for
one point both masses are equal, and otherwise each mass at a point `cᵢ` exceeds `mᵢ`
(`TauCeti.lt_brillLindquistMass_some`): the sum of these masses is larger than the mass at infinity,
and the difference is the interaction energy of Brill and Lindquist.

In both cases the conformal factor in the coordinates of the end has the form
`1 + ‖y‖ ^ (2 - n) h(y / ‖y‖²)` with `h` smooth at the origin, that is, `1` plus the Kelvin
transform `TauCeti.kelvinTransform h`, and the mass is `2 h(0)`, by
`TauCeti.tendsto_normalizedCoordinateFlux_of_pullbackMetricCoeff_eq_smul_one`.

## References

* D. R. Brill, R. W. Lindquist, *Interaction energy in geometrostatics*, Phys. Rev. 131 (1963),
  471–476.
-/

public section

noncomputable section

open Bornology Bundle EuclideanGeometry Filter InnerProductSpace Manifold Metric Module Set
  TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti

section InnerProductSpace

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ι → ℝ} {c : ι → E}

/-! ### The Brill–Lindquist factor -/

section Factor

variable [Fintype ι]

/-- The **Brill–Lindquist factor** `1 + Σᵢ mᵢ / (2 ‖x - cᵢ‖ ^ (n - 2))` on a real inner product
space of dimension `n`, with parameters `mᵢ` and poles `cᵢ`. -/
def brillLindquist (m : ι → ℝ) (c : ι → E) (x : E) : ℝ :=
  1 + ∑ i, m i / (2 * ‖x - c i‖ ^ (finrank ℝ E - 2))

/-- The defining formula of the Brill–Lindquist factor. -/
theorem brillLindquist_apply (m : ι → ℝ) (c : ι → E) (x : E) :
    brillLindquist m c x = 1 + ∑ i, m i / (2 * ‖x - c i‖ ^ (finrank ℝ E - 2)) :=
  (rfl)

/-- The summands of the Brill–Lindquist factor in terms of real powers of the distance. -/
private theorem div_two_mul_norm_pow (hE : 2 ≤ finrank ℝ E) (a : ℝ) (x : E) :
    a / (2 * ‖x‖ ^ (finrank ℝ E - 2)) = a / 2 * ‖x‖ ^ (2 - finrank ℝ E : ℝ) := by
  rw [← neg_sub (finrank ℝ E : ℝ) 2, Real.rpow_neg (norm_nonneg x), ← Nat.cast_ofNat,
    ← Nat.cast_sub hE, Real.rpow_natCast]
  field_simp

/-- For nonnegative parameters the Brill–Lindquist factor is at least `1`. -/
theorem one_le_brillLindquist (hm : ∀ i, 0 ≤ m i) (x : E) : 1 ≤ brillLindquist m c x := by
  rw [brillLindquist_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ div_nonneg (hm i) (by positivity))

/-- For nonnegative parameters the Brill–Lindquist factor is positive. -/
theorem brillLindquist_pos (hm : ∀ i, 0 ≤ m i) (x : E) : 0 < brillLindquist m c x :=
  zero_lt_one.trans_le (one_le_brillLindquist hm x)

/-- The Brill–Lindquist factor is smooth away from its poles. -/
theorem contDiffOn_brillLindquist (m : ι → ℝ) (c : ι → E) {k : ℕ∞ω} :
    ContDiffOn ℝ k (brillLindquist m c) (range c)ᶜ := fun x hx ↦ by
  have hne (i : ι) : x - c i ≠ 0 := sub_ne_zero.2 fun h ↦ hx ⟨i, h.symm⟩
  refine ContDiffAt.contDiffWithinAt ?_
  rw [funext (brillLindquist_apply m c)]
  refine contDiffAt_const.add (ContDiffAt.sum fun i _ ↦ ?_)
  exact contDiffAt_const.div (contDiffAt_const.mul
    (((contDiffAt_id.sub contDiffAt_const).norm ℝ (hne i)).pow _))
    (mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hne i))))

/-- **The Brill–Lindquist factor is harmonic** away from its poles. -/
theorem harmonicOnNhd_brillLindquist [FiniteDimensional ℝ E] (m : ι → ℝ) (c : ι → E) :
    HarmonicOnNhd (brillLindquist m c) (range c)ᶜ := by
  rw [show brillLindquist m c = (fun _ ↦ 1) +
    fun x ↦ ∑ i, m i / (2 * ‖x - c i‖ ^ (finrank ℝ E - 2)) by
      ext x; rw [brillLindquist_apply, Pi.add_apply]]
  refine (harmonicOnNhd_const 1).add (HarmonicOnNhd.sum fun i _ x hx ↦ ?_)
  rcases le_total 2 (finrank ℝ E) with hE | hE
  · simpa only [div_two_mul_norm_pow hE, Pi.smul_def, smul_eq_mul] using
      (harmonicOnNhd_norm_sub_rpow_two_sub_finrank (c i) x fun h ↦ hx ⟨i, h.symm⟩).const_smul
        (c := m i / 2)
  · simp [Nat.sub_eq_zero_of_le hE]

end Factor

/-! ### The Brill–Lindquist metric -/

/-- The domain of the Brill–Lindquist metric: the complement of the finitely many poles `cᵢ`, as an
open subset. -/
def brillLindquistDomain [Finite ι] (c : ι → E) : Opens E :=
  ⟨(range c)ᶜ, (finite_range c).isClosed.isOpen_compl⟩

omit [InnerProductSpace ℝ E] in
@[simp]
theorem coe_brillLindquistDomain [Finite ι] (c : ι → E) :
    (brillLindquistDomain c : Set E) = (range c)ᶜ :=
  (rfl)

omit [InnerProductSpace ℝ E] in
/-- A point lies in the domain of the Brill–Lindquist metric if it is none of the poles. -/
@[simp]
theorem mem_brillLindquistDomain [Finite ι] {x : E} :
    x ∈ brillLindquistDomain c ↔ ∀ i, x ≠ c i := by
  rw [← SetLike.mem_coe, coe_brillLindquistDomain]
  simp [eq_comm]

/-- The **Brill–Lindquist metric** `φ ^ (4 / (n - 2)) ⟪·, ·⟫` on the complement of the points `cᵢ`,
for the Brill–Lindquist factor `φ` with parameters `mᵢ ≥ 0`. -/
def brillLindquistMetric [Fintype ι] (m : ι → ℝ) (c : ι → E) (hm : ∀ i, 0 ≤ m i) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Yamabe.conformallyFlatMetric (brillLindquistDomain c) (brillLindquist m c)
    (coe_brillLindquistDomain c ▸ contDiffOn_brillLindquist m c) fun x _ ↦ brillLindquist_pos hm x

/-- The Brill–Lindquist metric is the conformally flat metric of the Brill–Lindquist factor. -/
theorem brillLindquistMetric_def [Fintype ι] (hm : ∀ i, 0 ≤ m i) :
    brillLindquistMetric m c hm =
      Yamabe.conformallyFlatMetric (brillLindquistDomain c) (brillLindquist m c)
        (coe_brillLindquistDomain c ▸ contDiffOn_brillLindquist m c)
        fun x _ ↦ brillLindquist_pos hm x :=
  (rfl)

/-- **Brill–Lindquist data are time-symmetric vacuum data**: in dimension `n ≥ 3` the scalar
curvature of the Brill–Lindquist metric vanishes. -/
theorem scalarCurvature_brillLindquistMetric [Fintype ι] [FiniteDimensional ℝ E]
    (hE : 3 ≤ finrank ℝ E) (hm : ∀ i, 0 ≤ m i) :
    (brillLindquistMetric m c hm).scalarCurvature = 0 := by
  rw [brillLindquistMetric_def, Yamabe.scalarCurvature_conformallyFlatMetric_eq_zero_iff hE,
    coe_brillLindquistDomain]
  exact harmonicOnNhd_brillLindquist m c

/-! ### The ends -/

/-- The radius `aᵢ = (mᵢ / 2) ^ (1 / (n - 2))` of the inversion parametrizing the end of the
Brill–Lindquist metric at `cᵢ`, for `μ = mᵢ` and a space `E` of dimension `n`. -/
def brillLindquistRadius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : ℝ) : ℝ :=
  (μ / 2) ^ (finrank ℝ E - 2 : ℝ)⁻¹

/-- The defining formula of the radius of the inversion at a pole. -/
theorem brillLindquistRadius_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) : brillLindquistRadius E μ = (μ / 2) ^ (finrank ℝ E - 2 : ℝ)⁻¹ :=
  (rfl)

/-- The radius of the inversion at a pole with positive parameter is positive. -/
theorem brillLindquistRadius_pos {μ : ℝ} (hμ : 0 < μ) : 0 < brillLindquistRadius E μ := by
  rw [brillLindquistRadius_def]
  exact Real.rpow_pos_of_pos (half_pos hμ) _

/-- The radius `a` is determined by `a ^ (n - 2) = μ / 2`. -/
theorem brillLindquistRadius_rpow (hE : finrank ℝ E ≠ 2) {μ : ℝ} (hμ : 0 ≤ μ) :
    brillLindquistRadius E μ ^ (finrank ℝ E - 2 : ℝ) = μ / 2 := by
  rw [brillLindquistRadius_def,
    Real.rpow_inv_rpow (by positivity) (sub_ne_zero.2 (by exact_mod_cast hE))]

/-- The parametrizations of the ends of the Brill–Lindquist metric as maps of the ambient space:
the identity for the end at infinity, and `y ↦ cᵢ + aᵢ² y / ‖y‖²` with
`aᵢ = TauCeti.brillLindquistRadius E mᵢ` for the end at `cᵢ`. -/
def brillLindquistEndMap (m : ι → ℝ) (c : ι → E) : Option ι → E → E
  | none, y => y
  | some i, y => c i + inversion 0 (brillLindquistRadius E (m i)) y

@[simp]
theorem brillLindquistEndMap_none (m : ι → ℝ) (c : ι → E) (y : E) :
    brillLindquistEndMap m c none y = y :=
  (rfl)

@[simp]
theorem brillLindquistEndMap_some (m : ι → ℝ) (c : ι → E) (i : ι) (y : E) :
    brillLindquistEndMap m c (some i) y = c i + inversion 0 (brillLindquistRadius E (m i)) y :=
  (rfl)

open scoped Classical in
/-- The parametrizations of the ends of the Brill–Lindquist metric: the end at infinity for `none`,
and the end at `cᵢ` for `some i`. Where the formula `TauCeti.brillLindquistEndMap` gives one of the
points `cⱼ`, which does not happen near infinity, the value is an arbitrary given point `p`. -/
def brillLindquistEnd [Finite ι] (m : ι → ℝ) (c : ι → E) (p : brillLindquistDomain c)
    (e : Option ι) (y : E) : brillLindquistDomain c :=
  if h : brillLindquistEndMap m c e y ∈ brillLindquistDomain c then ⟨_, h⟩ else p

/-- Where the map `TauCeti.brillLindquistEndMap` avoids the poles, the parametrization of an end is
given by this map. -/
@[simp]
theorem coe_brillLindquistEnd [Finite ι] {p : brillLindquistDomain c} {e : Option ι} {y : E}
    (h : brillLindquistEndMap m c e y ∈ brillLindquistDomain c) :
    (brillLindquistEnd m c p e y : E) = brillLindquistEndMap m c e y := by
  rw [brillLindquistEnd, dite_eq_left_of_eq_true (eq_true h)]

/-- Near infinity the parametrizations of the ends avoid the points `cᵢ`. -/
theorem eventually_brillLindquistEndMap_mem [Finite ι] (hm : ∀ i, 0 < m i)
    (hc : Function.Injective c) (e : Option ι) :
    ∀ᶠ y in cobounded E, brillLindquistEndMap m c e y ∈ brillLindquistDomain c := by
  simp_rw [mem_brillLindquistDomain]
  refine eventually_all.2 fun j ↦ ?_
  rcases e with _ | i
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖c j‖] with y hy h
    rw [brillLindquistEndMap_none] at h
    exact hy.ne (by rw [h])
  rcases eq_or_ne i j with rfl | hij
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with y hy h
    rw [brillLindquistEndMap_some, add_eq_left,
      inversion_eq_center (brillLindquistRadius_pos (hm i)).ne'] at h
    exact norm_pos_iff.1 hy h
  · have h := ((isSymbolAtInfinity_inversion_zero (E := E) 0
      (brillLindquistRadius E (m i))).tendsto_zero (by norm_num)).const_add (c i)
    rw [add_zero] at h
    exact h.eventually_ne (hc.ne hij)

/-- For positive parameters the parametrizations of the ends are injective on all of `E`. -/
theorem brillLindquistEndMap_injective (hm : ∀ i, 0 < m i) (e : Option ι) :
    Function.Injective (brillLindquistEndMap m c e) := by
  rcases e with _ | i
  · rw [funext (brillLindquistEndMap_none m c)]
    exact Function.injective_id
  · rw [funext (brillLindquistEndMap_some m c i)]
    exact (add_right_injective (c i)).comp
      (inversion_injective 0 (brillLindquistRadius_pos (hm i)).ne')

/-- The parametrizations of the ends are smooth away from the origin. -/
theorem contDiffAt_brillLindquistEndMap (e : Option ι) {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (brillLindquistEndMap m c e) y := by
  rcases e with _ | i
  · rw [funext (brillLindquistEndMap_none m c)]
    exact contDiffAt_fun_id
  · rw [funext (brillLindquistEndMap_some m c i)]
    exact contDiffAt_const.add (contDiffAt_inversion hy)

/-- The parametrizations of the ends have invertible derivative away from the origin. -/
theorem isInvertible_fderiv_brillLindquistEndMap (hm : ∀ i, 0 < m i) (e : Option ι) {y : E}
    (hy : y ≠ 0) : (fderiv ℝ (brillLindquistEndMap m c e) y).IsInvertible := by
  rcases e with _ | i
  · rw [funext (brillLindquistEndMap_none m c), fderiv_fun_id, ← ContinuousLinearEquiv.coe_refl]
    exact ContinuousLinearMap.isInvertible_equiv
  · rw [funext (brillLindquistEndMap_some m c i), fderiv_const_add,
      (hasFDerivAt_inversionFDerivEquiv 0 y _ (brillLindquistRadius_pos (hm i)).ne' hy).fderiv]
    exact ContinuousLinearMap.isInvertible_equiv

/-- The factor by which the parametrization `TauCeti.brillLindquistEndMap` of an end multiplies
squared lengths at `y`: it is `1` for the end at infinity, and `(aᵢ / ‖y‖) ^ 4` with
`aᵢ = TauCeti.brillLindquistRadius E mᵢ` for the end at `cᵢ`. -/
def brillLindquistEndScale (m : ι → ℝ) : Option ι → E → ℝ
  | none, _ => 1
  | some i, y => (brillLindquistRadius E (m i) / ‖y‖) ^ 4

@[simp]
theorem brillLindquistEndScale_none (m : ι → ℝ) (y : E) : brillLindquistEndScale m none y = 1 :=
  (rfl)

@[simp]
theorem brillLindquistEndScale_some (m : ι → ℝ) (i : ι) (y : E) :
    brillLindquistEndScale m (some i) y = (brillLindquistRadius E (m i) / ‖y‖) ^ 4 :=
  (rfl)

/-- The parametrization of an end is conformal, with conformal factor
`TauCeti.brillLindquistEndScale`. -/
theorem inner_fderiv_brillLindquistEndMap (e : Option ι) (y v w : E) :
    ⟪fderiv ℝ (brillLindquistEndMap m c e) y v, fderiv ℝ (brillLindquistEndMap m c e) y w⟫ =
      brillLindquistEndScale m e y * ⟪v, w⟫ := by
  rcases e with _ | i
  · rw [funext (brillLindquistEndMap_none m c), fderiv_fun_id]
    simp
  · rw [funext (brillLindquistEndMap_some m c i), fderiv_const_add, inner_fderiv_inversion,
      dist_zero_right, brillLindquistEndScale_some]

/-! ### The conformal factor in the coordinates of an end -/

variable [Fintype ι] [DecidableEq ι]

/-- The **masses of the Brill–Lindquist data**: `Σᵢ mᵢ` at infinity, and
`mᵢ (1 + Σ_{j ≠ i} mⱼ / (2 ‖cᵢ - cⱼ‖ ^ (n - 2)))` at the end at `cᵢ`. -/
def brillLindquistMass (m : ι → ℝ) (c : ι → E) : Option ι → ℝ
  | none => ∑ i, m i
  | some i => m i * (1 + ∑ j ∈ Finset.univ.erase i,
      m j / (2 * ‖c i - c j‖ ^ (finrank ℝ E - 2)))

@[simp]
theorem brillLindquistMass_none (m : ι → ℝ) (c : ι → E) :
    brillLindquistMass m c none = ∑ i, m i :=
  (rfl)

@[simp]
theorem brillLindquistMass_some (m : ι → ℝ) (c : ι → E) (i : ι) :
    brillLindquistMass m c (some i) = m i * (1 + ∑ j ∈ Finset.univ.erase i,
      m j / (2 * ‖c i - c j‖ ^ (finrank ℝ E - 2))) :=
  (rfl)

/-- For one point, the spatial Schwarzschild metric, the masses at both ends are equal to the
parameter `m`. -/
theorem brillLindquistMass_of_unique [Unique ι] (m : ι → ℝ) (c : ι → E) (e : Option ι) :
    brillLindquistMass m c e = m default := by
  rcases e with _ | i
  · simp
  · rw [brillLindquistMass_some, Finset.sum_eq_zero, add_zero, mul_one, Subsingleton.elim i default]
    exact fun j hj ↦ (Finset.ne_of_mem_erase hj (Subsingleton.elim j i)).elim

/-- In the presence of a second pole `cⱼ`, the mass of the end at `cᵢ` exceeds the parameter
`mᵢ`. -/
theorem lt_brillLindquistMass_some (hm : ∀ i, 0 < m i) (hc : Function.Injective c) {i j : ι}
    (hij : j ≠ i) : m i < brillLindquistMass m c (some i) := by
  rw [brillLindquistMass_some, lt_mul_iff_one_lt_right (hm i), lt_add_iff_pos_right]
  refine Finset.sum_pos (fun k hk ↦ div_pos (hm k) (mul_pos two_pos (pow_pos ?_ _)))
    ⟨j, Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩⟩
  exact norm_pos_iff.2 (sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hk).symm))

/-- The function `h` for which the conformal factor of the Brill–Lindquist metric, in the
coordinates of an end, is `1 + TauCeti.kelvinTransform h`. -/
private def endProfile (m : ι → ℝ) (c : ι → E) : Option ι → E → ℝ
  | none, z => ∑ i, m i / 2 *
      (1 - 2 * ⟪z, c i⟫ + ‖c i‖ ^ 2 * ‖z‖ ^ 2) ^ ((2 - finrank ℝ E : ℝ) / 2)
  | some i, z => m i / 2 * (1 + ∑ j ∈ Finset.univ.erase i,
      m j / 2 * ‖c i - c j + brillLindquistRadius E (m i) ^ 2 • z‖ ^ (2 - finrank ℝ E : ℝ))

/-- The profile of the end at infinity as a function. -/
private theorem endProfile_none (m : ι → ℝ) (c : ι → E) :
    endProfile m c none = fun z ↦ ∑ i, m i / 2 *
      (1 - 2 * ⟪z, c i⟫ + ‖c i‖ ^ 2 * ‖z‖ ^ 2) ^ ((2 - finrank ℝ E : ℝ) / 2) :=
  rfl

/-- The profile of the end at a pole as a function. -/
private theorem endProfile_some (m : ι → ℝ) (c : ι → E) (i : ι) :
    endProfile m c (some i) = fun z ↦ m i / 2 * (1 + ∑ j ∈ Finset.univ.erase i,
      m j / 2 * ‖c i - c j + brillLindquistRadius E (m i) ^ 2 • z‖ ^ (2 - finrank ℝ E : ℝ)) :=
  rfl

/-- Twice the value of the profile of an end at the origin is the mass of the end. -/
private theorem two_mul_endProfile_zero (hE : 2 ≤ finrank ℝ E) (e : Option ι) :
    2 * endProfile m c e 0 = brillLindquistMass m c e := by
  rcases e with _ | i
  · simp [endProfile_none, Finset.mul_sum, mul_div_cancel₀]
  · simp only [endProfile_some, brillLindquistMass_some, div_two_mul_norm_pow hE, smul_zero,
      add_zero]
    ring

/-- The profile of the end at infinity is smooth at the origin. -/
private theorem contDiffAt_endProfile_none {k : ℕ∞ω} :
    ContDiffAt ℝ k (endProfile m c none) 0 := by
  rw [endProfile_none]
  refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (ContDiffAt.rpow_const_of_ne ?_ (by simp))
  exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_const))).add
    (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)

/-- The profile of an end is smooth at the origin. -/
private theorem contDiffAt_endProfile (hc : Function.Injective c) (e : Option ι) {k : ℕ∞ω} :
    ContDiffAt ℝ k (endProfile m c e) 0 := by
  rcases e with _ | i
  · exact contDiffAt_endProfile_none
  · rw [endProfile_some]
    refine contDiffAt_const.mul (contDiffAt_const.add (ContDiffAt.sum fun j hj ↦
      contDiffAt_const.mul (ContDiffAt.rpow_const_of_ne (ContDiffAt.norm ℝ ?_ ?_) ?_)))
    · exact contDiffAt_const.add (contDiffAt_id.const_smul _)
    all_goals simpa [sub_eq_zero] using hc.ne (Finset.ne_of_mem_erase hj).symm

/-- The expansion of the Brill–Lindquist factor at infinity. -/
private theorem brillLindquist_eq_one_add_kelvinTransform_endProfile (hE : 2 ≤ finrank ℝ E) {y : E}
    (hy : y ≠ 0) : brillLindquist m c y =
      1 + kelvinTransform (endProfile m c none) y := by
  simp only [kelvinTransform_apply, smul_eq_mul, endProfile_none, brillLindquist_apply,
    div_two_mul_norm_pow hE, Finset.mul_sum, norm_sub_rpow_eq_norm_rpow_mul_inversion_zero_one hy]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The conformal factor in the coordinates of an end.** -/
private theorem brillLindquist_brillLindquistEndMap_rpow_mul_brillLindquistEndScale
    (hE : 3 ≤ finrank ℝ E) (hm : ∀ i, 0 < m i) (e : Option ι) {y : E} (hy : y ≠ 0) :
    brillLindquist m c (brillLindquistEndMap m c e y) ^ (4 / (finrank ℝ E - 2 : ℝ)) *
        brillLindquistEndScale m e y =
      (1 + kelvinTransform (endProfile m c e) y) ^ (4 / (finrank ℝ E - 2 : ℝ)) := by
  have hE' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
  have hE2 : (finrank ℝ E - 2 : ℝ) ≠ 0 := by linarith
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  rcases e with _ | i
  · rw [brillLindquistEndScale_none, mul_one, brillLindquistEndMap_none,
      brillLindquist_eq_one_add_kelvinTransform_endProfile (by omega) hy]
  · set a := brillLindquistRadius E (m i) with ha
    have ha0 : 0 < a := brillLindquistRadius_pos (hm i)
    have hq0 : 0 < a / ‖y‖ := div_pos ha0 hy'
    have ham : a ^ (finrank ℝ E - 2 : ℝ) = m i / 2 :=
      brillLindquistRadius_rpow (by omega) (hm i).le
    -- The scale is the `4 / (n - 2)`-th power of `(a / ‖y‖) ^ (n - 2)`.
    have hscale : brillLindquistEndScale m (some i) y =
        ((a / ‖y‖) ^ (finrank ℝ E - 2 : ℝ)) ^ (4 / (finrank ℝ E - 2 : ℝ)) := by
      rw [brillLindquistEndScale_some, ← ha, ← Real.rpow_mul hq0.le, mul_div_cancel₀ _ hE2,
        Real.rpow_ofNat]
    have hq : (a / ‖y‖) ^ (finrank ℝ E - 2 : ℝ) = m i / 2 * ‖y‖ ^ (2 - finrank ℝ E : ℝ) := by
      rw [Real.div_rpow ha0.le hy'.le, ham, div_eq_mul_inv, ← Real.rpow_neg hy'.le, neg_sub]
    -- The summand of the pole `cᵢ` itself contributes the constant `1`.
    have hself : m i / 2 * ‖inversion 0 a y‖ ^ (2 - finrank ℝ E : ℝ) *
        (a / ‖y‖) ^ (finrank ℝ E - 2 : ℝ) = 1 := by
      have hnorm : ‖inversion 0 a y‖ = a * (a / ‖y‖) := by rw [norm_inversion_zero]; ring
      calc _ = (a * (a / ‖y‖)) ^ (finrank ℝ E - 2 : ℝ) *
            (a * (a / ‖y‖)) ^ (2 - finrank ℝ E : ℝ) := by
            rw [hnorm, Real.mul_rpow (z := finrank ℝ E - 2) ha0.le hq0.le, ham]
            ring
        _ = 1 := by rw [← Real.rpow_add (mul_pos ha0 hq0)]; simp
    -- The other summands give the profile of the end.
    set S := ∑ j ∈ Finset.univ.erase i,
      m j / 2 * ‖c i - c j + inversion 0 a y‖ ^ (2 - finrank ℝ E : ℝ) with hS
    have hsum : brillLindquist m c (c i + inversion 0 a y) =
        1 + (m i / 2 * ‖inversion 0 a y‖ ^ (2 - finrank ℝ E : ℝ) + S) := by
      simp only [brillLindquist_apply, div_two_mul_norm_pow (by omega : 2 ≤ finrank ℝ E), hS,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_right_comm (c i),
        sub_self, zero_add]
    have hinv : a ^ 2 • inversion 0 1 y = inversion 0 a y := by
      simp [inversion_def, smul_smul, div_eq_mul_inv, mul_pow]
    have hprofile : endProfile m c (some i) (inversion 0 1 y) = m i / 2 * (1 + S) := by
      simp only [endProfile_some, ← ha, hinv, hS]
    rw [hscale, ← Real.mul_rpow (brillLindquist_pos (fun i ↦ (hm i).le) _).le (by positivity),
      brillLindquistEndMap_some, ← ha]
    congr 1
    calc _ = m i / 2 * ‖inversion 0 a y‖ ^ (2 - finrank ℝ E : ℝ) *
            (a / ‖y‖) ^ (finrank ℝ E - 2 : ℝ) +
          (1 + S) * (a / ‖y‖) ^ (finrank ℝ E - 2 : ℝ) := by rw [hsum]; ring
      _ = _ := by rw [hself, hq, kelvinTransform_apply, smul_eq_mul, hprofile]; ring

end InnerProductSpace

section EuclideanSpace

variable {ι : Type*} [Fintype ι] {n : ℕ} {m : ι → ℝ} {c : ι → EuclideanSpace ℝ (Fin n)}

/-- **The metric coefficients of the Brill–Lindquist metric in the coordinates of an end.** Where
the parametrization `ψ` of an end avoids the poles, they are `φ(ψ(y)) ^ (4 / (n - 2)) s(y) δ_ij`,
for the Brill–Lindquist factor `φ` and the factor `s = TauCeti.brillLindquistEndScale m e` by which
`ψ` multiplies squared lengths. -/
theorem pullbackMetricCoeff_brillLindquistEnd (hm : ∀ i, 0 ≤ m i) (p : brillLindquistDomain c)
    (e : Option ι) {y : EuclideanSpace ℝ (Fin n)}
    (hmem : ∀ᶠ z in 𝓝 y, brillLindquistEndMap m c e z ∈ brillLindquistDomain c) :
    (letI : RiemannianBundle
        (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      ⟨(brillLindquistMetric m c hm).toRiemannianMetric⟩;
      pullbackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (brillLindquistEnd m c p e) y) =
      (brillLindquist m c (brillLindquistEndMap m c e y) ^ (4 / (n - 2 : ℝ)) *
        brillLindquistEndScale m e y) • 1 := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hcoe : (fun z ↦ (brillLindquistEnd m c p e z : EuclideanSpace ℝ (Fin n))) =ᶠ[𝓝 y]
      brillLindquistEndMap m c e := hmem.mono fun z hz ↦ coe_brillLindquistEnd hz
  have hsmooth : ContDiffAt ℝ ∞ (brillLindquistEndMap m c e) y := by
    rcases e with _ | i
    · rw [funext (brillLindquistEndMap_none m c)]
      exact contDiffAt_fun_id
    · -- The parametrization of the end at `cᵢ` maps the origin to the pole `cᵢ`.
      refine contDiffAt_brillLindquistEndMap _ ?_
      rintro rfl
      exact mem_brillLindquistDomain.1 hmem.self_of_nhds i (by simp)
  have hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (brillLindquistEnd m c p e) y := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (hsmooth.congr_of_eventuallyEq hcoe).contMDiffAt
  rw [brillLindquistMetric_def, pullbackMetricCoeff_conformallyFlatMetric _ _ hφ, hE,
    hcoe.fderiv_eq, hcoe.eq_of_nhds, mul_smul]
  congr 1
  ext i j
  rw [Matrix.gram_apply, inner_fderiv_brillLindquistEndMap, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal]

/-- The metric coefficients in the coordinates of an end, in terms of the profile of the end. -/
private theorem pullbackMetricCoeff_brillLindquistEnd_eq_one_add_kelvinTransform_rpow_smul_one
    [DecidableEq ι] (hn : 3 ≤ n) (hm : ∀ i, 0 < m i) (p : brillLindquistDomain c) (e : Option ι)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (hmem : ∀ᶠ z in 𝓝 y, brillLindquistEndMap m c e z ∈ brillLindquistDomain c) :
    (letI : RiemannianBundle
        (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      ⟨(brillLindquistMetric m c fun i ↦ (hm i).le).toRiemannianMetric⟩;
      pullbackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (brillLindquistEnd m c p e) y) =
      (1 + kelvinTransform (endProfile m c e) y) ^ (4 / (n - 2 : ℝ)) • 1 := by
  have key := brillLindquist_brillLindquistEndMap_rpow_mul_brillLindquistEndScale (c := c)
    (by simpa using hn) hm e hy
  rw [finrank_euclideanSpace_fin] at key
  rw [← key]
  exact pullbackMetricCoeff_brillLindquistEnd (fun i ↦ (hm i).le) p e hmem

/-- Each parametrization of an end of the Brill–Lindquist metric is, on the exterior of every
sufficiently large ball, an asymptotically Euclidean end of order `n - 2`. -/
theorem eventually_isAsymptoticallyEuclideanEnd_brillLindquistEnd (hn : 3 ≤ n)
    (hm : ∀ i, 0 < m i) (hc : Function.Injective c) (p : brillLindquistDomain c) (e : Option ι) :
    letI : RiemannianBundle
        (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      ⟨(brillLindquistMetric m c fun i ↦ (hm i).le).toRiemannianMetric⟩
    ∀ᶠ r in atTop, IsAsymptoticallyEuclideanEnd 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (n - 2) r
      (brillLindquistEnd m c p e) := by
  classical
  let _ : RiemannianBundle
      (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    ⟨(brillLindquistMetric m c fun i ↦ (hm i).le).toRiemannianMetric⟩
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall
    (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1
      ((eventually_brillLindquistEndMap_mem hm hc e).and
        (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0))
  have hopen : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ :=
    isClosed_closedBall.isOpen_compl
  have hne {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (closedBall 0 R)ᶜ) : y ≠ 0 :=
    norm_pos_iff.1 (hR hy).2
  have hcoe : EqOn (Subtype.val ∘ brillLindquistEnd m c p e) (brillLindquistEndMap m c e)
      (closedBall 0 R)ᶜ := fun y hy ↦ coe_brillLindquistEnd (hR hy).1
  have hsmooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (brillLindquistEnd m c p e) (closedBall 0 R)ᶜ := by
    rw [← ContMDiffOn.subtypeVal_comp_iff]
    exact ContMDiffOn.congr (fun y hy ↦
      (contDiffAt_brillLindquistEndMap e (hne hy)).contMDiffAt.contMDiffWithinAt) hcoe
  refine IsAsymptoticallyEuclideanEnd.eventually_of_pullbackMetricCoeff_eq_smul_one hn hsmooth
    (fun y hy z hz h ↦ brillLindquistEndMap_injective (c := c) hm e ?_) (fun y hy ↦ ?_)
    (contDiffAt_endProfile (m := m) hc e) ?_
  · rw [← hcoe hy, ← hcoe hz, Function.comp_apply, Function.comp_apply, h]
  · -- The composite with the inclusion of the open subset has invertible differential.
    have hd := (hsmooth.contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by simp)
    have hinv : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (Subtype.val ∘ brillLindquistEnd m c p e) y).IsInvertible := by
      rw [mfderiv_eq_fderiv, (hcoe.eventuallyEq_of_mem (hopen.mem_nhds hy)).fderiv_eq]
      exact isInvertible_fderiv_brillLindquistEndMap hm e (hne hy)
    exact (isInvertible_mfderiv_of_isInvertible_mfderiv_comp rfl
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) hd hinv).1
  · filter_upwards [(hasBasis_cobounded_compl_closedBall 0).mem_of_mem (i := R) trivial] with y hy
    exact pullbackMetricCoeff_brillLindquistEnd_eq_one_add_kelvinTransform_rpow_smul_one hn hm p e
      (hne hy) (eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ (hR hz).1)

/-- **The masses of the Brill–Lindquist data.** The normalized fluxes of the Brill–Lindquist metric
through large coordinate spheres of an end tend to `Σᵢ mᵢ` at infinity and to
`mᵢ (1 + Σ_{j ≠ i} mⱼ / (2 ‖cᵢ - cⱼ‖ ^ (n - 2)))` at the end at `cᵢ`. -/
theorem tendsto_normalizedCoordinateFlux_brillLindquistEnd [DecidableEq ι] (hn : 3 ≤ n)
    (hm : ∀ i, 0 < m i) (hc : Function.Injective c) (p : brillLindquistDomain c) (e : Option ι) :
    letI : RiemannianBundle
        (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      ⟨(brillLindquistMetric m c fun i ↦ (hm i).le).toRiemannianMetric⟩
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (brillLindquistEnd m c p e))) atTop (𝓝 (brillLindquistMass m c e)) := by
  let _ : RiemannianBundle
      (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    ⟨(brillLindquistMetric m c fun i ↦ (hm i).le).toRiemannianMetric⟩
  rw [← two_mul_endProfile_zero (by rw [finrank_euclideanSpace_fin]; omega)]
  refine tendsto_normalizedCoordinateFlux_of_pullbackMetricCoeff_eq_smul_one hn
    (contDiffAt_endProfile (m := m) hc e) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0,
    Metric.eventually_cobounded_eventually_nhds.2 (eventually_brillLindquistEndMap_mem hm hc e)]
    with y hy hmem
  exact pullbackMetricCoeff_brillLindquistEnd_eq_one_add_kelvinTransform_rpow_smul_one hn hm p e
    (norm_pos_iff.1 hy) hmem

/-- **The mass at infinity as a flux on `ℝⁿ`.** For arbitrary real parameters `mᵢ` and points `cᵢ`,
the normalized fluxes of the coefficients `φ ^ (4 / (n - 2)) δ_ij`, for the Brill–Lindquist factor
`φ`, tend to `Σᵢ mᵢ`. -/
theorem tendsto_normalizedCoordinateFlux_brillLindquist (hn : 3 ≤ n) (m : ι → ℝ)
    (c : ι → EuclideanSpace ℝ (Fin n)) :
    Tendsto (normalizedCoordinateFlux fun (y : EuclideanSpace ℝ (Fin n)) i j ↦
      if i = j then brillLindquist m c y ^ (4 / (n - 2 : ℝ)) else 0) atTop (𝓝 (∑ i, m i)) := by
  classical
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [← brillLindquistMass_none m c, ← two_mul_endProfile_zero (by omega)]
  refine (tendsto_normalizedCoordinateFlux_one_add_kelvinTransform_rpow hn
    contDiffAt_endProfile_none).congr'
      (normalizedCoordinateFlux_eventuallyEq_of_eqOn (R := 0) fun y hy ↦ ?_)
  have hy : y ≠ 0 := norm_pos_iff.1 hy
  simp only [brillLindquist_eq_one_add_kelvinTransform_endProfile (m := m) (c := c) (by omega) hy]

/-! ### The finite-ended structure -/

omit [Fintype ι] in
/-- **The end at infinity.** Its image is the exterior of a ball about the origin. -/
theorem image_brillLindquistEnd_none_compl_closedBall [Finite ι] (p : brillLindquistDomain c)
    {r : ℝ}
    (hmem : ∀ y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ, y ∈ brillLindquistDomain c) :
    brillLindquistEnd m c p none '' (closedBall 0 r)ᶜ =
      {x : brillLindquistDomain c | r < ‖(x : EuclideanSpace ℝ (Fin n))‖} := by
  have hcoe {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ brillLindquistDomain c) :
      (brillLindquistEnd m c p none y : EuclideanSpace ℝ (Fin n)) = y := by
    rw [coe_brillLindquistEnd (by rwa [brillLindquistEndMap_none]), brillLindquistEndMap_none]
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, by simpa using hx, Subtype.ext (hcoe x.property)⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [hcoe (hmem y hy)] using hy

omit [Fintype ι] in
/-- **The end at a pole.** The parametrization of the end at `cᵢ` maps the exterior of the ball of
radius `r` onto the punctured ball of radius `aᵢ² / r` about `cᵢ`, where
`aᵢ = TauCeti.brillLindquistRadius _ mᵢ`. -/
theorem image_brillLindquistEnd_some_compl_closedBall [Finite ι] {i : ι} (hi : 0 < m i)
    (p : brillLindquistDomain c) {r : ℝ} (hr : 0 < r)
    (hmem : ∀ y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ,
      brillLindquistEndMap m c (some i) y ∈ brillLindquistDomain c) :
    brillLindquistEnd m c p (some i) '' (closedBall 0 r)ᶜ =
      {x : brillLindquistDomain c | ‖(x : EuclideanSpace ℝ (Fin n)) - c i‖ <
        brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) ^ 2 / r} := by
  ext x
  set a := brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) with ha
  have ha0 : 0 < a := brillLindquistRadius_pos hi
  have hx0 : 0 < ‖(x : EuclideanSpace ℝ (Fin n)) - c i‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (mem_brillLindquistDomain.1 x.property i))
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : r < ‖y‖ := by simpa using hy
    simp only [mem_ofPred_eq, coe_brillLindquistEnd (hmem y hy), brillLindquistEndMap_some,
      add_sub_cancel_left, norm_inversion_zero, ← ha]
    gcongr
  · have hy : inversion 0 a ((x : EuclideanSpace ℝ (Fin n)) - c i) ∈
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inversion_zero]
      exact (lt_div_comm₀ hx0 hr).1 hx
    refine ⟨_, hy, Subtype.ext ?_⟩
    rw [coe_brillLindquistEnd (hmem _ hy), brillLindquistEndMap_some, ← ha,
      inversion_inversion _ ha0.ne', add_sub_cancel]

omit [Fintype ι] in
/-- All sufficiently large radii `r` separate the ends: the punctured balls of radii `aᵢ² / r` about
the points `cᵢ` are disjoint and contained in the ball of radius `r`, and the parametrizations of
the ends avoid the points `cᵢ` on the exterior of this ball. -/
private theorem eventually_separated [Finite ι] (hm : ∀ i, 0 < m i) (hc : Function.Injective c) :
    ∀ᶠ r in atTop, 0 < r ∧
      (∀ i, ‖c i‖ + brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) ^ 2 / r < r) ∧
      (∀ i j, i ≠ j → brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) ^ 2 / r +
        brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m j) ^ 2 / r < ‖c i - c j‖) ∧
      ∀ e, ∀ y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ,
        brillLindquistEndMap m c e y ∈ brillLindquistDomain c := by
  have hlim (i : ι) : Tendsto
      (fun r ↦ brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) ^ 2 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine (eventually_gt_atTop 0).and ((eventually_all.2 fun i ↦ ?_).and
    ((eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_).and (eventually_all.2 fun e ↦ ?_)))
  · filter_upwards [(hlim i).eventually_lt_const one_pos, eventually_gt_atTop (‖c i‖ + 1)]
      with r h1 h2
    linarith
  · by_cases hij : i = j
    · simp [hij]
    · have h := (hlim i).add (hlim j)
      rw [add_zero] at h
      exact (h.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 (hc.ne hij)))).mono
        fun _ hr _ ↦ hr
  · obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall
      (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1 (eventually_brillLindquistEndMap_mem hm hc e)
    filter_upwards [eventually_ge_atTop R] with r hr y hy
    exact hR (compl_subset_compl.2 (closedBall_subset_closedBall hr) hy)

omit [Fintype ι] in
/-- If the radius `r` separates the ends, then the images of the exterior of the ball of radius `r`
under the parametrizations of the ends are pairwise disjoint. -/
private theorem pairwise_disjoint_image_brillLindquistEnd_compl_closedBall [Finite ι]
    (hm : ∀ i, 0 < m i) (p : brillLindquistDomain c) {r : ℝ} (hr0 : 0 < r)
    (hfar : ∀ i, ‖c i‖ + brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) ^ 2 / r < r)
    (hsep : ∀ i j, i ≠ j → brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) ^ 2 / r +
      brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m j) ^ 2 / r < ‖c i - c j‖)
    (hmem : ∀ e, ∀ y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ,
      brillLindquistEndMap m c e y ∈ brillLindquistDomain c) :
    Pairwise fun e e' : Option ι ↦ Disjoint (brillLindquistEnd m c p e '' (closedBall 0 r)ᶜ)
      (brillLindquistEnd m c p e' '' (closedBall 0 r)ᶜ) := by
  have hinfty := image_brillLindquistEnd_none_compl_closedBall (m := m) p
    (by simpa only [brillLindquistEndMap_none] using hmem none)
  have hpole (i : ι) := image_brillLindquistEnd_some_compl_closedBall (hm i) p hr0 (hmem (some i))
  -- The exterior of the large ball is disjoint from the small balls.
  have hnone (i : ι) : Disjoint (brillLindquistEnd m c p none '' (closedBall 0 r)ᶜ)
      (brillLindquistEnd m c p (some i) '' (closedBall 0 r)ᶜ) := by
    rw [hinfty, hpole, Set.disjoint_left]
    intro x hx hx'
    rw [mem_ofPred_eq] at hx hx'
    linarith [hfar i, norm_le_norm_add_norm_sub (c i) (x : EuclideanSpace ℝ (Fin n)),
      norm_sub_rev (c i) (x : EuclideanSpace ℝ (Fin n))]
  rintro (_ | i) (_ | j) hij
  · exact (hij rfl).elim
  · exact hnone j
  · exact (hnone i).symm
  · rw [hpole, hpole, Set.disjoint_left]
    intro x hx hx'
    rw [mem_ofPred_eq] at hx hx'
    have h := norm_sub_le_norm_sub_add_norm_sub (c i) (x : EuclideanSpace ℝ (Fin n)) (c j)
    rw [norm_sub_rev (c i) (x : EuclideanSpace ℝ (Fin n))] at h
    linarith [hsep i j fun h ↦ hij (congrArg some h)]

/-- **Brill–Lindquist data have `N + 1` asymptotically Euclidean ends.** In dimension `n ≥ 3`, for
`mᵢ > 0` and `N` distinct points `cᵢ`, the complement of the points `cᵢ` with the Brill–Lindquist
metric is finite-ended asymptotically Euclidean of order `n - 2`. Its ends are the end at infinity
and one end at each point `cᵢ`, on the exterior of any sufficiently large ball. -/
theorem eventually_isFiniteEndedAsymptoticallyEuclidean_brillLindquistEnd (hn : 3 ≤ n)
    (hm : ∀ i, 0 < m i) (hc : Function.Injective c) (p : brillLindquistDomain c) :
    letI : RiemannianBundle
        (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
      ⟨(brillLindquistMetric m c fun i ↦ (hm i).le).toRiemannianMetric⟩
    ∀ᶠ r in atTop, IsFiniteEndedAsymptoticallyEuclidean 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (n - 2)
      (fun _ : Option ι ↦ r) (brillLindquistEnd m c p) := by
  let _ : RiemannianBundle
      (fun x : brillLindquistDomain c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    ⟨(brillLindquistMetric m c fun i ↦ (hm i).le).toRiemannianMetric⟩
  filter_upwards [eventually_separated hm hc, eventually_all.2 fun e ↦
    eventually_isAsymptoticallyEuclideanEnd_brillLindquistEnd hn hm hc p e]
    with r ⟨hr0, hfar, hsep, hmem⟩ hend
  have hinfty := image_brillLindquistEnd_none_compl_closedBall (m := m) p
    (by simpa only [brillLindquistEndMap_none] using hmem none)
  have hpole (i : ι) := image_brillLindquistEnd_some_compl_closedBall (hm i) p hr0 (hmem (some i))
  refine
    { finite := inferInstance
      nonempty := inferInstance
      isAsymptoticallyEuclideanEnd := hend
      pairwise_disjoint := pairwise_disjoint_image_brillLindquistEnd_compl_closedBall hm p hr0 hfar
        hsep hmem
      isCompact_compl_iUnion := ?_ }
  · -- The rest is a closed ball without finitely many open balls about the points `cᵢ`.
    rw [Subtype.isCompact_iff]
    convert (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).inter_right
      (isClosed_iInter fun i ↦ (isOpen_ball (x := c i)
        (ε := brillLindquistRadius (EuclideanSpace ℝ (Fin n)) (m i) ^ 2 / r)).isClosed_compl)
      using 1
    ext x
    rw [iUnion_option, hinfty]
    simp only [hpole, mem_image, mem_compl_iff, mem_union, mem_iUnion,
      mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_closedBall_zero_iff, mem_ball, dist_eq_norm,
      not_or, not_lt, not_exists]
    refine ⟨?_, fun hx ↦ ⟨⟨x, mem_brillLindquistDomain.2 fun i h ↦ ?_⟩, hx, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · have := hx.2 i
      rw [h, sub_self, norm_zero] at this
      exact (div_pos (pow_pos (brillLindquistRadius_pos (hm i)) 2) hr0).not_ge this

end EuclideanSpace

end TauCeti
