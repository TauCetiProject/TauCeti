/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ExtendFrom
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Edge
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Vertex
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Boundary values of the Schwarz--Christoffel map

The Schwarz--Christoffel primitive has two kinds of boundary point on the real axis.  Away from
the prevertices it continues holomorphically across a neighbourhood, while at a prevertex it still
has a finite limit when the total exponent there is greater than `-1`.  This file packages both
cases in a single boundary map.

The canonical value `schwarzChristoffelBoundary a e z₀ x` is Mathlib's `extendFrom` extension of
the primitive from the upper half-plane.  That extension is a genuine limit of the primitive
wherever such a limit exists, which is the case whenever the total exponent at `x` is greater
than `-1`; this includes every point which is not a prevertex.  At every prevertex it agrees with
`schwarzChristoffelVertex`, and on an interval free of nonzero prevertices it is continuous,
injective, and has the explicit straight-edge increment formula from the boundary continuation.
Thus the boundary map is the common object in which the vertices and the open edges of the
eventual polygon meet.

## Main definitions

* `TauCeti.schwarzChristoffelBoundary` -- the boundary value of the Schwarz--Christoffel
  primitive at a real point.

## Main results

* `TauCeti.tendsto_schwarzChristoffelPrimitive_boundary` -- the primitive tends to the boundary
  value wherever the total exponent is greater than `-1`.
* `TauCeti.schwarzChristoffelBoundary_apply_prevertex` -- at a prevertex, the boundary value is the
  previously constructed Schwarz--Christoffel vertex.
* `TauCeti.schwarzChristoffelBoundary_change_base` -- changing the normalization point of the
  primitive subtracts a constant from the boundary map.
* `TauCeti.schwarzChristoffelBoundary_sub_eq` -- an increment of the boundary map along an open
  edge is a real integral times the fixed edge direction.
* `TauCeti.schwarzChristoffelBoundary_injOn` and
  `TauCeti.collinear_schwarzChristoffelBoundary_image` -- an open edge is embedded in a line.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 6, Section 2.
* T. Driscoll and L. Trefethen, *Schwarz--Christoffel Mapping*, Ch. 2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology UpperHalfPlane

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- At a point of an interval containing no prevertex with nonzero exponent, the sum of the
exponents at that point vanishes. -/
theorem sum_filter_eq_zero_of_mem_Ioo (a e : ι → ℝ) {p q x : ℝ}
    (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) (hx : x ∈ Ioo p q) :
    ∑ i with a i = x, e i = 0 := by
  exact Finset.sum_filter_eq_zero_of_ne fun i _ he hax ↦ ha i he (hax ▸ hx)

/-- The **boundary value of the Schwarz--Christoffel map** at a real point: the value at that
point of Mathlib's `extendFrom` extension of the normalized primitive from the upper half-plane.
The extension is total, so this is a limit of the primitive only where such a limit exists; that
happens whenever the total exponent at the point is greater than `-1`, by
`tendsto_schwarzChristoffelPrimitive_boundary`, and the value is unspecified elsewhere. -/
def schwarzChristoffelBoundary (a e : ι → ℝ) (z₀ : UpperHalfPlane) (x : ℝ) : ℂ :=
  extendFrom upperHalfPlaneSet (schwarzChristoffelPrimitive a e z₀) (x : ℂ)

/-- A limit of the Schwarz--Christoffel primitive from the upper half-plane is its canonical
boundary value. -/
theorem schwarzChristoffelBoundary_eq_of_tendsto (a e : ι → ℝ) (z₀ : UpperHalfPlane)
    (x : ℝ) {v : ℂ} (h : Tendsto (schwarzChristoffelPrimitive a e z₀)
      (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 v)) :
    schwarzChristoffelBoundary a e z₀ x = v := by
  rw [schwarzChristoffelBoundary]
  exact extendFrom_eq (by rw [Complex.closure_setOfPred_lt_im]; simp) h

/-- At a prevertex, the canonical Schwarz--Christoffel boundary value is the Schwarz--Christoffel
vertex. Both are defined as the limit of the primitive at the prevertex, so they agree for every
total exponent there; that the limit exists is known when the total exponent is greater than `-1`
(`tendsto_schwarzChristoffelPrimitive`), and otherwise both may be the same unspecified value. -/
@[simp]
theorem schwarzChristoffelBoundary_apply_prevertex (a e : ι → ℝ) (z₀ : UpperHalfPlane) (j : ι) :
    schwarzChristoffelBoundary a e z₀ (a j) = schwarzChristoffelVertex a e z₀ j := by
  -- After unfolding `extendFrom` the two `limUnder` terms differ only in their `Nonempty`
  -- instances, so `rw` closes the goal by `rfl`, using proof irrelevance.
  rw [schwarzChristoffelBoundary, extendFrom, schwarzChristoffelVertex_def]

private theorem exists_tendsto_schwarzChristoffelPrimitive_boundary (a e : ι → ℝ)
    (z₀ : UpperHalfPlane) (x : ℝ) (he : -1 < ∑ i with a i = x, e i) :
    ∃ v, Tendsto (schwarzChristoffelPrimitive a e z₀)
      (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 v) := by
  classical
  by_cases hx : x ∈ Set.range a
  · obtain ⟨j, hj⟩ := hx
    subst x
    exact ⟨_, tendsto_schwarzChristoffelPrimitive a e z₀ j he⟩
  · have hopen : IsOpen ((Set.range a)ᶜ : Set ℝ) :=
      Set.Finite.isClosed (Set.finite_range a) |>.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hxIoo : x ∈ Ioo (x - ε) (x + ε) := by constructor <;> linarith
    have ha : ∀ i, e i ≠ 0 → a i ∉ Ioo (x - ε) (x + ε) := by
      intro i _ hi
      have hai : a i ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hi.1, hi.2]
      exact (hball hai) ⟨i, rfl⟩
    obtain ⟨L, hL, -, -⟩ :=
      exists_tendsto_schwarzChristoffelPrimitive_sub_eq a e z₀ ha
    exact ⟨L x, hL x hxIoo⟩

/-- The Schwarz--Christoffel primitive tends to its canonical boundary value at every real point
where the total exponent is greater than `-1`.  At a prevertex this is the integrable-singularity
estimate; away from all prevertices the integrand continues holomorphically across a real
neighbourhood. -/
theorem tendsto_schwarzChristoffelPrimitive_boundary (a e : ι → ℝ)
    (z₀ : UpperHalfPlane) (x : ℝ) (he : -1 < ∑ i with a i = x, e i) :
    Tendsto (schwarzChristoffelPrimitive a e z₀)
      (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (schwarzChristoffelBoundary a e z₀ x)) := by
  rw [schwarzChristoffelBoundary]
  exact tendsto_extendFrom (exists_tendsto_schwarzChristoffelPrimitive_boundary a e z₀ x he)

/-- On the part of the circle of radius `R` in the closed upper half-plane, the primitive extends
continuously, provided every finite prevertex lies strictly inside the circle (`|a i| < R`). -/
theorem continuousOn_extendFrom_schwarzChristoffelPrimitive_sphere
    (a e : ι → ℝ) (z₀ : UpperHalfPlane)
    {R : ℝ} (haR : ∀ i, |a i| < R) :
    ContinuousOn (extendFrom upperHalfPlaneSet (schwarzChristoffelPrimitive a e z₀))
      (Metric.sphere 0 R ∩ closure upperHalfPlaneSet) := by
  classical
  apply continuousOn_extendFrom
  · intro z hz
    exact hz.2
  · intro z hz
    by_cases hzH : z ∈ upperHalfPlaneSet
    · exact ⟨schwarzChristoffelPrimitive a e z₀ z,
        ((differentiableOn_schwarzChristoffelPrimitive a e z₀ z hzH).differentiableAt
          (isOpen_upperHalfPlaneSet.mem_nhds hzH)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds⟩
    · have hzcl : 0 ≤ z.im := by
        simpa [Complex.closure_setOfPred_lt_im] using hz.2
      have hzim : z.im = 0 := le_antisymm (not_lt.mp hzH) hzcl
      have hzreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
      have hzabs : |z.re| = R := by
        have hznorm : ‖z‖ = R := by simpa using hz.1
        rw [← hzreal, norm_real, Real.norm_eq_abs] at hznorm
        exact hznorm
      have hne (i : ι) : a i ≠ z.re := by
        intro hi
        have := haR i
        rw [hi, hzabs] at this
        exact this.false
      have hlocal : ∑ i with a i = z.re, e i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact (hne i (Finset.mem_filter.mp hi).2).elim
      rw [← hzreal]
      exact ⟨schwarzChristoffelBoundary a e z₀ z.re,
        tendsto_schwarzChristoffelPrimitive_boundary a e z₀ z.re (by rw [hlocal]; norm_num)⟩

/-- Changing the base point of the normalized primitive subtracts, from the canonical
Schwarz--Christoffel boundary map, the value of the primitive at the old base point.  This is the
boundary counterpart of `schwarzChristoffelPrimitive_change_base`, and holds wherever the total
exponent is greater than `-1`. -/
theorem schwarzChristoffelBoundary_change_base (a e : ι → ℝ) (b c : UpperHalfPlane) (x : ℝ)
    (he : -1 < ∑ i with a i = x, e i) :
    schwarzChristoffelBoundary a e b x =
      schwarzChristoffelBoundary a e c x - schwarzChristoffelPrimitive a e c b := by
  refine schwarzChristoffelBoundary_eq_of_tendsto a e b x (Tendsto.congr' ?_
    ((tendsto_schwarzChristoffelPrimitive_boundary a e c x he).sub tendsto_const_nhds))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (schwarzChristoffelPrimitive_change_base a e b c hz).symm

/-- The canonical Schwarz--Christoffel boundary map is continuous on any set of real points at
which the total exponent is greater than `-1`.  This simultaneously gives continuity along open
edges and attachment of those edges to every integrable prevertex. -/
theorem continuousOn_schwarzChristoffelBoundary_of_exponent_sum_gt_neg_one (a e : ι → ℝ)
    (z₀ : UpperHalfPlane) {s : Set ℝ} (he : ∀ x ∈ s, -1 < ∑ i with a i = x, e i) :
    ContinuousOn (schwarzChristoffelBoundary a e z₀) s := by
  let F : ℂ → ℂ := schwarzChristoffelPrimitive a e z₀
  have hcont : ContinuousOn (extendFrom upperHalfPlaneSet F) (Complex.ofReal '' s) := by
    apply continuousOn_extendFrom
    · intro z hz
      rw [Complex.closure_setOfPred_lt_im]
      obtain ⟨x, -, rfl⟩ := hz
      simp
    · rintro z ⟨x, hx, rfl⟩
      exact exists_tendsto_schwarzChristoffelPrimitive_boundary a e z₀ x (he x hx)
  exact hcont.comp Complex.continuous_ofReal.continuousOn fun x hx => ⟨x, hx, rfl⟩

/-- On a real interval free of prevertices with nonzero exponent, the canonical boundary map is
continuous. -/
theorem continuousOn_schwarzChristoffelBoundary (a e : ι → ℝ) (z₀ : UpperHalfPlane)
    {p q : ℝ} (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    ContinuousOn (schwarzChristoffelBoundary a e z₀) (Ioo p q) := by
  obtain ⟨L, hL, hLcont, -⟩ :=
    exists_tendsto_schwarzChristoffelPrimitive_sub_eq a e z₀ ha
  refine hLcont.congr fun x hx => ?_
  exact schwarzChristoffelBoundary_eq_of_tendsto a e z₀ x (hL x hx)

/-- Along a real interval free of prevertices with nonzero exponent, the increment of the
canonical Schwarz--Christoffel boundary map between two points is the real integral of
`∏ i, |t - a i| ^ e i` between them, times the fixed unimodular direction with argument
`schwarzChristoffelEdgeAngle a e p`. -/
theorem schwarzChristoffelBoundary_sub_eq (a e : ι → ℝ) (z₀ : UpperHalfPlane)
    {p q : ℝ} (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) {x y : ℝ}
    (hx : x ∈ Ioo p q) (hy : y ∈ Ioo p q) :
    schwarzChristoffelBoundary a e z₀ x - schwarzChristoffelBoundary a e z₀ y =
      ((∫ t in y..x, schwarzChristoffelDensity a e t : ℝ) : ℂ) *
        Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I) := by
  obtain ⟨L, hL, -, hsub⟩ :=
    exists_tendsto_schwarzChristoffelPrimitive_sub_eq a e z₀ ha
  rw [schwarzChristoffelBoundary_eq_of_tendsto a e z₀ x (hL x hx),
    schwarzChristoffelBoundary_eq_of_tendsto a e z₀ y (hL y hy)]
  exact hsub x hx y hy

/-- On an open boundary interval containing no nonzero prevertex, the derivative of the
Schwarz--Christoffel boundary map is the positive density times the fixed edge direction. -/
theorem hasDerivAt_schwarzChristoffelBoundary (a e : ι → ℝ)
    (z₀ : UpperHalfPlane) {p q x : ℝ} (ha : ∀ k, e k ≠ 0 → a k ∉ Ioo p q)
    (hx : x ∈ Ioo p q) :
    HasDerivAt (schwarzChristoffelBoundary a e z₀)
      ((schwarzChristoffelDensity a e x : ℂ) *
        Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I)) x := by
  let C : ℂ := Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I)
  have hdcontOn := continuousOn_schwarzChristoffelDensity a e ha
  have hdcont : ContinuousAt (schwarzChristoffelDensity a e) x :=
    (hdcontOn x hx).continuousAt (isOpen_Ioo.mem_nhds hx)
  have hInt : HasDerivAt (fun y : ℝ ↦ ∫ t in x..y, schwarzChristoffelDensity a e t)
      (schwarzChristoffelDensity a e x) x :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun y hy ↦ (hdcontOn y hy).continuousAt (isOpen_Ioo.mem_nhds hy)) x hx) hdcont
  have hcast : HasDerivAt
      (fun y : ℝ ↦ ((∫ t in x..y, schwarzChristoffelDensity a e t : ℝ) : ℂ))
      (schwarzChristoffelDensity a e x : ℂ) x := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasDerivAt.scomp x hInt
  have hmodel : HasDerivAt
      (fun y : ℝ ↦ schwarzChristoffelBoundary a e z₀ x +
        ((∫ t in x..y, schwarzChristoffelDensity a e t : ℝ) : ℂ) * C)
      ((schwarzChristoffelDensity a e x : ℂ) * C) x :=
    (hcast.mul_const C).const_add _
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have h := schwarzChristoffelBoundary_sub_eq a e z₀ ha hy hx
  simp only [C] at h ⊢
  linear_combination h

/-- The canonical Schwarz--Christoffel boundary map is injective on every real interval free of
prevertices with nonzero exponent. -/
theorem schwarzChristoffelBoundary_injOn (a e : ι → ℝ) (z₀ : UpperHalfPlane)
    {p q : ℝ} (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    InjOn (schwarzChristoffelBoundary a e z₀) (Ioo p q) := by
  obtain ⟨L, hL, -, hLinj, -⟩ :=
    exists_tendsto_schwarzChristoffelPrimitive_injOn_collinear a e z₀ ha
  intro x hx y hy hxy
  apply hLinj hx hy
  rwa [schwarzChristoffelBoundary_eq_of_tendsto a e z₀ x (hL x hx),
    schwarzChristoffelBoundary_eq_of_tendsto a e z₀ y (hL y hy)] at hxy

/-- The image of a prevertex-free real interval under the canonical Schwarz--Christoffel boundary
map is collinear. -/
theorem collinear_schwarzChristoffelBoundary_image (a e : ι → ℝ)
    (z₀ : UpperHalfPlane) {p q : ℝ} (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    Collinear ℝ (schwarzChristoffelBoundary a e z₀ '' Ioo p q) := by
  obtain ⟨L, hL, -, -, hLcol⟩ :=
    exists_tendsto_schwarzChristoffelPrimitive_injOn_collinear a e z₀ ha
  convert hLcol using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (schwarzChristoffelBoundary_eq_of_tendsto a e z₀ x (hL x hx)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, schwarzChristoffelBoundary_eq_of_tendsto a e z₀ x (hL x hx)⟩

/-- Between two real endpoints whose total exponents are greater than `-1`, with no prevertex of
nonzero exponent strictly between them, the canonical Schwarz--Christoffel boundary map is
continuous on the closed interval.  When the endpoints are prevertices, this says that the open
straight edge supplied by `schwarzChristoffelBoundary_sub_eq` attaches continuously to its two
vertices. -/
theorem continuousOn_schwarzChristoffelBoundary_Icc (a e : ι → ℝ)
    (z₀ : UpperHalfPlane) {p q : ℝ} (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q)
    (hp : -1 < ∑ i with a i = p, e i) (hq : -1 < ∑ i with a i = q, e i) :
    ContinuousOn (schwarzChristoffelBoundary a e z₀) (Icc p q) := by
  classical
  apply continuousOn_schwarzChristoffelBoundary_of_exponent_sum_gt_neg_one
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpx
  · exact hp
  rcases eq_or_lt_of_le hx.2 with rfl | hxq
  · exact hq
  rw [sum_filter_eq_zero_of_mem_Ioo a e ha ⟨hpx, hxq⟩]
  norm_num

end TauCeti
