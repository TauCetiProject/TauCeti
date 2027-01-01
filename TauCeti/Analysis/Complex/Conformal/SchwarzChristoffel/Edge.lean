/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Primitive
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.HasPrimitives.Basic

/-!
# Straight boundary arcs of the Schwarz--Christoffel map

The Schwarz--Christoffel map is the primitive on the upper half-plane of the product
`∏ i, (z - a i) ^ (e i)` of principal powers with real prevertices `a i`.  This file proves a
boundary step toward identifying its image as a polygon: on a real interval containing no
prevertex, the map extends continuously and its boundary values run along a straight line, in the
direction `exp (i π ∑_{a i > x} e i)`.  Only prevertices with nonzero exponent have to be avoided,
since a factor with zero exponent is the constant `1`.

The obstacle is that the principal power is cut along the negative reals, so the integrand itself
can be discontinuous across the part of the real axis to the left of a prevertex.  It is only the
branch that is wrong: replacing the factor `(z - a i) ^ (e i)` by `(a i - z) ^ (e i)` for every
prevertex lying to the right of a reference point `c` produces
`schwarzChristoffelContinuedIntegrand`, which differs from the integrand on the upper half-plane
by the unimodular constant `exp (i · schwarzChristoffelEdgeAngle a e c)` and, when `c` is taken to
be the left endpoint of a prevertex-free interval, is holomorphic on the whole vertical strip that
interval cuts out.  On the interval itself it is real and positive, since every factor is then a
positive real raised to a real power.

Integrating the continued integrand, multiplied by that unimodular constant, over the disc whose
diameter is the interval — a disc which lies in the strip, so Morera's theorem for a disc supplies
a primitive there — gives a holomorphic
function agreeing with the Schwarz--Christoffel primitive up to an additive constant on the upper
half of the disc.  Its restriction to the interval is therefore the continuous boundary extension,
and the fundamental theorem of calculus writes an increment of it as a real multiple of the
direction constant.  That is the straight boundary arc.

The turning of the direction at a prevertex is `schwarzChristoffelEdgeAngle_sub`: passing a
prevertex `a i` rotates the edge direction by `-π · e i`, which for the classical choice
`e i = α i / π - 1` is the exterior angle `π - α i` of a polygon with interior angle `α i`.

## Main definitions

* `TauCeti.schwarzChristoffelDensity` -- the nonnegative real density obtained by taking the norm
  of the Schwarz--Christoffel integrand on the boundary; it is positive away from prevertices
  carrying nonzero exponent.
* `TauCeti.schwarzChristoffelContinuedIntegrand` -- the Schwarz--Christoffel integrand with the
  branch of every factor to the right of a reference point reflected, so that, as long as no
  prevertex equals that point, it continues holomorphically across the real axis near it.
* `TauCeti.schwarzChristoffelEdgeAngle` -- the argument `π ∑_{a i > c} e i` of the resulting
  edge direction.

## Main results

* `TauCeti.schwarzChristoffelEdgeAngle_sub_eq_pi_mul_exponent_sum_of_adjacent` -- across
  adjacent reference points `p < q`, the edge angle at `p` minus the edge angle at `q` is `π`
  times the total exponent carried by `q`; moving from left to right therefore changes the edge
  angle by `-π` times that total.
* `TauCeti.schwarzChristoffelIntegrand_eq_exp_mul_continued` -- on the upper half-plane the
  integrand is the continued integrand times the unimodular edge-direction constant.
* `TauCeti.schwarzChristoffelContinuedIntegrand_ofReal` -- on a prevertex-free real interval the
  continued integrand is the positive real `∏ i, |x - a i| ^ e i`.
* `TauCeti.schwarzChristoffelContinuedIntegrand_ne_zero` -- the continued integrand does not vanish
  at a complex point avoiding the prevertices with nonzero exponent.
* `TauCeti.tendsto_schwarzChristoffelIntegrand_nhdsWithin` -- the boundary value of the integrand
  at a point of such an interval, whose argument is the edge angle.
* `TauCeti.exists_tendsto_schwarzChristoffelPrimitive_sub_eq` -- the Schwarz--Christoffel map
  extends continuously to a prevertex-free real interval, and an increment of the extension is a
  real multiple of the edge direction.
* `TauCeti.exists_hasDerivAt_schwarzChristoffelPrimitive_continuation` -- on a disc around a
  regular edge interval, the primitive has a holomorphic continuation with explicit derivative.
* `TauCeti.exists_tendsto_schwarzChristoffelPrimitive_injOn_collinear` -- consequently the
  interval is carried injectively onto a collinear set: the boundary arc runs along a straight
  line.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 6, Section 2.
* T. Driscoll and L. Trefethen, *Schwarz--Christoffel Mapping*, Ch. 2.
-/

public section

noncomputable section

namespace TauCeti

open Complex Filter MeasureTheory Set Topology UpperHalfPlane

variable {ι : Type*} [Fintype ι]

/-- The real Schwarz--Christoffel density on the boundary. -/
noncomputable def schwarzChristoffelDensity (a e : ι → ℝ) (x : ℝ) : ℝ :=
  ∏ k, |x - a k| ^ e k

/-- The Schwarz--Christoffel density is its defining product. -/
theorem schwarzChristoffelDensity_def (a e : ι → ℝ) (x : ℝ) :
    schwarzChristoffelDensity a e x = ∏ k, |x - a k| ^ e k :=
  (rfl)

/-- The Schwarz--Christoffel boundary density is nonnegative. -/
theorem schwarzChristoffelDensity_nonneg (a e : ι → ℝ) (x : ℝ) :
    0 ≤ schwarzChristoffelDensity a e x := by
  rw [schwarzChristoffelDensity_def]
  exact Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg (x - a k)) _

/-- Reflecting the prevertices and the boundary parameter preserves the Schwarz--Christoffel
density. -/
theorem schwarzChristoffelDensity_neg (a e : ι → ℝ) (x : ℝ) :
    schwarzChristoffelDensity (fun i ↦ -a i) e x = schwarzChristoffelDensity a e (-x) := by
  simp only [schwarzChristoffelDensity_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show x - -a i = -(-x - a i) by ring, abs_neg]

/-- The Schwarz--Christoffel boundary density is positive away from every prevertex carrying a
nonzero exponent. -/
theorem schwarzChristoffelDensity_pos (a e : ι → ℝ) {x : ℝ}
    (hx : ∀ k, e k ≠ 0 → x ≠ a k) : 0 < schwarzChristoffelDensity a e x := by
  rw [schwarzChristoffelDensity_def]
  refine Finset.prod_pos fun k _ ↦ ?_
  rcases eq_or_ne (e k) 0 with he | he
  · simp [he]
  · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx k he))) _

/-- The Schwarz--Christoffel boundary density is continuous on an interval containing no
prevertex with nonzero exponent. -/
theorem continuousOn_schwarzChristoffelDensity (a e : ι → ℝ) {p q : ℝ}
    (ha : ∀ k, e k ≠ 0 → a k ∉ Ioo p q) :
    ContinuousOn (schwarzChristoffelDensity a e) (Ioo p q) := by
  unfold schwarzChristoffelDensity
  refine continuousOn_finsetProd _ fun k _ x hx ↦ ?_
  rcases eq_or_ne (e k) 0 with hk | hk
  · simpa [hk] using continuousWithinAt_const
  · have hxk : x ≠ a k := fun h ↦ ha k hk (h ▸ hx)
    exact (((continuous_id.sub continuous_const).abs.continuousAt).rpow_const
      (Or.inl (abs_ne_zero.mpr (sub_ne_zero_of_ne hxk)))).continuousWithinAt

/-- Zero turning exponents give constant boundary density one. -/
@[simp]
theorem schwarzChristoffelDensity_zero (a : ι → ℝ) :
    schwarzChristoffelDensity a 0 = 1 := by
  ext x
  simp [schwarzChristoffelDensity]

/-- The boundary density is the norm of the Schwarz--Christoffel integrand at a real point. -/
theorem schwarzChristoffelDensity_eq_norm_integrand (a e : ι → ℝ) (x : ℝ) :
    schwarzChristoffelDensity a e x = ‖schwarzChristoffelIntegrand a e (x : ℂ)‖ := by
  rw [norm_schwarzChristoffelIntegrand, schwarzChristoffelDensity]
  apply Finset.prod_congr rfl
  intro k _
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The **Schwarz--Christoffel integrand continued across a reference point** `c`.

Each factor `(z - a i) ^ (e i)` of `schwarzChristoffelIntegrand` whose prevertex `a i` lies to the
right of `c` is replaced by `(a i - z) ^ (e i)`, moving its branch cut from the real half-line to
the left of `a i` to the one to the right.  Provided no prevertex equals `c`, all the cuts then
avoid a neighbourhood of `c` in the real axis, so the product continues holomorphically across it
(`differentiableAt_schwarzChristoffelContinuedIntegrand`), while on the upper half-plane it still
agrees with the integrand up to the unimodular constant of
`schwarzChristoffelIntegrand_eq_exp_mul_continued`. -/
def schwarzChristoffelContinuedIntegrand (a e : ι → ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  ∏ i, (if a i ≤ c then z - (a i : ℂ) else (a i : ℂ) - z) ^ (e i : ℂ)

/-- The continued Schwarz--Christoffel integrand is the product of its reflected principal-power
factors. -/
theorem schwarzChristoffelContinuedIntegrand_def (a e : ι → ℝ) (c : ℝ) (z : ℂ) :
    schwarzChristoffelContinuedIntegrand a e c z =
      ∏ i, (if a i ≤ c then z - (a i : ℂ) else (a i : ℂ) - z) ^ (e i : ℂ) :=
  (rfl)

/-- The **Schwarz--Christoffel edge angle** at a reference point `c`: the argument `π ∑_{a i > c}
e i` of the direction in which the map runs along the image of the boundary interval containing
`c`. -/
def schwarzChristoffelEdgeAngle (a e : ι → ℝ) (c : ℝ) : ℝ :=
  Real.pi * ∑ i, if c < a i then e i else 0

/-- The Schwarz--Christoffel edge angle as a sum over the prevertices to the right of the
reference point. -/
theorem schwarzChristoffelEdgeAngle_eq_sum_filter (a e : ι → ℝ) (c : ℝ) :
    schwarzChristoffelEdgeAngle a e c =
      Real.pi * ∑ i ∈ Finset.univ.filter fun i => c < a i, e i := by
  rw [schwarzChristoffelEdgeAngle, Finset.sum_filter]

/-- The Schwarz--Christoffel edge angle is zero to the right of every prevertex. -/
theorem schwarzChristoffelEdgeAngle_eq_zero_of_forall_le (a e : ι → ℝ) {c : ℝ}
    (hc : ∀ i, a i ≤ c) :
    schwarzChristoffelEdgeAngle a e c = 0 := by
  rw [schwarzChristoffelEdgeAngle_eq_sum_filter]
  simp [not_lt.mpr (hc _)]

/-- To the left of every prevertex, the Schwarz--Christoffel edge angle is `π` times the total
exponent. -/
theorem schwarzChristoffelEdgeAngle_eq_pi_mul_sum_of_forall_lt (a e : ι → ℝ) {c : ℝ}
    (hc : ∀ i, c < a i) :
    schwarzChristoffelEdgeAngle a e c = Real.pi * ∑ i, e i := by
  rw [schwarzChristoffelEdgeAngle_eq_sum_filter]
  simp only [hc, Finset.filter_true]

/-- The edge angle drops, as the reference point moves to the right past a set of prevertices, by
`π` times the total of their exponents.  For the classical choice `e i = α i / π - 1` attached to a
polygon with interior angle `α i`, passing a single prevertex therefore turns the edge direction by
`-π * e i = π - α i`, the exterior angle at that vertex. -/
theorem schwarzChristoffelEdgeAngle_sub (a e : ι → ℝ) {c d : ℝ} (hcd : c ≤ d) :
    schwarzChristoffelEdgeAngle a e c - schwarzChristoffelEdgeAngle a e d =
      Real.pi * ∑ i ∈ Finset.univ.filter fun i => a i ∈ Ioc c d, e i := by
  rw [schwarzChristoffelEdgeAngle, schwarzChristoffelEdgeAngle, ← mul_sub, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt (a i) c with h₁ | h₁
  · simp [not_lt.mpr h₁, not_lt.mpr (h₁.trans hcd), Set.mem_Ioc]
  · rcases le_or_gt (a i) d with h₂ | h₂
    · simp [h₁, not_lt.mpr h₂, Set.mem_Ioc, h₂]
    · simp [h₁, h₂, Set.mem_Ioc, not_le.mpr h₂]

/-- Across two adjacent real reference points `p < q` -- that is, with no prevertex of nonzero
exponent strictly between them -- the Schwarz--Christoffel edge angle at `p` minus the edge angle
at `q` is exactly `π` times the total exponent carried by `q`; equivalently, moving from left to
right changes the edge angle by `-π` times that total.  For the classical choice
`e i = α i / π - 1`, every index `i` with `a i = q` contributes the exterior angle `π - α i` to
that left-to-right change, which is therefore the sum of those contributions.  It is a single
exterior angle when one index sits at `q`; with several indices at `q` the contributions add, and
those of opposite sign can cancel. -/
theorem schwarzChristoffelEdgeAngle_sub_eq_pi_mul_exponent_sum_of_adjacent (a e : ι → ℝ)
    {p q : ℝ} (hpq : p < q) (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    schwarzChristoffelEdgeAngle a e p - schwarzChristoffelEdgeAngle a e q =
      Real.pi * ∑ i with a i = q, e i := by
  rw [schwarzChristoffelEdgeAngle_sub a e hpq.le]
  congr 1
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hi]
    exact ⟨hpq, le_rfl⟩
  · intro i hi hiq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hiq
    by_contra hei
    exact ha i hei ⟨hi.1, hi.2.lt_of_ne hiq⟩

/-- On the upper half-plane the Schwarz--Christoffel integrand is
`schwarzChristoffelContinuedIntegrand` at any real reference point `c`, times the unimodular
constant with argument the edge angle at `c`.  The point `c` may be a prevertex; the identity is
only about the upper half-plane and says nothing about holomorphy at `c`. -/
theorem schwarzChristoffelIntegrand_eq_exp_mul_continued (a e : ι → ℝ) (c : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    schwarzChristoffelIntegrand a e z =
      Complex.exp (schwarzChristoffelEdgeAngle a e c * Complex.I) *
        schwarzChristoffelContinuedIntegrand a e c z := by
  have hz' : 0 < z.im := hz
  have hfac : ∀ i : ι, (z - (a i : ℂ)) ^ (e i : ℂ) =
      Complex.exp (if c < a i then (Real.pi : ℂ) * (e i : ℂ) * Complex.I else 0) *
        (if a i ≤ c then z - (a i : ℂ) else (a i : ℂ) - z) ^ (e i : ℂ) := by
    intro i
    by_cases h : a i ≤ c
    · rw [ite_eq_right (not_lt.mpr h), ite_eq_left h, Complex.exp_zero, one_mul]
    · rw [ite_eq_left (lt_of_not_ge h), ite_eq_right h]
      exact sub_cpow_eq_exp_mul_sub_cpow_of_im_pos hz' (a i) (e i : ℂ)
  rw [schwarzChristoffelIntegrand_def, schwarzChristoffelContinuedIntegrand_def,
    Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  rw [schwarzChristoffelEdgeAngle]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

/-- The continued Schwarz--Christoffel integrand is holomorphic at any point where each reflected
principal-power factor with nonzero exponent lies in `Complex.slitPlane`.  A factor with zero
exponent is the constant `1`, so it is unrestricted. -/
theorem differentiableAt_schwarzChristoffelContinuedIntegrand (a e : ι → ℝ) {c : ℝ} {z : ℂ}
    (hz : ∀ i, e i ≠ 0 →
      (if a i ≤ c then z - (a i : ℂ) else (a i : ℂ) - z) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (schwarzChristoffelContinuedIntegrand a e c) z := by
  unfold schwarzChristoffelContinuedIntegrand
  refine DifferentiableAt.fun_finsetProd fun i _ => ?_
  rcases eq_or_ne (e i) 0 with he | he
  · simp only [he, Complex.ofReal_zero, Complex.cpow_zero]
    exact differentiableAt_const 1
  · by_cases h : a i ≤ c
    · simp only [ite_eq_left h]
      exact (differentiableAt_id.sub_const _).cpow_const (by simpa [h] using hz i he)
    · simp only [ite_eq_right h]
      exact ((differentiableAt_const _).sub differentiableAt_id).cpow_const
        (by simpa [h] using hz i he)

/-- For an open interval free of prevertices with nonzero exponent, the continued
Schwarz--Christoffel integrand with reference point the left endpoint is holomorphic on the whole
open vertical strip over that interval.  The endpoint itself may be a prevertex, and then nothing
is claimed there. -/
theorem differentiableOn_schwarzChristoffelContinuedIntegrand (a e : ι → ℝ) {p q : ℝ}
    (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    DifferentiableOn ℂ (schwarzChristoffelContinuedIntegrand a e p) {z : ℂ | z.re ∈ Ioo p q} := by
  intro z hz
  refine (differentiableAt_schwarzChristoffelContinuedIntegrand a e fun i he =>
    ?_).differentiableWithinAt
  by_cases hi : a i ≤ p
  · rw [ite_eq_left hi]
    exact mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr (hi.trans_lt hz.1)))
  · rw [ite_eq_right hi]
    exact mem_slitPlane_iff.mpr (Or.inl (by
      simpa using sub_pos.mpr (hz.2.trans_le (not_lt.mp fun h => ha i he ⟨lt_of_not_ge hi, h⟩))))

/-- At a real point separated in the expected direction from every prevertex with nonzero
exponent, the continued Schwarz--Christoffel integrand takes the positive real value
`∏ i, |x - a i| ^ e i`: every such factor is a positive real raised to a real power, and a factor
with zero exponent is `1` on both sides. -/
theorem schwarzChristoffelContinuedIntegrand_ofReal (a e : ι → ℝ) {c x : ℝ}
    (hlo : ∀ i, e i ≠ 0 → a i ≤ c → a i < x) (hhi : ∀ i, e i ≠ 0 → c < a i → x < a i) :
    schwarzChristoffelContinuedIntegrand a e c (x : ℂ) =
      (schwarzChristoffelDensity a e x : ℂ) := by
  rw [schwarzChristoffelContinuedIntegrand_def, schwarzChristoffelDensity,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (e i) 0 with he | he
  · simp [he]
  · by_cases h : a i ≤ c
    · have hx : 0 < x - a i := sub_pos.mpr (hlo i he h)
      have hcast : (x : ℂ) - (a i : ℂ) = ((x - a i : ℝ) : ℂ) := by push_cast; ring
      rw [ite_eq_left h, hcast, ← Complex.ofReal_cpow hx.le, abs_of_pos hx]
    · have hx : 0 < a i - x := sub_pos.mpr (hhi i he (lt_of_not_ge h))
      have hcast : (a i : ℂ) - (x : ℂ) = ((a i - x : ℝ) : ℂ) := by push_cast; ring
      rw [ite_eq_right h, hcast, ← Complex.ofReal_cpow hx.le, abs_sub_comm, abs_of_pos hx]

/-- The continued Schwarz--Christoffel integrand does not vanish at any complex point avoiding
the prevertices with nonzero exponent, whatever the reference point: each factor is a nonzero
base raised to a complex power, or the constant `1` if its exponent is zero. -/
theorem schwarzChristoffelContinuedIntegrand_ne_zero (a e : ι → ℝ) (c : ℝ) {z : ℂ}
    (hz : ∀ i, e i ≠ 0 → z ≠ (a i : ℂ)) :
    schwarzChristoffelContinuedIntegrand a e c z ≠ 0 := by
  rw [schwarzChristoffelContinuedIntegrand_def, Finset.prod_ne_zero_iff]
  intro i _
  rcases eq_or_ne (e i) 0 with he | he
  · simp [he]
  · have hbase : (if a i ≤ c then z - (a i : ℂ) else (a i : ℂ) - z) ≠ 0 := by
      split_ifs
      · exact sub_ne_zero.mpr (hz i he)
      · exact sub_ne_zero.mpr (hz i he).symm
    exact fun h => hbase ((Complex.cpow_eq_zero_iff _ _).mp h).1

/-- The **boundary value of the Schwarz--Christoffel integrand** at a point of a real interval
free of prevertices with nonzero exponent: approaching from the upper half-plane, the integrand
tends to the positive real `∏ i, |x - a i| ^ e i` rotated by the edge angle.  In particular its
argument is constant along the interval. -/
theorem tendsto_schwarzChristoffelIntegrand_nhdsWithin (a e : ι → ℝ) {p q x : ℝ}
    (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) (hx : x ∈ Ioo p q) :
    Tendsto (schwarzChristoffelIntegrand a e) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 (Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I) *
        (schwarzChristoffelDensity a e x : ℂ))) := by
  have hstrip : IsOpen {z : ℂ | z.re ∈ Ioo p q} :=
    isOpen_Ioo.preimage Complex.continuous_re
  have hmem : (x : ℂ) ∈ {z : ℂ | z.re ∈ Ioo p q} := by simpa using hx
  have hval : schwarzChristoffelContinuedIntegrand a e p (x : ℂ) =
      (schwarzChristoffelDensity a e x : ℂ) :=
    schwarzChristoffelContinuedIntegrand_ofReal a e (fun i _ hi => hi.trans_lt hx.1)
      fun i he hi => hx.2.trans_le (not_lt.mp fun h => ha i he ⟨hi, h⟩)
  have hcont : ContinuousAt (schwarzChristoffelContinuedIntegrand a e p) (x : ℂ) :=
    ((differentiableOn_schwarzChristoffelContinuedIntegrand a e ha _ hmem).differentiableAt
      (hstrip.mem_nhds hmem)).continuousAt
  have hlim : Tendsto (fun z : ℂ => Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I) *
      schwarzChristoffelContinuedIntegrand a e p z) (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 (Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I) *
        (schwarzChristoffelDensity a e x : ℂ))) := by
    rw [← hval]
    exact (tendsto_const_nhds.mul hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (schwarzChristoffelIntegrand_eq_exp_mul_continued a e p hz).symm

/-- On a disc with prevertex-free real diameter, the Schwarz--Christoffel primitive has a
holomorphic continuation whose derivative is the continued integrand times the edge direction.
This is the analytic continuation underlying both the boundary increment formula and local
injectivity at a regular edge point. -/
theorem exists_hasDerivAt_schwarzChristoffelPrimitive_continuation
    (a e : ι → ℝ) (z₀ : UpperHalfPlane) {p q : ℝ}
    (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    ∃ G : ℂ → ℂ,
      (∀ z ∈ Metric.ball (((p + q) / 2 : ℝ) : ℂ) ((q - p) / 2),
        HasDerivAt G
          (Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I) *
            schwarzChristoffelContinuedIntegrand a e p z) z) ∧
      EqOn G (schwarzChristoffelPrimitive a e z₀)
        (Metric.ball (((p + q) / 2 : ℝ) : ℂ) ((q - p) / 2) ∩ upperHalfPlaneSet) := by
  set C : ℂ := Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I)
  set g : ℂ → ℂ := fun z => C * schwarzChristoffelContinuedIntegrand a e p z
  have hUre : ∀ z ∈ Metric.ball (((p + q) / 2 : ℝ) : ℂ) ((q - p) / 2),
      z.re ∈ Ioo p q := by
    intro z hz
    have hnorm : ‖z - (((p + q) / 2 : ℝ) : ℂ)‖ < (q - p) / 2 := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have h := (Complex.abs_re_le_norm (z - (((p + q) / 2 : ℝ) : ℂ))).trans_lt hnorm
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hgdiff : DifferentiableOn ℂ g
      (Metric.ball (((p + q) / 2 : ℝ) : ℂ) ((q - p) / 2)) :=
    fun z hz => ((differentiableOn_schwarzChristoffelContinuedIntegrand a e ha z
      (hUre z hz)).differentiableAt
        ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (hUre z hz))).const_mul C
        |>.differentiableWithinAt
  apply hgdiff.exists_hasDerivAt_eqOn_ball_inter (convex_halfSpace_im_gt 0)
  intro z hz
  have h := hasDerivAt_schwarzChristoffelPrimitive a e z₀ hz.2
  rw [schwarzChristoffelIntegrand_eq_exp_mul_continued a e p hz.2] at h
  exact h.hasDerivWithinAt

/-- **The Schwarz--Christoffel map has straight image edges.**  Let every prevertex `a i` with
nonzero exponent avoid the real interval `Ioo p q`; a prevertex with zero exponent contributes the
constant factor `1` and is harmless.  Then the Schwarz--Christoffel primitive extends continuously
from the upper half-plane to that interval, and any increment of the extension along it is a real
multiple of the unimodular direction with argument `schwarzChristoffelEdgeAngle a e p`.  The image
of the interval is therefore contained in a line with that direction; see
`exists_tendsto_schwarzChristoffelPrimitive_injOn_collinear`. -/
theorem exists_tendsto_schwarzChristoffelPrimitive_sub_eq (a e : ι → ℝ) (z₀ : UpperHalfPlane)
    {p q : ℝ} (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    ∃ L : ℝ → ℂ,
      (∀ x ∈ Ioo p q, Tendsto (schwarzChristoffelPrimitive a e z₀)
        (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (L x))) ∧
      ContinuousOn L (Ioo p q) ∧
      ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q,
        L x - L y = ((∫ t in y..x, schwarzChristoffelDensity a e t : ℝ) : ℂ) *
          Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I) := by
  set C : ℂ := Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I)
  set g : ℂ → ℂ := fun z => C * schwarzChristoffelContinuedIntegrand a e p z with hg
  have hUmem : ∀ x ∈ Ioo p q, ((x : ℂ)) ∈ Metric.ball (((p + q) / 2 : ℝ) : ℂ) ((q - p) / 2) := by
    intro x hx
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> [linarith [hx.1]; linarith [hx.2]]
  obtain ⟨G, hGderiv, hGeq⟩ :=
    exists_hasDerivAt_schwarzChristoffelPrimitive_continuation a e z₀ ha
  have hGdiff : DifferentiableOn ℂ G
      (Metric.ball (((p + q) / 2 : ℝ) : ℂ) ((q - p) / 2)) :=
    fun z hz => (hGderiv z hz).differentiableAt.differentiableWithinAt
  refine ⟨fun x => G (x : ℂ), fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have hxU := hUmem x hx
    refine Tendsto.congr' ?_
      (((hGderiv _ hxU).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hxU)] with z hz₁ hz₂
    exact hGeq ⟨hz₂, hz₁⟩
  · exact hGdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn hUmem x hx
  · have hsub : uIcc y x ⊆ Ioo p q := (Set.ordConnected_Ioo).uIcc_subset hy hx
    have hderiv : ∀ t ∈ uIcc y x, HasDerivAt (fun s : ℝ => G (s : ℂ)) (g (t : ℂ)) t :=
      fun t ht => (hGderiv _ (hUmem t (hsub ht))).comp_ofReal
    have hgcont : ContinuousOn (fun t : ℝ => g (t : ℂ)) (uIcc y x) := by
      have hcont := (differentiableOn_schwarzChristoffelContinuedIntegrand a e ha).continuousOn
        |>.comp Complex.continuous_ofReal.continuousOn (fun t ht => by simpa using hsub ht)
      simpa [g, Function.comp_def] using hcont.const_mul C
    have hint : IntervalIntegrable (fun t : ℝ => g (t : ℂ)) volume y x :=
      hgcont.intervalIntegrable
    have hval : EqOn (fun t : ℝ => g (t : ℂ))
        (fun t : ℝ => (schwarzChristoffelDensity a e t : ℂ) * C) (uIcc y x) := by
      intro t ht
      have h := schwarzChristoffelContinuedIntegrand_ofReal a e (c := p)
        (fun i _ hi => hi.trans_lt (hsub ht).1)
        fun i he hi => (hsub ht).2.trans_le (not_lt.mp fun h => ha i he ⟨hi, h⟩)
      simp only [hg, h]
      ring
    calc G (x : ℂ) - G (y : ℂ) = ∫ t in y..x, g (t : ℂ) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      _ = ∫ t in y..x, (schwarzChristoffelDensity a e t : ℂ) * C :=
          intervalIntegral.integral_congr hval
      _ = (∫ t in y..x, (schwarzChristoffelDensity a e t : ℂ)) * C :=
          intervalIntegral.integral_mul_const _ _
      _ = ((∫ t in y..x, schwarzChristoffelDensity a e t : ℝ) : ℂ) * C := by
          rw [intervalIntegral.integral_ofReal]

/-- **The Schwarz--Christoffel map carries a boundary interval free of prevertices with nonzero
exponent injectively into a line.**  The boundary values of the map along such an interval are
collinear, and distinct points of the interval have distinct boundary values, so the interval is
carried injectively onto a subset of a line — a candidate edge for a later polygon
identification. -/
theorem exists_tendsto_schwarzChristoffelPrimitive_injOn_collinear (a e : ι → ℝ)
    (z₀ : UpperHalfPlane) {p q : ℝ} (ha : ∀ i, e i ≠ 0 → a i ∉ Ioo p q) :
    ∃ L : ℝ → ℂ,
      (∀ x ∈ Ioo p q, Tendsto (schwarzChristoffelPrimitive a e z₀)
        (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (L x))) ∧
      ContinuousOn L (Ioo p q) ∧
      InjOn L (Ioo p q) ∧ Collinear ℝ (L '' Ioo p q) := by
  obtain ⟨L, hL, hLcont, hdiff⟩ := exists_tendsto_schwarzChristoffelPrimitive_sub_eq a e z₀ ha
  have hne : ∀ t ∈ Ioo p q, ∀ i, e i ≠ 0 → t ≠ a i := fun t ht i he h => ha i he (h ▸ ht)
  have hfcont := continuousOn_schwarzChristoffelDensity a e ha
  have key : ∀ x ∈ Ioo p q, ∀ y ∈ Ioo p q, y < x → L x - L y ≠ 0 := by
    intro x hx y hy hyx
    rw [hdiff x hx y hy]
    have hsub' : uIcc y x ⊆ Ioo p q := Set.ordConnected_Ioo.uIcc_subset hy hx
    have hpos : 0 < ∫ t in y..x, schwarzChristoffelDensity a e t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hfcont.mono hsub').intervalIntegrable
        (fun t ht => schwarzChristoffelDensity_pos a e
          (hne t (hsub' (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht))))) hyx
    exact mul_ne_zero (mod_cast hpos.ne') (Complex.exp_ne_zero _)
  have hinj : InjOn L (Ioo p q) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd (by simp [hxy]) (key y hy x hx h)
    · exact h
    · exact absurd (by simp [hxy]) (key x hx y hy h)
  refine ⟨L, hL, hLcont, hinj, ?_⟩
  rcases (Ioo p q).eq_empty_or_nonempty with hempty | ⟨m, hm⟩
  · rw [hempty, Set.image_empty]
    exact collinear_empty ℝ ℂ
  refine (collinear_iff_of_mem (Set.mem_image_of_mem L hm)).mpr
    ⟨Complex.exp (schwarzChristoffelEdgeAngle a e p * Complex.I), ?_⟩
  rintro - ⟨x, hx, rfl⟩
  refine ⟨∫ t in m..x, schwarzChristoffelDensity a e t, ?_⟩
  have := hdiff x hx _ hm
  simp only [Complex.real_smul, vadd_eq_add]
  linear_combination this

end TauCeti
