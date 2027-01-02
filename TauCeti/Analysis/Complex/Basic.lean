/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import TauCeti.Analysis.RCLike.Basic
import TauCeti.Algebra.Order.BigOperators.Group.Multiset
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Order.Interval.Basic

/-!
# Complex conjugation: invariant discs, symmetric norms and unit-norm quotients

Complex conjugation is an isometry fixing the real axis (Mathlib's `Complex.dist_conj_conj`), so
it maps every open or closed disc centred on the real axis to itself. Such discs are the natural
domains for reflection across the real axis, for instance the even reflection
`TauCeti.evenReflection`. A real `r ≥ 0` lies in the open disc about `0` of extended radius `ρ`
exactly when `r < ρ` (`TauCeti.ofReal_mem_eball_zero_iff`). A disc centred in the closed upper
half-plane is not invariant, but its mirror image meets the closed upper half-plane inside the disc
itself, since a point of the closed upper half-plane is at least as close to such a centre as to its
mirror image: the squared distances differ by `4 Im z Im w` (`TauCeti.norm_sub_conj_sq`,
`TauCeti.dist_le_dist_conj_of_im_nonneg`, `TauCeti.mem_ball_of_conj_mem_ball_of_im_nonneg`).
Consequently, for `a` in the closed upper half-plane, the Möbius map `w ↦ (w - a) / (w - conj a)`
sends the closed upper half-plane into the closed unit disc
(`TauCeti.norm_sub_div_sub_conj_le_one`); for nonreal `a` it sends the real axis into the unit
circle (`TauCeti.norm_sub_div_sub_conj_of_im_eq_zero`), and for `a` in the open upper half-plane
its denominator does not vanish on the closed upper half-plane
(`TauCeti.sub_conj_ne_zero_of_im_nonneg`). Likewise, the closure of the mirror images of any
family in the closed upper half-plane misses the open upper half-plane
(`TauCeti.notMem_closure_range_conj_of_im_nonneg`). The mirror images of points that tend to
infinity form a closed set (`Filter.Tendsto.isClosed_range_conj_of_cofinite_cocompact`), which
misses the real axis if the points are nonreal
(`TauCeti.ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact`).
For the right half-plane the corresponding Möbius map is `w ↦ (w - a) / (w + conj a)`: for `a` in
the open right half-plane its denominator does not vanish on the closed right half-plane
(`TauCeti.add_conj_ne_zero_of_re_nonneg`), and it sends the open right half-plane into the open
unit disc (`TauCeti.norm_sub_div_add_conj_lt_one`). Its value `ω` at `w` satisfies
`‖1 - ω‖ ^ 2 * re w = re a * (1 - ‖ω‖ ^ 2)`
(`TauCeti.sq_norm_one_sub_sub_div_add_conj_mul_re`).
Any set becomes invariant under conjugation once its mirror image is added
(`TauCeti.conj_mem_union_preimage_conj`).
Conjugation maps the real axis into itself
(`TauCeti.mapsTo_conj_setOf_im_eq_zero`), whereas the rotation `z ↦ I z` does not
(`TauCeti.not_mapsTo_I_mul_setOf_im_eq_zero`). A function `f : ℂ → ℂ` that commutes with
conjugation is real on the real line (`TauCeti.ofReal_re_apply_of_forall_conj`).

Conjugation also preserves norms (Mathlib's `Complex.norm_conj`), so the norm of
`1 - conj w * z` is symmetric in `z` and `w` (`Complex.norm_one_sub_conj_mul_comm`). This
expression is the denominator of the Möbius automorphisms of the unit disc and of the
pseudo-hyperbolic expression. For `w` on the unit circle it has the norm of `z - w`
(`Complex.norm_one_sub_conj_mul`), and for `z` in the closed unit disc it lies in the closed right
half-plane (`Complex.re_one_sub_conj_mul_nonneg`; strictly inside it for `z` in the open disc,
`Complex.re_one_sub_conj_mul_pos`), by the bound `re (conj u * e) ≤ ‖u‖ ‖e‖`
(`Complex.re_conj_mul_le`). Likewise a complex number within `η` of `1` has real part at least
`1 - η` (`Complex.one_sub_le_re_of_norm_sub_one_le`).

For `a`, `b`, `c` in the closed unit disc, the quantities `1 - re (a * conj b)` are nonnegative
(`Complex.one_sub_re_mul_conj_nonneg`, which only needs `‖a‖ ‖b‖ ≤ 1`), they vanish exactly when
`a = b` has modulus `1` (`Complex.re_mul_conj_eq_one_iff`; so `Re (a * conj b) < 1` for `a ≠ b`,
`Complex.re_mul_conj_lt_one`), and their square roots satisfy the
triangle inequality `√(1 - re (a * conj c)) ≤ √(1 - re (a * conj b)) + √(1 - re (b * conj c))`
(`Complex.sqrt_one_sub_re_mul_conj_le`, with the squared form
`Complex.one_sub_re_mul_conj_le`): indeed `2 (1 - re (a * conj b))` is
`‖a - b‖² + (1 - ‖a‖²) + (1 - ‖b‖²)`. At the points `z`, `1`, `conj w` this reads
`√(1 - re (z * w)) ≤ √(1 - re z) + √(1 - re w)` (`Complex.sqrt_one_sub_re_mul_le`). These are the
pointwise inequalities behind the triangle inequalities for the pretentious distance between
multiplicative functions.

For distinct points `x ≠ y` of the unit circle and real `t > 0`, `|t - 1| < ‖t x - y‖`
(`Complex.abs_sub_one_lt_norm_ofReal_mul_sub`), so `t x - y ≠ 0`
(`Complex.ofReal_mul_sub_ne_zero`), and for every real `t`, `‖x - t y‖ = ‖t x - y‖`
(`Complex.norm_sub_ofReal_mul_eq_norm_ofReal_mul_sub`, which only needs `‖x‖ = ‖y‖`). These
estimates describe the hyperbolic automorphisms of the unit disc fixing `x` and `y`.

As a continuous real-linear equivalence, conjugation is its own inverse (`Complex.conjCLE_symm`,
the counterpart of Mathlib's `Complex.conjLIE_symm`). Composing conjugation with negation gives
the real-linear isometry `Complex.negConjLIE`, the reflection `z ↦ -conj z` across the imaginary
axis.

If `c * a = conj c * b` for every complex `c`, then `a = b = 0`
(`Complex.eq_zero_of_forall_mul_eq_conj_mul`).

The real and imaginary parts of `exp (θ * I) ^ j` are `cos (j θ)` and `sin (j θ)`
(`Complex.re_exp_ofReal_mul_I_pow`, `Complex.im_exp_ofReal_mul_I_pow`): de Moivre's formula.

Inversion preserves both the open and closed right half-planes: `z⁻¹` has positive
(respectively nonnegative) real part exactly when `z` does (`Complex.inv_re_pos`,
`Complex.inv_re_nonneg`). An upper bound for `|z.re|` gives an upper bound for `|z⁻¹.re|`
after dividing by `‖z‖ ^ 2` (`Complex.abs_inv_re_le_div_norm_sq`), and `|Re z⁻¹| ≤ |Re z|⁻¹`
(`Complex.abs_inv_re_le`). Under a reflection symmetry
`f (a - z) = c * conj (f (conj z))`, a one-sided upper bound `Re ρ ≤ B` on all zeros of `f`
confines every zero to the vertical strip `|Re ρ| ≤ max B |Re a - B|`
(`TauCeti.abs_re_le_max_of_re_le_of_sub_conj`).

The map `y ↦ r² / y` (inversion in the circle of radius `r` followed by conjugation) satisfies
`‖conj x - r² / y‖ ≤ 3 ‖x - y‖` for `‖x‖ ≤ r ≤ ‖y‖` (`Complex.norm_conj_sub_sq_div_le`).

The scalar Cayley expression `1 + (z - conj z) / (r - z)` has unit norm for real `r`.
When `z ≠ r`, it is the quotient `(r - conj z) / (r - z)` of a complex number's conjugate
by itself; at `z = r`, Lean's totalized inverse gives value one.

Two integers whose images in `ℂ` are at distance less than `1` are equal
(`TauCeti.eq_of_dist_intCast_lt_one`), so the unit ball around an integer `n` contains no other
integer (`TauCeti.ne_intCast_of_mem_ball`). If `‖z - n‖ ≤ 1/2`, then `n` is a nearest integer
to `z` (`TauCeti.norm_sub_intCast_le_of_norm_sub_le_half`).
On any compact subset of `ℂ` avoiding the nonpositive
integers `-ℕ`, the shifted norms `‖(n : ℂ) + c‖` have a positive uniform lower bound
(`IsCompact.exists_pos_le_norm_natCast_add`). Moreover, the natural
numbers embedded in `ℂ` form a closed set (`Complex.isClosed_range_natCast`), and negating
`x + y * I` reflects both real coordinates (`Complex.neg_ofReal_add_mul_I`).

The oriented area `Im (conj ω₁ ω₂)` of the parallelogram spanned by `ω₁`, `ω₂` satisfies
`2 i Im (conj ω₁ ω₂) = ω₂ conj ω₁ - ω₁ conj ω₂` (`TauCeti.two_mul_I_mul_im_conj_mul`).

A shift `s + μ` stays off the real axis when `|Im μ| < |Im s|`
(`Complex.add_im_ne_zero_of_abs_im_lt`).

The canonical embedding of an `RCLike` field into `ℂ` is bundled as
`TauCeti.toComplexStarAlgHom`, so real star-algebra constructions can be transported to `ℂ`.

Dividing by a natural number does not increase the norm, so `‖(a z + b) / M‖ ≤ ‖a‖ C + ‖b‖`
whenever `‖z‖ ≤ C` (`Complex.norm_mul_add_div_natCast_le`).

The imaginary parts of a point in a ball of radius `r` around `z` have absolute value greater
than `|z.im| - r` (`Complex.abs_im_sub_lt_abs_im_of_mem_ball`).
The vertical segment from a point in an open disc to its projection onto the horizontal
diameter lies in the disc (`Complex.re_add_mul_I_mem_ball`).
A point `z` no longer than `w` has `|Im (z / w)| ≤ 1`
(`Complex.abs_im_div_le_one_of_norm_le`).
If `s |m|² ≤ M Im m` with `s > 0` and `M ≥ 0`, then `Im m ≤ M / s`
(`Complex.im_le_div_of_mul_sq_norm_le_mul_im`).

The real coordinates `equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ` do not increase distances, so they map the
disc of radius `r` about `equivRealProdCLM.symm z₀` into the square `B_r(z₀)` of `ℝ × ℝ`
(`Complex.dist_equivRealProdCLM_le`).

A point of the closed disc of centre `c` and radius `ρ` has real part in `[c.re - ρ, c.re + ρ]`
(`Complex.re_mem_Icc_of_norm_sub_le`, and `Complex.re_mem_Icc_of_normSq_sub_le` for the disc
written as `normSq (w - c) ≤ ρ ^ 2` with `0 ≤ ρ`). Two complex numbers whose real parts have the
same absolute value compare in norm as their imaginary parts compare in absolute value
(`Complex.norm_le_norm_iff_abs_im_le_abs_im_of_abs_re_eq`). Hence moving up the vertical ray from a
point `z` of the closed upper half-plane does not decrease the norm
(`Complex.norm_le_norm_add_ofReal_mul_I`), and every point `z + s * I` of the vertical line
through such a `z` has norm at least `(‖z‖ + s) / 2`
(`Complex.norm_add_div_two_le_norm_add_ofReal_mul_I`). For any `z` and a vertical shift leading away
from the real axis, `0 ≤ s * z.im`, one has `s ^ 2 + ‖z‖ ^ 2 ≤ ‖z + s * I‖ ^ 2`
(`Complex.sq_add_sq_norm_le_sq_norm_add_ofReal_mul_I`).

The difference of the real parts of two points is at most their distance
(`Complex.re_sub_re_le_dist`), their squared distance is the sum of the squares of the differences
of their real and imaginary parts (`Complex.sq_dist_eq_re_im`), and if the distance is at most the
difference of the real parts then the imaginary parts agree
(`Complex.im_eq_im_of_dist_le_re_sub_re`). A closed disc `closedBall c R` with `θ + R < c.re`,
and an open disc `ball c R` with `θ + R ≤ c.re`, lie in the open half-plane `{z | θ < z.re}`
(`Complex.closedBall_subset_setOfPred_lt_re`, `Complex.ball_subset_setOfPred_lt_re`).

For `0 ≤ r`, the circle of centre `c` and radius `r` has the equation
`(z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = r ^ 2` in real coordinates
(`Complex.mem_sphere_iff_re_im`) and the equation `(z - c) * conj (z - c) = r ^ 2` in terms of `z`
and its conjugate (`Complex.mem_sphere_iff_mul_conj`). The points of the line through `a` and `b`
are the `a + r * (b - a)` with `r` real (`Complex.mem_affineSpan_pair_iff`).

On the closed right half-plane `0 ≤ z.re`, `1 + z` has real part and norm at least `1`
(`Complex.one_le_re_one_add`, `Complex.one_le_norm_one_add`). More generally, on the closed
half-plane `-η ≤ z.re`, `1 + z` has norm at least `1 - η` (`Complex.one_sub_le_norm_one_add`).
Since `v ^ 2 - 1 = (v - 1) (1 + v)`, a bound `v ^ 2 - 1 = O(r)` for a function `v` with values in
the closed right half-plane gives `v - 1 = O(r)`
(`Complex.isBigO_sub_one_of_isBigO_sq_sub_one`).
For real `t ≥ 0` and `β ≠ 0` with `0 ≤ β.re`, shifting both terms of a quotient gives
`‖(α + t) / (β + t)‖ ≤ ‖α / β‖ + 1` (`Complex.norm_add_ofReal_div_add_ofReal_le`).

For `t ∈ [0, 1]`, `‖t y‖ ≤ ‖y‖` (`Complex.norm_ofReal_mul_le`); hence for real `x` with
`‖y‖ < x` the segment `x + t y`, `t ∈ [0, 1]`, from `x` to `x + y` lies in the open right
half-plane and in the slit plane (`Complex.re_ofReal_add_mul_pos`,
`Complex.ofReal_add_mul_mem_slitPlane`).

At height `1 ≤ |Im s|`, a point `s` is at distance at least `1` from `1`
(`Complex.one_le_norm_sub_one`), so `s ≠ 1` (`Complex.ne_one_of_one_le_abs_im`) and
`‖(s - 1)⁻¹‖ ≤ 1` (`Complex.norm_inv_sub_one_le_one`). For real `x`,
`‖(x : ℂ) - 1‖ = |x - 1|` (`Complex.norm_ofReal_sub_one_eq_abs`), which is `x - 1` for `1 ≤ x`
(`Complex.norm_ofReal_sub_one`). For real `0 ≤ c ≤ 2`, the point `c` lies
in the closed unit disc about `1` (`Complex.norm_one_sub_ofReal_le_one`), so every point is at most
`1` farther from `c` than from `1` (`Complex.norm_sub_ofReal_le_norm_sub_one_add_one`).
For real `η > 0`, the point `1 - η μ` lies in the open unit disc exactly when
`η ‖μ‖ ^ 2 < 2 Re μ` (`Complex.norm_one_sub_ofReal_mul_lt_one_iff`).

Any point `w` on the boundary of the square `[-ε, ε] × [-ε, ε]` satisfies `ε ≤ ‖w‖ ≤ 2 * ε`
(`Complex.norm_bounds_of_abs_re_le_of_abs_im_le`).

The inversion `z ↦ -1 / z` maps `i t` to `i / t` for real `t` (`Real.neg_one_div_I_mul`).

A real linear isometry from the plane maps `i` to a unit vector (`LinearIsometry.norm_map_I`).

A negation-invariant subset `S ⊆ ℂ` disjoint from the real axis decomposes as the disjoint union
of two copies of its upper-half-plane part `{ρ ∈ S | 0 < ρ.im}`
(`Complex.upperHalfSumEquivOfNegInvariant`).

There is no ring homomorphism from `ℂ` to a semireal semiring, such as `ℝ` or any linearly
ordered ring (`Complex.instIsEmptyRingHom`).

An `n`-th root (`n ≠ 0`) of a complex number `w` with `w * conj w = 1` has its inverse as
conjugate (`Complex.conj_eq_inv_of_pow_eq`).
The squared Hermitian norm of a vector `(b, d)` of `ℂ²` is, as a complex number,
`b conj b + d conj d` (`Complex.ofReal_sq_norm_add_sq_norm`).

Around any `w₀ : ℂ` whose real part avoids a closed real set `s` (in particular `-σ - ℕ`), an
open disc `Metric.ball w₀ δ` keeps `w.re ∉ s` and preserves which side of `w.re` each `y ∈ s`
lies on (`Complex.exists_ball_re_notMem_and_lt_iff`,
`Complex.exists_ball_re_add_ne_neg_natCast_and_lt_iff`).

For a multiset of points in the closed unit disc, the absolute value of the real part
of the sum is at most the cardinality. If the real part equals the cardinality, every
point is one.
-/

public section

/-- The complex denominator `x² - 1` does not vanish on the real ray `x > 1`. -/
theorem Complex.ofReal_sq_sub_one_ne_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    (x : ℂ) ^ 2 - 1 ≠ 0 := by
  have h : 1 < x ^ 2 := by nlinarith
  exact_mod_cast sub_ne_zero.mpr h.ne'

open scoped ComplexConjugate

/-- A point in a ball has imaginary part whose absolute value is greater than the absolute
imaginary part of the center minus the radius. -/
theorem Complex.abs_im_sub_lt_abs_im_of_mem_ball {z w : ℂ} {r : ℝ}
    (hw : w ∈ Metric.ball z r) : |z.im| - r < |w.im| := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hdist : |w.im - z.im| < r := by
    have h := Complex.abs_im_le_norm (w - z)
    simp only [Complex.sub_im] at h
    exact h.trans_lt hw
  have hdist' : |z.im - w.im| < r := by
    simpa [abs_sub_comm] using hdist
  have htri := abs_sub_abs_le_abs_sub z.im w.im
  linarith

/-- If `s |m|² ≤ M Im m` for some `s > 0` and `M ≥ 0`, then `Im m ≤ M / s`. -/
theorem Complex.im_le_div_of_mul_sq_norm_le_mul_im {m : ℂ} {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hP : s * ‖m‖ ^ 2 ≤ M * m.im) : m.im ≤ M / s := by
  rw [le_div_iff₀ hs]
  rcases le_or_gt m.im 0 with hm | hm
  · nlinarith
  have h : s * m.im ^ 2 ≤ M * m.im :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (Complex.im_le_norm m) 2) hs.le).trans hP
  nlinarith

/-- The vertical segment from the horizontal diameter to a point of an open disk
stays inside the disk, including the projection onto the diameter. -/
theorem Complex.re_add_mul_I_mem_ball {a z : ℂ} {r : ℝ} (hz : z ∈ Metric.ball a r)
    {t : ℝ} (ht : t ∈ Set.uIcc a.im z.im) : (z.re : ℂ) + t * Complex.I ∈ Metric.ball a r := by
  rw [Metric.mem_ball, Complex.dist_eq_re_im] at hz ⊢
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt ?_) hz
  simpa using add_le_add_right (sq_le_sq.mpr (Set.abs_sub_left_of_mem_uIcc ht))
    ((z.re - a.re) ^ 2)

/-- A complex number within distance `m` of the real number `m` has nonnegative real part. -/
theorem Complex.re_nonneg_of_norm_sub_ofReal_le {z : ℂ} {m : ℝ} (h : ‖z - m‖ ≤ m) :
    0 ≤ z.re := by
  have hr := Complex.re_le_norm ((m : ℂ) - z)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith


/-- A complex number and its inverse lie in the open right half-plane together. -/
theorem Complex.inv_re_pos {z : ℂ} : 0 < z⁻¹.re ↔ 0 < z.re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [inv_re, div_pos_iff_of_pos_right (normSq_pos.mpr hz)]

/-- A complex number and its inverse lie in the closed right half-plane together. -/
theorem Complex.inv_re_nonneg {z : ℂ} : 0 ≤ z⁻¹.re ↔ 0 ≤ z.re := by
  have hzero : z⁻¹.re = 0 ↔ z.re = 0 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [inv_re, hz]
  simpa only [le_iff_eq_or_lt, eq_comm (a := (0 : ℝ))] using or_congr hzero Complex.inv_re_pos

/-- Inversion divides an upper bound on the absolute real part by the square of the norm. -/
theorem Complex.abs_inv_re_le_div_norm_sq {z : ℂ} {B : ℝ} (h : |z.re| ≤ B) :
    |z⁻¹.re| ≤ B / ‖z‖ ^ 2 := by
  rw [Complex.inv_re, abs_div, abs_of_nonneg (Complex.normSq_nonneg z), Complex.normSq_eq_norm_sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg ‖z‖)

/-- `|Re (1 / w)| ≤ 1 / |Re w|` for every complex number `w`: the real part of a reciprocal is
small where the real part is large. -/
theorem Complex.abs_inv_re_le (w : ℂ) : |(w⁻¹).re| ≤ |w.re|⁻¹ := by
  rcases eq_or_ne w.re 0 with h | h
  · simp [Complex.inv_re, h]
  rw [Complex.inv_re, abs_div, abs_of_nonneg (Complex.normSq_nonneg w)]
  have hpos : 0 < |w.re| := abs_pos.2 h
  rw [div_le_iff₀ (Complex.normSq_pos.2 fun hw ↦ h (by simp [hw])), inv_mul_eq_div,
    le_div_iff₀ hpos, Complex.normSq_apply]
  nlinarith [sq_abs w.re, mul_self_nonneg w.im]

/-- The scalar Cayley expression has unit norm at real `r`, including when `z = r`
under the totalized inverse convention. -/
theorem Complex.norm_one_add_sub_conj_mul_inv_ofReal_sub (z : ℂ) (r : ℝ) :
    ‖1 + (z - conj z) * ((r : ℂ) - z)⁻¹‖ = 1 := by
  by_cases hne : (r : ℂ) - z = 0
  · simp [hne]
  have heq : 1 + (z - conj z) * ((r : ℂ) - z)⁻¹ =
      ((r : ℂ) - conj z) / ((r : ℂ) - z) := by
    field_simp
    ring
  have hnorm : ‖(r : ℂ) - conj z‖ = ‖(r : ℂ) - z‖ := by
    simpa using Complex.norm_conj ((r : ℂ) - z)
  rw [heq, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hne)]

namespace TauCeti

/-- The canonical real star-algebra embedding of an `RCLike` field into `ℂ`. -/
noncomputable def toComplexStarAlgHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →⋆ₐ[ℝ] ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp only [map_add, Complex.ofReal_add]; ring
  map_mul' := by
    intro x y
    simp only [RCLike.mul_re, RCLike.mul_im, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add]
    ring_nf
    rw [Complex.I_sq]
    ring
  commutes' := by intro r; simp
  map_star' := by intro x; simp [RCLike.star_def, mul_comm]

/-- The canonical complex embedding sends a scalar to its real and imaginary components. -/
@[simp]
theorem toComplexStarAlgHom_apply {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    toComplexStarAlgHom 𝕜 x = (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I :=
  (rfl)

/-- The canonical complex embedding is the identity on `ℂ`. -/
@[simp]
theorem toComplexStarAlgHom_complex : toComplexStarAlgHom ℂ = .id ℝ ℂ := by
  ext z
  simp

/-- The canonical complex embedding of `ℝ` is the real scalar inclusion. -/
@[simp]
theorem toComplexStarAlgHom_real : toComplexStarAlgHom ℝ = RCLike.ofRealStarAlgHom ℂ := by
  ext r
  simp

/-- The canonical complex embedding preserves the real scalar inclusion. -/
@[simp]
theorem toComplexStarAlgHom_comp_ofRealStarAlgHom (𝕜 : Type*) [RCLike 𝕜] :
    (toComplexStarAlgHom 𝕜).comp (RCLike.ofRealStarAlgHom 𝕜) =
      RCLike.ofRealStarAlgHom ℂ := by
  ext r
  simp

/-- The canonical complex embedding has the same underlying function as `RCLike.map`. -/
theorem coe_toComplexStarAlgHom_eq_map (𝕜 : Type*) [RCLike 𝕜] :
    (toComplexStarAlgHom 𝕜 : 𝕜 → ℂ) = RCLike.map 𝕜 ℂ :=
  (rfl)

/-- The canonical complex embedding preserves distances. -/
theorem isometry_toComplexStarAlgHom (𝕜 : Type*) [RCLike 𝕜] :
    Isometry (toComplexStarAlgHom 𝕜) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, ← map_sub, toComplexStarAlgHom_apply, RCLike.norm_to_complex,
    dist_eq_norm]

/-- The canonical complex embedding is continuous. -/
@[continuity, fun_prop]
theorem continuous_toComplexStarAlgHom (𝕜 : Type*) [RCLike 𝕜] :
    Continuous (toComplexStarAlgHom 𝕜) :=
  (isometry_toComplexStarAlgHom 𝕜).continuous

open ComplexConjugate Metric

variable {x₀ z : ℂ} {r : ℝ}

/-- A real `r ≥ 0` lies in the disc of radius `ρ` iff `ENNReal.ofReal r < ρ`. -/
theorem ofReal_mem_eball_zero_iff (hr : 0 ≤ r) {ρ : ENNReal} :
    (r : ℂ) ∈ eball (0 : ℂ) ρ ↔ ENNReal.ofReal r < ρ := by
  rw [mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Conjugation maps an open disc centred on the real axis to itself. -/
theorem conj_mem_ball_of_im_eq_zero (hx₀ : x₀.im = 0) (hz : z ∈ ball x₀ r) :
    conj z ∈ ball x₀ r := by
  rwa [mem_ball, ← Complex.conj_eq_iff_im.2 hx₀, Complex.dist_conj_conj]

/-- Conjugation maps a closed disc centred on the real axis to itself. -/
theorem conj_mem_closedBall_of_im_eq_zero (hx₀ : x₀.im = 0) (hz : z ∈ closedBall x₀ r) :
    conj z ∈ closedBall x₀ r := by
  rwa [mem_closedBall, ← Complex.conj_eq_iff_im.2 hx₀, Complex.dist_conj_conj]

/-- The squared distances from `z` to the mirror image `conj w` of a point `w` and to `w` itself
differ by `4 Im z Im w`. -/
theorem norm_sub_conj_sq (z w : ℂ) : ‖z - conj w‖ ^ 2 = ‖z - w‖ ^ 2 + 4 * z.im * w.im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- A point `w` of the closed upper half-plane is at least as close to a point `z` of the closed
upper half-plane as to its mirror image `conj z`. -/
theorem dist_le_dist_conj_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im) :
    dist w z ≤ dist w (conj z) := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_conj_sq]
  linarith [mul_nonneg hw hz]

/-- If the mirror image of a point `z` of the closed upper half-plane lies in an open disc centred
in the closed upper half-plane, then so does `z`. -/
theorem mem_ball_of_conj_mem_ball_of_im_nonneg (hx₀ : 0 ≤ x₀.im) (hz : 0 ≤ z.im)
    (h : conj z ∈ ball x₀ r) : z ∈ ball x₀ r :=
  (dist_le_dist_conj_of_im_nonneg hz hx₀).trans_lt (by rwa [← Complex.dist_conj_comm])

/-- If the mirror image of a point `z` of the closed upper half-plane lies in a closed disc centred
in the closed upper half-plane, then so does `z`. -/
theorem mem_closedBall_of_conj_mem_closedBall_of_im_nonneg (hx₀ : 0 ≤ x₀.im) (hz : 0 ≤ z.im)
    (h : conj z ∈ closedBall x₀ r) : z ∈ closedBall x₀ r :=
  (dist_le_dist_conj_of_im_nonneg hz hx₀).trans (by rwa [← Complex.dist_conj_comm])

/-- The mirror image `conj a` of a point `a` of the open upper half-plane differs from every point
`w` of the closed upper half-plane. -/
theorem sub_conj_ne_zero_of_im_nonneg {w a : ℂ} (hw : 0 ≤ w.im) (ha : 0 < a.im) :
    w - conj a ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at this
  linarith

/-- The closure of the conjugates of points of the closed upper half-plane does not meet the open
upper half-plane. -/
theorem notMem_closure_range_conj_of_im_nonneg {ι : Sort*} {a : ι → ℂ} (ha : ∀ i, 0 ≤ (a i).im)
    (hz : 0 < z.im) : z ∉ closure (Set.range fun i ↦ conj (a i)) := by
  intro h
  have hc : IsClosed {w : ℂ | w.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
  have hsub : (Set.range fun i ↦ conj (a i)) ⊆ {w : ℂ | w.im ≤ 0} :=
    Set.range_subset_iff.2 fun i ↦ by simpa using ha i
  have hz' : z.im ≤ 0 := by simpa only [Set.mem_ofPred_eq] using closure_minimal hsub hc h
  exact hz.not_ge hz'

open Filter in
/-- The conjugates of points that tend to infinity form a closed set. -/
theorem _root_.Filter.Tendsto.isClosed_range_conj_of_cofinite_cocompact {ι : Type*} {a : ι → ℂ}
    (htop : Tendsto a cofinite (cocompact ℂ)) : IsClosed (Set.range fun i ↦ conj (a i)) :=
  (Complex.conjCLE.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
    htop).isClosed_range_of_cofinite_cocompact

open Filter in
/-- If the nonreal points `aᵢ` tend to infinity, no real point is in the closure of their
conjugates. -/
theorem ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, (a i).im ≠ 0) (htop : Tendsto a cofinite (cocompact ℂ)) (x : ℝ) :
    (x : ℂ) ∉ closure (Set.range fun i ↦ conj (a i)) := by
  rw [htop.isClosed_range_conj_of_cofinite_cocompact.closure_eq]
  rintro ⟨i, hi⟩
  exact ha i (by simpa using congrArg Complex.im hi)

/-- The Möbius map `w ↦ (w - a) / (w - conj a)` centred at a point `a` of the closed upper
half-plane sends the closed upper half-plane into the closed unit disc. -/
theorem norm_sub_div_sub_conj_le_one {w a : ℂ} (hw : 0 ≤ w.im) (ha : 0 ≤ a.im) :
    ‖(w - a) / (w - conj a)‖ ≤ 1 := by
  rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
  exact div_le_one_of_le₀ (dist_le_dist_conj_of_im_nonneg hw ha) dist_nonneg

/-- The Möbius map `w ↦ (w - a) / (w - conj a)` centred at a nonreal point `a` sends the real
axis into the unit circle. -/
theorem norm_sub_div_sub_conj_of_im_eq_zero {w a : ℂ} (hw : w.im = 0) (ha : a.im ≠ 0) :
    ‖(w - a) / (w - conj a)‖ = 1 := by
  have hconj : ‖w - conj a‖ = ‖w - a‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, Complex.conj_eq_iff_im.2 hw]
  have hne : w - a ≠ 0 := fun h ↦ ha (by simpa [hw] using (congrArg Complex.im h).symm)
  rw [norm_div, hconj, div_self (norm_ne_zero_iff.2 hne)]

/-- The mirror image `-conj a` of a point `a` of the open right half-plane across the imaginary axis
differs from every point `w` of the closed right half-plane. -/
theorem add_conj_ne_zero_of_re_nonneg {w a : ℂ} (hw : 0 ≤ w.re) (ha : 0 < a.re) :
    w + conj a ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
  linarith

/-- The squared distances from `w` to `a` and to its mirror image `-conj a` across the imaginary
axis differ by `4 * re w * re a`. -/
theorem _root_.Complex.sq_norm_add_conj (w a : ℂ) :
    ‖w + conj a‖ ^ 2 = ‖w - a‖ ^ 2 + 4 * w.re * a.re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The Möbius map `w ↦ (w - a) / (w + conj a)` centred at a point `a` of the open right half-plane
sends the open right half-plane into the open unit disc. -/
theorem norm_sub_div_add_conj_lt_one {w a : ℂ} (hw : 0 < w.re) (ha : 0 < a.re) :
    ‖(w - a) / (w + conj a)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 (add_conj_ne_zero_of_re_nonneg hw.le ha))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm_add_conj]
  exact lt_add_of_pos_right _ (by positivity)

/-- The value `ω = (w - a) / (w + conj a)` of the Möbius map centred at `a` satisfies
`‖1 - ω‖ ^ 2 * re w = re a * (1 - ‖ω‖ ^ 2)`. -/
theorem sq_norm_one_sub_sub_div_add_conj_mul_re {w a : ℂ} (hne : w + conj a ≠ 0) :
    ‖1 - (w - a) / (w + conj a)‖ ^ 2 * w.re = a.re * (1 - ‖(w - a) / (w + conj a)‖ ^ 2) := by
  have hone : 1 - (w - a) / (w + conj a) = (2 * a.re : ℝ) / (w + conj a) := by
    rw [eq_div_iff hne, sub_mul, one_mul, div_mul_cancel₀ _ hne, ← Complex.add_conj]
    ring
  rw [hone, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, div_pow, sq_abs,
    eq_sub_of_add_eq (Complex.sq_norm_add_conj w a).symm]
  field_simp
  ring

/-- The union of a set `s` with its preimage under conjugation is invariant under conjugation. -/
theorem conj_mem_union_preimage_conj {s : Set ℂ} (hz : z ∈ s ∪ conj ⁻¹' s) :
    conj z ∈ s ∪ conj ⁻¹' s := by
  simp only [Set.mem_union, Set.mem_preimage, Complex.conj_conj] at hz ⊢
  exact hz.symm

/-- A set `s` and its preimage under conjugation meet the closed upper half-plane in the same set,
provided every point of the closed upper half-plane whose mirror image lies in `s` lies in `s`,
as for discs centred in the closed upper half-plane
(`TauCeti.mem_ball_of_conj_mem_ball_of_im_nonneg`). -/
theorem setOfPred_le_im_inter_union_preimage_conj {s : Set ℂ}
    (hs : ∀ z, 0 ≤ z.im → conj z ∈ s → z ∈ s) :
    {z : ℂ | 0 ≤ z.im} ∩ (s ∪ conj ⁻¹' s) = {z : ℂ | 0 ≤ z.im} ∩ s :=
  subset_antisymm (fun z ⟨hz, hzs⟩ ↦ ⟨hz, hzs.elim id (hs z hz)⟩)
    (Set.inter_subset_inter_right _ Set.subset_union_left)

/-- Complex conjugation maps the real axis into itself. -/
theorem mapsTo_conj_setOf_im_eq_zero :
    Set.MapsTo (conj ·) {z : ℂ | z.im = 0} {z : ℂ | z.im = 0} := fun z hz => by
  simpa using hz

/-- A function that commutes with complex conjugation is real on the real line:
`f x` is the cast of its real part. -/
theorem ofReal_re_apply_of_forall_conj {f : ℂ → ℂ} (hf : ∀ w, f (conj w) = conj (f w))
    (x : ℝ) : ((f x).re : ℂ) = f x :=
  Complex.conj_eq_iff_re.1 (by rw [← hf, Complex.conj_ofReal])

/-- The rotation `z ↦ I z` does not preserve the real axis, so it is not admissible on
half-discs. -/
theorem not_mapsTo_I_mul_setOf_im_eq_zero :
    ¬ Set.MapsTo (fun z : ℂ => Complex.I * z) {z | z.im = 0} {z | z.im = 0} := fun h => by
  simpa using h (show (1 : ℂ) ∈ {z : ℂ | z.im = 0} by simp)

/-- Under a reflection symmetry `f (a - z) = c * conj (f (conj z))`, a one-sided upper bound
`ρ.re ≤ B` on all zeros of `f` also gives `a.re - ρ.re ≤ B`, hence confines every zero to the
bounded vertical strip `|ρ.re| ≤ max B |a.re - B|`. -/
theorem abs_re_le_max_of_re_le_of_sub_conj {f : ℂ → ℂ} {B : ℝ}
    (hre : ∀ ρ : ℂ, f ρ = 0 → ρ.re ≤ B)
    {a c : ℂ} (hfe : ∀ z : ℂ, f (a - z) = c * conj (f (conj z)))
    {ρ : ℂ} (hρ : f ρ = 0) : |ρ.re| ≤ max B |a.re - B| := by
  have hsym : f (a - conj ρ) = 0 := by
    have := hfe (conj ρ)
    simpa [hρ] using this
  have h1 := hre (a - conj ρ) hsym
  simp only [Complex.sub_re, Complex.conj_re] at h1
  have hlow : -max B |a.re - B| ≤ a.re - B := by
    have := neg_abs_le (a.re - B)
    linarith [le_max_right B |a.re - B|]
  exact abs_le.mpr ⟨by linarith, (hre ρ hρ).trans (le_max_left _ _)⟩

variable {E : Type*} [TopologicalSpace E] {τ : E → E} {U : Set E} {ρ : ℝ}

/-- The parameter map `τ` composed with conjugation of the disc coordinate is continuous on the
product of `U` with a disc centred at zero, and maps this product and its punctured version to
themselves. -/
theorem continuousOn_mapsTo_prodMap_conj (hτ : ContinuousOn τ U) (hτU : Set.MapsTo τ U U) :
    ContinuousOn (fun b : E × ℂ ↦ (τ b.1, conj b.2)) (U ×ˢ ball 0 ρ) ∧
      Set.MapsTo (fun b : E × ℂ ↦ (τ b.1, conj b.2)) (U ×ˢ ball 0 ρ) (U ×ˢ ball 0 ρ) ∧
      Set.MapsTo (fun b : E × ℂ ↦ (τ b.1, conj b.2)) (U ×ˢ (ball 0 ρ \ {0}))
        (U ×ˢ (ball 0 ρ \ {0})) := by
  have hconjBall : Set.MapsTo conj (ball (0 : ℂ) ρ) (ball 0 ρ) := fun _ hz ↦
    conj_mem_ball_of_im_eq_zero (by simp) hz
  exact ⟨hτ.prodMap Complex.continuous_conj.continuousOn, hτU.prodMap hconjBall,
    hτU.prodMap fun z hz ↦ ⟨hconjBall hz.1, by simpa using hz.2⟩⟩

/-- **Two integers whose complex images are closer than `1` are equal.** -/
theorem eq_of_dist_intCast_lt_one {m n : ℤ} (h : dist (m : ℂ) (n : ℂ) < 1) : m = n := by
  by_contra hne
  have : (1 : ℝ) ≤ dist (m : ℂ) (n : ℂ) := by
    rw [Complex.isometry_intCast.dist_eq]; exact Int.pairwise_one_le_dist hne
  linarith

/-- The unit ball around an integer `n` contains no integer other than `n`. -/
theorem ne_intCast_of_mem_ball {z : ℂ} {n : ℤ} (hz : z ∈ Metric.ball (n : ℂ) 1) (hne : z ≠ n)
    (m : ℤ) : z ≠ m := by
  rintro rfl
  exact hne (congrArg _ (eq_of_dist_intCast_lt_one hz))

/-- An integer within distance `1/2` of `z` is a nearest integer to `z`. -/
theorem norm_sub_intCast_le_of_norm_sub_le_half {z : ℂ} {n : ℤ}
    (h : ‖z - n‖ ≤ 1 / 2) (m : ℤ) : ‖z - n‖ ≤ ‖z - m‖ := by
  rcases eq_or_ne m n with rfl | hm
  · exact le_rfl
  have h₁ : 1 ≤ dist (n : ℂ) (m : ℂ) :=
    le_of_not_gt fun hlt => hm (eq_of_dist_intCast_lt_one hlt).symm
  have ht := dist_triangle (n : ℂ) z (m : ℂ)
  rw [dist_comm (n : ℂ) z, dist_eq_norm z, dist_eq_norm z (m : ℂ)] at ht
  linarith

open Complex in
/-- `2 i Im (conj ω₁ ω₂) = ω₂ conj ω₁ - ω₁ conj ω₂`. -/
theorem two_mul_I_mul_im_conj_mul {ω₁ ω₂ : ℂ} :
    (2 * I * (conj ω₁ * ω₂).im : ℂ) = ω₂ * conj ω₁ - ω₁ * conj ω₂ := by
  have h := sub_conj (conj ω₁ * ω₂)
  simp only [map_mul, conj_conj, ofReal_mul, ofReal_ofNat] at h
  linear_combination -h

/-- Reverse triangle lower bound for a natural-number shift: `(n : ℝ) - ‖c‖ ≤ ‖(n : ℂ) + c‖`. -/
theorem _root_.Complex.sub_norm_le_norm_natCast_add (n : ℕ) (c : ℂ) :
    (n : ℝ) - ‖c‖ ≤ ‖(n : ℂ) + c‖ := by
  simpa [Complex.norm_natCast] using norm_sub_norm_le (n : ℂ) (-c)

/-- Shifting a complex number in the open right half-plane by a natural number stays in the open
right half-plane. -/
theorem _root_.Complex.natCast_add_re_pos (n : ℕ) {c : ℂ} (hc : 0 < c.re) :
    0 < ((n : ℂ) + c).re := by
  simp only [Complex.add_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- On any compact subset `K ⊆ ℂ` disjoint from `-ℕ`, the shifted norms `‖(n : ℂ) + c‖` are
uniformly bounded below by a positive constant `δ ≤ 1`. -/
theorem _root_.IsCompact.exists_pos_le_norm_natCast_add {K : Set ℂ} (hK : IsCompact K)
    (hKc : ∀ c ∈ K, ∀ n : ℕ, (n : ℂ) + c ≠ 0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ c ∈ K, ∀ n : ℕ, δ ≤ ‖(n : ℂ) + c‖ := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  set C' : ℝ := max C 0
  set N : ℕ := Nat.ceil (C' + 1)
  have hlarge : ∀ c ∈ K, ∀ n : ℕ, N ≤ n → 1 ≤ ‖(n : ℂ) + c‖ := fun c hc n hn => by
    have hc' : ‖c‖ ≤ C' := (hC c hc).trans (le_max_left C 0)
    have hn' : C' + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    linarith [Complex.sub_norm_le_norm_natCast_add n c]
  have hcont : Continuous (fun p : ℕ × ℂ => ‖(p.1 : ℂ) + p.2‖) :=
    continuous_norm.comp ((continuous_of_discreteTopology.comp continuous_fst).add continuous_snd)
  obtain ⟨δ₀, hδ₀, hmin⟩ := ((Finset.finite_toSet (Finset.range N)).isCompact.prod hK)
    |>.exists_forall_le' hcont.continuousOn (fun p hp => norm_pos_iff.mpr (hKc p.2 hp.2 p.1))
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun c hc n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (min_le_left _ _).trans (hmin (n, c) ⟨Finset.mem_range.mpr hn, hc⟩)
  · exact (min_le_right _ _).trans (hlarge c hc n hn)

end TauCeti

namespace Multiset

/-- For a multiset in the closed unit disc the absolute real part of the sum
is at most the cardinality. -/
theorem abs_re_sum_le_card_of_norm_le_one (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ 1) : |s.sum.re| ≤ (s.card : ℝ) := by
  have h := Multiset.abs_sum_map_le_card_nsmul s Complex.re (B := 1)
    (fun z hz ↦ (Complex.abs_re_le_norm z).trans (hs z hz))
  rw [← Complex.coe_reAddGroupHom, map_multiset_sum, Complex.coe_reAddGroupHom]
  simpa only [nsmul_eq_mul, mul_one] using h

/-- Equality in the upper bound on the real part forces each summand to be one. -/
theorem eq_one_of_re_sum_eq_card_of_norm_le_one (s : Multiset ℂ)
    (he : s.sum.re = (s.card : ℝ)) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (z : ℂ) (hz : z ∈ s) : z = 1 := by
  have hb := hs z hz
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hz
  have h := s.abs_re_sum_le_card_of_norm_le_one
    (fun a ha ↦ hs _ (Multiset.mem_cons_of_mem ha))
  simp only [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add,
    Nat.cast_one] at he
  have hr : z.re = 1 := by linarith [(le_abs_self _).trans h, z.re_le_norm]
  exact Complex.ext hr (RCLike.im_eq_zero_of_le (a := z) (hb.trans hr.ge))

end Multiset

namespace Complex

/-- Membership in both open disks of radius `r` with conjugate centres `a ± b i` is
determined by the larger vertical distance `|Im z| + |b|`. -/
theorem norm_sub_add_mul_I_lt_and_norm_sub_sub_mul_I_lt_iff {z : ℂ} {a b r : ℝ} (hr : 0 ≤ r) :
    (‖z - (a + b * I)‖ < r ∧ ‖z - (a - b * I)‖ < r) ↔
      (z.re - a) ^ 2 + (|z.im| + |b|) ^ 2 < r ^ 2 := by
  simp only [← sq_lt_sq₀ (norm_nonneg _) hr, Complex.sq_norm, normSq_apply, sub_re, add_re,
    sub_im, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, add_zero, sub_zero, zero_add, zero_sub, sub_neg_eq_add, ← sq]
  rw [add_sq |z.im|, sq_abs, sq_abs, mul_assoc, ← abs_mul]
  rcases abs_cases (z.im * b) with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [h] <;>
    constructor <;> intro H
  · linarith [H.2]
  · constructor <;> linarith
  · linarith [H.1]
  · constructor <;> linarith

/-- Real arguments approaching `a` from above approach its complex image through a punctured
neighborhood. -/
theorem tendsto_ofReal_nhdsGT_nhdsNE (a : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (x : ℂ))
      (nhdsWithin a (Set.Ioi a)) (nhdsWithin (a : ℂ) {(a : ℂ)}ᶜ) :=
  continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    fun x hx ↦ by simpa using hx.ne'

/-- The square of `1 + i`. -/
theorem one_add_I_sq : (1 + I) ^ 2 = 2 * I := by
  linear_combination I_sq

/-- The modulus of `1 + i`. -/
@[simp]
theorem norm_one_add_I : ‖1 + I‖ = √2 := by
  rw [norm_def, normSq_apply]
  norm_num

/-- The square of `1 - i`. -/
theorem one_sub_I_sq : (1 - I) ^ 2 = -(2 * I) := by
  linear_combination I_sq

open ComplexConjugate

/-- A nonzero complex number divided by its conjugate has norm one. -/
theorem norm_div_conj {z : ℂ} (hz : z ≠ 0) : ‖z / conj z‖ = 1 := by
  rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hz)]

/-- The distance from `z / conj z` to `1` is twice the absolute imaginary part over `‖z‖`. -/
theorem norm_one_sub_div_conj {z : ℂ} (hz : z ≠ 0) : ‖1 - z / conj z‖ = 2 * |z.im| / ‖z‖ := by
  conv_lhs => rw [← div_self (by simpa using hz : conj z ≠ 0), ← sub_div]
  rw [norm_div, ← dist_eq_norm, dist_conj_self, norm_conj]

/-- The imaginary part of a quotient is the imaginary part of the conjugate product divided
by the squared norm of the denominator. -/
theorem div_im_eq_im_mul_conj_div_normSq (z w : ℂ) :
    (z / w).im = (z * conj w).im / normSq w := by
  simp only [div_im, mul_im, conj_re, conj_im, mul_neg]
  ring

/-- A point no longer than `w` satisfies `|Im (z / w)| ≤ 1`, since `|Im (z / w)| ≤ ‖z / w‖`. -/
theorem abs_im_div_le_one_of_norm_le {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) : |(z / w).im| ≤ 1 :=
  (abs_im_le_norm _).trans (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))

/-- The real part of `exp (θ * I) ^ j` is `cos (j θ)`: the real part of de Moivre's formula. -/
@[simp]
theorem re_exp_ofReal_mul_I_pow (θ : ℝ) (j : ℕ) : (exp (θ * I) ^ j).re = Real.cos (j * θ) := by
  rw [← exp_natCast_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_re]

/-- The imaginary part of `exp (θ * I) ^ j` is `sin (j θ)`: the imaginary part of de Moivre's
formula. -/
@[simp]
theorem im_exp_ofReal_mul_I_pow (θ : ℝ) (j : ℕ) : (exp (θ * I) ^ j).im = Real.sin (j * θ) := by
  rw [← exp_natCast_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_im]

/-- Complex conjugation, as a continuous real-linear equivalence, is its own inverse. -/
@[simp]
theorem conjCLE_symm : conjCLE.symm = conjCLE := by
  rw [← conjLIE_toCLE, ← LinearIsometryEquiv.toContinuousLinearEquiv_symm, conjLIE_symm]

/-- The real-linear isometry that reflects the complex plane across the imaginary axis. -/
noncomputable def negConjLIE : ℂ ≃ₗᵢ[ℝ] ℂ :=
  conjLIE.trans (LinearIsometryEquiv.neg ℝ (E := ℂ))

@[simp]
theorem negConjLIE_apply (z : ℂ) : negConjLIE z = -starRingEnd ℂ z := by
  simp [negConjLIE]

@[simp]
theorem negConjLIE_symm_apply (z : ℂ) : negConjLIE.symm z = -starRingEnd ℂ z := by
  simp [LinearIsometryEquiv.symm_apply_eq]

/-- If `c * a = conj c * b` for every complex `c`, then `a = 0` and `b = 0`: the cases `c = 1` and
`c = I` separate the two numbers. -/
theorem eq_zero_of_forall_mul_eq_conj_mul {a b : ℂ} (h : ∀ c : ℂ, c * a = conj c * b) :
    a = 0 ∧ b = 0 := by
  have h₁ := h 1
  have h₂ := h I
  simp only [one_mul, map_one, conj_I] at h₁ h₂
  exact ⟨by linear_combination (h₁ - I * h₂) / 2 + (a + b) / 2 * I_sq,
    by linear_combination (-h₁ - I * h₂) / 2 + (a + b) / 2 * I_sq⟩

/-- The imaginary part of a conjugate product is bounded by the product of the norms. -/
theorem abs_im_conj_mul_le (u e : ℂ) : |(conj u * e).im| ≤ ‖u‖ * ‖e‖ := by
  simpa [norm_mul] using abs_im_le_norm (conj u * e)

/-- A complex number within `η` of `1` has real part at least `1 - η`. -/
theorem one_sub_le_re_of_norm_sub_one_le {z : ℂ} {η : ℝ} (h : ‖z - 1‖ ≤ η) : 1 - η ≤ z.re := by
  have := (abs_re_le_norm _).trans h
  rw [sub_re, one_re, abs_le] at this
  linarith

/-- The real part of a conjugate product is bounded by the product of the norms. -/
theorem re_conj_mul_le (u e : ℂ) : (conj u * e).re ≤ ‖u‖ * ‖e‖ := by
  simpa [norm_mul] using re_le_norm (conj u * e)

/-- The norm of `1 - conj w * z` is symmetric in `z` and `w`: conjugation swaps the two
expressions and preserves norms. -/
theorem norm_one_sub_conj_mul_comm (z w : ℂ) : ‖1 - conj w * z‖ = ‖1 - conj z * w‖ := by
  rw [← norm_conj]
  simp [mul_comm]

/-- For `‖w‖ = 1`, `1 - conj w * z` has the norm of `z - w`. -/
theorem norm_one_sub_conj_mul {w z : ℂ} (hw : ‖w‖ = 1) : ‖1 - conj w * z‖ = ‖z - w‖ := by
  have h : w * (1 - conj w * z) = w - z := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_conj, normSq_eq_norm_sq, hw]
    simp
  rw [norm_sub_rev z w, ← h, norm_mul, hw, one_mul]

/-- For `‖w‖ = 1` and `‖z‖ ≤ 1`, `1 - conj w * z` has nonnegative real part. -/
theorem re_one_sub_conj_mul_nonneg {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1) :
    0 ≤ (1 - conj w * z).re := by
  simpa [hw] using (re_conj_mul_le w z).trans (by simpa [hw] using hz)

/-- For `‖w‖ = 1` and `‖z‖ < 1`, `1 - conj w * z` has positive real part. -/
theorem re_one_sub_conj_mul_pos {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ < 1) :
    0 < (1 - conj w * z).re := by
  simpa [hw] using (re_conj_mul_le w z).trans_lt (by simpa [hw] using hz)

/-- If `‖a‖ ‖b‖ ≤ 1`, in particular for `a`, `b` in the closed unit disc, then
`0 ≤ 1 - Re (a * conj b)`. -/
theorem one_sub_re_mul_conj_nonneg {a b : ℂ} (h : ‖a‖ * ‖b‖ ≤ 1) : 0 ≤ 1 - (a * conj b).re := by
  refine sub_nonneg.2 ((re_le_norm _).trans ?_)
  rwa [norm_mul, RCLike.norm_conj]

/-- For `a`, `b` in the closed unit disc, `0 ≤ 1 - Re (a * conj b)`. -/
theorem one_sub_re_mul_conj_nonneg_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    0 ≤ 1 - (a * conj b).re :=
  one_sub_re_mul_conj_nonneg ((mul_le_of_le_one_left (norm_nonneg b) ha).trans hb)

/-- For `a`, `b` in the closed unit disc, `Re (a * conj b) = 1` exactly when `a = b` has modulus
`1`: indeed `‖a - b‖² = ‖a‖² + ‖b‖² - 2 Re (a * conj b)`. -/
theorem re_mul_conj_eq_one_iff {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    (a * conj b).re = 1 ↔ a = b ∧ ‖a‖ = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha2 : normSq a ≤ 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg a) ha
    have hb2 : normSq b ≤ 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg b) hb
    have h0 : normSq (a - b) = 0 :=
      le_antisymm (by rw [normSq_sub, h]; linarith) (normSq_nonneg _)
    obtain rfl : a = b := sub_eq_zero.1 (normSq_eq_zero.1 h0)
    rw [mul_conj, ofReal_re, normSq_eq_norm_sq] at h
    exact ⟨rfl, (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h⟩
  · rintro ⟨rfl, h1⟩
    rw [mul_conj, ofReal_re, normSq_eq_norm_sq, h1, one_pow]

/-- For distinct points `a ≠ b` of the closed unit disc, `Re (a * conj b) < 1`. -/
theorem re_mul_conj_lt_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : a ≠ b) :
    (a * conj b).re < 1 :=
  (sub_nonneg.1 (one_sub_re_mul_conj_nonneg_of_norm_le_one ha hb)).lt_of_ne
    fun h ↦ hab ((re_mul_conj_eq_one_iff ha hb).1 h).1

/-- For distinct points `x ≠ y` of the unit circle and real `t > 0`, `|t - 1| < ‖t x - y‖`. -/
theorem abs_sub_one_lt_norm_ofReal_mul_sub {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) : |t - 1| < ‖(t : ℂ) * x - y‖ := by
  refine abs_lt_of_sq_lt_sq ?_ (norm_nonneg _)
  have hx' : normSq x = 1 := by simp [normSq_eq_norm_sq, hx]
  have hy' : normSq y = 1 := by simp [normSq_eq_norm_sq, hy]
  simp only [Complex.sq_norm, normSq_sub, normSq_mul, normSq_ofReal, hx', hy', mul_assoc,
    re_ofReal_mul]
  nlinarith [re_mul_conj_lt_one hx.le hy.le hxy]

/-- For distinct points `x ≠ y` of the unit circle and real `t > 0`, `t x - y ≠ 0`. -/
theorem ofReal_mul_sub_ne_zero {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) {t : ℝ}
    (ht : 0 < t) : (t : ℂ) * x - y ≠ 0 :=
  norm_pos_iff.1 <| (abs_nonneg _).trans_lt (abs_sub_one_lt_norm_ofReal_mul_sub hx hy hxy ht)

/-- For points `x`, `y` of equal norm and real `t`, `‖x - t y‖ = ‖t x - y‖`. -/
theorem norm_sub_ofReal_mul_eq_norm_ofReal_mul_sub {x y : ℂ} (hxy : ‖x‖ = ‖y‖) (t : ℝ) :
    ‖x - (t : ℂ) * y‖ = ‖(t : ℂ) * x - y‖ := by
  have hxy' : normSq x = normSq y := by simp [normSq_eq_norm_sq, hxy]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [Complex.sq_norm, normSq_sub, normSq_ofReal, hxy', map_mul, conj_ofReal,
    mul_left_comm _ (t : ℂ), mul_assoc (t : ℂ), re_ofReal_mul]
  ring

/-- **Three-point inequality in the unit disc.** For `a`, `b`, `c` in the closed unit disc,
`1 - Re (a conj c) ≤ (√(1 - Re (a conj b)) + √(1 - Re (b conj c)))²`, with the square on the
right written out. -/
theorem one_sub_re_mul_conj_le {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    1 - (a * conj c).re ≤ (1 - (a * conj b).re) + (1 - (b * conj c).re) +
      2 * (√(1 - (a * conj b).re) * √(1 - (b * conj c).re)) := by
  have hsq {z : ℂ} (hz : ‖z‖ ≤ 1) : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← normSq_apply, ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg z) hz
  have ha' := hsq ha
  have hb' := hsq hb
  have hc' := hsq hc
  have hP := one_sub_re_mul_conj_nonneg_of_norm_le_one ha hb
  have hQ := one_sub_re_mul_conj_nonneg_of_norm_le_one hb hc
  -- In real coordinates, write `⟨u, v⟩` for the dot product, `P = 1 - ⟨a, b⟩`,
  -- `Q = 1 - ⟨b, c⟩`, `d = ⟨a - b, b - c⟩` and `t = 1 - |b|²`. Then
  -- `(1 - ⟨a, c⟩) - P - Q = d - t`, and for `d ≥ t` Cauchy–Schwarz gives
  -- `(d - t)² ≤ (|a - b|² + t) (|b - c|² + t) ≤ 4 P Q`.
  simp only [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add] at hP hQ ⊢
  generalize a.re = a₁, a.im = a₂, b.re = b₁, b.im = b₂, c.re = c₁, c.im = c₂
    at ha' hb' hc' hP hQ ⊢
  have hroot := mul_nonneg (Real.sqrt_nonneg (1 - (a₁ * b₁ + a₂ * b₂)))
    (Real.sqrt_nonneg (1 - (b₁ * c₁ + b₂ * c₂)))
  rcases le_or_gt ((a₁ - b₁) * (b₁ - c₁) + (a₂ - b₂) * (b₂ - c₂)) (1 - (b₁ * b₁ + b₂ * b₂))
    with hdt | hdt
  · linarith
  have ht : 0 ≤ 1 - (b₁ * b₁ + b₂ * b₂) := sub_nonneg.2 hb'
  have hCS : ((a₁ - b₁) * (b₁ - c₁) + (a₂ - b₂) * (b₂ - c₂)) ^ 2 ≤
      ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) * ((b₁ - c₁) ^ 2 + (b₂ - c₂) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
      ![a₁ - b₁, a₂ - b₂] ![b₁ - c₁, b₂ - c₂]
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have h₁ : ((a₁ - b₁) * (b₁ - c₁) + (a₂ - b₂) * (b₂ - c₂) - (1 - (b₁ * b₁ + b₂ * b₂))) ^ 2 ≤
      ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (1 - (b₁ * b₁ + b₂ * b₂))) *
        ((b₁ - c₁) ^ 2 + (b₂ - c₂) ^ 2 + (1 - (b₁ * b₁ + b₂ * b₂))) := by
    nlinarith [mul_nonneg (ht.trans hdt.le) ht, mul_nonneg ht (sq_nonneg (a₁ - b₁)),
      mul_nonneg ht (sq_nonneg (a₂ - b₂)), mul_nonneg ht (sq_nonneg (b₁ - c₁)),
      mul_nonneg ht (sq_nonneg (b₂ - c₂))]
  have h₂ : ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (1 - (b₁ * b₁ + b₂ * b₂))) *
      ((b₁ - c₁) ^ 2 + (b₂ - c₂) ^ 2 + (1 - (b₁ * b₁ + b₂ * b₂))) ≤
        (2 * (1 - (a₁ * b₁ + a₂ * b₂))) * (2 * (1 - (b₁ * c₁ + b₂ * c₂))) :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  have h₃ : ((a₁ - b₁) * (b₁ - c₁) + (a₂ - b₂) * (b₂ - c₂) - (1 - (b₁ * b₁ + b₂ * b₂))) ^ 2 ≤
      (2 * (√(1 - (a₁ * b₁ + a₂ * b₂)) * √(1 - (b₁ * c₁ + b₂ * c₂)))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ]
    linarith
  have h₄ := (abs_le_of_sq_le_sq' h₃ (by positivity)).2
  linarith

/-- For `a`, `b`, `c` in the closed unit disc,
`√(1 - Re (a conj c)) ≤ √(1 - Re (a conj b)) + √(1 - Re (b conj c))`. -/
theorem sqrt_one_sub_re_mul_conj_le {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    √(1 - (a * conj c).re) ≤ √(1 - (a * conj b).re) + √(1 - (b * conj c).re) := by
  rw [Real.sqrt_le_iff, add_sq,
    Real.sq_sqrt (one_sub_re_mul_conj_nonneg_of_norm_le_one ha hb),
    Real.sq_sqrt (one_sub_re_mul_conj_nonneg_of_norm_le_one hb hc)]
  exact ⟨by positivity, by linarith [one_sub_re_mul_conj_le ha hb hc]⟩

/-- For `z`, `w` in the closed unit disc, `√(1 - Re (z w)) ≤ √(1 - Re z) + √(1 - Re w)`. -/
theorem sqrt_one_sub_re_mul_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    √(1 - (z * w).re) ≤ √(1 - z.re) + √(1 - w.re) := by
  have h := sqrt_one_sub_re_mul_conj_le hz norm_one.le ((RCLike.norm_conj w).trans_le hw)
  simpa only [conj_conj, map_one, mul_one, one_mul] using h

/-- For a point `x` of the closed disc of radius `r` and a point `y` outside the open disc, the
conjugate `conj x` is within `3 ‖x - y‖` of the point `r² / y`, the inversion of `y` in the circle
of radius `r` followed by conjugation. -/
theorem norm_conj_sub_sq_div_le {r : ℝ} (x y : ℂ)
    (hx : ‖x‖ ≤ r) (hy : r ≤ ‖y‖) :
    ‖conj x - (r : ℂ)^2/y‖ ≤ 3*‖x - y‖ := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  rcases eq_or_ne y 0 with rfl | hyne
  · have hr0 : r = 0 := le_antisymm (by simpa using hy) hr
    have hx0 : x = 0 := norm_le_zero_iff.mp (hr0 ▸ hx)
    simp [hr0, hx0]
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hyne
  have heq : conj y - (r : ℂ)^2/y = (((‖y‖^2 - r^2 : ℝ) : ℂ))/y := by
    apply (eq_div_iff hyne).mpr
    rw [sub_mul, div_mul_cancel₀ _ hyne, conj_mul', ofReal_sub, ofReal_pow, ofReal_pow]
  have hgap : ‖y‖-r ≤ ‖x - y‖ := by
    have h := norm_le_norm_add_norm_sub x y
    linarith
  have htail : ‖conj y - (r : ℂ)^2/y‖ ≤ 2 * (‖y‖-r) := by
    rw [heq, norm_div, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith : 0 ≤ ‖y‖^2 - r^2)]
    apply (div_le_iff₀ hy0).mpr
    nlinarith
  calc
    _ ≤ ‖conj x - conj y‖ + ‖conj y - (r : ℂ)^2/y‖ := by
      simpa only [dist_eq_norm] using dist_triangle (conj x) (conj y) ((r : ℂ)^2/y)
    _ ≤ ‖x - y‖ + 2 * (‖y‖-r) := by
      rw [← map_sub, norm_conj]
      exact add_le_add le_rfl htail
    _ ≤ _ := by linarith

/-- Dividing by a natural number does not increase the norm, so the point `(a z + b) / M` has
norm at most `‖a‖ C + ‖b‖` when `‖z‖ ≤ C`. For `M = 0` the quotient is `0` by Lean's convention
`x / 0 = 0`. -/
theorem norm_mul_add_div_natCast_le (M : ℕ) (a b : ℂ) {z : ℂ} {C : ℝ} (hz : ‖z‖ ≤ C) :
    ‖(a * z + b) / M‖ ≤ ‖a‖ * C + ‖b‖ := by
  rw [norm_div, Complex.norm_natCast]
  exact (div_nat_le_self_of_nonneg (norm_nonneg _) M).trans
    (norm_add_le_of_le (norm_mul_le_of_le le_rfl hz) le_rfl)

/-- The natural numbers embedded in `ℂ` form a closed set, complementing Mathlib's
`Complex.isClosed_range_intCast`. -/
theorem isClosed_range_natCast : IsClosed (Set.range ((↑) : ℕ → ℂ)) := by
  have h : Set.range ((↑) : ℕ → ℂ) = Set.range ((↑) : ℤ → ℂ) ∩ {z : ℂ | 0 ≤ z.re} := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n, by simp⟩, by simp⟩
    · rintro ⟨⟨k, rfl⟩, hk⟩
      have hk' : 0 ≤ k := by simpa using hk
      lift k to ℕ using hk'
      exact ⟨k, by simp⟩
  rw [h]
  exact isClosed_range_intCast.inter (isClosed_le continuous_const continuous_re)

/-- Negating a complex number written as `x + y * I` reflects both real coordinates:
`-(x + y * I) = (-x : ℝ) + (-y : ℝ) * I`. -/
theorem neg_ofReal_add_mul_I (x y : ℝ) :
    -((x : ℂ) + (y : ℂ) * I) = ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
  rw [ofReal_neg, ofReal_neg, neg_add, neg_mul]

/-- The real coordinates `equivRealProdCLM` do not increase distances, so they map the disc of
radius `r` about `equivRealProdCLM.symm z₀` into the square `B_r(z₀)` of `ℝ × ℝ`. -/
theorem dist_equivRealProdCLM_le (y : ℂ) (z₀ : ℝ × ℝ) :
    dist (equivRealProdCLM y) z₀ ≤ dist y (equivRealProdCLM.symm z₀) := by
  conv_lhs => rw [← equivRealProdCLM.apply_symm_apply z₀]
  exact (lipschitz_equivRealProd.dist_le_mul y _).trans (by simp)

/-- A point of the closed disc of centre `c` and radius `ρ` has real part in
`[c.re - ρ, c.re + ρ]`. -/
theorem re_mem_Icc_of_norm_sub_le (w : ℂ) {c : ℂ} {ρ : ℝ} (h : ‖w - c‖ ≤ ρ) :
    w.re ∈ Set.Icc (c.re - ρ) (c.re + ρ) := by
  -- the real part is `1`-Lipschitz, so it maps `closedBall c ρ` into `closedBall c.re ρ`
  rw [← Real.closedBall_eq_Icc]
  simpa only [RCLike.re_to_complex, NNReal.coe_one, one_mul] using
    (RCLike.lipschitzWith_one_re (K := ℂ)).mapsTo_closedBall c ρ
      (by rwa [Metric.mem_closedBall, dist_eq])

/-- A point `w` with `normSq (w - c) ≤ ρ ^ 2`, for `0 ≤ ρ`, has real part in
`[c.re - ρ, c.re + ρ]`. -/
theorem re_mem_Icc_of_normSq_sub_le (w : ℂ) {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : normSq (w - c) ≤ ρ ^ 2) : w.re ∈ Set.Icc (c.re - ρ) (c.re + ρ) :=
  re_mem_Icc_of_norm_sub_le w <| by
    rw [norm_def, ← Real.sqrt_sq hρ]
    exact Real.sqrt_le_sqrt h

/-- The difference of the real parts of two complex numbers is at most their distance. -/
theorem re_sub_re_le_dist (z w : ℂ) : z.re - w.re ≤ dist z w := by
  rw [dist_eq, ← sub_re]
  exact re_le_norm _

/-- The square of the distance between two complex numbers is the sum of the squares of the
differences of their real and imaginary parts. -/
theorem sq_dist_eq_re_im (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- The equation of a circle in the complex plane, in real coordinates. -/
theorem mem_sphere_iff_re_im {c z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.sphere c r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = r ^ 2 := by
  rw [Metric.mem_sphere, ← sq_dist_eq_re_im, sq_eq_sq₀ dist_nonneg hr]

/-- The equation of a circle in the complex plane, in terms of `z` and its conjugate. -/
theorem mem_sphere_iff_mul_conj {c z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.sphere c r ↔ (z - c) * conj (z - c) = r ^ 2 := by
  rw [mem_sphere_iff_norm, mul_conj', ← sq_eq_sq₀ (norm_nonneg _) hr]
  norm_cast

/-- The points of the line through `a` and `b` in the complex plane are the points
`a + r * (b - a)` for real `r`. -/
theorem mem_affineSpan_pair_iff {a b z : ℂ} :
    z ∈ line[ℝ, a, b] ↔ ∃ r : ℝ, z = a + r * (b - a) := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add, real_smul, add_comm _ a, eq_comm]

/-- If the distance between two complex numbers is at most the difference of their real parts,
then they have the same imaginary part. -/
theorem im_eq_im_of_dist_le_re_sub_re {z w : ℂ} (h : dist z w ≤ z.re - w.re) : z.im = w.im := by
  rw [dist_eq, ← sub_re] at h
  rw [← sub_eq_zero, ← sub_im]
  simpa only [RCLike.im_to_complex] using
    RCLike.im_eq_zero_of_le (K := ℂ) (a := z - w) (by simpa only [RCLike.re_to_complex] using h)

/-- A closed disc `closedBall c R` with `θ + R < c.re` lies in the open half-plane
`{z | θ < z.re}`. -/
theorem closedBall_subset_setOfPred_lt_re {c : ℂ} {R θ : ℝ} (h : θ + R < c.re) :
    Metric.closedBall c R ⊆ {z | θ < z.re} := fun w hw ↦
  Set.mem_ofPred.2 <| by
    have : |w.re - c.re| ≤ R := by
      simpa only [RCLike.re_to_complex] using RCLike.abs_re_sub_le_of_mem_closedBall hw
    linarith [(abs_le.1 this).1]

/-- An open disc `ball c R` with `θ + R ≤ c.re` lies in the open half-plane `{z | θ < z.re}`. -/
theorem ball_subset_setOfPred_lt_re {c : ℂ} {R θ : ℝ} (h : θ + R ≤ c.re) :
    Metric.ball c R ⊆ {z | θ < z.re} := fun w hw ↦
  Set.mem_ofPred.2 <| by
    have : c.re - R < w.re := by
      simpa only [RCLike.re_to_complex] using (RCLike.re_mem_Ioo_of_mem_ball hw).1
    linarith

/-- Two complex numbers whose real parts have the same absolute value compare in norm as their
imaginary parts compare in absolute value. -/
theorem norm_le_norm_iff_abs_im_le_abs_im_of_abs_re_eq (z : ℂ) {w : ℂ} (h : |z.re| = |w.re|) :
    ‖z‖ ≤ ‖w‖ ↔ |z.im| ≤ |w.im| := by
  rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg w), ← sq_le_sq]
  -- `‖·‖ ^ 2 = re ^ 2 + im ^ 2`, and the squares of the real parts agree
  have hz := sq_norm_sub_sq_re z
  have hw := sq_norm_sub_sq_re w
  rw [← sq_abs z.re, h, sq_abs] at hz
  constructor <;> intro <;> linarith

/-- Shifting both terms of a quotient by a nonnegative real increases its norm by at most
one when the denominator is nonzero and lies in the closed right half-plane. -/
theorem norm_add_ofReal_div_add_ofReal_le (α : ℂ) {β : ℂ} (hβ : β ≠ 0)
    (hre : 0 ≤ β.re) {t : ℝ} (ht : 0 ≤ t) : ‖(α + t) / (β + t)‖ ≤ ‖α / β‖ + 1 := by
  have h₁ : ‖β‖ ≤ ‖β + t‖ := by
    apply norm_le_norm_of_im_eq_of_abs_re_le β (by simp)
    rw [add_re, ofReal_re, abs_of_nonneg hre]
    exact (le_add_of_nonneg_right ht).trans (le_abs_self _)
  have h₂ : t ≤ ‖β + t‖ := le_trans (by simpa using hre) (re_le_norm _)
  have h₀ : 0 < ‖β‖ := norm_pos_iff.2 hβ
  rw [norm_div, div_le_iff₀ (h₀.trans_le h₁)]
  calc ‖α + t‖ ≤ ‖α / β‖ * ‖β‖ + t := by
        rw [← norm_mul, div_mul_cancel₀ _ hβ]
        exact (norm_add_le _ _).trans_eq (by rw [norm_real, Real.norm_of_nonneg ht])
    _ ≤ (‖α / β‖ + 1) * ‖β + t‖ := by rw [add_one_mul]; gcongr

/-- For `z` in the closed upper half-plane, every point `z + s * I` (`s ≥ 0`) of the vertical ray
going upward from `z` is at least as far from the origin as `z`. -/
theorem norm_le_norm_add_ofReal_mul_I (z : ℂ) (hz : 0 ≤ z.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖z‖ ≤ ‖z + (s : ℂ) * I‖ := by
  have him : (z + (s : ℂ) * I).im = z.im + s := by simp
  exact (norm_le_norm_iff_abs_im_le_abs_im_of_abs_re_eq z (by simp)).2
    (abs_le_abs (by linarith) (by linarith))

/-- If `Re z > 0` and `w² = z² - 1`, then `|Re w| < Re z`. -/
theorem abs_re_lt_re_of_sq_eq {z w : ℂ} (hz : 0 < z.re) (hw : w ^ 2 = z ^ 2 - 1) :
    |w.re| < z.re := by
  have h₁ := congrArg re hw
  have h₂ := congrArg im hw
  simp only [sq, mul_re, mul_im, sub_re, sub_im, one_re, one_im] at h₁ h₂
  refine abs_lt_of_sq_lt_sq ?_ hz.le
  by_contra! h
  have hprod : z.re ^ 2 * (z.im ^ 2 + 1) ≤ w.re ^ 2 * w.im ^ 2 :=
    mul_le_mul h (by linarith) (by positivity) (sq_nonneg _)
  have heq : w.re ^ 2 * w.im ^ 2 = z.re ^ 2 * z.im ^ 2 := by
    rw [← mul_pow, ← mul_pow, show w.re * w.im = z.re * z.im by linarith]
  linarith [pow_pos hz 2]

/-- For a vertical shift `s * I` leading away from the real axis, `0 ≤ s * z.im`, the squared
distance of `z + s * I` from the origin is at least `s ^ 2 + ‖z‖ ^ 2`. -/
theorem sq_add_sq_norm_le_sq_norm_add_ofReal_mul_I (z : ℂ) {s : ℝ} (hs : 0 ≤ s * z.im) :
    s ^ 2 + ‖z‖ ^ 2 ≤ ‖z + (s : ℂ) * I‖ ^ 2 := by
  have hre : (z + (s : ℂ) * I).re = z.re := by simp
  have him : (z + (s : ℂ) * I).im = z.im + s := by simp
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, hre, him]
  linarith

/-- For `z` in the closed upper half-plane and every real `s`, the point `z + s * I` of the
vertical line through `z` is at distance at least `(‖z‖ + s) / 2` from the origin. -/
theorem norm_add_div_two_le_norm_add_ofReal_mul_I (z : ℂ) (hz : 0 ≤ z.im) (s : ℝ) :
    (‖z‖ + s) / 2 ≤ ‖z + (s : ℂ) * I‖ := by
  rcases le_total 0 s with hs | hs
  · -- `s` is at most the imaginary part `z.im + s` of `z + s * I`, hence at most its norm
    have h : s ≤ ‖z + (s : ℂ) * I‖ := le_trans (by simpa using hz) (im_le_norm _)
    linarith [norm_le_norm_add_ofReal_mul_I z hz hs]
  · -- for `s ≤ 0`, the triangle inequality gives `‖z‖ ≤ ‖z + s * I‖ - s`
    have h := norm_le_norm_add_norm_sub' z (z + (s : ℂ) * I)
    have hsI : ‖z - (z + (s : ℂ) * I)‖ = -s := by simp [abs_of_nonpos hs]
    linarith [norm_nonneg (z + (s : ℂ) * I)]

/-- For `z` in the closed right half-plane (`0 ≤ z.re`), `1 + z` has real part at least `1`. -/
theorem one_le_re_one_add {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ (1 + z).re := by
  simp [hz]

/-- For `z` in the closed right half-plane (`0 ≤ z.re`), `1 + z` has norm at least `1`. -/
theorem one_le_norm_one_add {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ :=
  (one_le_re_one_add hz).trans (re_le_norm _)

open Filter Asymptotics in
/-- In the closed right half-plane, a bound for `v ^ 2 - 1` is a bound for `v - 1`. -/
theorem isBigO_sub_one_of_isBigO_sq_sub_one {α F : Type*} [Norm F] {l : Filter α} {v : α → ℂ}
    {r : α → F} (hre : ∀ᶠ x in l, 0 ≤ (v x).re) (hv : (fun x ↦ v x ^ 2 - 1) =O[l] r) :
    (fun x ↦ v x - 1) =O[l] r := by
  refine (IsBigO.of_bound' (hre.mono fun x hx ↦ ?_)).trans hv
  rw [show v x ^ 2 - 1 = (v x - 1) * (1 + v x) by ring, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_one_add hx)

/-- On the closed half-plane `-η ≤ z.re`, `1 + z` has norm at least `1 - η`. -/
theorem one_sub_le_norm_one_add {η : ℝ} {z : ℂ} (hz : -η ≤ z.re) : 1 - η ≤ ‖1 + z‖ :=
  (by simp only [add_re, one_re]; linarith : 1 - η ≤ (1 + z).re).trans (re_le_norm _)

/-- A point at height `1 ≤ |Im s|` is at distance at least `1` from `1`. -/
theorem one_le_norm_sub_one {s : ℂ} (ht : 1 ≤ |s.im|) : 1 ≤ ‖s - 1‖ := by
  have h := abs_im_le_norm (s - 1)
  rw [sub_im, one_im, sub_zero] at h
  exact ht.trans h

/-- A point at height `1 ≤ |Im s|` is not `1`. -/
theorem ne_one_of_one_le_abs_im {s : ℂ} (ht : 1 ≤ |s.im|) : s ≠ 1 := by
  rintro rfl
  norm_num at ht

/-- At height `1 ≤ |Im s|`, `‖(s - 1)⁻¹‖ ≤ 1`. -/
theorem norm_inv_sub_one_le_one {s : ℂ} (ht : 1 ≤ |s.im|) : ‖(s - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (one_le_norm_sub_one ht)

/-- The distance from a real number to `1`, computed in `ℂ`, is `|x - 1|`. -/
theorem norm_ofReal_sub_one_eq_abs (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]

/-- For real `1 ≤ r`, the norm of `(r : ℂ) - 1` is `r - 1`. -/
theorem norm_ofReal_sub_one {r : ℝ} (h : 1 ≤ r) : ‖(r : ℂ) - 1‖ = r - 1 := by
  rw [norm_ofReal_sub_one_eq_abs, abs_of_nonneg (sub_nonneg.2 h)]

/-- For `0 ≤ c ≤ 2`, the real point `c` lies in the closed unit disc about `1`. -/
theorem norm_one_sub_ofReal_le_one {c : ℝ} (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) : ‖(1 : ℂ) - c‖ ≤ 1 := by
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- For a positive real step `η`, the complex number `1 - η μ` lies in the open unit disc exactly
when `η ‖μ‖ ^ 2 < 2 Re μ`, since `‖1 - η μ‖ ^ 2 = 1 - 2 η Re μ + η ^ 2 ‖μ‖ ^ 2`. -/
theorem norm_one_sub_ofReal_mul_lt_one_iff {η : ℝ} (hη : 0 < η) {μ : ℂ} :
    ‖1 - (η : ℂ) * μ‖ < 1 ↔ η * ‖μ‖ ^ 2 < 2 * μ.re := by
  have hsq : ‖1 - (η : ℂ) * μ‖ ^ 2 = 1 - 2 * η * μ.re + η ^ 2 * ‖μ‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im,
      one_im, mul_im]
    ring
  rw [← sq_lt_one_iff₀ (norm_nonneg _), hsq]
  constructor <;> intro h <;> nlinarith

/-- For `0 ≤ c ≤ 2`, every point is at most `1` farther from the real point `c` than from `1`. -/
theorem norm_sub_ofReal_le_norm_sub_one_add_one {c : ℝ} (hc₀ : 0 ≤ c) (hc₂ : c ≤ 2) (v : ℂ) :
    ‖v - c‖ ≤ ‖v - 1‖ + 1 := by
  have h := norm_add_le (v - 1) (1 - c)
  rw [sub_add_sub_cancel] at h
  linarith [norm_one_sub_ofReal_le_one hc₀ hc₂]

/-- A shift `s + μ` stays off the real axis when `|Im μ| < |Im s|`. -/
theorem add_im_ne_zero_of_abs_im_lt {s μ : ℂ} (h : |μ.im| < |s.im|) : (s + μ).im ≠ 0 :=
  fun h0 ↦ by
    rw [add_im, ← eq_neg_iff_add_eq_zero] at h0
    rw [h0, abs_neg] at h
    exact h.false

/-- A negation-invariant subset `S ⊆ ℂ` disjoint from the real axis decomposes as the disjoint
union of two copies of its upper-half-plane part `{ρ ∈ S | 0 < ρ.im}`, sending `Sum.inl ρ ↦ ρ`
and `Sum.inr ρ ↦ -ρ`. -/
noncomputable def upperHalfSumEquivOfNegInvariant {S : Set ℂ} (hneg : ∀ {ρ}, ρ ∈ S → -ρ ∈ S)
    (him : ∀ {ρ}, ρ ∈ S → ρ.im ≠ 0) :
    {ρ : ℂ | ρ ∈ S ∧ 0 < ρ.im} ⊕ {ρ : ℂ | ρ ∈ S ∧ 0 < ρ.im} ≃ S :=
  letI := Classical.propDecidable
  let P : Set S := {ρ : S | 0 < (ρ : ℂ).im}
  let ePos : {ρ : ℂ | ρ ∈ S ∧ 0 < ρ.im} ≃ P :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) (fun ρ : ℂ ↦ 0 < ρ.im)).symm
  let eNegS : S ≃ S :=
    Equiv.subtypeEquiv (Equiv.neg ℂ) fun _ ↦ ⟨fun h ↦ hneg h, fun h ↦ by simpa using hneg h⟩
  let eComp : P ≃ (Pᶜ : Set S) :=
    Equiv.subtypeEquiv eNegS fun ρ ↦ by
      have him_neg : ((eNegS ρ : S) : ℂ).im = -(ρ : ℂ).im := by
        simp [eNegS]
      simp only [P, Set.mem_compl_iff, Set.mem_ofPred_eq, him_neg, Left.neg_pos_iff, not_lt]
      exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h (Ne.symm (him ρ.property))⟩
  (Equiv.sumCongr ePos (ePos.trans eComp)).trans (Equiv.Set.sumCompl P)

/-- On the left summand, `Complex.upperHalfSumEquivOfNegInvariant` acts as the inclusion
into `ℂ`. -/
@[simp]
theorem coe_upperHalfSumEquivOfNegInvariant_inl {S : Set ℂ} (hneg : ∀ {ρ}, ρ ∈ S → -ρ ∈ S)
    (him : ∀ {ρ}, ρ ∈ S → ρ.im ≠ 0) (ρ : {ρ : ℂ | ρ ∈ S ∧ 0 < ρ.im}) :
    ((upperHalfSumEquivOfNegInvariant hneg him (Sum.inl ρ) : S) : ℂ) = ρ := by
  simp [upperHalfSumEquivOfNegInvariant, Equiv.subtypeSubtypeEquivSubtypeInter]

/-- On the right summand, `Complex.upperHalfSumEquivOfNegInvariant` acts as negation
into `ℂ`. -/
@[simp]
theorem coe_upperHalfSumEquivOfNegInvariant_inr {S : Set ℂ} (hneg : ∀ {ρ}, ρ ∈ S → -ρ ∈ S)
    (him : ∀ {ρ}, ρ ∈ S → ρ.im ≠ 0) (ρ : {ρ : ℂ | ρ ∈ S ∧ 0 < ρ.im}) :
    ((upperHalfSumEquivOfNegInvariant hneg him (Sum.inr ρ) : S) : ℂ) = -ρ := by
  simp [upperHalfSumEquivOfNegInvariant, Equiv.subtypeSubtypeEquivSubtypeInter]

/-- Any point `w` on the boundary of the square `[-ε, ε] × [-ε, ε]` satisfies
`ε ≤ ‖w‖ ≤ 2 * ε`. -/
theorem norm_bounds_of_abs_re_le_of_abs_im_le (w : ℂ) (ε : ℝ) (hre : |w.re| ≤ ε)
    (him : |w.im| ≤ ε) (hside : |w.re| = ε ∨ |w.im| = ε) :
    ε ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ε := by
  refine ⟨?_, (norm_le_abs_re_add_abs_im w).trans (by linarith)⟩
  rcases hside with h | h
  · exact h ▸ abs_re_le_norm w
  · exact h ▸ abs_im_le_norm w

/-- There is no ring homomorphism from `ℂ` to a semireal semiring `R` (one in which `1 + s ≠ 0`
for every sum of squares `s`), such as `ℝ` or any linearly ordered ring: it would send
`1 + I * I = 0` to `1 + f I * f I = 0`. -/
instance instIsEmptyRingHom {R : Type*} [NonAssocSemiring R] [IsSemireal R] :
    IsEmpty (ℂ →+* R) :=
  ⟨fun f => IsSumSq.one_add_ne_zero (IsSumSq.mul_self (f I)) <| by
    rw [← map_one f, ← map_mul, ← map_add, I_mul_I, add_neg_cancel, map_zero]⟩

/-- An `n`-th root `z`, `n ≠ 0`, of a complex number `w` with `w * conj w = 1` lies on the unit
circle, so its conjugate is its inverse. -/
theorem conj_eq_inv_of_pow_eq {z w : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = w)
    (hw : w * conj w = 1) : conj z = z⁻¹ := by
  have hw' : ‖w‖ = 1 := TauCeti.RCLike.mul_conj_eq_one_iff.1 hw
  have hz' : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn).mp (by rw [← norm_pow, hz, hw'])
  exact (inv_eq_conj hz').symm

/-- The squared Hermitian norm `|b| ^ 2 + |d| ^ 2` of a vector `(b, d)` of `ℂ²`, as a complex
number, is `b conj b + d conj d`. -/
theorem ofReal_sq_norm_add_sq_norm (b d : ℂ) :
    ((‖b‖ ^ 2 + ‖d‖ ^ 2 : ℝ) : ℂ) = b * conj b + d * conj d := by
  rw [ofReal_add, ofReal_pow, ofReal_pow, mul_conj', mul_conj']

/-- Around any `w₀ : ℂ` whose real part avoids a closed set `s : Set ℝ`, there is an open disc
`Metric.ball w₀ δ` (`0 < δ`) on which `w.re ∉ s` and every `y ∈ s` lies on the same side of
`w.re` as of `w₀.re` (`y < w₀.re ↔ y < w.re`). -/
theorem exists_ball_re_notMem_and_lt_iff (w₀ : ℂ) {s : Set ℝ} (hs : IsClosed s)
    (hw₀ : w₀.re ∉ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball w₀ δ,
      w.re ∉ s ∧ ∀ y ∈ s, y < w₀.re ↔ y < w.re := by
  obtain ⟨a, b, ⟨ha, hb⟩, h⟩ := hs.exists_Ioo_disjoint_and_lt_iff hw₀
  refine ⟨min (w₀.re - a) (b - w₀.re), lt_min (sub_pos.2 ha) (sub_pos.2 hb), fun w hw => ?_⟩
  have hre : |w.re - w₀.re| < min (w₀.re - a) (b - w₀.re) :=
    (abs_re_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.1 hw)
  exact h w.re ⟨by linarith [(abs_lt.1 hre).1, min_le_left (w₀.re - a) (b - w₀.re)],
    by linarith [(abs_lt.1 hre).2, min_le_right (w₀.re - a) (b - w₀.re)]⟩

/-- Around any `w₀ : ℂ` with `∀ k : ℕ, w₀.re + σ ≠ -k`, there is an open disc `Metric.ball w₀ δ`
(`0 < δ`) on which `∀ k : ℕ, w.re + σ ≠ -k` and every `-w - k` lies on the same side of the
vertical line `Re s = σ` as `-w₀ - k` (`(-w₀ - k).re < σ ↔ (-w - k).re < σ`). -/
theorem exists_ball_re_add_ne_neg_natCast_and_lt_iff (w₀ : ℂ) {σ : ℝ}
    (hw₀ : ∀ k : ℕ, w₀.re + σ ≠ -k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball w₀ δ,
      (∀ k : ℕ, w.re + σ ≠ -k) ∧
        ∀ k : ℕ, (-w₀ - k).re < σ ↔ (-w - k).re < σ := by
  have hcl : IsClosed ((fun x : ℝ => -(x + σ)) ⁻¹' Set.range ((↑) : ℕ → ℝ)) :=
    Nat.isClosedEmbedding_coe_real.isClosed_range.preimage
      (continuous_neg.comp (continuous_id.add continuous_const))
  obtain ⟨δ, hδ, hav⟩ := exists_ball_re_notMem_and_lt_iff w₀ hcl
    (by rintro ⟨k, hk⟩; exact hw₀ k (by linarith))
  refine ⟨δ, hδ, fun w hw => ⟨fun k hk => (hav w hw).1 ⟨k, by linarith⟩, fun k => ?_⟩⟩
  have h := (hav w hw).2 (-(k : ℝ) - σ) ⟨k, by ring⟩
  simp only [sub_re, neg_re, natCast_re]
  exact ⟨fun _ => by linarith [h.1 (by linarith)], fun _ => by linarith [h.2 (by linarith)]⟩

/-- For `t ∈ [0, 1]`, `‖t y‖ ≤ ‖y‖`. -/
theorem norm_ofReal_mul_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℂ) :
    ‖(t : ℂ) * y‖ ≤ ‖y‖ := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg y) ht.2

/-- For real `x` and `‖y‖ < x`, the segment from `x` to `x + y` lies in the open right half
plane: `0 < Re (x + t y)` for `t ∈ [0, 1]`. -/
theorem re_ofReal_add_mul_pos {x : ℝ} {y : ℂ} (hy : ‖y‖ < x) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < ((x : ℂ) + t * y).re := by
  rw [add_re, ofReal_re]
  linarith [(abs_le.mp (abs_re_le_norm ((t : ℂ) * y))).1, norm_ofReal_mul_le ht y]

/-- For real `x` and `‖y‖ < x`, the segment from `x` to `x + y` lies in the slit plane:
`x + t y ∈ slitPlane` for `t ∈ [0, 1]`. -/
theorem ofReal_add_mul_mem_slitPlane {x : ℝ} {y : ℂ} (hy : ‖y‖ < x) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (x : ℂ) + t * y ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (re_ofReal_add_mul_pos hy ht))

end Complex

/-- A linear isometry from the plane maps `i` to a unit vector. -/
theorem LinearIsometry.norm_map_I {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (ι : ℂ →ₗᵢ[ℝ] E) : ‖ι Complex.I‖ = 1 :=
  (ι.norm_map _).trans Complex.norm_I

/-- The inversion `z ↦ -1 / z` maps the point `i t` of the imaginary axis to `i / t`. It holds
for every real `t`, both sides being `0` for `t = 0`. -/
theorem Real.neg_one_div_I_mul (t : ℝ) :
    -1 / (Complex.I * (t : ℂ)) = Complex.I * ↑t⁻¹ := by
  simp [div_eq_mul_inv, mul_comm]
