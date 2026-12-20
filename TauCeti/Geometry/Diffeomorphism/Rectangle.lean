/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Prod
public import TauCeti.Geometry.Diffeomorphism.Topology
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Icc.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Instances.Icc.Curve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Separation
import TauCeti.Geometry.Manifold.Riemannian.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Diffeomorphisms of a rectangle preserving the horizontal segments

Let `R = [a, b] × [c, d]`, `a < b`, `c < d`, be a closed rectangle, a manifold with corners. This
file shows that the `C^n` diffeomorphisms of `R`, `n ≠ 0`, which are the identity on a
neighbourhood of the boundary of `R` and map every horizontal segment `[a, b] × {y}` to itself
form a contractible space for the weak Whitney topology
(`TauCeti.contractibleSpace_horizontalRectangleDiff`).

Such a diffeomorphism has the form `f (x, y) = (f₁ (x, y), y)`. The contraction moves only the
first coordinate, along the straight line to the identity: at time `t ∈ [0, 1]` the diffeomorphism
`f` is moved to

`(x, y) ↦ ((1 - t) f₁ (x, y) + t x, y)`

(`TauCeti.straightenRectangle`). This is the parametric form of the straight-line contraction of
the diffeomorphisms of an interval (`TauCeti.straightenIcc`), with the height `y` as parameter.
The contraction is smooth in the time parameter and the point jointly
(`TauCeti.contMDiff_straightenRectangle`), it fixes the identity at all times, and it is continuous
in the diffeomorphism (`TauCeti.continuous_straightenRectangle`).

In Smale's proof that the diffeomorphisms of the square equal to the identity near the boundary
form a contractible space, these diffeomorphisms are the fibre over the horizontal field `∂_x` of
the map `f ↦ f_* ∂_x / |f_* ∂_x|` to the unit vector fields equal to `∂_x` near the boundary. This
file proves that description, in two halves. First, horizontality: a diffeomorphism equal to the
identity near the boundary preserves every horizontal segment exactly when its pushforward of `∂_x`
is horizontal, that is, when its differential sends each horizontal tangent vector `(v, 0)` to a
vector with vanishing second component
(`TauCeti.mem_horizontalRectangleDiff_iff_snd_mfderiv_apply_eq_zero`): along each segment its
second coordinate then has zero differential, and it is the identity on the left side. Second,
positivity: such a diffeomorphism is strictly increasing on each segment
(`TauCeti.strictMono_fst_apply_of_mem_horizontalRectangleDiff`), since it is injective and fixes
both endpoints. So its differential sends the horizontal unit vector `(1, 0)` to a positive multiple
`(r • 1, 0)` of the horizontal unit vector
(`TauCeti.exists_pos_mfderiv_apply_one_zero_eq_of_mem_horizontalRectangleDiff`): the derivative of
an increasing function is nonnegative, and it is nonzero since the differential is invertible.
Together, a diffeomorphism equal to the identity near the boundary preserves the horizontal
segments exactly when it pushes `∂_x` forward to a positive multiple of `∂_x`
(`TauCeti.mem_horizontalRectangleDiff_iff_exists_pos_mfderiv_apply_one_zero_eq`), so these
diffeomorphisms are the fibre over `∂_x` of `f ↦ f_* ∂_x / |f_* ∂_x|`. That map itself and its
homotopy lifting property are not formalized here.

The intermediate maps are diffeomorphisms by the following argument. Write `δ (x, y)` for the
horizontal displacement `f₁ (x, y) - x`, extended to the plane through the nearest point
projection onto `R`. It vanishes off the open rectangle, and near every such point, since `f` is
the identity near the boundary, so it is a `C^n` function on `ℝ²`. On each horizontal line the map
`x ↦ x + δ (x, y)` is inverted by the corresponding map of `f⁻¹`, so its derivative never vanishes,
and it is `1` far out; hence `1 + ∂ₓ δ > 0` everywhere. So for `t ∈ [0, 1]` each line map
`x ↦ x + (1 - t) δ (x, y)` is a strictly increasing bijection of `ℝ` mapping `[a, b]` onto
itself, and by the parametric inverse function theorem
(`ContDiffOn.parametric_invFun_of_injective_fderiv`) its inverse depends `C^n` on the height and
the point jointly.

## Main definitions

* `TauCeti.horizontalRectangleDiff a b c d n`: the `C^n` diffeomorphisms of `[a, b] × [c, d]` equal
  to the identity near the boundary and preserving the second coordinate.
* `TauCeti.straightenRectangle`: the straight-line contraction
  `(x, y) ↦ ((1 - t) f₁ (x, y) + t x, y)`.
* `TauCeti.straighteningHomotopyRectangle`: the contraction as a homotopy from the identity to the
  constant map at the identity, fixing the identity.

## Main results

* `TauCeti.continuous_straightenRectangle`: the contraction is jointly continuous.
* `TauCeti.contMDiff_straightenRectangle`: the contraction is jointly `C^n` in the time and the
  point.
* `TauCeti.contractibleSpace_horizontalRectangleDiff`: the diffeomorphisms of `[a, b] × [c, d]`
  equal to the identity near the boundary and preserving the second coordinate form a contractible
  space.
* `TauCeti.mem_horizontalRectangleDiff_iff_snd_mfderiv_apply_eq_zero`: a diffeomorphism equal to
  the identity near the boundary preserves the second coordinate exactly when its pushforward of
  `∂_x` is horizontal.
* `TauCeti.strictMono_fst_apply_of_mem_horizontalRectangleDiff`: a diffeomorphism preserving the
  horizontal segments is strictly increasing on each of them.
* `TauCeti.exists_pos_mfderiv_apply_one_zero_eq_of_mem_horizontalRectangleDiff`,
  `TauCeti.mem_horizontalRectangleDiff_iff_exists_pos_mfderiv_apply_one_zero_eq`: a diffeomorphism
  equal to the identity near the boundary preserves the horizontal segments exactly when its
  pushforward of `∂_x` is a positive multiple of `∂_x`.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626,
  Theorem B and its proof.
-/

public section

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {a b c d : ℝ} [Fact (a < b)] [Fact (c < d)] {n : ℕ∞ω}

variable (a b c d n) in
/-- The `C^n` diffeomorphisms of the rectangle `[a, b] × [c, d]` that are the identity on a
neighbourhood of its boundary and preserve the second coordinate, so map every horizontal segment
`[a, b] × {y}` to itself. -/
abbrev horizontalRectangleDiff : Subgroup
    ((Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)) :=
  Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)) ⊓
    Diffeomorph.sndPreservingSubgroup

/-! ### The horizontal displacement, extended to the plane -/

/-- The nearest point projection of the plane onto the rectangle `[a, b] × [c, d]`. -/
private def projRect (z : ℝ × ℝ) : Icc a b × Icc c d :=
  (projIcc a b (Fact.out : a < b).le z.1, projIcc c d (Fact.out : c < d).le z.2)

/-- The inclusion of the rectangle `[a, b] × [c, d]` into the plane. -/
private def toPlane (p : Icc a b × Icc c d) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

private theorem projRect_toPlane (p : Icc a b × Icc c d) : projRect (toPlane p) = p :=
  Prod.ext (projIcc_val (Fact.out : a < b).le _) (projIcc_val (Fact.out : c < d).le _)

private theorem toPlane_projRect {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc c d) :
    toPlane (projRect (a := a) (b := b) (c := c) (d := d) z) = z :=
  Prod.ext (congrArg Subtype.val (projIcc_of_mem (Fact.out : a < b).le hz.1))
    (congrArg Subtype.val (projIcc_of_mem (Fact.out : c < d).le hz.2))

private theorem continuous_projRect :
    Continuous (projRect (a := a) (b := b) (c := c) (d := d)) :=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

private theorem contMDiffOn_projRect :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) n (projRect (a := a) (b := b) (c := c) (d := d))
      (Icc a b ×ˢ Icc c d) :=
  (contMDiffOn_projIcc.comp (contDiff_fst.contMDiff.contMDiffOn)
      fun (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc c d) ↦ hz.1).prodMk
    (contMDiffOn_projIcc.comp (contDiff_snd.contMDiff.contMDiffOn)
      fun (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc c d) ↦ hz.2)

/-- A point of the plane off the open rectangle projects to the boundary of the rectangle. -/
private theorem projRect_mem_boundary {z : ℝ × ℝ} (hz : z ∉ Ioo a b ×ˢ Ioo c d) :
    projRect z ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d) := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc, boundary_Icc]
  -- `boundary_prod` is stated with `Set.prod`; `×ˢ` unfolds to it definitionally, and this
  -- restatement lets `mem_prod` and `simp` apply.
  change projRect z ∈ univ ×ˢ _ ∪ _ ×ˢ univ
  simp only [mem_prod, mem_Ioo, not_and_or, not_lt] at hz
  rcases hz with (h | h) | h | h <;>
    simp [projRect, projIcc_of_le_left, projIcc_of_right_le, h, Subtype.ext_iff]

/-- The horizontal displacement `(x, y) ↦ f₁ (x, y) - x` of a self-map `f` of the rectangle,
extended to the plane through the nearest point projection. -/
private def hDisp (f : Icc a b × Icc c d → Icc a b × Icc c d) (z : ℝ × ℝ) : ℝ :=
  ((f (projRect z)).1 : ℝ) - (projRect (a := a) (b := b) (c := c) (d := d) z).1

private theorem hDisp_toPlane (f : Icc a b × Icc c d → Icc a b × Icc c d)
    (p : Icc a b × Icc c d) : hDisp f (toPlane p) = ((f p).1 : ℝ) - p.1 := by
  rw [hDisp, projRect_toPlane]

section Displacement

variable {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}

/-- The displacement of a diffeomorphism equal to the identity near the boundary vanishes near
every point off the open rectangle. -/
private theorem hDisp_eventuallyEq_zero
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    {z : ℝ × ℝ} (hz : z ∉ Ioo a b ×ˢ Ioo c d) : hDisp f =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have h := (Diffeomorph.mem_nhdsFixingSubgroup_iff.mp hf).filter_mono
    (nhds_le_nhdsSet (projRect_mem_boundary hz))
  filter_upwards [(continuous_projRect.tendsto z).eventually h] with w hw
  rw [hDisp, hw, sub_self]

private theorem hDisp_eq_zero
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    {z : ℝ × ℝ} (hz : z ∉ Ioo a b ×ˢ Ioo c d) : hDisp f z = 0 :=
  (hDisp_eventuallyEq_zero hf hz).eq_of_nhds

/-- The displacement of a diffeomorphism equal to the identity near the boundary is a `C^n`
function on the plane. -/
private theorem contDiff_hDisp
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) :
    ContDiff ℝ n (hDisp f) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ Ioo a b ×ˢ Ioo c d
  · -- On the closed rectangle the displacement is a smooth map read through the projection.
    have hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) n
        fun p : Icc a b × Icc c d ↦ ((f p).1 : ℝ) - p.1 :=
      (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp f.contMDiff)).sub
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
    have hon : ContDiffOn ℝ n (hDisp f) (Icc a b ×ˢ Icc c d) :=
      contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn contMDiffOn_projRect)
    exact hon.contDiffAt (prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) (Icc_mem_nhds hz.2.1 hz.2.2))
  · exact contDiffAt_const.congr_of_eventuallyEq (hDisp_eventuallyEq_zero hf hz)

/-- On each horizontal line, `x ↦ x + δ (x, y)` for the displacement `δ` of `f⁻¹` inverts the
corresponding map for `f`. -/
private theorem add_hDisp_inv (hf : f ∈ horizontalRectangleDiff a b c d n) (z : ℝ × ℝ) :
    z.1 + hDisp f z + hDisp ⇑f⁻¹ (z.1 + hDisp f z, z.2) = z.1 := by
  by_cases hz : z ∈ Icc a b ×ˢ Icc c d
  · obtain ⟨p, rfl⟩ : ∃ p, toPlane p = z := ⟨projRect z, toPlane_projRect hz⟩
    have hfp : ((toPlane p).1 + hDisp f (toPlane p), (toPlane p).2) = toPlane (f p) := by
      rw [hDisp_toPlane]
      exact Prod.ext (by simp only [toPlane]; ring)
        (by simp only [toPlane, Diffeomorph.mem_sndPreservingSubgroup_iff.mp hf.2 p])
    rw [hfp, hDisp_toPlane, hDisp_toPlane, Diffeomorph.inv_apply, Diffeomorph.symm_apply_apply]
    simp only [toPlane]
    ring
  · have hz' : z ∉ Ioo a b ×ˢ Ioo c d := fun h ↦ hz ⟨Ioo_subset_Icc_self h.1,
      Ioo_subset_Icc_self h.2⟩
    rw [hDisp_eq_zero hf.1 hz', add_zero, hDisp_eq_zero (inv_mem hf).1 hz', add_zero]

private theorem contDiff_hDisp_line
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    (y : ℝ) : ContDiff ℝ n fun x ↦ hDisp f (x, y) :=
  (contDiff_hDisp hf).comp (contDiff_id.prodMk contDiff_const)

/-- On each horizontal line, `x ↦ x + δ (x, y)` has positive derivative: it is inverted by the
corresponding map of `f⁻¹`, and its derivative is `1` to the left of the rectangle. -/
private theorem one_add_deriv_hDisp_pos (hn : n ≠ 0) (hf : f ∈ horizontalRectangleDiff a b c d n)
    (x y : ℝ) : 0 < 1 + deriv (fun x ↦ hDisp f (x, y)) x := by
  -- To the left of the rectangle the displacement vanishes, so the slope is `1` there.
  have hzero : (fun x ↦ hDisp f (x, y)) =ᶠ[𝓝 (a - 1)] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds (sub_one_lt a)] with u hu
    exact hDisp_eq_zero hf.1 fun h ↦ lt_asymm hu h.1.1
  exact LeftInverse.one_add_deriv_pos (d' := fun u ↦ hDisp ⇑f⁻¹ (u, y))
    (fun u ↦ add_hDisp_inv hf (u, y)) ((contDiff_hDisp_line hf.1 y).differentiable hn)
    ((contDiff_hDisp_line (inv_mem hf).1 y).differentiable hn) (x₀ := a - 1)
    (by rw [hzero.deriv_eq, deriv_const, add_zero]; exact one_pos) x

private theorem one_add_mul_deriv_hDisp_pos (hn : n ≠ 0)
    (hf : f ∈ horizontalRectangleDiff a b c d n) (t : unitInterval) (x y : ℝ) :
    0 < 1 + (1 - (t : ℝ)) * deriv (fun x ↦ hDisp f (x, y)) x := by
  have h := one_add_deriv_hDisp_pos hn hf x y
  rcases t.property.2.lt_or_eq with ht | ht
  · nlinarith [mul_pos (sub_pos.mpr ht) h, t.property.1]
  · rw [ht, sub_self, zero_mul, add_zero]
    exact zero_lt_one

/-! ### The straightening of each horizontal line -/

/-- The map `x ↦ x + (1 - t) δ (x, y)` on the horizontal line at height `y`, for the displacement
`δ` of `f`, as a function of `(y, x)`. -/
private def straightenLine (f : Icc a b × Icc c d → Icc a b × Icc c d) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 + (1 - t) * hDisp f (q.2, q.1)

private theorem contDiff_straightenLine
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    (t : ℝ) : ContDiff ℝ n (straightenLine f t) :=
  contDiff_snd.add
    (contDiff_const.mul ((contDiff_hDisp hf).comp (contDiff_snd.prodMk contDiff_fst)))

private theorem straightenLine_of_notMem
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    (t : ℝ) {y x : ℝ} (hx : x ∉ Ioo a b) : straightenLine f t (y, x) = x := by
  rw [straightenLine, hDisp_eq_zero hf fun h ↦ hx h.1, mul_zero, add_zero]

private theorem hasDerivAt_straightenLine (hn : n ≠ 0)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    (t y x : ℝ) : HasDerivAt (fun x ↦ straightenLine f t (y, x))
      (1 + (1 - t) * deriv (fun x ↦ hDisp f (x, y)) x) x :=
  (hasDerivAt_id x).add ((((contDiff_hDisp_line hf y).differentiable hn x).hasDerivAt).const_mul _)

/-- Each line map is a bijection of `ℝ`: it is strictly increasing, and equal to the identity
outside `[a, b]`. -/
private theorem bijective_straightenLine (hn : n ≠ 0) (hf : f ∈ horizontalRectangleDiff a b c d n)
    (t : unitInterval) (y : ℝ) : Bijective fun x ↦ straightenLine f t (y, x) := by
  refine ⟨(strictMono_of_deriv_pos fun x ↦ (hasDerivAt_straightenLine hn hf.1 t y x).deriv ▸
    one_add_mul_deriv_hDisp_pos hn hf t x y).injective, ?_⟩
  have hcont : Continuous fun x ↦ straightenLine f t (y, x) :=
    (contDiff_straightenLine (n := n) hf.1 t).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact hcont.surjective
    (tendsto_id.congr' ((eventually_gt_atTop b).mono fun x hx ↦
      (straightenLine_of_notMem hf.1 t fun h ↦ lt_asymm hx h.2).symm))
    (tendsto_id.congr' ((eventually_lt_atBot a).mono fun x hx ↦
      (straightenLine_of_notMem hf.1 t fun h ↦ lt_asymm hx h.1).symm))

/-- The inverses of the line maps depend `C^n` on the height and the point jointly, by the
parametric inverse function theorem. -/
private theorem contDiff_invFun_straightenLine (hn : n ≠ 0)
    (hf : f ∈ horizontalRectangleDiff a b c d n) (t : unitInterval) :
    ContDiff ℝ n fun q : ℝ × ℝ ↦ invFun (fun x ↦ straightenLine f t (q.1, x)) q.2 := by
  have h := (contDiff_straightenLine (n := n) hf.1 t).contDiffOn
    |>.parametric_invFun_of_injective_fderiv isOpen_univ (ENat.one_le_iff_ne_zero_withTop.mpr hn)
    (fun y _ ↦ bijective_straightenLine hn hf t y) (fun y _ x v w hvw ↦ ?_) rfl
  · rwa [univ_prod_univ, contDiffOn_univ] at h
  · -- The derivative of a line map is multiplication by its positive slope.
    have hmul (u : ℝ) : fderiv ℝ (fun x ↦ straightenLine f t (y, x)) x u =
        u * (1 + (1 - (t : ℝ)) * deriv (fun x ↦ hDisp f (x, y)) x) := by
      conv_lhs => rw [← mul_one u, ← smul_eq_mul, map_smul]
      rw [fderiv_apply_one_eq_deriv, (hasDerivAt_straightenLine hn hf.1 t y x).deriv, smul_eq_mul]
    rw [hmul, hmul] at hvw
    exact mul_right_cancel₀ (one_add_mul_deriv_hDisp_pos hn hf t x y).ne' hvw

/-- The inverse of a line map sends `[a, b]` into itself: a point outside `[a, b]` is fixed by the
line map. -/
private theorem invFun_straightenLine_mem (hn : n ≠ 0)
    (hf : f ∈ horizontalRectangleDiff a b c d n) (t : unitInterval) (y : ℝ) {x : ℝ}
    (hx : x ∈ Icc a b) : invFun (fun x ↦ straightenLine f t (y, x)) x ∈ Icc a b := by
  have h := rightInverse_invFun (bijective_straightenLine hn hf t y).2 x
  by_contra hmem
  rw [straightenLine_of_notMem hf.1 t fun h ↦ hmem (Ioo_subset_Icc_self h)] at h
  exact hmem (by rw [h]; exact hx)

/-! ### The straightening of the rectangle -/

/-- On the rectangle, the line map is the convex combination of `f` and the identity in the first
coordinate. -/
private theorem coe_convexComb_eq_straightenLine (t : unitInterval) (p : Icc a b × Icc c d) :
    (Icc.convexComb (f p).1 p.1 t : ℝ) = straightenLine f t ((p.2 : ℝ), (p.1 : ℝ)) := by
  have h := hDisp_toPlane f p
  simp only [toPlane] at h
  rw [Icc.coe_convexComb, straightenLine, h]
  ring

/-- For `t ∈ [0, 1]`, the map `(x, y) ↦ ((1 - t) f₁ (x, y) + t x, y)` of a diffeomorphism `f` of
the rectangle equal to the identity near the boundary and preserving the second coordinate is a
diffeomorphism. Its inverse inverts the line maps. -/
private theorem exists_diffeomorph_convexComb (hn : n ≠ 0)
    (hf : f ∈ horizontalRectangleDiff a b c d n) (t : unitInterval) :
    ∃ g : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d),
      ∀ p, g p = (Icc.convexComb (f p).1 p.1 t, p.2) := by
  set ψ := fun q : ℝ × ℝ ↦ invFun (fun x ↦ straightenLine f t (q.1, x)) q.2
  have hψmem (p : Icc a b × Icc c d) : ψ ((p.2 : ℝ), (p.1 : ℝ)) ∈ Icc a b :=
    invFun_straightenLine_mem hn hf t _ p.1.property
  set F : Icc a b × Icc c d → Icc a b × Icc c d := fun p ↦ (Icc.convexComb (f p).1 p.1 t, p.2)
  set G : Icc a b × Icc c d → Icc a b × Icc c d := fun p ↦
    (projIcc a b (Fact.out : a < b).le (ψ ((p.2 : ℝ), (p.1 : ℝ))), p.2)
  have hG (p : Icc a b × Icc c d) : ((G p).1 : ℝ) = ψ ((p.2 : ℝ), (p.1 : ℝ)) :=
    congrArg Subtype.val (projIcc_of_mem (Fact.out : a < b).le (hψmem p))
  refine ⟨{ toFun := F
            invFun := G
            left_inv := fun p ↦ Prod.ext (Subtype.ext ?_) rfl
            right_inv := fun p ↦ Prod.ext (Subtype.ext ?_) rfl
            contMDiff_toFun := (ContMDiff.convexComb (contMDiff_fst.comp f.contMDiff)
              contMDiff_fst contMDiff_const).prodMk contMDiff_snd
            contMDiff_invFun := ?_ }, fun _ ↦ rfl⟩
  · rw [hG, coe_convexComb_eq_straightenLine]
    exact leftInverse_invFun (bijective_straightenLine hn hf t _).1 _
  · rw [coe_convexComb_eq_straightenLine, hG]
    exact rightInverse_invFun (bijective_straightenLine hn hf t _).2 _
  · refine ContMDiff.prodMk (contMDiffOn_projIcc.comp_contMDiff ?_ hψmem) contMDiff_snd
    exact (contDiff_invFun_straightenLine hn hf t).contMDiff.comp
      ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk_space
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst))

end Displacement

/-! ### The straight-line contraction -/

/-- **The straight-line contraction of the diffeomorphisms of a rectangle preserving the horizontal
segments.** For `n ≠ 0`, a `C^n` diffeomorphism `f` of `[a, b] × [c, d]` equal to the identity
near the boundary and preserving the second coordinate, and a time `t ∈ [0, 1]`, give the
diffeomorphism `(x, y) ↦ ((1 - t) f₁ (x, y) + t x, y)` (`TauCeti.straightenRectangle_apply`), again
of this kind. It is `f` at time `0` and the identity at time `1`. -/
def straightenRectangle (hn : n ≠ 0) (f : horizontalRectangleDiff a b c d n) (t : unitInterval) :
    horizontalRectangleDiff a b c d n :=
  ⟨(exists_diffeomorph_convexComb hn f.property t).choose, by
    have h := (exists_diffeomorph_convexComb hn f.property t).choose_spec
    refine Subgroup.mem_inf.mpr ⟨Diffeomorph.mem_nhdsFixingSubgroup_iff.mpr ?_,
      Diffeomorph.mem_sndPreservingSubgroup_iff.mpr fun p ↦ by rw [h]⟩
    filter_upwards [Diffeomorph.mem_nhdsFixingSubgroup_iff.mp f.property.1] with p hp
    rw [h, hp, Icc.convexComb_eq]⟩

/-- The straight-line contraction at time `t` is `(x, y) ↦ ((1 - t) f₁ (x, y) + t x, y)`. -/
@[simp]
theorem straightenRectangle_apply (hn : n ≠ 0) (f : horizontalRectangleDiff a b c d n)
    (t : unitInterval) (p : Icc a b × Icc c d) :
    (straightenRectangle hn f t : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
      (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)) p =
      (Icc.convexComb ((f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
        (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)) p).1 p.1 t, p.2) :=
  (exists_diffeomorph_convexComb hn f.property t).choose_spec p

/-- At time `0` the straight-line contraction is the diffeomorphism itself. -/
@[simp]
theorem straightenRectangle_zero (hn : n ≠ 0) (f : horizontalRectangleDiff a b c d n) :
    straightenRectangle hn f 0 = f :=
  Subtype.ext (Diffeomorph.ext fun p ↦ by
    rw [straightenRectangle_apply, Icc.convexComb_zero]
    exact Prod.ext rfl (Diffeomorph.mem_sndPreservingSubgroup_iff.mp f.property.2 p).symm)

/-- At time `1` the straight-line contraction is the identity. -/
@[simp]
theorem straightenRectangle_one (hn : n ≠ 0) (f : horizontalRectangleDiff a b c d n) :
    straightenRectangle hn f 1 = 1 :=
  Subtype.ext (Diffeomorph.ext fun p ↦ by
    rw [straightenRectangle_apply, Icc.convexComb_one, OneMemClass.coe_one, Diffeomorph.one_apply])

/-- The straight-line contraction fixes the identity at all times. -/
@[simp]
theorem straightenRectangle_one_left (hn : n ≠ 0) (t : unitInterval) :
    straightenRectangle (a := a) (b := b) (c := c) (d := d) hn 1 t = 1 :=
  Subtype.ext (Diffeomorph.ext fun p ↦ by
    rw [straightenRectangle_apply, OneMemClass.coe_one, Diffeomorph.one_apply, Icc.convexComb_eq])

/-- **The straight-line contraction is smooth in the time parameter**: for a fixed `f`, the map
`(t, (x, y)) ↦ ((1 - t) f₁ (x, y) + t x, y)` is jointly `C^n`. -/
theorem contMDiff_straightenRectangle (hn : n ≠ 0) (f : horizontalRectangleDiff a b c d n) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ 1))) ((𝓡∂ 1).prod (𝓡∂ 1)) n
      fun q : unitInterval × (Icc a b × Icc c d) ↦
        (straightenRectangle hn f q.1 : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
          (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)) q.2 := by
  simp only [straightenRectangle_apply]
  exact (ContMDiff.convexComb (contMDiff_fst.comp ((f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
    (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)).contMDiff.comp contMDiff_snd))
    (contMDiff_fst.comp contMDiff_snd) contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- **The straight-line contraction is continuous** in the diffeomorphism and the time jointly,
for the weak Whitney topology. -/
theorem continuous_straightenRectangle (hn : n ≠ 0) :
    Continuous fun q : horizontalRectangleDiff a b c d n × unitInterval ↦
      straightenRectangle hn q.1 q.2 := by
  have := ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney (I := (𝓡∂ 1).prod (𝓡∂ 1))
    (M := Icc a b × Icc c d) (F := ℝ) (n := n)
  have := (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := (𝓡∂ 1).prod (𝓡∂ 1))
    (M := Icc a b × Icc c d) (F := ℝ) (n := n)).continuousSMul
  set ι : C^n⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓘(ℝ), ℝ⟯ :=
    ContMDiffMap.subtypeValIcc.comp ContMDiffMap.fst
  have hemb := ContMDiffMap.isEmbedding_subtypeValIcc_comp (I := (𝓡∂ 1).prod (𝓡∂ 1))
    (M := Icc a b × Icc c d) (n := n) (a := a) (b := b)
  -- The first coordinate of the contraction is read on real functions, where it is the affine
  -- expression `(x, y) ↦ x + (1 - t) (f₁ (x, y) - x)`.
  have hfst : Continuous fun q : horizontalRectangleDiff a b c d n × unitInterval ↦
      (ContMDiffMap.fst : C^n⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓡∂ 1, Icc a b⟯).comp
        (straightenRectangle hn q.1 q.2).val.toContMDiffMap := by
    refine hemb.continuous_iff.mpr ?_
    have hf : Continuous fun q : horizontalRectangleDiff a b c d n × unitInterval ↦
        ι.comp q.1.val.toContMDiffMap :=
      (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney ι).comp
        (Diffeomorph.continuous_toContMDiffMap.comp (continuous_subtypeVal.comp continuous_fst))
    refine Continuous.congr (f := fun q ↦ ι + (1 - (q.2 : ℝ)) • (ι.comp q.1.val.toContMDiffMap - ι))
      (continuous_const.add ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).smul
        (hf.sub continuous_const))) fun q ↦ ContMDiffMap.ext fun p ↦ ?_
    simp only [ι, Function.comp_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ContMDiffMap.comp_apply,
      ContMDiffMap.coe_subtypeValIcc, ContMDiffMap.fst_apply, Diffeomorph.coe_toContMDiffMap,
      straightenRectangle_apply, Icc.coe_convexComb, smul_eq_mul]
    ring
  -- The second coordinate is the projection, since the contraction preserves it.
  refine continuous_induced_rng.mpr (Diffeomorph.continuous_weakWhitney_iff.mpr ?_)
  refine (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp
    (hfst.prodMk (continuous_const (y := (ContMDiffMap.snd : C^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
      Icc a b × Icc c d; 𝓡∂ 1, Icc c d⟯))))).congr fun q ↦ ContMDiffMap.ext fun p ↦ ?_
  simp only [Function.comp_apply, ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply,
    ContMDiffMap.fst_apply, ContMDiffMap.snd_apply, Diffeomorph.coe_toContMDiffMap]
  exact Prod.ext rfl (Diffeomorph.mem_sndPreservingSubgroup_iff.mp
    (straightenRectangle hn q.1 q.2).property.2 p).symm

variable (a b c d) in
/-- **The straight-line contraction as a homotopy.** It joins the identity map of the group of
diffeomorphisms of `[a, b] × [c, d]` equal to the identity near the boundary and preserving the
second coordinate to the constant map at the identity diffeomorphism, and fixes the identity
diffeomorphism throughout. -/
def straighteningHomotopyRectangle (hn : n ≠ 0) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (horizontalRectangleDiff a b c d n))
      (ContinuousMap.const _ 1) {1} where
  toFun q := straightenRectangle hn q.2 q.1
  continuous_toFun := (continuous_straightenRectangle hn).comp continuous_swap
  map_zero_left := straightenRectangle_zero hn
  map_one_left := straightenRectangle_one hn
  prop' t f hf := by
    obtain rfl := mem_singleton_iff.mp hf
    exact straightenRectangle_one_left hn t

/-- The straight-line homotopy at time `t` is the straight-line contraction at time `t`. -/
@[simp]
theorem straighteningHomotopyRectangle_apply (hn : n ≠ 0) (t : unitInterval)
    (f : horizontalRectangleDiff a b c d n) :
    straighteningHomotopyRectangle a b c d hn (t, f) = straightenRectangle hn f t :=
  (rfl)

/-! ### The pushforward of `∂_x` -/

open Fact.Manifold in
/-- A diffeomorphism of the rectangle equal to the identity near the boundary fixes the points
`(a, y)` and `(b, y)` of the vertical sides. -/
private theorem apply_bot_top_eq {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
      (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    (y : Icc c d) : f (⊥, y) = (⊥, y) ∧ f (⊤, y) = (⊤, y) := by
  have hfix := Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ hf
  refine ⟨Diffeomorph.apply_eq_of_mem_fixingSubgroup hfix ?_,
    Diffeomorph.apply_eq_of_mem_fixingSubgroup hfix ?_⟩ <;>
  · rw [ModelWithCorners.boundary_prod, boundary_Icc, boundary_Icc]
    exact Or.inr ⟨by simp, mem_univ _⟩

open Fact.Manifold in
/-- **The diffeomorphisms of a rectangle preserving the horizontal segments are those whose
pushforward of `∂_x` is horizontal.** For `n ≠ 0`, a `C^n` diffeomorphism `f` of `[a, b] × [c, d]`
equal to the identity near the boundary maps every horizontal segment `[a, b] × {y}` to itself
exactly when its differential sends every horizontal tangent vector `(v, 0)` to a vector with
vanishing second component.

In Smale's proof that the diffeomorphisms of the square equal to the identity near the boundary
form a contractible space, this is the horizontality half of the description of the fibre over
`∂_x` of the map `f ↦ f_* ∂_x / |f_* ∂_x|`; such an `f` is increasing on each horizontal segment
(`TauCeti.strictMono_fst_apply_of_mem_horizontalRectangleDiff`). -/
theorem mem_horizontalRectangleDiff_iff_snd_mfderiv_apply_eq_zero (hn : n ≠ 0)
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)} :
    f ∈ horizontalRectangleDiff a b c d n ↔
      f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)) ∧
        ∀ (p : Icc a b × Icc c d) (v : TangentSpace (𝓡∂ 1) p.1),
          (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p (v, 0)).2 = 0 := by
  have hdiff := f.contMDiff.mdifferentiable hn
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨fun hf ↦ ⟨hf.1, fun p v ↦ (hdiff p).snd_mfderiv_apply_of_forall_snd_eq
    (Diffeomorph.mem_sndPreservingSubgroup_iff.mp hf.2) (v, 0)⟩, fun ⟨hfix, hzero⟩ ↦
    ⟨hfix, Diffeomorph.mem_sndPreservingSubgroup_iff.mpr
      (hdiff.snd_apply_eq_of_snd_mfderiv_apply_eq_zero (x₀ := ⊥)
        (fun y ↦ by rw [(apply_bot_top_eq hfix y).1]) hzero)⟩⟩

open Fact.Manifold in
/-- **A diffeomorphism of a rectangle preserving the horizontal segments is increasing on each of
them.** For `f` in `horizontalRectangleDiff a b c d n`, every map `x ↦ (f (x, y)).1` of `[a, b]` to
itself is strictly increasing. -/
theorem strictMono_fst_apply_of_mem_horizontalRectangleDiff
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ horizontalRectangleDiff a b c d n) (y : Icc c d) :
    StrictMono fun x : Icc a b ↦ (f (x, y)).1 := by
  have hsnd := Diffeomorph.mem_sndPreservingSubgroup_iff.mp hf.2
  refine (continuous_fst.comp (f.continuous.comp (continuous_id.prodMk continuous_const)))
    |>.strictMono_of_inj_boundedOrder ?_ fun x x' hxx' ↦ ?_
  · simp only [Function.comp_apply, id_eq]
    rw [(apply_bot_top_eq hf.1 y).1, (apply_bot_top_eq hf.1 y).2]
    exact bot_le
  · -- Both points lie on the segment at height `y`, which `f` preserves.
    have h := f.injective (Prod.ext hxx' ((hsnd (x, y)).trans (hsnd (x', y)).symm))
    exact congrArg Prod.fst h

open Fact.Manifold in
/-- **A diffeomorphism of a rectangle preserving the horizontal segments pushes `∂_x` forward to
a positive multiple of `∂_x`.** For `n ≠ 0` and `f` in `horizontalRectangleDiff a b c d n`, the
differential of `f` at every point `p` sends the horizontal unit vector `(1, 0)` at `p` to
`(r • 1, 0)` at `f p` for some `r > 0`, where `1` is the unit tangent vector of `[a, b]`.

In Smale's proof that the diffeomorphisms of the square equal to the identity near the boundary
form a contractible space, this is the positivity half of the description of the fibre over
`∂_x` of the map `f ↦ f_* ∂_x / |f_* ∂_x|`
(`TauCeti.mem_horizontalRectangleDiff_iff_exists_pos_mfderiv_apply_one_zero_eq`). -/
theorem exists_pos_mfderiv_apply_one_zero_eq_of_mem_horizontalRectangleDiff (hn : n ≠ 0)
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ horizontalRectangleDiff a b c d n) (p : Icc a b × Icc c d) :
    ∃ r : ℝ, 0 < r ∧
      mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p
          ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) =
        (r • (1 : TangentSpace (𝓡∂ 1) (f p).1), (0 : TangentSpace (𝓡∂ 1) (f p).2)) := by
  have hdiff := f.contMDiff.mdifferentiable hn
  -- The map `x ↦ f (x, p.2)` along the horizontal segment through `p`, and its first coordinate.
  have hι : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ 1)) (fun x : Icc a b ↦ (x, p.2)) p.1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hfι : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ 1)) (fun x ↦ f (x, p.2)) p.1 :=
    (hdiff p).comp p.1 hι
  have hc := mfderiv_comp_apply p.1 (hdiff p) hι (1 : TangentSpace (𝓡∂ 1) p.1)
  rw [mfderiv_prod_left] at hc
  have hfst : (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p
      ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2))).1 =
        mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun x ↦ (f (x, p.2)).1) p.1 1 := by
    rw [hfι.mfderiv_fst_apply]
    -- `ContinuousLinearMap.inl` sends `1` to `(1, 0)`, and `f ∘ (·, p.2)` is `x ↦ f (x, p.2)`, both
    -- by definition.
    exact congrArg Prod.fst hc.symm
  -- That first coordinate is increasing, so its derivative is a nonnegative multiple of `1`.
  set r := derivWithin (fun t ↦ ((f (projIcc a b (Fact.out : a < b).le t, p.2)).1 : ℝ))
    (Icc a b) p.1
  have hr₀ : 0 ≤ r := (Monotone.monotoneOn (fun _ _ hst ↦
    (strictMono_fst_apply_of_mem_horizontalRectangleDiff hf p.2).monotone
      (monotone_projIcc _ hst)) _).derivWithin_nonneg
  have hD : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p
      ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) =
        (r • (1 : TangentSpace (𝓡∂ 1) (f p).1), (0 : TangentSpace (𝓡∂ 1) (f p).2)) :=
    Prod.ext (hfst.trans (mfderiv_Icc_Icc_apply_one_eq_derivWithin_smul hfι.fst))
      ((hdiff p).snd_mfderiv_apply_of_forall_snd_eq
        (Diffeomorph.mem_sndPreservingSubgroup_iff.mp hf.2) _)
  refine ⟨r, hr₀.lt_of_ne fun h ↦ ?_, hD⟩
  -- If `r = 0`, then `df_p` kills `(1, 0)`, which is impossible since `df_p` is invertible.
  obtain ⟨e, he⟩ := f.isInvertible_mfderiv hn (x := p)
  -- The tangent space of the product model at `f p` is, by definition, the product of the factor
  -- tangent spaces, so its zero is `(0, 0)` and both components below close by `rfl`.
  have h10 : ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) = 0 :=
    e.map_eq_zero_iff.mp ((DFunLike.congr_fun he _).trans
      (hD.trans (Prod.ext (by rw [← h, zero_smul]; rfl) rfl)))
  have h1 : (1 : TangentSpace (𝓡∂ 1) p.1) = 0 := congrArg Prod.fst h10
  have h1' := mvfderiv_subtypeVal_Icc_one p.1
  rw [h1, map_zero] at h1'
  exact zero_ne_one h1'

open Fact.Manifold in
/-- **The diffeomorphisms of a rectangle preserving the horizontal segments are those pushing
`∂_x` forward to a positive multiple of `∂_x`.** For `n ≠ 0`, a `C^n` diffeomorphism `f` of
`[a, b] × [c, d]` equal to the identity near the boundary maps every horizontal segment
`[a, b] × {y}` to itself exactly when its differential at every point `p` sends the horizontal
unit vector `(1, 0)` at `p` to `(r • 1, 0)` at `f p` for some `r > 0`.

This identifies `horizontalRectangleDiff a b c d n` with the fibre over `∂_x` of Smale's map
`f ↦ f_* ∂_x / |f_* ∂_x|` on the diffeomorphisms of the rectangle equal to the identity near the
boundary. -/
theorem mem_horizontalRectangleDiff_iff_exists_pos_mfderiv_apply_one_zero_eq (hn : n ≠ 0)
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)} :
    f ∈ horizontalRectangleDiff a b c d n ↔
      f ∈ Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)) ∧
        ∀ p : Icc a b × Icc c d, ∃ r : ℝ, 0 < r ∧
          mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p
              ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) =
            (r • (1 : TangentSpace (𝓡∂ 1) (f p).1), (0 : TangentSpace (𝓡∂ 1) (f p).2)) := by
  refine ⟨fun hf ↦
    ⟨hf.1, exists_pos_mfderiv_apply_one_zero_eq_of_mem_horizontalRectangleDiff hn hf⟩,
    fun ⟨hfix, h⟩ ↦ (mem_horizontalRectangleDiff_iff_snd_mfderiv_apply_eq_zero hn).2
      ⟨hfix, fun p v ↦ ?_⟩⟩
  obtain ⟨r, -, hr⟩ := h p
  -- Every horizontal vector `(v, 0)` is a multiple `s • (1, 0)`.
  set s := mvfderiv (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) p.1 v
  have hv : (v, (0 : TangentSpace (𝓡∂ 1) p.2)) =
      s • ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) :=
    Prod.ext (eq_mvfderiv_subtypeVal_smul_one_Icc p.1 v) (smul_zero s).symm
  -- `rw` does not find pairs of factor tangent vectors inside the product tangent space, so each
  -- step is a term.
  set D := mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p
  calc (D (v, 0)).2
      = (D (s • ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)))).2 :=
        congrArg (fun w ↦ (D w).2) hv
    _ = (s • D ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2))).2 :=
        congrArg Prod.snd (map_smul D s _)
    _ = s • (D ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2))).2 :=
        Prod.smul_snd s _
    _ = s • 0 := congrArg (s • ·) (congrArg Prod.snd hr)
    _ = 0 := smul_zero s

variable (a b c d) in
/-- **The diffeomorphisms of a rectangle preserving the horizontal segments form a contractible
space.** For `a < b`, `c < d` and `n ≠ 0`, the `C^n` diffeomorphisms of `[a, b] × [c, d]` that are
the identity on a neighbourhood of the boundary and map every horizontal segment `[a, b] × {y}` to
itself form a contractible space in the weak Whitney topology. -/
theorem contractibleSpace_horizontalRectangleDiff (hn : n ≠ 0) :
    ContractibleSpace (horizontalRectangleDiff a b c d n) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨1, ⟨(straighteningHomotopyRectangle a b c d hn).toHomotopy⟩⟩

end TauCeti
