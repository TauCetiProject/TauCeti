/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Disc
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Diffeomorph.Extend
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ClosedBall
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Diffeomorphisms of the sphere fixed near a cap are diffeomorphisms of the disc fixed near the
boundary

Let `p` be a point of the unit sphere `Sⁿ` of an `(n + 1)`-dimensional real inner product space and
`-1 < c < 1`. The closed cap `C = {x | c ≤ ⟪p, x⟫}` about `p` and the complementary closed cap
`{x | ⟪p, x⟫ ≤ c}` share the boundary sphere `⟪p, x⟫ = c`. Stereographic projection from `p`
carries the complementary cap onto the closed ball of radius `TauCeti.sphereCapRadius c` of
`ℝⁿ`, and a dilation carries that onto the closed unit ball `Dⁿ`.

Conjugating by this identification turns a diffeomorphism of `Sⁿ` equal to the identity on a
neighbourhood of `C` into a diffeomorphism of `Dⁿ` equal to the identity on a neighbourhood of the
boundary sphere `∂Dⁿ`; conversely such a diffeomorphism of `Dⁿ` extends by the identity to `ℝⁿ`
and then, through the stereographic chart, to `Sⁿ`. This file shows that this is a group
isomorphism and a homeomorphism for the weak Whitney topologies, for every smoothness exponent
(`TauCeti.sphereCapDiscContinuousMulEquiv`).

The group on the disc side is the group of Smale's theorem on the disc; through this
identification, that theorem applies to the diffeomorphisms of the sphere which are the identity
near a cap, as in Smale's proof that the diffeomorphisms of `S²` deformation retract onto the
orthogonal group (Smale, *Diffeomorphisms of the 2-sphere*, Theorem A).

Continuity in each direction is checked on vector-valued maps: maps into `Dⁿ` and into `Sⁿ` embed
in maps into the ambient spaces (`ContMDiffMap.isEmbedding_subtypeValClosedBall_comp`,
`ContMDiffMap.isEmbedding_coeSphereMap_comp`). Restricting to the disc composes with fixed smooth
maps and with stereographic projection, which is smooth off the pole. Extending from the disc
glues along the boundary sphere (`ContMDiffMap.continuous_extend_closedBall`) and is local on the
sphere.

## Main definitions

* `TauCeti.sphereCapRadius c`: the radius `2 √((1 + c) / (1 - c))` of the stereographic image of
  the cap `{x | ⟪p, x⟫ ≤ c}`.
* `TauCeti.sphereCapDiscContinuousMulEquiv m p hc₁ hc₂`: the group isomorphism and homeomorphism
  between the diffeomorphisms of `Sⁿ` equal to the identity near `{x | c ≤ ⟪p, x⟫}` and the
  diffeomorphisms of `Dⁿ` equal to the identity near `∂Dⁿ`.

## Main results

* `TauCeti.inner_stereographic'_symm`: inverse stereographic projection from `p` sends `w` to a
  point at height `(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)` along `p`.
* `TauCeti.coe_sphereCapDiscContinuousMulEquiv_apply`: on the disc, the isomorphism reads a
  diffeomorphism `f` of the sphere through stereographic projection and the dilation.
* `TauCeti.sphereCapDiscContinuousMulEquiv_symm_apply_stereographic'_symm`: its inverse extends a
  diffeomorphism of the disc, read through the same identification.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1, for the weak Whitney topology.
-/

public section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff InnerProductSpace TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)]

/-! ### Caps in stereographic coordinates -/

/-- The preferred chart of the sphere at `-p` is stereographic projection from `p`; its source is
the sphere minus `p`. -/
private theorem extChartAt_neg_source (p : sphere (0 : V) 1) :
    (extChartAt (𝓡 n) (-p)).source = {p}ᶜ := by
  rw [extChartAt_sphere, neg_neg]
  exact stereographic'_source p

/-- The preferred chart of the sphere at `-p` has the whole model space as target. -/
private theorem extChartAt_neg_target (p : sphere (0 : V) 1) :
    (extChartAt (𝓡 n) (-p)).target = univ := by
  rw [extChartAt_sphere, neg_neg]
  exact stereographic'_target p

/-- Inverse stereographic projection from `p` sends `w` to the point of the sphere at height
`(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)` along `p`. -/
theorem inner_stereographic'_symm (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(p : V), ((stereographic' n p).symm w : V)⟫_ℝ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  rw [stereographic'_symm_apply]
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere p)).repr
  have hU : ⟪(p : V), (U.symm w : V)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm w).property
  have hnorm : ‖(U.symm w : V)‖ = ‖w‖ := by
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  have hp : ⟪(p : V), (p : V)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  simp only [inner_add_right, inner_smul_right, hU, hp, hnorm]
  have h4 : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  field_simp
  ring

/-- The radius `2 √((1 + c) / (1 - c))` of the image under stereographic projection from `p` of the
closed cap `{x | ⟪p, x⟫ ≤ c}` of the sphere. -/
noncomputable def sphereCapRadius (c : ℝ) : ℝ :=
  2 * √((1 + c) / (1 - c))

variable {c : ℝ}

/-- The stereographic radius of a cap with `-1 < c < 1` is positive. -/
theorem sphereCapRadius_pos (hc₁ : -1 < c) (hc₂ : c < 1) : 0 < sphereCapRadius c :=
  mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))

/-- A point `w` of the model space has `‖w‖ ≤ sphereCapRadius c` exactly when
`(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) ≤ c`. -/
private theorem norm_le_sphereCapRadius_iff (hc₁ : -1 < c) (hc₂ : c < 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ≤ sphereCapRadius c ↔ (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) ≤ c := by
  have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
  have h1c : 0 < 1 - c := by linarith
  rw [div_le_iff₀ h4, sphereCapRadius, ← div_le_iff₀' two_pos,
    Real.le_sqrt (by positivity) (div_nonneg (by linarith) h1c.le), le_div_iff₀ h1c]
  constructor <;> intro h <;> nlinarith

/-- A point `w` of the model space has `sphereCapRadius c < ‖w‖` exactly when
`c < (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)`. -/
private theorem sphereCapRadius_lt_norm_iff (hc₁ : -1 < c) (hc₂ : c < 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    sphereCapRadius c < ‖w‖ ↔ c < (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  rw [← not_le, norm_le_sphereCapRadius_iff hc₁ hc₂, not_le]

/-- A point `w` of the model space has `‖w‖ < sphereCapRadius c` exactly when
`(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) < c`. -/
private theorem norm_lt_sphereCapRadius_iff (hc₂ : c < 1) (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ < sphereCapRadius c ↔ (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) < c := by
  have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
  have h1c : 0 < 1 - c := by linarith
  rw [div_lt_iff₀ h4, sphereCapRadius, ← div_lt_iff₀' two_pos,
    Real.lt_sqrt (by positivity), lt_div_iff₀ h1c]
  constructor <;> intro h <;> nlinarith

/-- Inverse stereographic projection from `p`, as the inverse of the preferred chart at `-p`, sends
`w` to the point of the sphere at height `(‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)` along `p`. -/
private theorem inner_extChartAt_neg_symm (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(p : V), ((extChartAt (𝓡 n) (-p)).symm w : V)⟫_ℝ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  rw [extChartAt_sphere, neg_neg]
  exact inner_stereographic'_symm p w

/-- A point of the sphere lies in the complementary cap `⟪p, x⟫ ≤ c` exactly when its stereographic
image lies in the closed ball of radius `sphereCapRadius c`. -/
private theorem inner_extChartAt_neg_symm_le_iff (hc₁ : -1 < c) (hc₂ : c < 1)
    (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(p : V), ((extChartAt (𝓡 n) (-p)).symm w : V)⟫_ℝ ≤ c ↔ ‖w‖ ≤ sphereCapRadius c := by
  rw [inner_extChartAt_neg_symm, norm_le_sphereCapRadius_iff hc₁ hc₂]

/-- A point of the sphere lies in the open cap `c < ⟪p, x⟫` minus `p` exactly when its stereographic
image lies outside the closed ball of radius `sphereCapRadius c`. -/
private theorem lt_inner_extChartAt_neg_symm_iff (hc₁ : -1 < c) (hc₂ : c < 1)
    (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    c < ⟪(p : V), ((extChartAt (𝓡 n) (-p)).symm w : V)⟫_ℝ ↔ sphereCapRadius c < ‖w‖ := by
  rw [inner_extChartAt_neg_symm, sphereCapRadius_lt_norm_iff hc₁ hc₂]

/-- A point of the sphere lies in the cap `c ≤ ⟪p, x⟫` exactly when its stereographic image lies
outside the open ball of radius `sphereCapRadius c`. -/
private theorem le_inner_extChartAt_neg_symm_iff (hc₂ : c < 1)
    (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    c ≤ ⟪(p : V), ((extChartAt (𝓡 n) (-p)).symm w : V)⟫_ℝ ↔ sphereCapRadius c ≤ ‖w‖ := by
  rw [inner_extChartAt_neg_symm, ← not_lt, ← not_lt, norm_lt_sphereCapRadius_iff hc₂]

/-- The inverse of stereographic projection from `p` never meets `p`. -/
private theorem extChartAt_neg_symm_ne (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    (extChartAt (𝓡 n) (-p)).symm w ≠ p := by
  have h := (extChartAt (𝓡 n) (-p)).map_target (x := w) (by rw [extChartAt_neg_target]; trivial)
  rwa [extChartAt_neg_source] at h

/-- Away from `p`, stereographic projection from `p` is undone by its inverse. -/
private theorem extChartAt_neg_symm_apply {p x : sphere (0 : V) 1} (hx : x ≠ p) :
    (extChartAt (𝓡 n) (-p)).symm (extChartAt (𝓡 n) (-p) x) = x :=
  (extChartAt (𝓡 n) (-p)).left_inv (by rw [extChartAt_neg_source]; exact hx)

/-- Stereographic projection from `p` undoes its inverse. -/
private theorem extChartAt_neg_apply_symm (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    extChartAt (𝓡 n) (-p) ((extChartAt (𝓡 n) (-p)).symm w) = w :=
  (extChartAt (𝓡 n) (-p)).right_inv (by rw [extChartAt_neg_target]; trivial)

/-! ### Diffeomorphisms equal to the identity near the cap -/

variable {m : ℕ∞ω}

/-- A diffeomorphism equal to the identity near the cap `c ≤ ⟪p, x⟫` fixes `p`. -/
private theorem apply_self_of_mem (hc₂ : c < 1) {p : sphere (0 : V) 1}
    {f : Diff (𝓡 n) (sphere (0 : V) 1) m}
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    f p = p :=
  Diffeomorph.apply_eq_of_mem_fixingSubgroup (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ hf)
    (by simp [hc₂.le])

/-- A diffeomorphism equal to the identity near the cap `c ≤ ⟪p, x⟫` maps the complementary cap
into itself. -/
private theorem inner_apply_le {p : sphere (0 : V) 1}
    {f : Diff (𝓡 n) (sphere (0 : V) 1) m}
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    {x : sphere (0 : V) 1} (hx : ⟪(p : V), x⟫_ℝ ≤ c) : ⟪(p : V), f x⟫_ℝ ≤ c := by
  by_contra h
  have hfix := Diffeomorph.apply_eq_of_mem_fixingSubgroup
    (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ hf) (x := f x) (not_le.mp h).le
  rw [f.injective hfix] at h
  exact h hx

/-! ### Extension by the identity from the closed ball -/

/-- The dimension of `ℝⁿ`, in the form in which the closed-ball manifold structure takes it. -/
private theorem fact_finrank_euclideanSpace_fin :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_euclideanSpace_fin

/-- The map of `ℝⁿ` equal to `y ↦ r • g (r⁻¹ • y)` on the closed ball of radius `r` and to the
identity outside, for a self-map `g` of the closed unit ball. -/
private noncomputable def ballExtend (r : ℝ)
    (g : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  r • extend Subtype.val (fun x ↦ (g x : EuclideanSpace ℝ (Fin n))) id (r⁻¹ • y)

variable {r : ℝ}
  {g g' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}

private theorem norm_inv_smul_le_one (hr : 0 < r) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ r) :
    r⁻¹ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact inv_mul_le_one_of_le₀ hy hr.le

private theorem ballExtend_of_norm_le (hr : 0 < r) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ r) :
    ballExtend r g y = r • (g ⟨r⁻¹ • y, norm_inv_smul_le_one hr hy⟩ : EuclideanSpace ℝ (Fin n)) :=
  congrArg (r • ·) (Subtype.val_injective.extend_apply _ id ⟨r⁻¹ • y, _⟩)

private theorem ballExtend_of_lt_norm (hr : 0 < r) {y : EuclideanSpace ℝ (Fin n)} (hy : r < ‖y‖) :
    ballExtend r g y = y := by
  have hnot : ¬∃ a : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, (a : _) = r⁻¹ • y := by
    rintro ⟨a, ha⟩
    have := mem_closedBall_zero_iff.mp (ha ▸ a.property)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
      at this
    exact this.not_gt hy
  rw [ballExtend, extend_apply' _ _ _ hnot, id, smul_inv_smul₀ hr.ne']

private theorem norm_ballExtend_le (hr : 0 < r) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ r) :
    ‖ballExtend r g y‖ ≤ r := by
  rw [ballExtend_of_norm_le hr hy, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp (g _).property)

/-- Extension by the identity is compatible with composition. -/
private theorem ballExtend_ballExtend (hr : 0 < r) (y : EuclideanSpace ℝ (Fin n)) :
    ballExtend r g (ballExtend r g' y) = ballExtend r (g ∘ g') y := by
  rcases le_or_gt ‖y‖ r with hy | hy
  · have hpt : (⟨r⁻¹ • ballExtend r g' y, norm_inv_smul_le_one hr (norm_ballExtend_le hr hy)⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = g' ⟨r⁻¹ • y, norm_inv_smul_le_one hr hy⟩ :=
      Subtype.ext (by rw [Subtype.coe_mk, ballExtend_of_norm_le hr hy, inv_smul_smul₀ hr.ne'])
    rw [ballExtend_of_norm_le (g := g) (y := ballExtend r g' y) hr (norm_ballExtend_le hr hy),
      hpt, ballExtend_of_norm_le (g := g ∘ g') hr hy, Function.comp_apply]
  · rw [ballExtend_of_lt_norm hr hy, ballExtend_of_lt_norm hr hy, ballExtend_of_lt_norm hr hy]

private theorem ballExtend_id (hr : 0 < r) (y : EuclideanSpace ℝ (Fin n)) :
    ballExtend r id y = y := by
  rcases le_or_gt ‖y‖ r with hy | hy
  · rw [ballExtend_of_norm_le hr hy, id, smul_inv_smul₀ hr.ne']
  · exact ballExtend_of_lt_norm hr hy

variable [NeZero n] {g : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m}

/-- The inclusion of the closed ball, composed with a diffeomorphism of the ball. -/
private theorem coe_subtypeValClosedBall_comp :
    ⇑(ContMDiffMap.subtypeValClosedBall.comp g.toContMDiffMap) =
      fun x ↦ (g x : EuclideanSpace ℝ (Fin n)) := by
  ext x
  simp

/-- A diffeomorphism of the closed ball equal to the identity near the boundary sphere agrees with
the identity near the boundary sphere, read in the ambient space. -/
private theorem eventually_coe_apply_eq (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)),
      (ContMDiffMap.subtypeValClosedBall.comp g.toContMDiffMap) x =
        id (x : EuclideanSpace ℝ (Fin n)) :=
  (Diffeomorph.mem_nhdsFixingSubgroup_iff.mp hg).mono fun x hx ↦ by simp [hx]

private theorem contDiff_ballExtend (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ContDiff ℝ m (ballExtend r g) := by
  have h := ContMDiffMap.contDiff_extend_closedBall _ contDiff_id (eventually_coe_apply_eq hg)
  rw [coe_subtypeValClosedBall_comp] at h
  exact (h.comp (contDiff_id.const_smul r⁻¹)).const_smul r

/-- Outside the open ball of radius `r`, the extension of a diffeomorphism equal to the identity
near the boundary sphere agrees with the identity near every point. -/
private theorem ballExtend_eventuallyEq_id (hr : 0 < r) (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    {y : EuclideanSpace ℝ (Fin n)} (hy : r ≤ ‖y‖) : ballExtend r g =ᶠ[𝓝 y] id := by
  have h := extend_closedBall_eventuallyEq_of_one_le_norm (eventually_coe_apply_eq hg)
    (y := r⁻¹ • y) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (one_le_inv_mul₀ hr).mpr hy)
  filter_upwards [(continuous_const_smul r⁻¹).continuousAt.eventually h] with z hz
  rw [coe_subtypeValClosedBall_comp] at hz
  rw [ballExtend, hz, id, id, smul_inv_smul₀ hr.ne']

/-- The extension by the identity of a diffeomorphism `g` of the closed unit ball equal to the
identity near the boundary sphere, rescaled to the ball of radius `r`. -/
private noncomputable def ballExtendDiffeomorph (hr : 0 < r)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    EuclideanSpace ℝ (Fin n) ≃ₘ^m⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      EuclideanSpace ℝ (Fin n) where
  toFun := ballExtend r g
  invFun := ballExtend r g.symm
  left_inv y := by
    rw [ballExtend_ballExtend hr, show ⇑g.symm ∘ ⇑g = id from funext g.symm_apply_apply,
      ballExtend_id hr]
  right_inv y := by
    rw [ballExtend_ballExtend hr, show ⇑g ∘ ⇑g.symm = id from funext g.apply_symm_apply,
      ballExtend_id hr]
  contMDiff_toFun := (contDiff_ballExtend hg).contMDiff
  contMDiff_invFun := (contDiff_ballExtend (g := g⁻¹) (inv_mem hg)).contMDiff

private theorem coe_ballExtendDiffeomorph (hr : 0 < r)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ⇑(ballExtendDiffeomorph hr hg) = ballExtend r g :=
  rfl

/-! ### The two directions -/

/-- The extension of a diffeomorphism `g` of the closed unit ball, equal to the identity near the
boundary sphere, to the sphere: through stereographic projection from `p` and the dilation by
`sphereCapRadius c`, and by the identity on the cap `c ≤ ⟪p, x⟫`. -/
private noncomputable def capExtend (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    Diff (𝓡 n) (sphere (0 : V) 1) m :=
  (ballExtendDiffeomorph (sphereCapRadius_pos hc₁ hc₂) hg).chartExtend (I := 𝓡 n) (-p)
    (isCompact_closedBall 0 (sphereCapRadius c))
    (by rw [extChartAt_neg_target, interior_univ]; exact subset_univ _)
    fun _ hy ↦ by
      rw [coe_ballExtendDiffeomorph]
      exact ballExtend_of_lt_norm (sphereCapRadius_pos hc₁ hc₂) (by simpa using hy)

variable {p : sphere (0 : V) 1}

/-- Off `p`, the extension of `g` to the sphere reads as its extension to `ℝⁿ` in the stereographic
chart. -/
private theorem capExtend_apply_of_ne (hc₁ : -1 < c) (hc₂ : c < 1)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    {x : sphere (0 : V) 1} (hx : x ≠ p) :
    capExtend hc₁ hc₂ p hg x = (extChartAt (𝓡 n) (-p)).symm
      (ballExtend (sphereCapRadius c) g (extChartAt (𝓡 n) (-p) x)) := by
  rw [capExtend, Diffeomorph.coe_chartExtend,
    chartExtend_of_mem (by rw [extChartAt_neg_source]; exact hx), coe_ballExtendDiffeomorph]

/-- The extension of `g` to the sphere fixes `p`. -/
private theorem capExtend_apply_self (hc₁ : -1 < c) (hc₂ : c < 1)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    capExtend hc₁ hc₂ p hg p = p := by
  rw [capExtend, Diffeomorph.coe_chartExtend,
    chartExtend_of_notMem (by rw [extChartAt_neg_source]; exact fun h ↦ h rfl)]

/-- The extension of `g` to the sphere is the identity near the cap `c ≤ ⟪p, x⟫`. -/
private theorem capExtend_mem (hc₁ : -1 < c) (hc₂ : c < 1) (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    capExtend hc₁ hc₂ p hg ∈
      Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} := by
  set σ := extChartAt (𝓡 n) (-p)
  have hρ := sphereCapRadius_pos hc₁ hc₂
  refine Diffeomorph.mem_nhdsFixingSubgroup_iff.mpr (eventually_nhdsSet_iff_forall.mpr
    fun x hx ↦ ?_)
  by_cases hxp : x = p
  · -- Near `p`, the points other than `p` lie outside the ball in the chart.
    subst hxp
    have hO : IsOpen {y : sphere (0 : V) 1 | c < ⟪(x : V), y⟫_ℝ} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtypeVal)
    filter_upwards [hO.mem_nhds (by simpa [real_inner_self_eq_norm_sq] using hc₂)] with y hy
    by_cases hyx : y = x
    · rw [hyx, capExtend_apply_self hc₁ hc₂]
    have hy' : sphereCapRadius c < ‖σ y‖ := by
      rw [← lt_inner_extChartAt_neg_symm_iff hc₁ hc₂ x (σ y), extChartAt_neg_symm_apply hyx]
      exact hy
    rw [capExtend_apply_of_ne hc₁ hc₂ hg hyx, ballExtend_of_lt_norm hρ hy',
      extChartAt_neg_symm_apply hyx]
  · -- Elsewhere on the cap, the extension of `g` to `ℝⁿ` is the identity near the chart image.
    have hxσ : sphereCapRadius c ≤ ‖σ x‖ := by
      rw [← le_inner_extChartAt_neg_symm_iff hc₂ p (σ x), extChartAt_neg_symm_apply hxp]
      exact hx
    have hsrc : {p}ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hxp
    have hcont : ContinuousAt σ x :=
      (continuousOn_extChartAt (-p)).continuousAt (by rwa [extChartAt_neg_source])
    filter_upwards [hsrc, hcont.eventually (ballExtend_eventuallyEq_id hρ hg hxσ)] with y hy hy'
    rw [capExtend_apply_of_ne hc₁ hc₂ hg hy, hy', id, extChartAt_neg_symm_apply hy]

/-- Extending to the sphere is compatible with composition. -/
private theorem capExtend_mul (hc₁ : -1 < c) (hc₂ : c < 1)
    {g' : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m}
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hg' : g' ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    capExtend hc₁ hc₂ p (mul_mem hg hg') = capExtend hc₁ hc₂ p hg * capExtend hc₁ hc₂ p hg' := by
  ext x
  rw [Diffeomorph.mul_apply]
  by_cases hx : x = p
  · rw [hx, capExtend_apply_self hc₁ hc₂, capExtend_apply_self hc₁ hc₂,
      capExtend_apply_self hc₁ hc₂]
  rw [capExtend_apply_of_ne hc₁ hc₂ _ hx, capExtend_apply_of_ne hc₁ hc₂ hg' hx,
    capExtend_apply_of_ne hc₁ hc₂ hg (extChartAt_neg_symm_ne p _), extChartAt_neg_apply_symm,
    ballExtend_ballExtend (sphereCapRadius_pos hc₁ hc₂), Diffeomorph.coe_mul]

/-! ### Restriction to the complementary cap -/

/-- A self-map `f` of the sphere read on the closed ball of radius `1` of `ℝⁿ` through the dilation
by `sphereCapRadius c` and stereographic projection from `p`. -/
private noncomputable def capRestrictFun (c : ℝ) (p : sphere (0 : V) 1)
    (f : sphere (0 : V) 1 → sphere (0 : V) 1) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (sphereCapRadius c)⁻¹ • extChartAt (𝓡 n) (-p)
    (f ((extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • y)))

omit [NeZero n] in
/-- Points of the closed unit ball come from points of the complementary cap other than `p`. -/
private theorem extChartAt_neg_symm_smul_mem (hc₁ : -1 < c) (hc₂ : c < 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪(p : V), ((extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • y) : V)⟫_ℝ ≤ c := by
  rw [inner_extChartAt_neg_symm_le_iff hc₁ hc₂, norm_smul,
    Real.norm_of_nonneg (sphereCapRadius_pos hc₁ hc₂).le]
  exact mul_le_of_le_one_right (sphereCapRadius_pos hc₁ hc₂).le (mem_closedBall_zero_iff.mp hy)

variable {f f' : Diff (𝓡 n) (sphere (0 : V) 1) m}

omit [NeZero n] in
/-- A diffeomorphism equal to the identity near the cap moves no point other than `p` to `p`. -/
private theorem apply_ne_self_of_ne (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    {x : sphere (0 : V) 1} (hx : x ≠ p) : f x ≠ p := fun h ↦
  hx (f.injective (h.trans (apply_self_of_mem hc₂ hf).symm))

omit [NeZero n] in
private theorem capRestrictFun_mem (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    capRestrictFun c p f y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  set x := (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • y)
  have hρ := sphereCapRadius_pos hc₁ hc₂
  have hfx := apply_ne_self_of_ne hc₂ hf (extChartAt_neg_symm_ne p (sphereCapRadius c • y))
  have hle : ‖extChartAt (𝓡 n) (-p) (f x)‖ ≤ sphereCapRadius c := by
    rw [← inner_extChartAt_neg_symm_le_iff hc₁ hc₂ p, extChartAt_neg_symm_apply hfx]
    exact inner_apply_le hf (extChartAt_neg_symm_smul_mem hc₁ hc₂ hy)
  rw [mem_closedBall_zero_iff, capRestrictFun, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  exact inv_mul_le_one_of_le₀ hle hρ.le

omit [NeZero n] in
private theorem capRestrictFun_capRestrictFun (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf' : f' ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    (y : EuclideanSpace ℝ (Fin n)) :
    capRestrictFun c p f (capRestrictFun c p f' y) = capRestrictFun c p (f ∘ f') y := by
  have hfx := apply_ne_self_of_ne hc₂ hf' (extChartAt_neg_symm_ne p (sphereCapRadius c • y))
  rw [capRestrictFun, capRestrictFun, smul_inv_smul₀ (sphereCapRadius_pos hc₁ hc₂).ne',
    extChartAt_neg_symm_apply hfx]
  rfl

omit [NeZero n] in
private theorem capRestrictFun_id (hc₁ : -1 < c) (hc₂ : c < 1) (y : EuclideanSpace ℝ (Fin n)) :
    capRestrictFun c p (id : sphere (0 : V) 1 → sphere (0 : V) 1) y = y := by
  rw [capRestrictFun, id, extChartAt_neg_apply_symm,
    inv_smul_smul₀ (sphereCapRadius_pos hc₁ hc₂).ne']

/-- Read on the closed unit ball, a diffeomorphism of the sphere equal to the identity near the
cap is `C^m`. -/
private theorem contMDiff_capRestrictFun (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m
      fun y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        capRestrictFun c p f (y : EuclideanSpace ℝ (Fin n)) := by
  have h₁ : ContMDiff (𝓡∂ n) (𝓡 n) m fun y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))) :=
    (contMDiffOn_extChartAt_symm (-p)).comp_contMDiff
      ((contMDiff_const (I' := 𝓘(ℝ)) (c := sphereCapRadius c)).smul
        contMDiff_subtypeVal_closedBall) fun _ ↦ by
        rw [extChartAt_neg_target]; trivial
  intro y
  have hfy := apply_ne_self_of_ne hc₂ hf
    (extChartAt_neg_symm_ne p (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))))
  exact (contMDiffAt_const (I' := 𝓘(ℝ)) (c := (sphereCapRadius c)⁻¹)).smul
    ((contMDiffAt_extChartAt' (I := 𝓡 n) (x := -p) (n := m)
      (by rw [← extChartAt_source (I := 𝓡 n), extChartAt_neg_source]; exact hfy)).comp y
        (f.contMDiff.contMDiffAt.comp y (h₁ y)))

/-- The restriction of a diffeomorphism of the sphere equal to the identity near the cap
`c ≤ ⟪p, x⟫` to the complementary cap, read on the closed unit ball. -/
private noncomputable def capRestrict (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m where
  toFun y := ⟨capRestrictFun c p f y, capRestrictFun_mem hc₁ hc₂ hf y.property⟩
  invFun y := ⟨capRestrictFun c p ⇑(f⁻¹) y, capRestrictFun_mem hc₁ hc₂ (inv_mem hf) y.property⟩
  left_inv y := Subtype.ext <| by
    rw [Subtype.coe_mk, Subtype.coe_mk, capRestrictFun_capRestrictFun hc₁ hc₂ hf,
      Diffeomorph.coe_inv, show ⇑f.symm ∘ ⇑f = id from funext f.symm_apply_apply,
      capRestrictFun_id hc₁ hc₂]
  right_inv y := Subtype.ext <| by
    rw [Subtype.coe_mk, Subtype.coe_mk, capRestrictFun_capRestrictFun hc₁ hc₂ (inv_mem hf),
      Diffeomorph.coe_inv, show ⇑f ∘ ⇑f.symm = id from funext f.apply_symm_apply,
      capRestrictFun_id hc₁ hc₂]
  contMDiff_toFun := contMDiff_iff_comp_subtypeVal_closedBall.mpr
    (contMDiff_capRestrictFun hc₂ hf)
  contMDiff_invFun := contMDiff_iff_comp_subtypeVal_closedBall.mpr
    (contMDiff_capRestrictFun hc₂ (inv_mem hf))

private theorem coe_capRestrict_apply (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (capRestrict hc₁ hc₂ p hf y : EuclideanSpace ℝ (Fin n)) = capRestrictFun c p f y :=
  rfl

omit [NeZero n] in
private theorem coe_extChartAt_neg (p : sphere (0 : V) 1) :
    ⇑(extChartAt (𝓡 n) (-p)) = stereographic' n p := by
  rw [extChartAt_sphere, neg_neg, OpenPartialHomeomorph.coe_toPartialEquiv]

omit [NeZero n] in
private theorem coe_extChartAt_neg_symm (p : sphere (0 : V) 1) :
    ⇑(extChartAt (𝓡 n) (-p)).symm = (stereographic' n p).symm := by
  rw [extChartAt_sphere, neg_neg, OpenPartialHomeomorph.coe_toPartialEquiv_symm]

omit [NeZero n] in
/-- Stereographic projection from `p` is the restriction of a map of `V` which is analytic off the
hyperplane `⟪p, z⟫ = 1`. -/
private theorem extChartAt_neg_apply (p : sphere (0 : V) 1) (x : sphere (0 : V) 1) :
    extChartAt (𝓡 n) (-p) x = (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
      (ne_zero_of_mem_unit_sphere p)).repr (stereoToFun (p : V) x) := by
  rw [coe_extChartAt_neg]
  simp only [stereographic', OpenPartialHomeomorph.trans_apply, stereographic_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, LinearIsometryEquiv.coe_toHomeomorph,
    stereoToFun_apply, innerSL_apply_apply]

omit [NeZero n] in
private theorem contMDiff_extChartAt_neg_symm (p : sphere (0 : V) 1) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) m (extChartAt (𝓡 n) (-p)).symm := by
  rw [← contMDiffOn_univ, ← extChartAt_neg_target p]
  exact contMDiffOn_extChartAt_symm _

private theorem capRestrict_mem (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    capRestrict hc₁ hc₂ p hf ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hρ := sphereCapRadius_pos hc₁ hc₂
  refine Diffeomorph.mem_nhdsFixingSubgroup_iff.mpr (eventually_nhdsSet_iff_forall.mpr
    fun y hy ↦ ?_)
  rw [boundary_closedBall (n := n), mem_preimage, mem_sphere_zero_iff_norm] at hy
  -- The point of the sphere over `y` lies on the boundary of the cap, where `f` is the identity.
  set j : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : V) 1 :=
    fun y ↦ (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n)))
  have hj : Continuous j := ((contMDiff_extChartAt_neg_symm (m := m) p).comp
    ((contMDiff_const (I' := 𝓘(ℝ)) (c := sphereCapRadius c)).smul
      (contMDiff_subtypeVal_closedBall (n := n)))).continuous
  have hjC : c ≤ ⟪(p : V), (j y : V)⟫_ℝ := by
    rw [le_inner_extChartAt_neg_symm_iff hc₂, norm_smul, Real.norm_of_nonneg hρ.le, hy, mul_one]
  have hf' := (Diffeomorph.mem_nhdsFixingSubgroup_iff.mp hf).filter_mono (nhds_le_nhdsSet hjC)
  filter_upwards [hj.continuousAt.eventually hf'] with z hz
  refine Subtype.ext ?_
  rw [coe_capRestrict_apply hc₁ hc₂, capRestrictFun]
  change _ • extChartAt (𝓡 n) (-p) (f (j z)) = _
  rw [hz, extChartAt_neg_apply_symm, inv_smul_smul₀ hρ.ne']

/-! ### The isomorphism -/

variable (m) in
/-- The group isomorphism underlying `TauCeti.sphereCapDiscContinuousMulEquiv`. -/
private noncomputable def sphereCapDiscMulEquiv (hc₁ : -1 < c) (hc₂ : c < 1)
    (p : sphere (0 : V) 1) :
    Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
        {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} ≃*
      Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
        ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) where
  toFun f := ⟨capRestrict hc₁ hc₂ p f.property, capRestrict_mem hc₁ hc₂ f.property⟩
  invFun g := ⟨capExtend hc₁ hc₂ p g.property, capExtend_mem hc₁ hc₂ g.property⟩
  left_inv f := by
    have hρ := sphereCapRadius_pos hc₁ hc₂
    refine Subtype.ext (Diffeomorph.ext fun x ↦ ?_)
    dsimp only
    by_cases hx : x = p
    · rw [hx, capExtend_apply_self (V := V) (n := n) hc₁ hc₂, apply_self_of_mem hc₂ f.property]
    rw [capExtend_apply_of_ne (V := V) (n := n) hc₁ hc₂ _ hx]
    rcases le_or_gt ‖extChartAt (𝓡 n) (-p) x‖ (sphereCapRadius c) with hxρ | hxρ
    · rw [ballExtend_of_norm_le hρ hxρ, coe_capRestrict_apply hc₁ hc₂, capRestrictFun,
        smul_inv_smul₀ hρ.ne', smul_inv_smul₀ hρ.ne', extChartAt_neg_symm_apply hx,
        extChartAt_neg_symm_apply (apply_ne_self_of_ne hc₂ f.property hx)]
    · rw [ballExtend_of_lt_norm hρ hxρ, extChartAt_neg_symm_apply hx]
      refine (Diffeomorph.apply_eq_of_mem_fixingSubgroup
        (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ f.property) ?_).symm
      rw [mem_ofPred_eq, ← extChartAt_neg_symm_apply (n := n) hx]
      exact ((lt_inner_extChartAt_neg_symm_iff hc₁ hc₂ p _).mpr hxρ).le
  right_inv g := by
    have hρ := sphereCapRadius_pos hc₁ hc₂
    refine Subtype.ext (Diffeomorph.ext fun y ↦ Subtype.ext ?_)
    dsimp only
    have hy : ‖sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))‖ ≤ sphereCapRadius c := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp y.property)
    rw [coe_capRestrict_apply hc₁ hc₂, capRestrictFun,
      capExtend_apply_of_ne (V := V) (n := n) hc₁ hc₂ _ (extChartAt_neg_symm_ne p _),
      extChartAt_neg_apply_symm,
      extChartAt_neg_apply_symm, ballExtend_of_norm_le hρ hy, inv_smul_smul₀ hρ.ne']
    congr 2
    exact Subtype.ext (inv_smul_smul₀ hρ.ne' _)
  map_mul' f f' := by
    refine Subtype.ext (Diffeomorph.ext fun y ↦ Subtype.ext ?_)
    simp only [Subgroup.coe_mul, Diffeomorph.mul_apply, coe_capRestrict_apply hc₁ hc₂]
    rw [capRestrictFun_capRestrictFun hc₁ hc₂ f'.property, Diffeomorph.coe_mul]

/-! ### Continuity -/

variable [FiniteDimensional ℝ V]

/-- Restricting to the complementary cap is continuous: read in the ambient space of the disc, it is
postcomposition of a continuous family of `V`-valued maps with stereographic projection, which is
analytic off the hyperplane `⟪p, z⟫ = 1`. -/
private theorem continuous_capRestrict (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1) :
    Continuous fun f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
        {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} ↦ capRestrict hc₁ hc₂ p f.property := by
  rw [Diffeomorph.continuous_weakWhitney_iff,
    ContMDiffMap.isEmbedding_subtypeValClosedBall_comp.continuous_iff]
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere p)).repr
  -- The fixed inclusion of the closed ball as the complementary cap.
  let J : C^m⟮𝓡∂ n, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1; 𝓡 n, sphere (0 : V) 1⟯ :=
    ⟨fun y ↦ (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))),
      (contMDiff_extChartAt_neg_symm p).comp ((contMDiff_const (I' := 𝓘(ℝ))
        (c := sphereCapRadius c)).smul (contMDiff_subtypeVal_closedBall (n := n)))⟩
  have hf : Continuous fun f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
      {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} ↦
        (f : Diff (𝓡 n) (sphere (0 : V) 1) m).toContMDiffMap :=
    Diffeomorph.continuous_toContMDiffMap.comp continuous_subtypeVal
  have hh := (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney coeSphereMap).comp
    (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (hf.prodMk (continuous_const (y := J))))
  refine ContMDiffMap.continuous_of_coe_eq_comp
    (κ := fun z : V ↦ (sphereCapRadius c)⁻¹ • U (stereoToFun (p : V) z))
    (isOpen_ne_fun (innerSL ℝ (p : V)).continuous continuous_const)
    ((U.contDiff.comp_contDiffOn contDiffOn_stereoToFun).const_smul _) hh (fun f y ↦ ?_)
    fun f ↦ ?_
  · -- The values avoid `p`, the pole of the projection.
    have hne := apply_ne_self_of_ne hc₂ f.property (extChartAt_neg_symm_ne p
      (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))))
    simp only [Function.comp_apply, mem_ofPred_eq, innerSL_apply_apply, ContMDiffMap.comp_apply,
      coeSphereMap_apply, J]
    exact fun h ↦ hne (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere p)
      (norm_eq_of_mem_sphere _)).mp h).symm)
  · funext y
    simp only [Function.comp_apply, ContMDiffMap.comp_apply,
      ContMDiffMap.subtypeValClosedBall_apply, Diffeomorph.coe_toContMDiffMap,
      coe_capRestrict_apply hc₁ hc₂, capRestrictFun, extChartAt_neg_apply, coeSphereMap_apply, J, U]
    rfl

omit [FiniteDimensional ℝ V] in
/-- Away from `p`, extending from the disc is continuous: read in the ambient space of the sphere,
it is the gluing of the disc diffeomorphism with the identity along the boundary sphere, composed
with fixed maps given by stereographic projection. -/
private theorem continuous_restrict_capExtend_compl (hc₁ : -1 < c) (hc₂ : c < 1)
    (p : sphere (0 : V) 1) :
    Continuous fun g : Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
        ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ↦
      (coeSphereMap.comp (capExtend (V := V) hc₁ hc₂ p g.property).toContMDiffMap).restrict
        ⟨{p}ᶜ, isOpen_compl_singleton⟩ := by
  let A : C^m⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); 𝓘(ℝ, V), V⟯ :=
    ⟨fun w ↦ ((extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • w) : V),
      contMDiff_coe_sphere.comp ((contMDiff_extChartAt_neg_symm p).comp
        (contDiff_id.const_smul _).contMDiff)⟩
  let B : C^m⟮𝓡 n, (⟨{p}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens (sphere (0 : V) 1));
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ :=
    ⟨fun x ↦ (sphereCapRadius c)⁻¹ • extChartAt (𝓡 n) (-p) x, fun x ↦
      (contMDiffAt_const (I' := 𝓘(ℝ)) (c := (sphereCapRadius c)⁻¹)).smul
        ((contMDiffAt_extChartAt' (I := 𝓡 n) (x := -p) (n := m)
          (by rw [← extChartAt_source (I := 𝓡 n), extChartAt_neg_source]; exact x.property)).comp
            x contMDiff_subtypeVal.contMDiffAt)⟩
  -- The gluing of `g` with the identity along the boundary sphere, as a `C^m` map of `ℝⁿ`.
  let Ext (g : Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
      C^m⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n);
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ :=
    ⟨extend Subtype.val ⇑(ContMDiffMap.subtypeValClosedBall.comp
        (g : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m).toContMDiffMap) id,
      (ContMDiffMap.contDiff_extend_closedBall _ contDiff_id
        (eventually_coe_apply_eq g.property)).contMDiff⟩
  have hExt : Continuous Ext := ContMDiffMap.continuous_extend_closedBall
    ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney _).comp
      (Diffeomorph.continuous_toContMDiffMap.comp continuous_subtypeVal)) contDiff_id
    (fun g ↦ eventually_coe_apply_eq g.property) fun _ ↦ rfl
  refine ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney A).comp
    ((ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (continuous_id.prodMk (continuous_const (y := B)))).comp hExt)).congr fun g ↦
        ContMDiffMap.ext fun x ↦ ?_
  have hx : (x : sphere (0 : V) 1) ≠ p := x.property
  simp only [Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.restrict_apply,
    coeSphereMap_apply, Diffeomorph.coe_toContMDiffMap,
    capExtend_apply_of_ne hc₁ hc₂ g.property hx]
  simp only [A, Ext, ContMDiffMap.coeFn_mk, coe_subtypeValClosedBall_comp, ballExtend]
  rfl

/-- Extending from the disc is continuous: away from `p` by
`continuous_restrict_capExtend_compl`, and near the cap every extension is the identity. The weak
Whitney topology on the `V`-valued maps of the sphere is local. -/
private theorem continuous_capExtend (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1) :
    Continuous fun g : Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
        ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ↦
      capExtend (V := V) hc₁ hc₂ p g.property := by
  rw [Diffeomorph.continuous_weakWhitney_iff,
    ContMDiffMap.isEmbedding_coeSphereMap_comp.continuous_iff]
  let U₁ : TopologicalSpace.Opens (sphere (0 : V) 1) := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  let U₂ : TopologicalSpace.Opens (sphere (0 : V) 1) :=
    ⟨{x | c < ⟪(p : V), x⟫_ℝ}, isOpen_lt continuous_const
      (continuous_const.inner continuous_subtypeVal)⟩
  refine (ContMDiffMap.continuous_iff_forall_continuous_restrict
    (fun b : Bool ↦ cond b U₁ U₂) fun x ↦ ?_).mpr fun b ↦ ?_
  · by_cases hx : x = p
    · refine ⟨false, ?_⟩
      simp [U₂, hx, hc₂]
    · exact ⟨true, hx⟩
  cases b <;> dsimp only [Bool.cond_false, Bool.cond_true]
  · -- On the open cap, every extension is the identity.
    refine (continuous_const (y := (coeSphereMap (m := m) (n := n)).restrict U₂)).congr
      fun g ↦ ContMDiffMap.ext fun x ↦ ?_
    have hx : c < ⟪(p : V), (x : sphere (0 : V) 1)⟫_ℝ := x.property
    have hfix : capExtend (V := V) hc₁ hc₂ p g.property x = x :=
      Diffeomorph.apply_eq_of_mem_fixingSubgroup (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _
        (capExtend_mem hc₁ hc₂ g.property)) hx.le
    rw [ContMDiffMap.restrict_apply, ContMDiffMap.restrict_apply, Function.comp_apply,
      ContMDiffMap.comp_apply, coeSphereMap_apply, coeSphereMap_apply,
      Diffeomorph.coe_toContMDiffMap, hfix]
  · exact continuous_restrict_capExtend_compl hc₁ hc₂ p

/-- **Diffeomorphisms of the sphere fixed near a cap are diffeomorphisms of the disc fixed near the
boundary.** For a point `p` of the unit sphere `Sⁿ` of an `(n + 1)`-dimensional real inner product
space and `-1 < c < 1`, the `C^m` diffeomorphisms of `Sⁿ` equal to the identity on a neighbourhood
of the closed cap `{x | c ≤ ⟪p, x⟫}` form a topological group isomorphic, for the weak Whitney
topologies, to the `C^m` diffeomorphisms of the closed unit ball `Dⁿ` equal to the identity on a
neighbourhood of its boundary sphere. A diffeomorphism of the sphere is read on the complementary
cap through stereographic projection from `p` and the dilation by `TauCeti.sphereCapRadius c`
(`TauCeti.coe_sphereCapDiscContinuousMulEquiv_apply`); a diffeomorphism of the disc is extended by
the identity (`TauCeti.sphereCapDiscContinuousMulEquiv_symm_apply_stereographic'_symm`). -/
noncomputable def sphereCapDiscContinuousMulEquiv (m : ℕ∞ω) (p : sphere (0 : V) 1)
    (hc₁ : -1 < c) (hc₂ : c < 1) :
    Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
        {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} ≃ₜ*
      Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
        ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  { sphereCapDiscMulEquiv m hc₁ hc₂ p with
    continuous_toFun := (continuous_capRestrict hc₁ hc₂ p).subtype_mk _
    continuous_invFun := (continuous_capExtend hc₁ hc₂ p).subtype_mk _ }

/-- The isomorphism `TauCeti.sphereCapDiscContinuousMulEquiv` reads a diffeomorphism `f` of the
sphere on the closed unit ball through the dilation by `sphereCapRadius c` and stereographic
projection from `p`. -/
@[simp]
theorem coe_sphereCapDiscContinuousMulEquiv_apply (p : sphere (0 : V) 1) (hc₁ : -1 < c)
    (hc₂ : c < 1) (f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
      {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((sphereCapDiscContinuousMulEquiv m p hc₁ hc₂ f :
        Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m) y :
          EuclideanSpace ℝ (Fin n)) =
      (sphereCapRadius c)⁻¹ • stereographic' n p
        ((f : Diff (𝓡 n) (sphere (0 : V) 1) m)
          ((stereographic' n p).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))))) := by
  rw [← coe_extChartAt_neg, ← coe_extChartAt_neg_symm]
  rfl

/-- The inverse of `TauCeti.sphereCapDiscContinuousMulEquiv` extends a diffeomorphism `g` of the
closed unit ball: on the complementary cap, read through stereographic projection from `p` and the
dilation by `sphereCapRadius c`, it is `g`. On the cap `{x | c ≤ ⟪p, x⟫}` it is the identity, as
every element of its target. -/
theorem sphereCapDiscContinuousMulEquiv_symm_apply_stereographic'_symm (p : sphere (0 : V) 1)
    (hc₁ : -1 < c) (hc₂ : c < 1) (g : Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((sphereCapDiscContinuousMulEquiv m p hc₁ hc₂).symm g : Diff (𝓡 n) (sphere (0 : V) 1) m)
        ((stereographic' n p).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n)))) =
      (stereographic' n p).symm (sphereCapRadius c •
        ((g : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m) y :
          EuclideanSpace ℝ (Fin n))) := by
  have hρ := sphereCapRadius_pos hc₁ hc₂
  have hy : ‖sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))‖ ≤ sphereCapRadius c := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp y.property)
  rw [← coe_extChartAt_neg_symm]
  change capExtend hc₁ hc₂ p g.property _ = _
  rw [capExtend_apply_of_ne hc₁ hc₂ _ (extChartAt_neg_symm_ne p _), extChartAt_neg_apply_symm,
    ballExtend_of_norm_le hρ hy]
  simp only [inv_smul_smul₀ hρ.ne', Subtype.coe_eta]

end TauCeti
