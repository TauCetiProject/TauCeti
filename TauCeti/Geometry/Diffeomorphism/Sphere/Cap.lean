/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.ClosedBall
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Topology
public import TauCeti.Geometry.Manifold.Diffeomorph.Extend
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Ambient
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Data.Set.Function
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ClosedBall

/-!
# Diffeomorphisms of the sphere fixed near a cap are diffeomorphisms of the disc fixed near the
boundary

Let `p` be a point of the unit sphere `Sⁿ` of an `(n + 1)`-dimensional real inner product space and
`-1 < c < 1`. The closed cap `C = {x | c ≤ ⟪p, x⟫}` about `p` and the complementary closed cap
`{x | ⟪p, x⟫ ≤ c}` share the boundary sphere `⟪p, x⟫ = c`. Stereographic projection from `p`
carries the complementary cap onto the closed ball of radius `TauCeti.sphereCapRadius c` of
`ℝⁿ` (`TauCeti.inner_stereographic'_symm_le_iff`), and a dilation carries that onto the closed unit
ball `Dⁿ`.

Conjugating by this identification turns a diffeomorphism of `Sⁿ` equal to the identity on a
neighbourhood of `C` into a diffeomorphism of `Dⁿ` equal to the identity on a neighbourhood of the
boundary sphere `∂Dⁿ`; conversely such a diffeomorphism of `Dⁿ` extends by the identity to `ℝⁿ`
(`TauCeti.closedBallExtendDiffeomorph`) and then, through the stereographic chart, to `Sⁿ`. This
file shows that this is a group isomorphism and a homeomorphism for the weak Whitney topologies,
for every smoothness exponent (`TauCeti.sphereCapDiscContinuousMulEquiv`).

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

* `TauCeti.sphereCapDiscContinuousMulEquiv m p hc₁ hc₂`: the group isomorphism and homeomorphism
  between the diffeomorphisms of `Sⁿ` equal to the identity near `{x | c ≤ ⟪p, x⟫}` and the
  diffeomorphisms of `Dⁿ` equal to the identity near `∂Dⁿ`.

## Main results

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
open scoped Manifold ContDiff InnerProductSpace EuclideanSpace TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)]

/-! ### Caps in the stereographic chart from `p` -/

/-- Stereographic projection from `p`, the preferred chart of the sphere at `-p`, is defined off
`p`. -/
private theorem extChartAt_neg_source (p : sphere (0 : V) 1) :
    (extChartAt (𝓡 n) (-p)).source = {p}ᶜ := by
  rw [extChartAt_sphere_source, neg_neg]

private theorem coe_extChartAt_neg_symm (p : sphere (0 : V) 1) :
    ⇑(extChartAt (𝓡 n) (-p)).symm = (stereographic' n p).symm := by
  rw [coe_extChartAt_sphere_symm, neg_neg]

/-- The inverse of stereographic projection from `p` never meets `p`. -/
private theorem extChartAt_neg_symm_ne (p : sphere (0 : V) 1) (w : EuclideanSpace ℝ (Fin n)) :
    (extChartAt (𝓡 n) (-p)).symm w ≠ p := by
  simpa only [neg_neg] using extChartAt_sphere_symm_ne (n := n) (-p) w

/-- Away from `p`, stereographic projection from `p` is undone by its inverse. -/
private theorem extChartAt_neg_symm_apply_apply {p x : sphere (0 : V) 1} (hx : x ≠ p) :
    (extChartAt (𝓡 n) (-p)).symm (extChartAt (𝓡 n) (-p) x) = x :=
  extChartAt_sphere_symm_apply_apply (by rwa [neg_neg])

variable {c : ℝ}

/-- The dilation by `sphereCapRadius c` maps the closed unit ball into the closed ball of radius
`sphereCapRadius c`. -/
private theorem norm_sphereCapRadius_smul_le {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖sphereCapRadius c • y‖ ≤ sphereCapRadius c := by
  rw [norm_smul, Real.norm_of_nonneg (sphereCapRadius_nonneg c)]
  exact mul_le_of_le_one_right (sphereCapRadius_nonneg c) (mem_closedBall_zero_iff.mp hy)

/-- Points of the closed unit ball come, through the dilation and inverse stereographic projection
from `p`, from points of the complementary cap. -/
private theorem extChartAt_neg_symm_smul_mem (hc₁ : -1 ≤ c) (hc₂ : c < 1)
    {p : sphere (0 : V) 1} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪(p : V), ((extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • y) : V)⟫_ℝ ≤ c := by
  rw [coe_extChartAt_neg_symm, inner_stereographic'_symm_le_iff hc₁ hc₂]
  exact norm_sphereCapRadius_smul_le hy

/-! ### Diffeomorphisms equal to the identity near the cap -/

variable {m : ℕ∞ω}

/-- Away from `p`, stereographic projection from `p` is `C^m`. -/
private theorem contMDiffAt_extChartAt_neg {p x : sphere (0 : V) 1} (hx : x ≠ p) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m (extChartAt (𝓡 n) (-p)) x :=
  contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓡 n), extChartAt_neg_source]; exact hx)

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
    {x : sphere (0 : V) 1} (hx : ⟪(p : V), x⟫_ℝ ≤ c) : ⟪(p : V), f x⟫_ℝ ≤ c :=
  f.injective.mapsTo_of_eq_self (K := {x : sphere (0 : V) 1 | ⟪(p : V), x⟫_ℝ ≤ c})
    (fun y (hy : ¬⟪(p : V), y⟫_ℝ ≤ c) ↦ Diffeomorph.apply_eq_of_mem_fixingSubgroup
      (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ hf) (not_le.mp hy).le) hx

/-- A diffeomorphism equal to the identity near the cap moves no point other than `p` to `p`. -/
private theorem apply_ne_self_of_ne (hc₂ : c < 1) {p : sphere (0 : V) 1}
    {f : Diff (𝓡 n) (sphere (0 : V) 1) m}
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    {x : sphere (0 : V) 1} (hx : x ≠ p) : f x ≠ p := fun h ↦
  hx (f.injective (h.trans (apply_self_of_mem hc₂ hf).symm))

variable [NeZero n] {g : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m}

/-! ### The two directions -/

/-- The extension of a diffeomorphism `g` of the closed unit ball, equal to the identity near the
boundary sphere, to the sphere: through stereographic projection from `p` and the dilation by
`sphereCapRadius c`, and by the identity on the cap `c ≤ ⟪p, x⟫`. -/
private noncomputable def capExtend (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    Diff (𝓡 n) (sphere (0 : V) 1) m :=
  (closedBallExtendDiffeomorph (sphereCapRadius_pos hc₁ hc₂) hg).chartExtend (I := 𝓡 n) (-p)
    (isCompact_closedBall 0 (sphereCapRadius c))
    (by rw [extChartAt_sphere_target, interior_univ]; exact subset_univ _)
    fun _ hy ↦ by
      rw [coe_closedBallExtendDiffeomorph]
      exact closedBallExtend_of_lt_norm (sphereCapRadius_pos hc₁ hc₂) (by simpa using hy)

variable {p : sphere (0 : V) 1}

/-- Off `p`, the extension of `g` to the sphere reads as its extension to `ℝⁿ` in the stereographic
chart. -/
private theorem capExtend_apply_of_ne (hc₁ : -1 < c) (hc₂ : c < 1)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    {x : sphere (0 : V) 1} (hx : x ≠ p) :
    capExtend hc₁ hc₂ p hg x = (extChartAt (𝓡 n) (-p)).symm
      (closedBallExtend (sphereCapRadius c) g (extChartAt (𝓡 n) (-p) x)) := by
  rw [capExtend, Diffeomorph.coe_chartExtend,
    chartExtend_of_mem (by rw [extChartAt_neg_source]; exact hx), coe_closedBallExtendDiffeomorph]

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
  have hρ := sphereCapRadius_pos hc₁ hc₂
  refine Diffeomorph.mem_nhdsFixingSubgroup_iff.mpr (eventually_nhdsSet_iff_forall.mpr
    fun x hx ↦ ?_)
  by_cases hxp : x = p
  · -- The open cap about `p` meets the chart only outside the ball, where `g` extends by the
    -- identity.
    subst hxp
    have hO : IsOpen {y : sphere (0 : V) 1 | c < ⟪(x : V), y⟫_ℝ} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtypeVal)
    filter_upwards [hO.mem_nhds (by simpa [real_inner_self_eq_norm_sq] using hc₂)] with y hy
    rw [capExtend, Diffeomorph.coe_chartExtend, coe_closedBallExtendDiffeomorph]
    refine chartExtend_eq_self (K := closedBall 0 (sphereCapRadius c))
      (fun w hw ↦ closedBallExtend_of_lt_norm hρ (by simpa using hw)) ?_
    rintro ⟨w, hw, rfl⟩
    rw [coe_extChartAt_neg_symm, lt_inner_stereographic'_symm_iff hc₁.le hc₂] at hy
    exact (mem_closedBall_zero_iff.mp hw).not_gt hy
  · -- Elsewhere on the cap, the extension of `g` to `ℝⁿ` is the identity near the chart image.
    have hxσ : sphereCapRadius c ≤ ‖extChartAt (𝓡 n) (-p) x‖ := by
      rw [← le_inner_stereographic'_symm_iff hc₂ p, ← coe_extChartAt_neg_symm,
        extChartAt_neg_symm_apply_apply hxp]
      exact hx
    have hsrc : {p}ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hxp
    have hcont : ContinuousAt (extChartAt (𝓡 n) (-p)) x :=
      (continuousOn_extChartAt (-p)).continuousAt (by rwa [extChartAt_neg_source])
    filter_upwards [hsrc, hcont.eventually (closedBallExtend_eventuallyEq_id hρ hg hxσ)]
      with y hy hy'
    rw [capExtend_apply_of_ne hc₁ hc₂ hg hy, hy', id, extChartAt_neg_symm_apply_apply hy]

/-! ### Restriction to the complementary cap -/

/-- A self-map `f` of the sphere read on the closed ball of radius `1` of `ℝⁿ` through the dilation
by `sphereCapRadius c` and stereographic projection from `p`. -/
private noncomputable def capRestrictFun (c : ℝ) (p : sphere (0 : V) 1)
    (f : sphere (0 : V) 1 → sphere (0 : V) 1) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (sphereCapRadius c)⁻¹ • extChartAt (𝓡 n) (-p)
    (f ((extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • y)))

/-- The inclusion of the closed unit ball as the complementary cap `⟪p, x⟫ ≤ c` of the sphere: the
dilation by `sphereCapRadius c` followed by inverse stereographic projection from `p`. -/
private noncomputable def capInclusion (c : ℝ) (p : sphere (0 : V) 1) :
    C^m⟮𝓡∂ n, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1; 𝓡 n, sphere (0 : V) 1⟯ :=
  ⟨fun y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))),
    (contMDiff_extChartAt_sphere_symm (-p)).comp
      ((contMDiff_const (I' := 𝓘(ℝ)) (c := sphereCapRadius c)).smul
        contMDiff_subtypeVal_closedBall)⟩

private theorem coe_capInclusion (c : ℝ) (p : sphere (0 : V) 1) :
    ⇑(capInclusion (m := m) (n := n) c p) = fun y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))) :=
  rfl

private theorem capInclusion_apply (c : ℝ) (p : sphere (0 : V) 1)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    capInclusion (m := m) c p y =
      (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))) :=
  rfl

variable {f f' : Diff (𝓡 n) (sphere (0 : V) 1) m}

omit [NeZero n] in
private theorem capRestrictFun_mem (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    capRestrictFun c p f y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  set x := (extChartAt (𝓡 n) (-p)).symm (sphereCapRadius c • y)
  have hρ := sphereCapRadius_pos hc₁ hc₂
  have hfx := apply_ne_self_of_ne hc₂ hf (extChartAt_neg_symm_ne p (sphereCapRadius c • y))
  have hle : ‖extChartAt (𝓡 n) (-p) (f x)‖ ≤ sphereCapRadius c := by
    rw [← inner_stereographic'_symm_le_iff hc₁.le hc₂ p, ← coe_extChartAt_neg_symm,
      extChartAt_neg_symm_apply_apply hfx]
    exact inner_apply_le hf (extChartAt_neg_symm_smul_mem hc₁.le hc₂ hy)
  rw [mem_closedBall_zero_iff, capRestrictFun, norm_inv_smul_of_nonneg hρ.le]
  exact (div_le_one hρ).mpr hle

omit [NeZero n] in
private theorem capRestrictFun_capRestrictFun (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf' : f' ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    (y : EuclideanSpace ℝ (Fin n)) :
    capRestrictFun c p f (capRestrictFun c p f' y) = capRestrictFun c p (f ∘ f') y := by
  have hfx := apply_ne_self_of_ne hc₂ hf' (extChartAt_neg_symm_ne p (sphereCapRadius c • y))
  rw [capRestrictFun, capRestrictFun, smul_inv_smul₀ (sphereCapRadius_pos hc₁ hc₂).ne',
    extChartAt_neg_symm_apply_apply hfx]
  rfl

omit [NeZero n] in
private theorem capRestrictFun_id (hc₁ : -1 < c) (hc₂ : c < 1) (y : EuclideanSpace ℝ (Fin n)) :
    capRestrictFun c p (id : sphere (0 : V) 1 → sphere (0 : V) 1) y = y := by
  rw [capRestrictFun, id, extChartAt_sphere_apply_symm_apply,
    inv_smul_smul₀ (sphereCapRadius_pos hc₁ hc₂).ne']

/-- Read on the closed unit ball, a diffeomorphism of the sphere equal to the identity near the
cap is `C^m`. -/
private theorem contMDiff_capRestrictFun (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m
      fun y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        capRestrictFun c p f (y : EuclideanSpace ℝ (Fin n)) := by
  have h₁ := ContMDiffMap.contMDiff (capInclusion (m := m) (n := n) c p)
  rw [coe_capInclusion] at h₁
  intro y
  have hfy := apply_ne_self_of_ne hc₂ hf
    (extChartAt_neg_symm_ne p (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))))
  exact (contMDiffAt_const (I' := 𝓘(ℝ)) (c := (sphereCapRadius c)⁻¹)).smul
    ((contMDiffAt_extChartAt_neg hfy).comp y (f.contMDiff.contMDiffAt.comp y (h₁ y)))

/-- The restriction of a diffeomorphism of the sphere equal to the identity near the cap
`c ≤ ⟪p, x⟫` to the complementary cap, read on the closed unit ball. -/
private noncomputable def capRestrict (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m where
  toFun y := ⟨capRestrictFun c p f y, capRestrictFun_mem hc₁ hc₂ hf y.property⟩
  invFun y := ⟨capRestrictFun c p ⇑(f⁻¹) y, capRestrictFun_mem hc₁ hc₂ (inv_mem hf) y.property⟩
  left_inv y := Subtype.ext <| by
    rw [Subtype.coe_mk, Subtype.coe_mk, capRestrictFun_capRestrictFun hc₁ hc₂ hf,
      Diffeomorph.coe_inv, ← Diffeomorph.coe_trans, Diffeomorph.self_trans_symm,
      Diffeomorph.coe_refl, capRestrictFun_id hc₁ hc₂]
  right_inv y := Subtype.ext <| by
    rw [Subtype.coe_mk, Subtype.coe_mk, capRestrictFun_capRestrictFun hc₁ hc₂ (inv_mem hf),
      Diffeomorph.coe_inv, ← Diffeomorph.coe_trans, Diffeomorph.symm_trans_self,
      Diffeomorph.coe_refl, capRestrictFun_id hc₁ hc₂]
  contMDiff_toFun := contMDiff_iff_comp_subtypeVal_closedBall.mpr
    (contMDiff_capRestrictFun hc₂ hf)
  contMDiff_invFun := contMDiff_iff_comp_subtypeVal_closedBall.mpr
    (contMDiff_capRestrictFun hc₂ (inv_mem hf))

private theorem coe_capRestrict_apply (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (capRestrict hc₁ hc₂ p hf y : EuclideanSpace ℝ (Fin n)) = capRestrictFun c p f y :=
  rfl

private theorem capRestrict_mem (hc₁ : -1 < c) (hc₂ : c < 1)
    (hf : f ∈ Diffeomorph.nhdsFixingSubgroup {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    capRestrict hc₁ hc₂ p hf ∈ Diffeomorph.nhdsFixingSubgroup
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hρ := sphereCapRadius_pos hc₁ hc₂
  refine Diffeomorph.mem_nhdsFixingSubgroup_iff.mpr (eventually_nhdsSet_iff_forall.mpr
    fun y hy ↦ ?_)
  rw [boundary_closedBall (n := n), mem_preimage, mem_sphere_zero_iff_norm] at hy
  -- The point of the sphere over `y` lies on the boundary of the cap, where `f` is the identity.
  have hjC : c ≤ ⟪(p : V), (capInclusion (m := m) c p y : V)⟫_ℝ := by
    rw [capInclusion_apply, coe_extChartAt_neg_symm, le_inner_stereographic'_symm_iff hc₂,
      norm_smul, Real.norm_of_nonneg hρ.le, hy, mul_one]
  have hf' := (Diffeomorph.mem_nhdsFixingSubgroup_iff.mp hf).filter_mono (nhds_le_nhdsSet hjC)
  filter_upwards [(map_continuous (capInclusion (m := m) (n := n) c p)).continuousAt.eventually hf']
    with z hz
  refine Subtype.ext ?_
  rw [coe_capRestrict_apply hc₁ hc₂, capRestrictFun, ← capInclusion_apply (m := m), hz,
    capInclusion_apply, extChartAt_sphere_apply_symm_apply, inv_smul_smul₀ hρ.ne']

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
    · rw [closedBallExtend_of_norm_le hρ hxρ, coe_capRestrict_apply hc₁ hc₂, capRestrictFun,
        smul_inv_smul₀ hρ.ne', smul_inv_smul₀ hρ.ne', extChartAt_neg_symm_apply_apply hx,
        extChartAt_neg_symm_apply_apply (apply_ne_self_of_ne hc₂ f.property hx)]
    · rw [closedBallExtend_of_lt_norm hρ hxρ, extChartAt_neg_symm_apply_apply hx]
      refine (Diffeomorph.apply_eq_of_mem_fixingSubgroup
        (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ f.property) ?_).symm
      rw [mem_ofPred_eq, ← extChartAt_neg_symm_apply_apply (n := n) hx, coe_extChartAt_neg_symm]
      exact ((lt_inner_stereographic'_symm_iff hc₁.le hc₂ p _).mpr hxρ).le
  right_inv g := by
    have hρ := sphereCapRadius_pos hc₁ hc₂
    refine Subtype.ext (Diffeomorph.ext fun y ↦ Subtype.ext ?_)
    dsimp only
    rw [coe_capRestrict_apply hc₁ hc₂, capRestrictFun,
      capExtend_apply_of_ne (V := V) (n := n) hc₁ hc₂ _ (extChartAt_neg_symm_ne p _),
      extChartAt_sphere_apply_symm_apply, extChartAt_sphere_apply_symm_apply,
      closedBallExtend_of_norm_le hρ (norm_sphereCapRadius_smul_le y.property),
      inv_smul_smul₀ hρ.ne']
    congr 2
    exact Subtype.ext (inv_smul_smul₀ hρ.ne' _)
  map_mul' f f' := by
    refine Subtype.ext (Diffeomorph.ext fun y ↦ Subtype.ext ?_)
    simp only [Subgroup.coe_mul, Diffeomorph.mul_apply, coe_capRestrict_apply hc₁ hc₂]
    rw [capRestrictFun_capRestrictFun hc₁ hc₂ f'.property, Diffeomorph.coe_mul]

/-! ### Continuity -/

-- The weak Whitney topology on diffeomorphisms needs a compact sphere, hence a finite-dimensional
-- ambient space. Instance search cannot derive this from `Fact (finrank ℝ V = n + 1)`, so the
-- statements below supply it through `letI`, and callers need no further instance.

/-- Restricting to the complementary cap is continuous: read in the ambient space of the disc, it is
postcomposition of a continuous family of `V`-valued maps with stereographic projection, which is
analytic off the hyperplane `⟪p, z⟫ = 1`. -/
private theorem continuous_capRestrict (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
    Continuous fun f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
        {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} ↦ capRestrict hc₁ hc₂ p f.property := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  rw [Diffeomorph.continuous_weakWhitney_iff,
    ContMDiffMap.isEmbedding_subtypeValClosedBall_comp.continuous_iff]
  -- Stereographic projection from `p` is the restriction of a map `κ` of `V`, analytic on `W`.
  obtain ⟨κ, W, hW, hκ, hpre, heq⟩ :=
    exists_contDiffOn_and_eqOn_comp_coe_extChartAt_sphere (n := n) (-p)
  have hf : Continuous fun f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
      {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} ↦
        (f : Diff (𝓡 n) (sphere (0 : V) 1) m).toContMDiffMap :=
    Diffeomorph.continuous_toContMDiffMap.comp continuous_subtypeVal
  have hh := (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney coeSphereMap).comp
    (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (hf.prodMk (continuous_const (y := capInclusion c p))))
  -- The values avoid `p`, the pole of the projection.
  have hmem (f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
      {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
      (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (f : Diff (𝓡 n) (sphere (0 : V) 1) m) (capInclusion (m := m) c p y) ∈
        (extChartAt (𝓡 n) (-p)).source := by
    rw [extChartAt_neg_source, capInclusion_apply]
    exact apply_ne_self_of_ne hc₂ f.property (extChartAt_neg_symm_ne p _)
  refine ContMDiffMap.continuous_of_coe_eq_comp (κ := fun z : V ↦ (sphereCapRadius c)⁻¹ • κ z) hW
    ((hκ.of_le le_top).const_smul _) hh (fun f y ↦ ?_) fun f ↦ ?_
  · simpa only [Function.comp_apply, ContMDiffMap.comp_apply, coeSphereMap_apply,
      Diffeomorph.coe_toContMDiffMap, ← hpre, mem_preimage] using hmem f y
  · funext y
    simp only [Function.comp_apply, ContMDiffMap.comp_apply,
      ContMDiffMap.subtypeValClosedBall_apply, Diffeomorph.coe_toContMDiffMap,
      coe_capRestrict_apply hc₁ hc₂, capRestrictFun, coeSphereMap_apply]
    rw [← capInclusion_apply (m := m)]
    exact congrArg _ (heq (hmem f y)).symm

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
      contMDiff_coe_sphere.comp ((contMDiff_extChartAt_sphere_symm (-p)).comp
        (contDiff_id.const_smul _).contMDiff)⟩
  let B : C^m⟮𝓡 n, (⟨{p}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens (sphere (0 : V) 1));
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ :=
    ⟨fun x ↦ (sphereCapRadius c)⁻¹ • extChartAt (𝓡 n) (-p) x, fun x ↦
      (contMDiffAt_const (I' := 𝓘(ℝ)) (c := (sphereCapRadius c)⁻¹)).smul
        ((contMDiffAt_extChartAt_neg x.property).comp x contMDiff_subtypeVal.contMDiffAt)⟩
  -- `B` is a local bundled map, whose coercion is its underlying function by definition; the
  -- smoothness proof elaborates the function as a pointwise product, so `coeFn_mk` does not match.
  have hB (x) : B x = (sphereCapRadius c)⁻¹ • extChartAt (𝓡 n) (-p) x := rfl
  -- The gluing of `g` with the identity along the boundary sphere, as a `C^m` map of `ℝⁿ`.
  let Ext (g : Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
      C^m⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n);
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n)⟯ :=
    ⟨extend Subtype.val ⇑(ContMDiffMap.subtypeValClosedBall.comp
        (g : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m).toContMDiffMap) id,
      (ContMDiffMap.contDiff_extend_closedBall _ contDiff_id
        (eventually_subtypeValClosedBall_comp_eq_of_mem_nhdsFixingSubgroup g.property)).contMDiff⟩
  have hExt : Continuous Ext := ContMDiffMap.continuous_extend_closedBall
    ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney _).comp
      (Diffeomorph.continuous_toContMDiffMap.comp continuous_subtypeVal)) contDiff_id
    (fun g ↦ eventually_subtypeValClosedBall_comp_eq_of_mem_nhdsFixingSubgroup g.property)
    fun _ ↦ rfl
  refine ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney A).comp
    (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (hExt.prodMk (continuous_const (y := B))))).congr fun g ↦ ContMDiffMap.ext fun x ↦ ?_
  have hx : (x : sphere (0 : V) 1) ≠ p := x.property
  simp only [Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.restrict_apply,
    coeSphereMap_apply, Diffeomorph.coe_toContMDiffMap,
    capExtend_apply_of_ne hc₁ hc₂ g.property hx]
  simp only [A, hB, Ext, ContMDiffMap.coeFn_mk, ContMDiffMap.coe_subtypeValClosedBall_comp,
    Diffeomorph.coe_toContMDiffMap, closedBallExtend_def]

/-- Extending from the disc is continuous: away from `p` by
`continuous_restrict_capExtend_compl`, and near the cap every extension is the identity. The weak
Whitney topology on the `V`-valued maps of the sphere is local. -/
private theorem continuous_capExtend (hc₁ : -1 < c) (hc₂ : c < 1) (p : sphere (0 : V) 1) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
    Continuous fun g : Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
        ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ↦
      capExtend (V := V) hc₁ hc₂ p g.property := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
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
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
    Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
        {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ} ≃ₜ*
      Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
        ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
  { sphereCapDiscMulEquiv m hc₁ hc₂ p with
    continuous_toFun := (continuous_capRestrict hc₁ hc₂ p).subtype_mk _
    continuous_invFun := (continuous_capExtend hc₁ hc₂ p).subtype_mk _ }

/-- The isomorphism `TauCeti.sphereCapDiscContinuousMulEquiv` is, by definition, restriction to
the complementary cap. -/
private theorem coe_sphereCapDiscContinuousMulEquiv (p : sphere (0 : V) 1) (hc₁ : -1 < c)
    (hc₂ : c < 1) (f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
      {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ}) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
    (sphereCapDiscContinuousMulEquiv m p hc₁ hc₂ f :
        Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m) =
      capRestrict hc₁ hc₂ p f.property :=
  rfl

/-- The isomorphism `TauCeti.sphereCapDiscContinuousMulEquiv` reads a diffeomorphism `f` of the
sphere on the closed unit ball through the dilation by `sphereCapRadius c` and stereographic
projection from `p`. -/
@[simp]
theorem coe_sphereCapDiscContinuousMulEquiv_apply (p : sphere (0 : V) 1) (hc₁ : -1 < c)
    (hc₂ : c < 1) (f : Diffeomorph.nhdsFixingSubgroup (I := 𝓡 n) (n := m)
      {x : sphere (0 : V) 1 | c ≤ ⟪(p : V), x⟫_ℝ})
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
    ((sphereCapDiscContinuousMulEquiv m p hc₁ hc₂ f :
        Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m) y :
          EuclideanSpace ℝ (Fin n)) =
      (sphereCapRadius c)⁻¹ • stereographic' n p
        ((f : Diff (𝓡 n) (sphere (0 : V) 1) m)
          ((stereographic' n p).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n))))) := by
  rw [coe_sphereCapDiscContinuousMulEquiv, coe_capRestrict_apply, capRestrictFun,
    coe_extChartAt_sphere, coe_extChartAt_neg_symm, neg_neg]

/-- The inverse of `TauCeti.sphereCapDiscContinuousMulEquiv` extends a diffeomorphism `g` of the
closed unit ball: on the complementary cap, read through stereographic projection from `p` and the
dilation by `sphereCapRadius c`, it is `g`. On the cap `{x | c ≤ ⟪p, x⟫}` it is the identity, as
every element of its target. -/
@[simp]
theorem sphereCapDiscContinuousMulEquiv_symm_apply_stereographic'_symm (p : sphere (0 : V) 1)
    (hc₁ : -1 < c) (hc₂ : c < 1) (g : Diffeomorph.nhdsFixingSubgroup (I := 𝓡∂ n) (n := m)
      ((𝓡∂ n).boundary (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
    ((sphereCapDiscContinuousMulEquiv m p hc₁ hc₂).symm g : Diff (𝓡 n) (sphere (0 : V) 1) m)
        ((stereographic' n p).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n)))) =
      (stereographic' n p).symm (sphereCapRadius c •
        ((g : Diff (𝓡∂ n) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) m) y :
          EuclideanSpace ℝ (Fin n))) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  set e := sphereCapDiscContinuousMulEquiv (n := n) m p hc₁ hc₂
  set F : Diff (𝓡 n) (sphere (0 : V) 1) m := ↑(e.symm g)
  -- Read `g = e (e.symm g)` through the forward formula and undo the dilation and projection.
  have h := coe_sphereCapDiscContinuousMulEquiv_apply p hc₁ hc₂ (e.symm g) y
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  have hsrc : F ((stereographic' n p).symm (sphereCapRadius c • (y : EuclideanSpace ℝ (Fin n)))) ∈
      (stereographic' n p).source := by
    rw [stereographic'_source, ← coe_extChartAt_neg_symm]
    exact apply_ne_self_of_ne hc₂ (e.symm g).property (extChartAt_neg_symm_ne p _)
  rw [h, smul_inv_smul₀ (sphereCapRadius_pos hc₁ hc₂).ne', (stereographic' n p).left_inv hsrc]

end TauCeti
