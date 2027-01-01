/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Negative gradient trajectories of a pullback along a Riemannian submersion

Let `f : M → N` be a Riemannian submersion and `g : N → ℝ` a `C²` function. The gradient of the
pullback `g ∘ f` is the horizontal lift of the gradient of `g`
(`TauCeti.IsRiemannianSubmersion.mgradient_comp`). This file draws the consequences for the
negative gradient flows `V = -grad (g ∘ f)` on `M` and `W = -grad g` on `N`. For a Morse function
`g` on the base of a fibre bundle, `g ∘ f` is the Morse–Bott function whose critical submanifolds
are the fibres over the critical points of `g`, used to compare Morse–Bott and Morse homology of
fibre bundles. The results here describe its trajectories: each is determined by its projection,
a trajectory of `W`, and its value at time `0` in a fibre. For convergence assume that
both manifolds are boundaryless. A trajectory of `V` over a trajectory of `W` running from a
nondegenerate critical point `x` of `g` to another one `y` converges
exponentially fast to a point of the fibre over `y` as `t → ∞`, and to a point of the fibre over
`x` as `t → -∞`, when it stays in a compact set.

* **Projection.** `f` maps integral curves of `V` to integral curves of `W`, for which it
  suffices that `g` is differentiable along the projected curve
  (`TauCeti.IsRiemannianSubmersion.isMIntegralCurveOn_comp`), so the maximal flow of `V` covers
  that of `W` (`TauCeti.IsRiemannianSubmersion.apply_maximalIntegralCurve`). Since `df` is an
  isometry on horizontal vectors, a trajectory of `V` and its projection have the same speed, so
  the same Riemannian length on every time interval
  (`TauCeti.IsRiemannianSubmersion.pathELength_maximalIntegralCurve`).
* **Lifting.** When `V` is complete, as on a compact boundaryless `M`, the global trajectories of
  `V` correspond bijectively to the pairs of a global trajectory `c` of `W` and a point of the fibre
  over `c 0` (`TauCeti.IsRiemannianSubmersion.liftIntegralCurveEquiv`): a trajectory `γ` of `V`
  goes to `(f ∘ γ, γ 0)`, and `(c, z)` to the trajectory of `V` through `z`, which lies over `c`.
* **Convergence into the critical fibres.** If the trajectory of `W` through `f z` converges to a
  nondegenerate critical point `x` of `g` and the forward trajectory of `V` through `z` stays in a
  compact set, then the latter converges to a point of `f ⁻¹' {x}`, exponentially fast in the
  Riemannian distance (`TauCeti.IsRiemannianSubmersion.` +
  `exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp`), and
  the same holds for backward trajectories (`TauCeti.IsRiemannianSubmersion.` +
  `exists_tendsto_atBot_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp`).
  The critical fibre need not be a single point, so the Morse decay estimates do not apply to `V`
  directly. Instead the tail length of the lift equals that of the base trajectory, which the
  Łojasiewicz inequality at `x` bounds by `K * sqrt (g (c t) - g x)` (`TauCeti.` +
  `IsRiemannianSubmersion.exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient_comp`),
  and a curve whose tail lengths tend to zero converges to each of its cluster points
  (`TauCeti.Manifold.tendsto_of_mapClusterPt_of_forall_pathELength_le`).
* **Stable and unstable sets of the critical fibres.** On a compact `M`, the points whose
  trajectory converges in forward, respectively backward, time into the fibre over a nondegenerate
  critical point `x` are exactly the preimage of the stable, respectively unstable, set of `x`
  (`TauCeti.IsRiemannianSubmersion.setOf_exists_tendsto_maximalIntegralCurve_neg_mgradient_comp`,
  `TauCeti.IsRiemannianSubmersion.` +
  `setOf_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp`).

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the Morse–Bott function pulled back from the base of a
  fibre bundle).
* B. O'Neill, *The fundamental equations of a submersion*, Michigan Math. J. 13 (1966),
  459–469, §1.
-/

public section

open Bundle Filter Function Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti

namespace IsRiemannianSubmersion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {g : N → ℝ}

/-! ### Projection of trajectories -/

section Projection

variable [IsManifold I 1 M] [IsManifold J 1 N] (h : IsRiemannianSubmersion I J f)
include h

/-- **Trajectories project to trajectories.** A Riemannian submersion `f` maps an integral curve
of `-grad (g ∘ f)` to an integral curve of `-grad g` if `g` is differentiable at the points of the
projected curve. -/
theorem isMIntegralCurveOn_comp {γ : ℝ → M} {s : Set ℝ}
    (hg : ∀ t ∈ s, MDifferentiableAt J 𝓘(ℝ) g (f (γ t)))
    (hγ : IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) s) :
    IsMIntegralCurveOn (f ∘ γ) (-mgradient J g) s :=
  hγ.map_of_mfderiv_eq (W := -mgradient J g)
    (fun _ _ ↦ h.isSubmersion.contMDiff.mdifferentiableAt (by simp))
    fun t ht ↦ h.mfderiv_neg_mgradient_comp (hg t ht)

/-- A Riemannian submersion `f` maps a global integral curve of `-grad (g ∘ f)` to a global
integral curve of `-grad g` if `g` is differentiable at the points of the projected curve. -/
theorem isMIntegralCurve_comp {γ : ℝ → M}
    (hg : ∀ t, MDifferentiableAt J 𝓘(ℝ) g (f (γ t)))
    (hγ : IsMIntegralCurve γ (-mgradient I (g ∘ f))) :
    IsMIntegralCurve (f ∘ γ) (-mgradient J g) :=
  isMIntegralCurve_iff_isMIntegralCurveOn.2
    (h.isMIntegralCurveOn_comp (fun t _ ↦ hg t) (isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ))

/-- The maximal trajectory of `-grad (g ∘ f)` through `z` exists at most as long as the maximal
trajectory of `-grad g` through `f z`. It suffices that `g` is differentiable at the points of
`f ∘ γ` for each solution `γ` through `z` on an open interval around time `0`. -/
theorem maximalIntegralCurveInterval_subset {z : M}
    (hg : ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) (Ioo a b) →
      γ 0 = z → 0 ∈ Ioo a b → ∀ t ∈ Ioo a b, MDifferentiableAt J 𝓘(ℝ) g (f (γ t))) :
    maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ⊆
      maximalIntegralCurveInterval (-mgradient J g) (f z) := by
  intro t ht
  obtain ⟨γ, a, b, hγ, hz, h0, ht', -⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  exact (h.isMIntegralCurveOn_comp (hg γ a b hγ hz h0) hγ).subset_maximalIntegralCurveInterval
    h0 (congrArg f hz) ht'

end Projection

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The pullback of a `C²` function along a Riemannian submersion is `C²`. -/
private theorem contMDiff_comp (h : IsRiemannianSubmersion I J f) (hg : ContMDiff J 𝓘(ℝ) 2 g) :
    ContMDiff I 𝓘(ℝ) 2 (g ∘ f) :=
  hg.comp (h.isSubmersion.contMDiff.of_le (by simp))

section Flow

variable [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [T2Space N]
  (h : IsRiemannianSubmersion I J f)
include h

section

variable [IsManifold I 1 M]

/-- **The flow of the lifted field covers the flow on the base.** Along the maximal trajectory of
`-grad (g ∘ f)` through `z`, the projection `f` agrees with the maximal trajectory of `-grad g`
through `f z`. -/
theorem apply_maximalIntegralCurve (hg : ContMDiff J 𝓘(ℝ) 2 g) {z : M} {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    f (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) =
      maximalIntegralCurve (-mgradient J g) (f z) t := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  have hg1 : MDifferentiable J 𝓘(ℝ) g := hg.mdifferentiable (by norm_num)
  simpa only [flowOf_apply] using
    (h.isSubmersion.contMDiff.mdifferentiable (by simp)).apply_flowOf
      (X := -mgradient I (g ∘ f)) (contMDiff_neg_mgradient_one hg)
      (fun _ ↦ h.mfderiv_neg_mgradient_comp (hg1 _)) (mem_flowDomain.2 ht)

/-- **Trajectories of a complete lifted field lie over trajectories on the base.** If
`-grad (g ∘ f)` is complete, the projection of its maximal trajectory through `z` is the maximal
trajectory of `-grad g` through `f z`. -/
theorem comp_maximalIntegralCurve (hg : ContMDiff J 𝓘(ℝ) 2 g)
    (hV : IsCompleteVectorField (-mgradient I (g ∘ f))) (z : M) :
    f ∘ maximalIntegralCurve (-mgradient I (g ∘ f)) z =
      maximalIntegralCurve (-mgradient J g) (f z) :=
  funext fun t ↦ h.apply_maximalIntegralCurve hg (hV.mem_maximalIntegralCurveInterval z t)

/-- **Lifting a trajectory through a point of the fibre.** If `-grad (g ∘ f)` is complete, then
for every global trajectory `c` of `-grad g` and every point `z` of the fibre over `c 0`, the
maximal trajectory of `-grad (g ∘ f)` through `z` lies over `c`. -/
theorem comp_maximalIntegralCurve_of_isMIntegralCurve (hg : ContMDiff J 𝓘(ℝ) 2 g)
    (hV : IsCompleteVectorField (-mgradient I (g ∘ f))) {c : ℝ → N}
    (hc : IsMIntegralCurve c (-mgradient J g)) {z : M} (hz : f z = c 0) :
    f ∘ maximalIntegralCurve (-mgradient I (g ∘ f)) z = c := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  rw [h.comp_maximalIntegralCurve hg hV, hz]
  -- The prescribed curve relates the unit field on the line to the negative gradient.
  simp only [isMIntegralCurve_iff_curveVelocity_eq, curveVelocity_apply, forall_and] at hc
  have hd : MDifferentiable 𝓘(ℝ) J c := hc.1
  funext t
  rw [← flowOf_apply]
  simpa only [flowOf_const, smul_eq_mul, mul_one, zero_add] using
    (hd.apply_flowOf (contMDiff_neg_mgradient_one hg) hc.2
      ((isCompleteVectorField_const (1 : ℝ)).mem_flowDomain t 0)).symm

/-- **Limits of lifted trajectories project to limits on the base.** If the trajectory
through `z` exists eventually along `l` and tends to `z'`, then the maximal trajectory on the
base through `f z` tends to `f z'` along `l`. -/
theorem tendsto_maximalIntegralCurve_of_tendsto (hg : ContMDiff J 𝓘(ℝ) 2 g)
    {l : Filter ℝ} {z z' : M}
    (hdom : ∀ᶠ t in l, t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z)
    (hγ : Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) l (𝓝 z')) :
    Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) l (𝓝 (f z')) :=
  ((h.isSubmersion.contMDiff.continuous.tendsto z').comp hγ).congr'
    (hdom.mono fun _ ht ↦ h.apply_maximalIntegralCurve hg ht)

end

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- **A lifted trajectory has the length of its projection.** On every time interval within its
interval of existence, the maximal trajectory of `-grad (g ∘ f)` through `z` has the same
Riemannian length as the maximal trajectory of `-grad g` through `f z`: their speeds are the
lengths of the gradients, which agree since `df` is isometric on horizontal vectors. -/
theorem pathELength_maximalIntegralCurve
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {z : M} {a b : ℝ}
    (hab : Icc a b ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) a b =
      Manifold.pathELength J (maximalIntegralCurve (-mgradient J g) (f z)) a b := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hg1 : MDifferentiable J 𝓘(ℝ) g := hg.mdifferentiable (by norm_num)
  rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo,
    pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have htV : t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z :=
    hab (Ioo_subset_Icc_self ht)
  have htW := h.maximalIntegralCurveInterval_subset (fun _ _ _ _ _ _ _ _ ↦ hg1 _) htV
  simp only [curveVelocity_maximalIntegralCurve_neg_mgradient (h.contMDiff_comp hg) htV,
    curveVelocity_maximalIntegralCurve_neg_mgradient hg htW, ← ofReal_norm, norm_neg,
    h.norm_mgradient_comp (hg1 _)]
  rw [h.apply_maximalIntegralCurve hg htV]

/-! ### Lifting trajectories -/

/-- **Horizontal lifting of trajectories.** If `-grad (g ∘ f)` is complete, as on a compact
boundaryless manifold, its global trajectories correspond to the pairs of a global trajectory `c` of
`-grad g` and a point of the fibre of `f` over `c 0`: a trajectory `γ` corresponds to
`(f ∘ γ, γ 0)`, and `(c, z)` to the maximal trajectory through `z`, which lies over `c`. -/
def liftIntegralCurveEquiv (hg : ContMDiff J 𝓘(ℝ) 2 g)
    (hV : IsCompleteVectorField (-mgradient I (g ∘ f))) :
    {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))} ≃
      Σ c : {c : ℝ → N // IsMIntegralCurve c (-mgradient J g)}, f ⁻¹' {c.val 0} where
  toFun γ := ⟨⟨f ∘ γ.val, by
    have : IsManifold J 1 N := IsManifold.of_le one_le_two
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    exact h.isMIntegralCurve_comp (fun _ ↦ hg.mdifferentiable (by norm_num) _) γ.property⟩,
    ⟨γ.val 0, rfl⟩⟩
  invFun p := ⟨maximalIntegralCurve (-mgradient I (g ∘ f)) p.2,
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    isMIntegralCurve_maximalIntegralCurve_of_eq_univ
      (contMDiff_neg_mgradient_one (h.contMDiff_comp hg))
      (hV.maximalIntegralCurveInterval_eq_univ _)⟩
  left_inv γ := by
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    exact Subtype.ext (funext (γ.property.maximalIntegralCurve_eq
      (fun _ ↦ contMDiff_neg_mgradient_one (h.contMDiff_comp hg) _)))
  right_inv p := Sigma.subtype_ext
    (Subtype.ext
      (h.comp_maximalIntegralCurve_of_isMIntegralCurve hg hV p.1.property p.2.property))
    maximalIntegralCurve_zero

/-- The trajectory on the base attached to a lifted trajectory is its projection. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_fst (hg : ContMDiff J 𝓘(ℝ) 2 g)
    (hV : IsCompleteVectorField (-mgradient I (g ∘ f)))
    (γ : {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))}) :
    ((h.liftIntegralCurveEquiv hg hV γ).1 : ℝ → N) = f ∘ γ :=
  (rfl)

/-- The fibre point attached to a lifted trajectory is its value at time `0`. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_snd (hg : ContMDiff J 𝓘(ℝ) 2 g)
    (hV : IsCompleteVectorField (-mgradient I (g ∘ f)))
    (γ : {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))}) :
    ((h.liftIntegralCurveEquiv hg hV γ).2 : M) = γ.val 0 :=
  (rfl)

/-- The lift of a trajectory `c` on the base through a point `z` of the fibre over `c 0` is the
maximal trajectory of `-grad (g ∘ f)` through `z`. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_symm (hg : ContMDiff J 𝓘(ℝ) 2 g)
    (hV : IsCompleteVectorField (-mgradient I (g ∘ f)))
    (p : Σ c : {c : ℝ → N // IsMIntegralCurve c (-mgradient J g)}, f ⁻¹' {c.val 0}) :
    ((h.liftIntegralCurveEquiv hg hV).symm p : ℝ → M) =
      maximalIntegralCurve (-mgradient I (g ∘ f)) p.2 :=
  (rfl)

end Flow

/-! ### Convergence into the critical fibres -/

section Convergence

variable [IsManifold I 2 M] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [T2Space M] [BoundarylessManifold I M] [T2Space N] [BoundarylessManifold J N]
  (h : IsRiemannianSubmersion I J f)
include h

omit [BoundarylessManifold I M] in
/-- **The tail length of a lifted trajectory is controlled by the energy on the base.** If the
maximal trajectory `c` of `-grad g` through `f z` converges to a nondegenerate critical point `x`
of `g`, and the maximal trajectory `γ` of `-grad (g ∘ f)` through `z` exists for all positive
time, then for some `K > 0` and all large `t`, every piece of `γ` starting at time `t` has
Riemannian length at most `K * sqrt (g (c t) - g x)`. -/
theorem exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient_comp
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : N} (hx : IsManifoldNondegenerateCriticalPoint J g x)
    {z : M} (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atTop (𝓝 x))
    (hIci : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) t s ≤
        ENNReal.ofReal (K * √(g (maximalIntegralCurve (-mgradient J g) (f z) t) - g x)) := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  obtain ⟨K, hK, hlen⟩ :=
    exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient hx.mem_criticalPoints
      hx.exists_mul_abs_sub_le_norm_mgradient_sq hconv hg
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlen, eventually_ge_atTop 0] with t ht ht0 s
  rw [h.pathELength_maximalIntegralCurve hg fun r hr ↦ hIci (ht0.trans hr.1)]
  exact ht s

/-- **Lifted trajectories converge exponentially fast into the critical fibre.** Let the maximal
trajectory `c` of `-grad g` through `f z` converge to a nondegenerate critical point `x` of `g`,
and let the forward maximal trajectory `γ` of `-grad (g ∘ f)` through `z` stay in a compact set
`K`. Then `γ` converges to a point `z'` of `K` in the fibre over `x`, and the Riemannian distance
from `γ t` to `z'` is at most `C * exp (-μ * t)` for some `μ, C > 0` and all large `t`. -/
theorem exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : N} (hx : IsManifoldNondegenerateCriticalPoint J g x)
    {z : M} (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atTop (𝓝 x))
    {K : Set M} (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I (g ∘ f)) z)
      (maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Ici 0) K) :
    ∃ z' ∈ K, f z' = x ∧
      Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atTop (𝓝 z') ∧
      ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atTop,
        Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) z' ≤
          ENNReal.ofReal (C * Real.exp (-(μ * t))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  set γ := maximalIntegralCurve (-mgradient I (g ∘ f)) z
  set c := maximalIntegralCurve (-mgradient J g) (f z)
  have hgf := h.contMDiff_comp hg
  have hIci : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z :=
    Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo
      (contMDiff_neg_mgradient_one hgf) hK hmem
  have hγC : CMDiff[Ici 0] 1 γ := (contMDiffOn_maximalIntegralCurve_neg_mgradient hgf).mono hIci
  -- The tail lengths of `γ` tend to zero with the energy of `c`.
  obtain ⟨L, hL, hlen⟩ :=
    h.exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient_comp hg hx hconv hIci
  have henergy : Tendsto (fun t ↦ ENNReal.ofReal (L * √(g (c t) - g x))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ g (c t) - g x) atTop (𝓝 (g x - g x)) :=
      ((hg.continuous.tendsto x).comp hconv).sub_const _
    rw [sub_self] at hlim
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := L)).mul ((Real.continuous_sqrt.tendsto 0).comp hlim))
  have htail : ∀ ε > 0, ∀ᶠ t in atTop, ∀ s, Manifold.pathELength I γ t s ≤ ε := fun ε hε ↦ by
    filter_upwards [hlen, ENNReal.tendsto_nhds_zero.1 henergy ε hε] with t ht hε s
    exact (ht s).trans hε
  -- A cluster point of `γ` in `K` is its limit, and it lies over `x`.
  obtain ⟨z', hz'K, hz'⟩ := hK.exists_mapClusterPt (f := atTop) (u := γ) (tendsto_principal.2
    (by filter_upwards [eventually_ge_atTop 0] with t ht using hmem ⟨hIci ht, ht⟩))
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hγz' : Tendsto γ atTop (𝓝 z') :=
    Manifold.tendsto_of_mapClusterPt_of_forall_pathELength_le hγC hz' htail
  have hfz' : f z' = x :=
    tendsto_nhds_unique (h.tendsto_maximalIntegralCurve_of_tendsto hg
      ((eventually_ge_atTop 0).mono fun _ ht ↦ hIci ht) hγz') hconv
  refine ⟨z', hz'K, hfz', hγz', ?_⟩
  -- The rate: the distance to `z'` is at most the tail length, and the energy decays.
  obtain ⟨μ, hμ, C, hC, hdecay⟩ :=
    exists_sub_le_mul_exp_maximalIntegralCurve_neg_mgradient hg hx.mem_criticalPoints
      hx.exists_mul_abs_sub_le_norm_mgradient_sq hconv
  refine ⟨μ / 2, by positivity, L * √C, by positivity, ?_⟩
  filter_upwards [hlen, hdecay, eventually_ge_atTop 0] with t ht hte ht0
  refine (Manifold.riemannianEDist_le_of_tendsto_of_forall_pathELength_le
    (hγC.mono (Ici_subset_Ici.2 ht0)) hγz' ht).trans (ENNReal.ofReal_le_ofReal ?_)
  calc L * √(g (c t) - g x) ≤ L * √(C * Real.exp (-(μ * t))) := by gcongr
    _ = L * √C * Real.exp (-(μ / 2 * t)) := by
        rw [Real.sqrt_mul hC.le, ← Real.exp_half, mul_assoc]
        ring_nf

/-- **Lifted trajectories converge into the critical fibre in backward time too.** Let `g` be
a `C²` function, let the maximal trajectory of `-grad g` through `f z` converge as `t → -∞` to a
nondegenerate critical point `x` of `g`, and let the backward maximal trajectory `γ` of
`-grad (g ∘ f)` through `z` stay in a compact set `K`. Then `γ` converges as
`t → -∞` to a point `z'` of `K` in the fibre over `x`, and the Riemannian distance from `γ t` to
`z'` is at most `C * exp (μ * t)` for some `μ, C > 0` and all `t` near `-∞`. -/
theorem exists_tendsto_atBot_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : N} (hx : IsManifoldNondegenerateCriticalPoint J g x)
    {z : M} (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atBot (𝓝 x))
    {K : Set M} (hK : IsCompact K)
    (hmem : MapsTo (maximalIntegralCurve (-mgradient I (g ∘ f)) z)
      (maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Iic 0) K) :
    ∃ z' ∈ K, f z' = x ∧
      Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atBot (𝓝 z') ∧
      ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot,
        Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) z' ≤
          ENNReal.ofReal (C * Real.exp (μ * t)) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  set γ := maximalIntegralCurve (-mgradient I (g ∘ f)) z
  set c := maximalIntegralCurve (-mgradient J g) (f z)
  -- Reversing time turns trajectories of `-grad φ` into trajectories of `-grad (-φ)`.
  have hg' : ContMDiff J 𝓘(ℝ) 2 (-g) := hg.neg
  have hγrev : maximalIntegralCurve (-mgradient I ((-g) ∘ f)) z = γ ∘ (- ·) :=
    funext fun t ↦ by
      rw [Pi.neg_comp, maximalIntegralCurve_neg_mgradient_neg (h.contMDiff_comp hg), comp_apply]
  have hcrev : maximalIntegralCurve (-mgradient J (-g)) (f z) = c ∘ (- ·) :=
    funext fun t ↦ by rw [maximalIntegralCurve_neg_mgradient_neg hg, comp_apply]
  have hmem' : MapsTo (maximalIntegralCurve (-mgradient I ((-g) ∘ f)) z)
      (maximalIntegralCurveInterval (-mgradient I ((-g) ∘ f)) z ∩ Ici 0) K := by
    rintro t ⟨ht, ht0⟩
    have hneg : mgradient I ((-g) ∘ f) = -mgradient I (g ∘ f) := by
      rw [Pi.neg_comp]
      exact funext fun _ ↦ by rw [mgradient_neg, Pi.neg_apply]
    rw [hneg, ← mem_flowDomain, mem_flowDomain_neg_iff, mem_flowDomain] at ht
    rw [hγrev, comp_apply]
    exact hmem ⟨ht, mem_Iic.2 (neg_nonpos.2 (mem_Ici.1 ht0))⟩
  obtain ⟨z', hz'K, hz', hlim, μ, hμ, C, hC, hrate⟩ :=
    h.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
      hg' hx.neg (by rw [hcrev]; exact hconv.comp tendsto_neg_atTop_atBot) hK hmem'
  rw [hγrev] at hlim hrate
  refine ⟨z', hz'K, hz', ?_, μ, hμ, C, hC, ?_⟩
  · simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop
  · filter_upwards [tendsto_neg_atBot_atTop.eventually hrate] with t ht
    simpa [Function.comp_def, mul_comm μ t] using ht

/-- **The stable set of a nondegenerate critical fibre.** On a compact manifold, the points whose
trajectory under `-grad (g ∘ f)` converges to a point of the fibre over a nondegenerate critical
point `x` of `g` are exactly the preimage under `f` of the stable set of `x` for `-grad g`. -/
theorem setOf_exists_tendsto_maximalIntegralCurve_neg_mgradient_comp [CompactSpace M]
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : N} (hx : IsManifoldNondegenerateCriticalPoint J g x) :
    {z | ∃ z' ∈ f ⁻¹' {x},
        Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atTop (𝓝 z')} =
      f ⁻¹' {y | Tendsto (maximalIntegralCurve (-mgradient J g) y) atTop (𝓝 x)} := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hV : IsCompleteVectorField (-mgradient I (g ∘ f)) :=
    isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one (h.contMDiff_comp hg))
  ext z
  refine ⟨fun ⟨z', hz', hγ⟩ ↦ ?_, fun hconv ↦ ?_⟩
  · exact mem_singleton_iff.1 hz' ▸ h.tendsto_maximalIntegralCurve_of_tendsto hg
      (Eventually.of_forall (hV.mem_maximalIntegralCurveInterval z)) hγ
  · obtain ⟨z', -, hz', hγ, -⟩ :=
      h.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp hg
        hx hconv isCompact_univ (mapsTo_univ _ _)
    exact ⟨z', hz', hγ⟩

/-- **The unstable set of a nondegenerate critical fibre.** On a compact manifold, the points
whose trajectory under `-grad (g ∘ f)` converges in backward time to a point of the fibre over a
nondegenerate critical point `x` of `g` are exactly the preimage under `f` of the unstable set of
`x` for `-grad g`. -/
theorem setOf_exists_tendsto_atBot_maximalIntegralCurve_neg_mgradient_comp [CompactSpace M]
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : N} (hx : IsManifoldNondegenerateCriticalPoint J g x) :
    {z | ∃ z' ∈ f ⁻¹' {x},
        Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atBot (𝓝 z')} =
      f ⁻¹' {y | Tendsto (maximalIntegralCurve (-mgradient J g) y) atBot (𝓝 x)} := by
  -- Reversing time turns trajectories of `-grad φ` into trajectories of `-grad (-φ)`.
  have hlift (z : M) : maximalIntegralCurve (-mgradient I ((-g) ∘ f)) z =
      fun t ↦ maximalIntegralCurve (-mgradient I (g ∘ f)) z (-t) :=
    funext fun t ↦ by
      rw [Pi.neg_comp, maximalIntegralCurve_neg_mgradient_neg (h.contMDiff_comp hg)]
  have hbase (y : N) : maximalIntegralCurve (-mgradient J (-g)) y =
      fun t ↦ maximalIntegralCurve (-mgradient J g) y (-t) :=
    funext (maximalIntegralCurve_neg_mgradient_neg hg y)
  simpa only [hlift, hbase, tendsto_comp_neg_atTop_iff] using
    h.setOf_exists_tendsto_maximalIntegralCurve_neg_mgradient_comp (g := -g) hg.neg hx.neg

end Convergence

end IsRiemannianSubmersion

end TauCeti
