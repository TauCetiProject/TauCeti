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
import Mathlib.Analysis.Convex.Measure
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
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
fibre bundles. For the comparison of maximal trajectories it suffices that `g` be `C²` at the
points of the image of `f`. Projection, lifting and length comparison allow boundaries.

* **Projection.** `f` maps integral curves of `V` to integral curves of `W`
  (`TauCeti.IsRiemannianSubmersion.isMIntegralCurveOn_comp`). The maximal trajectories agree
  after projection whenever existence on the base implies existence of the lift, including
  times outside both intervals (`TauCeti.IsRiemannianSubmersion.apply_maximalIntegralCurve`).
  The length of the lift is the integral of the speed on the base over the part of the time
  interval where the lift exists
  (`TauCeti.IsRiemannianSubmersion.pathELength_maximalIntegralCurve_eq_setLIntegral`).
  In particular the lengths agree when the lift exists at every interior time where the base
  trajectory does
  (`TauCeti.IsRiemannianSubmersion.pathELength_maximalIntegralCurve`).
* **Lifting.** Suppose each lift starting over a global trajectory of `W` exists for all time.
  Then global trajectories of `V` correspond bijectively to pairs of a global trajectory `c`
  of `W` and a point over `c 0` (`TauCeti.IsRiemannianSubmersion.liftIntegralCurveEquiv`).
  The correspondence sends `γ` to `(f ∘ γ, γ 0)`. The lift of `(c, z)` is the maximal trajectory
  of `V` through `z`.
* **Convergence into the critical fibres.** Assume now that both manifolds are boundaryless.
  If the trajectory of `W` through `f z` converges to a
  nondegenerate critical point `x` of `g` and the forward trajectory of `V` through `z` stays in a
  compact set, then the latter converges to a point of `f ⁻¹' {x}`, exponentially fast in the
  Riemannian distance (`TauCeti.IsRiemannianSubmersion.` +
  `exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp`), and on
  a compact `M` the same holds in backward time (`TauCeti.IsRiemannianSubmersion.` +
  `exists_tendsto_atBot_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp`).
  The critical fibre need not be a single point, so the Morse decay estimates do not apply to `V`
  directly. Instead the tail length of the lift is bounded by that of the base trajectory, which the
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

open Bundle Filter Function MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti

namespace IsRiemannianSubmersion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {g : N → ℝ}

/-- The pullback is `C²` if the function is `C²` at the points of the image. -/
private theorem contMDiff_comp (h : IsRiemannianSubmersion I J f)
    (hg : ∀ x, ContMDiffAt J 𝓘(ℝ) 2 g (f x)) :
    ContMDiff I 𝓘(ℝ) 2 (g ∘ f) :=
  fun x ↦ (hg x).comp x (h.isSubmersion.contMDiff.of_le (by simp) x)

-- Outside the closure of the maximal interval the curve is locally constant. Its speed
-- contributes nothing there, and the frontier of the interval has measure zero.
private theorem pathELength_restrict_maximalInterval {v : (x : M) → TangentSpace I x}
    {z : M} {a b : ℝ} :
    Manifold.pathELength I (maximalIntegralCurve v z) a b =
      ∫⁻ t in maximalIntegralCurveInterval v z ∩ Ioo a b,
        ‖curveVelocity I (maximalIntegralCurve v z) t‖ₑ := by
  have hcv : Convex ℝ (maximalIntegralCurveInterval v z) :=
    convex_iff_ordConnected.mpr ordConnected_maximalIntegralCurveInterval
  rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo,
    ← setLIntegral_indicator isOpen_maximalIntegralCurveInterval.measurableSet]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [closure_ae_eq_of_null_frontier (hcv.addHaar_frontier volume)] with t hcl
  by_cases ht : t ∈ maximalIntegralCurveInterval v z
  · rw [indicator_of_mem ht]
  · have heq : maximalIntegralCurve v z =ᶠ[𝓝 t] fun _ ↦ z := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt hcl.mp ht)] with u hu
      exact maximalIntegralCurve_eq_of_not_mem (fun h ↦ hu (subset_closure h))
    rw [indicator_of_notMem ht, ← ofReal_norm, heq.norm_curveVelocity_eq, curveVelocity_const,
      norm_zero, ENNReal.ofReal_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-! ### Projection of trajectories -/

section Projection

variable [IsManifold I 1 M] [IsManifold J 1 N] (h : IsRiemannianSubmersion I J f)
include h

/-- **Trajectories project to trajectories.** A Riemannian submersion `f` maps every integral
curve of `-grad (g ∘ f)` to an integral curve of `-grad g` if `g` is differentiable at the
points of the projected curve. -/
theorem isMIntegralCurveOn_comp {γ : ℝ → M} {s : Set ℝ}
    (hg : ∀ t ∈ s, MDifferentiableAt J 𝓘(ℝ) g (f (γ t)))
    (hγ : IsMIntegralCurveOn γ (-mgradient I (g ∘ f)) s) :
    IsMIntegralCurveOn (f ∘ γ) (-mgradient J g) s :=
  hγ.map_of_mfderiv_eq (W := -mgradient J g)
    (fun _ _ ↦ h.isSubmersion.contMDiff.mdifferentiableAt (by simp))
    fun t ht ↦ h.mfderiv_neg_mgradient_comp (hg t ht)

/-- A Riemannian submersion `f` maps every global integral curve of `-grad (g ∘ f)` to a global
integral curve of `-grad g`. -/
theorem isMIntegralCurve_comp {γ : ℝ → M}
    (hg : ∀ t, MDifferentiableAt J 𝓘(ℝ) g (f (γ t)))
    (hγ : IsMIntegralCurve γ (-mgradient I (g ∘ f))) :
    IsMIntegralCurve (f ∘ γ) (-mgradient J g) :=
  isMIntegralCurve_iff_isMIntegralCurveOn.2
    (h.isMIntegralCurveOn_comp (fun t _ ↦ hg t) (isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ))

/-- The maximal trajectory of `-grad (g ∘ f)` through `z` exists at most as long as the maximal
trajectory of `-grad g` through `f z`. -/
theorem maximalIntegralCurveInterval_subset
    (hg : ∀ x, MDifferentiableAt J 𝓘(ℝ) g (f x)) (z : M) :
    maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ⊆
      maximalIntegralCurveInterval (-mgradient J g) (f z) :=
  (h.isSubmersion.contMDiff.mdifferentiable (by simp)).maximalIntegralCurveInterval_subset
    (X := -mgradient I (g ∘ f)) (Y := -mgradient J g)
    (fun _ ↦ h.mfderiv_neg_mgradient_comp (hg _)) z

end Projection

section Flow

variable [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [T2Space N]
  (h : IsRiemannianSubmersion I J f) (hg : ∀ x, ContMDiffAt J 𝓘(ℝ) 2 g (f x))
include h hg

section

variable [IsManifold I 1 M]

/-- **Projection of a trajectory at one time.** It suffices that existence at the given time
on the base implies existence of the lifted solution. If neither solution exists then both
maximal curves take their initial values. -/
theorem apply_maximalIntegralCurve {z : M} {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient J g) (f z) →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    f (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) =
      maximalIntegralCurve (-mgradient J g) (f z) t := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  simpa only [flowOf_apply] using
    (h.isSubmersion.contMDiff.mdifferentiable (by simp)).apply_flowOf_of_mem_imp
      (X := -mgradient I (g ∘ f)) (fun x ↦ (hg x).neg_mgradient_one)
      (fun _ ↦ h.mfderiv_neg_mgradient_comp ((hg _).mdifferentiableAt two_ne_zero))
      (fun h ↦ mem_flowDomain.mpr (ht (mem_flowDomain.mp h)))

/-- **Projection at all times.** A lifted gradient trajectory projects to the base trajectory
if it exists throughout the interval of the latter, even when this interval is proper. -/
theorem comp_maximalIntegralCurve {z : M}
    (hz : maximalIntegralCurveInterval (-mgradient J g) (f z) ⊆
      maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    f ∘ maximalIntegralCurve (-mgradient I (g ∘ f)) z =
      maximalIntegralCurve (-mgradient J g) (f z) :=
  funext fun _ ↦ h.apply_maximalIntegralCurve hg (fun ht ↦ hz ht)

/-- **Lifting through a point of the fibre.** Let `c` be a global trajectory of `-grad g` and
`z` a point of the fibre over `c 0`. If the trajectory of `-grad (g ∘ f)` through `z` exists
for all time, it lies over `c`. -/
theorem comp_maximalIntegralCurve_of_isMIntegralCurve
    {z : M} (hdom : maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z = univ)
    {c : ℝ → N} (hc : IsMIntegralCurve c (-mgradient J g)) (hz : f z = c 0) :
    f ∘ maximalIntegralCurve (-mgradient I (g ∘ f)) z = c := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  funext t
  -- Use uniqueness along a projected witness. Its image lies where we know regularity of
  -- the base field, whereas `c` is not yet known to take values in the image of `f`.
  obtain ⟨γ, a, b, hγ, hzero, h₀, ht, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (show t ∈ _ by rw [hdom]; trivial)
  rw [comp_apply, heq]
  have hp := h.isMIntegralCurveOn_comp
    (fun u _ ↦ (hg (γ u)).mdifferentiableAt two_ne_zero) hγ
  exact hp.eqOn_of_isPreconnected (hc.isMIntegralCurveOn _) isPreconnected_Ioo h₀
    (fun u _ ↦ (hg (γ u)).neg_mgradient_one) ((congrArg f hzero).trans hz) ht

/-- **Limits of lifted trajectories project to limits on the base.** If the maximal trajectory
through `z` tends to `z'`, then the trajectory through `f z` tends to `f z'` whenever eventually
existence on the base implies existence of the lift. -/
theorem tendsto_maximalIntegralCurve_of_tendsto
    {l : Filter ℝ} {z z' : M}
    (hdom : ∀ᶠ t in l, t ∈ maximalIntegralCurveInterval (-mgradient J g) (f z) →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z)
    (hγ : Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) l (𝓝 z')) :
    Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) l (𝓝 (f z')) :=
  ((h.isSubmersion.contMDiff.continuous.tendsto z').comp hγ).congr'
    (hdom.mono fun _ ht ↦ h.apply_maximalIntegralCurve hg ht)

end

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- The length of the lifted trajectory is the integral of the base speed over the intersection
of the lift's maximal interval with `(a, b)`. Neither trajectory needs to exist throughout that
interval. -/
theorem pathELength_maximalIntegralCurve_eq_setLIntegral {z : M} {a b : ℝ} :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) a b =
      ∫⁻ t in maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z ∩ Ioo a b,
        ‖curveVelocity J (maximalIntegralCurve (-mgradient J g) (f z)) t‖ₑ := by
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  let γ := maximalIntegralCurve (-mgradient I (g ∘ f)) z
  rw [pathELength_restrict_maximalInterval]
  apply setLIntegral_congr_fun (isOpen_maximalIntegralCurveInterval.measurableSet.inter
    measurableSet_Ioo)
  intro t ht
  have heq : maximalIntegralCurve (-mgradient J g) (f z) =ᶠ[𝓝 t] f ∘ γ := by
    filter_upwards [isOpen_maximalIntegralCurveInterval.mem_nhds ht.1] with u hu
    exact (h.apply_maximalIntegralCurve hg (fun _ ↦ hu)).symm
  have hγ := isMIntegralCurveOn_maximalIntegralCurve (x := z)
    (contMDiff_neg_mgradient_one (h.contMDiff_comp hg))
  have hd := (hγ.isMIntegralCurveAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds ht.1)).hasMFDerivAt.mdifferentiableAt
  have hg' := (hg (γ t)).mdifferentiableAt two_ne_zero
  have hv := curveVelocity_maximalIntegralCurve_neg_mgradient (h.contMDiff_comp hg) ht.1
  dsimp only
  rw [← ofReal_norm, ← ofReal_norm, heq.norm_curveVelocity_eq, curveVelocity_map
    (h.isSubmersion.contMDiff.mdifferentiableAt (by simp)) hd, hv,
    h.mfderiv_neg_mgradient_comp hg', norm_neg, norm_neg, h.norm_mgradient_comp hg']

/-- **A lifted trajectory has the length of its projection.** It suffices for the lift to
exist at each time in the open interval where the base trajectory exists. This includes the
case when neither curve exists at the endpoints. -/
theorem pathELength_maximalIntegralCurve {z : M} {a b : ℝ}
    (hab : ∀ t ∈ Ioo a b, t ∈ maximalIntegralCurveInterval (-mgradient J g) (f z) →
      t ∈ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z) :
    Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) a b =
      Manifold.pathELength J (maximalIntegralCurve (-mgradient J g) (f z)) a b := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  have hsub := h.maximalIntegralCurveInterval_subset
    (fun x ↦ (hg x).mdifferentiableAt two_ne_zero) z
  rw [h.pathELength_maximalIntegralCurve_eq_setLIntegral hg, pathELength_restrict_maximalInterval]
  congr 2
  exact Subset.antisymm (inter_subset_inter_left _ hsub)
    (fun t ht ↦ ⟨hab t ht.2 ht.1, ht.2⟩)

/-! ### Lifting trajectories -/

variable (hV : ∀ {c : ℝ → N}, IsMIntegralCurve c (-mgradient J g) → ∀ {z}, f z = c 0 →
  maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z = univ)

/-- **Horizontal lifting of trajectories.** Suppose `M` and `N` are Hausdorff.
Assume the lift exists for all time through any point over the start of a global trajectory.
Each global trajectory `γ` of `-grad (g ∘ f)` corresponds to its projection `f ∘ γ` and initial
point `γ 0`. Conversely a global trajectory `c` of `-grad g` and a point `z` of the fibre over
`c 0` determine the maximal trajectory through `z`, which lies over `c`. -/
def liftIntegralCurveEquiv :
    {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))} ≃
      Σ c : {c : ℝ → N // IsMIntegralCurve c (-mgradient J g)}, f ⁻¹' {c.val 0} where
  toFun γ := ⟨⟨f ∘ γ.val, by
    have : IsManifold J 1 N := IsManifold.of_le one_le_two
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    exact h.isMIntegralCurve_comp (fun t ↦ (hg (γ.val t)).mdifferentiableAt two_ne_zero)
      γ.property⟩,
    ⟨γ.val 0, rfl⟩⟩
  invFun p := ⟨maximalIntegralCurve (-mgradient I (g ∘ f)) p.2,
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    isMIntegralCurve_maximalIntegralCurve_of_eq_univ
      (contMDiff_neg_mgradient_one (h.contMDiff_comp hg))
      (hV p.1.property p.2.property)⟩
  left_inv γ := by
    have : IsManifold I 1 M := IsManifold.of_le one_le_two
    exact Subtype.ext (funext (γ.property.maximalIntegralCurve_eq
      fun _ ↦ (contMDiff_neg_mgradient_one (h.contMDiff_comp hg)).contMDiffAt))
  right_inv p := Sigma.subtype_ext
    (Subtype.ext
      (h.comp_maximalIntegralCurve_of_isMIntegralCurve hg (hV p.1.property p.2.property)
        p.1.property p.2.property))
    maximalIntegralCurve_zero

/-- The trajectory on the base attached to a lifted trajectory is its projection. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_fst
    (γ : {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))}) :
    ((h.liftIntegralCurveEquiv hg hV γ).1 : ℝ → N) = f ∘ γ :=
  (rfl)

/-- The fibre point attached to a lifted trajectory is its value at time `0`. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_snd
    (γ : {γ : ℝ → M // IsMIntegralCurve γ (-mgradient I (g ∘ f))}) :
    ((h.liftIntegralCurveEquiv hg hV γ).2 : M) = γ.val 0 :=
  (rfl)

/-- The lift of a trajectory `c` on the base through a point `z` of the fibre over `c 0` is the
maximal trajectory of `-grad (g ∘ f)` through `z`. -/
@[simp]
theorem coe_liftIntegralCurveEquiv_symm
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
  [T2Space M] [T2Space N] [BoundarylessManifold J N]
  (h : IsRiemannianSubmersion I J f)
include h

/-- **The tail length of a lifted trajectory is controlled by the energy on the base.** If the
maximal trajectory `c` of `-grad g` through `f z` converges to a nondegenerate critical point `x`
of `g`, then for some `K > 0` and all large `t`, the lifted maximal trajectory starting at
`z` has length at most `K * sqrt (g (c t) - g x)` from `t` to any later time. Beyond its
interval of existence the lifted curve is constant, so the bound requires no forward existence. -/
theorem exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient_comp
    (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : N} (hx : IsManifoldNondegenerateCriticalPoint J g x)
    {z : M} (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atTop (𝓝 x)) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ s,
      Manifold.pathELength I (maximalIntegralCurve (-mgradient I (g ∘ f)) z) t s ≤
        ENNReal.ofReal (K * √(g (maximalIntegralCurve (-mgradient J g) (f z) t) - g x)) := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
  obtain ⟨K, hK, hlen⟩ :=
    exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient hx.mem_criticalPoints
      hx.exists_mul_abs_sub_le_norm_mgradient_sq hconv hg
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlen] with t ht s
  rw [h.pathELength_maximalIntegralCurve_eq_setLIntegral (fun _ ↦ hg _)]
  refine le_trans ?_ (ht s)
  rw [pathELength_eq_setLIntegral_enorm_curveVelocity_Ioo]
  exact lintegral_mono_set inter_subset_right

variable [BoundarylessManifold I M]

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
  have hgf := h.contMDiff_comp (fun _ ↦ hg _)
  have hIci : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I (g ∘ f)) z :=
    Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo
      (contMDiff_neg_mgradient_one hgf) hK hmem
  have hγC : CMDiff[Ici 0] 1 γ := (contMDiffOn_maximalIntegralCurve_neg_mgradient hgf).mono hIci
  -- The tail lengths of `γ` tend to zero with the energy of `c`.
  obtain ⟨L, hL, hlen⟩ :=
    h.exists_pathELength_le_mul_sqrt_maximalIntegralCurve_neg_mgradient_comp hg hx hconv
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
    tendsto_nhds_unique (h.tendsto_maximalIntegralCurve_of_tendsto (fun _ ↦ hg _)
      ((eventually_ge_atTop 0).mono fun _ ht _ ↦ hIci ht) hγz') hconv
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

/-- **Lifted trajectories converge into the critical fibre in backward time too.** On a compact
manifold, if the trajectory of `-grad g` through `f z` converges as `t → -∞` to a nondegenerate
critical point `x` of `g`, then the trajectory `γ` of `-grad (g ∘ f)` through `z` converges as
`t → -∞` to a point `z'` of the fibre over `x`, and the Riemannian distance from `γ t` to `z'` is
at most `C * exp (μ * t)` for some `μ, C > 0` and all `t` near `-∞`. -/
theorem exists_tendsto_atBot_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
    [CompactSpace M] (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : N}
    (hx : IsManifoldNondegenerateCriticalPoint J g x) {z : M}
    (hconv : Tendsto (maximalIntegralCurve (-mgradient J g) (f z)) atBot (𝓝 x)) :
    ∃ z' ∈ f ⁻¹' {x},
      Tendsto (maximalIntegralCurve (-mgradient I (g ∘ f)) z) atBot (𝓝 z') ∧
      ∃ μ > 0, ∃ C > 0, ∀ᶠ t in atBot,
        Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I (g ∘ f)) z t) z' ≤
          ENNReal.ofReal (C * Real.exp (μ * t)) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsManifold J 1 N := IsManifold.of_le one_le_two
  set γ := maximalIntegralCurve (-mgradient I (g ∘ f)) z
  set c := maximalIntegralCurve (-mgradient J g) (f z)
  have hV1 := contMDiff_neg_mgradient_one (h.contMDiff_comp (fun _ ↦ hg _))
  have hγ : IsMIntegralCurve γ (-mgradient I (g ∘ f)) := isMIntegralCurve_maximalIntegralCurve hV1
  have hc : IsMIntegralCurve c (-mgradient J g) := by
    have hfc : f ∘ γ = c :=
      h.comp_maximalIntegralCurve (fun _ ↦ hg _) fun _ _ ↦
        (isCompleteVectorField_of_compactSpace hV1).mem_maximalIntegralCurveInterval z _
    rw [← hfc]
    exact h.isMIntegralCurve_comp (fun _ ↦ hg.mdifferentiable two_ne_zero _) hγ
  -- Reversing time turns trajectories of `-grad φ` into trajectories of `-grad (-φ)`.
  have hg' : ContMDiff J 𝓘(ℝ) 2 (-g) := hg.neg
  have hγrev : maximalIntegralCurve (-mgradient I ((-g) ∘ f)) z = γ ∘ (· * -1) :=
    maximalIntegralCurve_neg_mgradient_neg (h.contMDiff_comp (fun _ ↦ hg _)) hγ
  have hcrev : maximalIntegralCurve (-mgradient J (-g)) (f z) = c ∘ (· * -1) :=
    maximalIntegralCurve_neg_mgradient_neg hg hc
  have htop : Tendsto (fun t : ℝ ↦ t * -1) atTop atBot := by
    simpa only [mul_neg_one] using tendsto_neg_atTop_atBot
  have hbot : Tendsto (fun t : ℝ ↦ t * -1) atBot atTop := by
    simpa only [mul_neg_one] using tendsto_neg_atBot_atTop
  obtain ⟨z', -, hz', hlim, μ, hμ, C, hC, hrate⟩ :=
    h.exists_tendsto_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
      hg' hx.neg (z := z) (by rw [hcrev]; exact hconv.comp htop) isCompact_univ
      (mapsTo_univ _ _)
  rw [hγrev] at hlim hrate
  refine ⟨z', hz', ?_, μ, hμ, C, hC, ?_⟩
  · simpa [Function.comp_def] using hlim.comp hbot
  · filter_upwards [hbot.eventually hrate] with t ht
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
    isCompleteVectorField_of_compactSpace
      (contMDiff_neg_mgradient_one (h.contMDiff_comp (fun _ ↦ hg _)))
  ext z
  refine ⟨fun ⟨z', hz', hγ⟩ ↦ ?_, fun hconv ↦ ?_⟩
  · exact mem_singleton_iff.1 hz' ▸ h.tendsto_maximalIntegralCurve_of_tendsto (fun _ ↦ hg _)
      (Eventually.of_forall fun t _ ↦ hV.mem_maximalIntegralCurveInterval z t) hγ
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
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hV : IsCompleteVectorField (-mgradient I (g ∘ f)) :=
    isCompleteVectorField_of_compactSpace
      (contMDiff_neg_mgradient_one (h.contMDiff_comp (fun _ ↦ hg _)))
  ext z
  refine ⟨fun ⟨z', hz', hγ⟩ ↦ ?_, fun hconv ↦ ?_⟩
  · exact mem_singleton_iff.1 hz' ▸ h.tendsto_maximalIntegralCurve_of_tendsto (fun _ ↦ hg _)
      (Eventually.of_forall fun t _ ↦ hV.mem_maximalIntegralCurveInterval z t) hγ
  · obtain ⟨z', hz', hγ, -⟩ :=
      h.exists_tendsto_atBot_and_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_comp
        hg hx hconv
    exact ⟨z', hz', hγ⟩

end Convergence

end IsRiemannianSubmersion

end TauCeti
