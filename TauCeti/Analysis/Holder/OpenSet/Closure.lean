/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
public import TauCeti.Analysis.Holder.OpenSet.Const
public import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.OpenSet.FDeriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Values on the closure of elements of `C^{k+1,α}(Ω)`

An element of `C^{k,α}(Ω)` is a function on the open set `Ω` only. On a convex open set and from
order one on, its derivative is bounded by its norm, so by the mean value theorem it is Lipschitz
on `Ω` with constant its norm, and with values in a Banach space it converges at each point of
the closure of `Ω`. This file names the resulting extension to the closure, the limit of the
element along `Ω` (Mathlib's `extendFrom`), and packages the value at a point of the closure as a
continuous linear functional of norm at most one. These boundary values are how boundary
conditions are imposed on elements of `C^{k+1,α}(Ω)`, for instance totally real boundary
conditions for the Cauchy–Riemann operator on the disc.

Conversely, a function that is differentiable on an open `Ω` with compact closure, whose value and
derivative extend continuously to the closure and whose derivative is `α`-Hölder on `Ω`, defines
an element of `C^{1,α}(Ω)`, for every exponent `α`
(`TauCeti.exists_ckHolderSpaceOn_one_of_isCompact_closure`).

## Main declarations

* `TauCeti.CkHolderSpaceOn.closureExtend`: the extension `extendFrom Ω f` of an element to `E`; it
  agrees with the element on `Ω` (`TauCeti.CkHolderSpaceOn.closureExtend_apply`), and the zero
  element extends by zero (`TauCeti.CkHolderSpaceOn.closureExtend_zero`).
* `TauCeti.CkHolderSpaceOn.closureExtend_eq_of_continuousWithinAt`: it is the value at the point
  of any function agreeing with the element on `Ω` and continuous within `Ω` there.
* `TauCeti.CkHolderSpaceOn.holderWith_fderiv_extend`: the derivative of an element of
  `C^{1,α}(Ω)` is `α`-Hölder on `Ω` with constant its norm.
* `TauCeti.CkHolderSpaceOn.norm_sub_const_le`: the distance of an element of `C^{1,α}(Ω)` to a
  constant, in terms of bounds on its values and derivative.
* `TauCeti.CkHolderSpaceOn.differentiableOn_closureExtend`: from order one on, the extension to the
  closure is differentiable on `Ω`.
* `TauCeti.CkHolderSpaceOn.lipschitzOnWith_extend`: on a convex open set an element of
  `C^{k+1,α}(Ω)` is Lipschitz on `Ω` with constant its norm.
* `TauCeti.CkHolderSpaceOn.tendsto_closureExtend`,
  `TauCeti.CkHolderSpaceOn.lipschitzOnWith_closureExtend`: the element converges along `Ω` at each
  point to its extension, which is Lipschitz on the closure with the same constant.
* `TauCeti.CkHolderSpaceOn.contDiffOn_closureExtend`: for `0 < α`, the extension of an element of
  `C^{1,α}(Ω)` is `C¹` on the closure of a convex open set `Ω`.
* `TauCeti.CkHolderSpaceOn.closureExtend_const`: a constant element extends by the constant.
* `TauCeti.CkHolderSpaceOn.closureEvalL`: the value of the extension at a point of the closure,
  as a continuous linear functional on `C^{k+1,α}(Ω)` of norm at most one.
* `TauCeti.CkHolderSpaceOn.continuousOn_uncurry_closureExtend`: that value is jointly continuous in
  the element and the point.
* `TauCeti.CkHolderSpaceOn.eventually_forall_dist_closureExtend_lt`,
  `TauCeti.CkHolderSpaceOn.eventually_forall_closureExtend_mem`: elements close to `u₀` have
  extensions uniformly close to that of `u₀`; near a constant they take their values on the
  closure near the constant.
* `TauCeti.exists_ckHolderSpaceOn_one_of_isCompact_closure`: an element of `C^{1,α}(Ω)` from a
  function differentiable on `Ω` whose value and derivative are continuous on the compact closure,
  with derivative `α`-Hölder on `Ω`. Unlike
  `TauCeti.CkHolderSpaceOn.exists_apply_eq_of_differentiableOn_of_holderOnWith`, it also covers
  the exponent `α = 0`.
-/

public section

noncomputable section

namespace TauCeti.CkHolderSpaceOn

open Filter TopologicalSpace Topology
open scoped NNReal

variable {k : ℕ} {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The extension of an element of `C^{k,α}(Ω)` to `E` by its limits along `Ω`
(Mathlib's `extendFrom`). It agrees with the element on `Ω`; on a convex open set, from order one
on and for complete values, it is the continuous extension of the element to the closure of `Ω`
(`TauCeti.CkHolderSpaceOn.lipschitzOnWith_closureExtend`). -/
def closureExtend (f : CkHolderSpaceOn k α Ω F) : E → F :=
  extendFrom Ω f.extend

/-- The defining formula for `closureExtend`. -/
theorem closureExtend_def (f : CkHolderSpaceOn k α Ω F) :
    f.closureExtend = extendFrom Ω f.extend :=
  (rfl)

/-- The extension to the closure agrees with the element on `Ω`. -/
@[simp]
theorem closureExtend_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω) :
    f.closureExtend x = f x := by
  rw [closureExtend, extendFrom_extends f.contDiffOn_extend.continuousOn x x.property,
    extend_apply]

/-- The extension to the closure agrees with the extension by zero near each point of `Ω`. -/
theorem closureExtend_eventuallyEq_extend (f : CkHolderSpaceOn k α Ω F) {x : E} (hx : x ∈ Ω) :
    f.closureExtend =ᶠ[𝓝 x] f.extend := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  exact (f.closureExtend_apply ⟨y, hy⟩).trans (f.extend_apply_of_mem hy).symm

/-- The first derivative of the extension by zero is bounded on the domain by the norm
of an element of positive differentiability order. -/
theorem norm_fderiv_extend_le (f : CkHolderSpaceOn k α Ω F) (hk : 1 ≤ k)
    {x : E} (hx : x ∈ Ω) : ‖fderiv ℝ f.extend x‖ ≤ ‖f‖ := by
  simpa only [norm_iteratedFDeriv_one] using f.norm_iteratedFDeriv_extend_le hk ⟨x, hx⟩

/-- **Elements of `C^{k+1,α}(Ω)` are Lipschitz.** On a convex open set, an element of
`C^{k+1,α}(Ω)` is Lipschitz on `Ω` with constant its norm, which bounds its derivative. -/
theorem lipschitzOnWith_extend (hΩ : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn (k + 1) α Ω F) :
    LipschitzOnWith ‖f‖₊ f.extend Ω := by
  refine hΩ.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact f.differentiableAt_extend hx
  · exact_mod_cast f.norm_fderiv_extend_le (by omega) hx

/-- On a convex open set, an element of positive differentiability order is Lipschitz
as a map on the domain subtype, with constant its norm. -/
theorem lipschitzWith (hΩ : Convex ℝ (Ω : Set E)) (hk : 1 ≤ k)
    (f : CkHolderSpaceOn k α Ω F) : LipschitzWith ‖f‖₊ (f : Ω → F) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Set.domRestrict_def, extend_apply] using (f.lipschitzOnWith_extend hΩ).to_restrict

/-- On a convex open set, the derivative of the extension by zero of an element of order
at least two is Lipschitz on the domain, with constant the norm of the element. -/
theorem lipschitzOnWith_fderiv_extend (hΩ : Convex ℝ (Ω : Set E))
    (f : CkHolderSpaceOn (k + 2) α Ω F) : LipschitzOnWith ‖f‖₊ (fderiv ℝ f.extend) Ω := by
  have hnorm : ‖fderivL (k + 1) α Ω F f‖ ≤ ‖f‖ := by
    simpa only [one_mul] using
      (fderivL (k + 1) α Ω F).le_of_opNorm_le norm_fderivL_le_one f
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h := ((fderivL (k + 1) α Ω F f).lipschitzOnWith_extend hΩ).dist_le_mul x hx y hy
  rw [extend_apply_of_mem _ hx, extend_apply_of_mem _ hy, fderivL_apply, fderivL_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right hnorm dist_nonneg)

/-- The derivative of the extension by zero of an element of `C^{1,α}(Ω)` is `α`-Hölder on `Ω`,
as a map on the domain subtype, with constant the norm of the element. -/
theorem holderWith_fderiv_extend (f : CkHolderSpaceOn 1 α Ω F) :
    HolderWith ‖f‖₊ α fun x : Ω ↦ fderiv ℝ f.extend x :=
  (holderOnWith_iteratedFDeriv_one_iff.1 (f.holderOnWith_iteratedFDeriv_extend.mono_const
    (show _ ≤ ‖f‖₊ from f.nnHolderNorm_iteratedFDeriv_le))).holderWith

/-- **The distance to a constant.** If an element of `C^{1,α}(Ω)` stays within `A` of `c` on `Ω`,
and its derivative is bounded by `A` and has Hölder constant at most `A` there, then it is within
`3 A` of the constant `c` in the norm of `C^{1,α}(Ω)`. -/
theorem norm_sub_const_le {f : CkHolderSpaceOn 1 α Ω F} {c : F} {A : ℝ≥0}
    (h₀ : ∀ x ∈ Ω, dist (f.extend x) c ≤ A) (h₁ : ∀ x ∈ Ω, ‖fderiv ℝ f.extend x‖ ≤ A)
    (hH : HolderOnWith A α (fderiv ℝ f.extend) Ω) : ‖f - const 1 α Ω c‖ ≤ 3 * A := by
  have hfd : fderiv ℝ (fun x ↦ f.extend x - c) = fderiv ℝ f.extend := by
    funext x
    exact fderiv_sub_const c
  have h := norm_le_of_forall_norm_iteratedFDeriv_le (f := f - const 1 α Ω c)
    (g := fun x ↦ f.extend x - c) (N := A) (fun x ↦ by simp [coe_sub, f.extend_apply])
    (fun i hi x ↦ ?_) ?_
  · exact h.trans_eq (by norm_num)
  · interval_cases i
    · rw [_root_.norm_iteratedFDeriv_zero, ← dist_eq_norm]
      exact h₀ x x.property
    · rw [_root_.norm_iteratedFDeriv_one, hfd]
      exact h₁ x x.property
  · rw [holderOnWith_iteratedFDeriv_one_iff, hfd]
    exact hH

/-- From order one on, the extension to the closure is differentiable on `Ω`. -/
theorem differentiableOn_closureExtend (f : CkHolderSpaceOn (k + 1) α Ω F) :
    DifferentiableOn ℝ f.closureExtend Ω := fun _ hx ↦
  ((f.differentiableAt_extend hx).congr_of_eventuallyEq
    (f.closureExtend_eventuallyEq_extend hx)).differentiableWithinAt

/-- **Uniqueness of the extension to the closure.** At a point of the closure of `Ω`, the
extension to the closure takes the value of any function that agrees with the element on `Ω` and
is continuous within `Ω` at that point. -/
theorem closureExtend_eq_of_continuousWithinAt (f : CkHolderSpaceOn k α Ω F) {g : E → F}
    (hfg : ∀ x : Ω, f x = g x) {x : E} (hx : x ∈ closure (Ω : Set E))
    (hg : ContinuousWithinAt g Ω x) : f.closureExtend x = g x := by
  refine extendFrom_eq hx (hg.tendsto.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [f.extend_apply_of_mem hy, hfg]

/-- The extension of the zero element of `C^{k,α}(Ω)` vanishes on the closure of `Ω`. -/
@[simp]
theorem closureExtend_zero {x : E} (hx : x ∈ closure (Ω : Set E)) :
    (0 : CkHolderSpaceOn k α Ω F).closureExtend x = 0 := by
  refine extendFrom_eq hx (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [extend_apply _ ⟨y, hy⟩, coe_zero, Pi.zero_apply]

/-- The extension of a constant element of `C^{k,α}(Ω)` is that constant on the closure of `Ω`. -/
@[simp]
theorem closureExtend_const (c : F) {x : E} (hx : x ∈ closure (Ω : Set E)) :
    (const k α Ω c).closureExtend x = c :=
  closureExtend_eq_of_continuousWithinAt _ (g := fun _ ↦ c) (const_apply c) hx
    continuousWithinAt_const

variable [CompleteSpace F]

/-- On a convex open set, an element of `C^{k+1,α}(Ω)` with complete values converges along `Ω`
at each point of the space, to the value of its extension to the closure. Off the closure of `Ω`
there is nothing to prove, since no point of `Ω` is near the point. -/
theorem tendsto_closureExtend (hΩ : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn (k + 1) α Ω F)
    (x : E) :
    Tendsto f.extend (𝓝[Ω] x) (𝓝 (f.closureExtend x)) :=
  HolderOnWith.tendsto_extendFrom (C := ‖f‖₊) (r := 1)
    (f.lipschitzOnWith_extend hΩ).holderOnWith one_pos x

/-- On a convex open set, the extension to the closure of an element of `C^{k+1,α}(Ω)` with
complete values is Lipschitz on the closure of `Ω`, with constant the norm of the element. -/
theorem lipschitzOnWith_closureExtend (hΩ : Convex ℝ (Ω : Set E))
    (f : CkHolderSpaceOn (k + 1) α Ω F) :
    LipschitzOnWith ‖f‖₊ f.closureExtend (closure Ω) :=
  holderOnWith_one.1 (HolderOnWith.extendFrom_closure (C := ‖f‖₊) (r := 1)
    (f.lipschitzOnWith_extend hΩ).holderOnWith one_pos).2

/-- On a convex open set, the extension to the closure of an element of `C^{k+1,α}(Ω)` with
complete values is continuous on the closure of `Ω`. -/
theorem continuousOn_closureExtend (hΩ : Convex ℝ (Ω : Set E))
    (f : CkHolderSpaceOn (k + 1) α Ω F) :
    ContinuousOn f.closureExtend (closure Ω) :=
  (f.lipschitzOnWith_closureExtend hΩ).continuousOn

/-- **Elements of `C^{1,α}(Ω)` are `C¹` up to the boundary.** On a convex open set and for `0 < α`,
the extension to the closure of an element of `C^{1,α}(Ω)` with complete values is `C¹` on the
closure of `Ω`: its derivative is Hölder continuous on `Ω`, so it extends continuously. -/
theorem contDiffOn_closureExtend (hΩ : Convex ℝ (Ω : Set E)) (hα : 0 < α)
    (f : CkHolderSpaceOn 1 α Ω F) : ContDiffOn ℝ 1 f.closureExtend (closure Ω) := by
  have hH : HolderOnWith ‖f‖₊ α (fderiv ℝ f.closureExtend) Ω :=
    (HolderWith.restrict_iff.1 f.holderWith_fderiv_extend).congr fun x hx ↦
      (f.closureExtend_eventuallyEq_extend hx).fderiv_eq.symm
  have hc := ((HolderOnWith.extendFrom_closure hH hα).2).continuousOn hα
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  refine fun x hx ↦ ⟨closure Ω, by rw [Set.insert_eq_of_mem hx]; exact self_mem_nhdsWithin,
    by simp, _, fun y _ ↦ ?_, contDiffOn_zero.2 hc⟩
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv f.differentiableOn_closureExtend hΩ Ω.isOpen
    (fun z hz ↦ (f.continuousOn_closureExtend hΩ z hz).mono subset_closure)
    (HolderOnWith.tendsto_extendFrom hH hα y)

/-- The values of the extension to the closure are bounded by the norm of the element. -/
theorem norm_closureExtend_le (hΩ : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn (k + 1) α Ω F)
    {x : E} (hx : x ∈ closure (Ω : Set E)) : ‖f.closureExtend x‖ ≤ ‖f‖ := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine le_of_tendsto (f.tendsto_closureExtend hΩ x).norm
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  rw [f.extend_apply_of_mem hy]
  exact f.norm_apply_le _

/-- The extension to the closure is additive. -/
theorem closureExtend_add (hΩ : Convex ℝ (Ω : Set E)) (f g : CkHolderSpaceOn (k + 1) α Ω F)
    {x : E} (hx : x ∈ closure (Ω : Set E)) :
    (f + g).closureExtend x = f.closureExtend x + g.closureExtend x := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine tendsto_nhds_unique ((f + g).tendsto_closureExtend hΩ x) ?_
  refine ((f.tendsto_closureExtend hΩ x).add (g.tendsto_closureExtend hΩ x)).congr'
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  rw [(f + g).extend_apply_of_mem hy, f.extend_apply_of_mem hy, g.extend_apply_of_mem hy,
    coe_add, Pi.add_apply]

/-- The extension to the closure commutes with real scalar multiplication. -/
theorem closureExtend_smul (hΩ : Convex ℝ (Ω : Set E)) (c : ℝ) (f : CkHolderSpaceOn (k + 1) α Ω F)
    {x : E} (hx : x ∈ closure (Ω : Set E)) :
    (c • f).closureExtend x = c • f.closureExtend x := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine tendsto_nhds_unique ((c • f).tendsto_closureExtend hΩ x) ?_
  refine ((f.tendsto_closureExtend hΩ x).const_smul c).congr'
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  rw [(c • f).extend_apply_of_mem hy, f.extend_apply_of_mem hy, coe_smul, Pi.smul_apply]

/-- The value at a point `x` of the closure of a convex open set `Ω`, as a continuous linear
functional of norm at most one on `C^{k+1,α}(Ω)`: the limit of the element along `Ω` at `x`. -/
def closureEvalL (hΩ : Convex ℝ (Ω : Set E)) {x : E} (hx : x ∈ closure (Ω : Set E)) :
    CkHolderSpaceOn (k + 1) α Ω F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun f := f.closureExtend x
      map_add' f g := closureExtend_add hΩ f g hx
      map_smul' c f := closureExtend_smul hΩ c f hx } 1 fun f ↦ by
    rw [one_mul]
    exact norm_closureExtend_le hΩ f hx

@[simp]
theorem closureEvalL_apply (hΩ : Convex ℝ (Ω : Set E)) {x : E} (hx : x ∈ closure (Ω : Set E))
    (f : CkHolderSpaceOn (k + 1) α Ω F) : closureEvalL hΩ hx f = f.closureExtend x :=
  (rfl)

/-- The value at a point of the closure has operator norm at most one. -/
theorem norm_closureEvalL_le (hΩ : Convex ℝ (Ω : Set E)) {x : E}
    (hx : x ∈ closure (Ω : Set E)) : ‖closureEvalL (k := k) (α := α) (F := F) hΩ hx‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On a convex open set, the value of the extension to the closure of an element of `C^{k+1,α}(Ω)`
is jointly continuous in the element and the point of the closure. -/
theorem continuousOn_uncurry_closureExtend (hΩ : Convex ℝ (Ω : Set E)) :
    ContinuousOn (fun p : CkHolderSpaceOn (k + 1) α Ω F × E ↦ p.1.closureExtend p.2)
      (Set.univ ×ˢ closure Ω) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ 1
    (fun f _ ↦ f.continuousOn_closureExtend hΩ) fun x hx ↦ LipschitzOnWith.of_dist_le_mul
      fun f _ g _ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← closureEvalL_apply hΩ hx f, ← closureEvalL_apply hΩ hx g,
    ← map_sub]
  exact (closureEvalL hΩ hx).le_of_opNorm_le (norm_closureEvalL_le hΩ hx) _

/-- On a convex open set, the extensions to the closure of elements of `C^{k+1,α}(Ω)` close to
`u₀` are uniformly close to that of `u₀` on the closure of `Ω`. -/
theorem eventually_forall_dist_closureExtend_lt (hΩ : Convex ℝ (Ω : Set E))
    (u₀ : CkHolderSpaceOn (k + 1) α Ω F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 u₀, ∀ x ∈ closure (Ω : Set E), dist (u.closureExtend x) (u₀.closureExtend x) < ε := by
  filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu x hx
  rw [dist_eq_norm, ← closureEvalL_apply hΩ hx u, ← closureEvalL_apply hΩ hx u₀, ← map_sub,
    closureEvalL_apply]
  exact (norm_closureExtend_le hΩ _ hx).trans_lt (mem_ball_iff_norm.1 hu)

/-- On a convex open set, elements of `C^{k+1,α}(Ω)` close to the constant `c` take all their
values on the closure of `Ω` in a given neighbourhood of `c`. -/
theorem eventually_forall_closureExtend_mem (hΩ : Convex ℝ (Ω : Set E)) (c : F) {V : Set F}
    (hV : V ∈ 𝓝 c) :
    ∀ᶠ u in 𝓝 (const (k + 1) α Ω c), ∀ x ∈ closure (Ω : Set E), u.closureExtend x ∈ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  filter_upwards [eventually_forall_dist_closureExtend_lt hΩ _ hε] with u hu x hx
  have h := hu x hx
  rw [closureExtend_const c hx] at h
  exact hεV h

end TauCeti.CkHolderSpaceOn

namespace TauCeti

open TopologicalSpace
open scoped NNReal

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function `u` that is differentiable on an open set `Ω` with compact closure, with `u` and a
field `u'` continuous on the closure, where `u'` is the derivative of `u` on `Ω` and is `α`-Hölder
on `Ω`, agrees on `Ω` with an element of `C^{1,α}(Ω)`. -/
theorem exists_ckHolderSpaceOn_one_of_isCompact_closure (hΩ : IsCompact (closure (Ω : Set E)))
    {u : E → F} (hu : ContinuousOn u (closure (Ω : Set E))) (hud : DifferentiableOn ℝ u Ω)
    {u' : E → E →L[ℝ] F} {K : ℝ≥0} (hu'c : ContinuousOn u' (closure (Ω : Set E)))
    (hu'H : HolderOnWith K α u' Ω) (hu' : ∀ z ∈ (Ω : Set E), fderiv ℝ u z = u' z) :
    ∃ U : CkHolderSpaceOn 1 α Ω F, ∀ x, U x = u x := by
  have hcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) u Ω := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
    exact ⟨hud, by simp, contDiffOn_zero.2 ((hu'c.mono subset_closure).congr hu')⟩
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hu
  obtain ⟨C', hC'⟩ := hΩ.exists_bound_of_continuousOn hu'c
  refine ⟨CkHolderSpaceOn.ofContDiffOn u hcd (fun i hi ↦ ?_) ⟨K, ?_⟩,
    CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _⟩
  · interval_cases i
    · exact ⟨C, fun x ↦ by
        rw [norm_iteratedFDeriv_zero]
        exact hC x (subset_closure x.property)⟩
    · exact ⟨C', fun x ↦ by
        rw [norm_iteratedFDeriv_one, hu' x x.property]
        exact hC' x (subset_closure x.property)⟩
  · have h : HolderOnWith K α (iteratedFDeriv ℝ 1 u) Ω := by
      rw [holderOnWith_iteratedFDeriv_one_iff]
      exact hu'H.congr fun z hz ↦ (hu' z hz).symm
    exact h.holderWith

end TauCeti
