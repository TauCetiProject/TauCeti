/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.ContinuousMap.MkD

/-!
# Superposition on continuous maps with values in a convex set

Let `K` be a compact space, `s` a convex subset of a real normed space `E`, and `f : E → F` a map
with a Taylor series up to order `n` on `s`. The set `s` need not be open, and `f` need not have a
smooth extension to a neighbourhood of `s`. The superposition operator `h ↦ f ∘ h` is of class
`C^n`, in the uniform norm, on the set of the continuous maps `h : K → E` with values in `s`.

The operator is totalized by `ContinuousMap.mkD`, since `f ∘ h` need not be continuous when `h`
leaves `s`; its values are given by `ContinuousOn.mkD_comp_apply`, and its continuity is
`ContinuousOn.continuousOn_mkD_comp`. The corresponding statement at a single map whose range lies
in an open set is `ContinuousMap.contDiffAt_mkD_comp`.

## Main results

* `ContinuousMap.hasFDerivWithinAt_mkD_comp`: if `f` has the continuous derivative `f'` on a convex
  set `s`, the derivative of superposition at a map `g` with values in `s`, within the continuous
  maps with values in `s`, is `k ↦ (t ↦ f' (g t) (k t))`.
* `HasFTaylorSeriesUpToOn.contDiffOn_mkD_comp`: superposition with a map that has a Taylor series
  up to order `n` on a convex set `s` is `C^n` on the continuous maps with values in `s`.

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics 95, Cambridge University Press, 1990.
-/

public section

open ContinuousMap Metric Set Topology
open scoped ContDiff

universe u v

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The derivative of superposition on a convex set.** On the continuous maps with values in a
convex set `s` on which `f` has the continuous derivative `f'`, the operator `h ↦ f ∘ h` has at `g`
the derivative `k ↦ (t ↦ f' (g t) (k t))`. The set `s` need not be open. -/
theorem ContinuousMap.hasFDerivWithinAt_mkD_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf' : ContinuousOn f' s) (default : C(K, F))
    {g : C(K, E)} (hg : ∀ t, g t ∈ s) :
    HasFDerivWithinAt (fun h : C(K, E) ↦ mkD (fun t ↦ f (h t)) default)
      (applyContinuousLinearMap (mkD (fun t ↦ f' (g t)) 0)) {h | ∀ t, h t ∈ s} g := by
  have hfc : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousWithinAt
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ∀ᶠ h in 𝓝[{h : C(K, E) | ∀ t, h t ∈ s}] g,
      dist (mkD (fun t ↦ f' (h t)) 0) (mkD (fun t ↦ f' (g t)) 0) < c :=
    Metric.tendsto_nhds.1 (hf'.continuousOn_mkD_comp 0 g hg).tendsto c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hcont
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun h ⟨hball, hh⟩ ↦ ?_⟩
  refine (norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hseg : segment ℝ (g t) (h t) ⊆ s := hs.segment_subset (hg t) (hh t)
  -- A point between `g t` and `h t` is the value at `t` of a map between `g` and `h`.
  have hbound : ∀ z ∈ segment ℝ (g t) (h t), ‖f' z - f' (g t)‖ ≤ c := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hw : ∀ r, (a • g + b • h) r ∈ s := fun r ↦ hs (hg r) (hh r) ha hb hab
    have hwδ := hd ⟨convex_ball g δ (mem_ball_self hδ) hball ha hb hab, hw⟩
    have := (dist_apply_le_dist t).trans_lt hwδ
    rw [hf'.mkD_comp_apply hw, hf'.mkD_comp_apply hg, dist_eq_norm] at this
    simpa using this.le
  simp only [sub_apply, applyContinuousLinearMap_apply, hfc.mkD_comp_apply hh,
    hfc.mkD_comp_apply hg, hf'.mkD_comp_apply hg]
  exact ((convex_segment (g t) (h t)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz ↦ (hf z (hseg hz)).mono hseg) hbound (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)).trans
      (mul_le_mul_of_nonneg_left (norm_coe_le_norm (h - g) t) hc.le)

/-- The finite orders, for a codomain in a universe that is closed under `F ↦ (E →L[ℝ] F)`. -/
private theorem contDiffOn_mkD_comp_nat (n : ℕ) {F : Type (max u v)} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {p : E → FormalMultilinearSeries ℝ E F} {s : Set E}
    (hf : HasFTaylorSeriesUpToOn n f p s) (hs : Convex ℝ s) (default : C(K, F)) :
    ContDiffOn ℝ n (fun h : C(K, E) ↦ mkD (fun t ↦ f (h t)) default) {h | ∀ t, h t ∈ s} := by
  induction n generalizing F with
  | zero => exact contDiffOn_zero.2 (hf.continuousOn.continuousOn_mkD_comp default)
  | succ n ih =>
    obtain ⟨-, -, hp⟩ := hasFTaylorSeriesUpToOn_succ_nat_iff_right.1 hf
    intro g hg
    rw [Nat.cast_add, Nat.cast_one, contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp),
      insert_eq_of_mem hg]
    have hA : ContDiff ℝ n (applyContinuousLinearMap :
        C(K, E →L[ℝ] F) → C(K, E) →L[ℝ] C(K, F)) := ContinuousLinearMap.contDiff _
    refine ⟨_, self_mem_nhdsWithin, by simp, _,
      fun h hh ↦ hasFDerivWithinAt_mkD_comp hs (fun x hx ↦ ?_) hp.continuousOn default hh,
      hA.comp_contDiffOn (ih hp 0) g hg⟩
    exact hf.hasFDerivWithinAt (by simp) hx

/-- **Superposition on a convex set.** If `f` has a Taylor series up to order `n ≤ ∞` on the convex
set `s`, then `h ↦ f ∘ h` is `C^n`, in the uniform norm, on the set of the continuous maps on a
compact space with values in `s`. The set `s` need not be open. -/
theorem HasFTaylorSeriesUpToOn.contDiffOn_mkD_comp {n : ℕ∞} {F : Type v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {p : E → FormalMultilinearSeries ℝ E F} {s : Set E}
    (hf : HasFTaylorSeriesUpToOn n f p s) (hs : Convex ℝ s) (default : C(K, F)) :
    ContDiffOn ℝ n (fun h : C(K, E) ↦ mkD (fun t ↦ f (h t)) default) {h | ∀ t, h t ∈ s} := by
  -- The induction needs a codomain in a universe containing that of `E`, so lift `F` to one.
  let e : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have key : ContDiffOn ℝ n (fun h : C(K, E) ↦ mkD (fun t ↦ e.symm (f (h t))) 0)
      {h | ∀ t, h t ∈ s} := by
    refine contDiffOn_iff_forall_nat_le.2 fun m hm ↦ contDiffOn_mkD_comp_nat m
      ((hf.of_le (m := (m : ℕ∞ω)) (by exact_mod_cast hm)).continuousLinearMap_comp
        (e.symm : F →L[ℝ] ULift.{u} F)) hs 0
  refine ((e : ULift.{u} F →L[ℝ] F).compLeftContinuous ℝ K).contDiff.comp_contDiffOn key
    |>.congr fun h hh ↦ ContinuousMap.ext fun t ↦ ?_
  have he : ContinuousOn (fun x ↦ e.symm (f x)) s := e.symm.continuous.comp_continuousOn
    hf.continuousOn
  simp [hf.continuousOn.mkD_comp_apply hh, he.mkD_comp_apply hh]

/-- If `f` has a Taylor series up to order `n` on a convex set `s`, then `λ ↦ (x ↦ f (λ x))`, with
`x` in a compact set `A`, is `C^n` in the uniform norm on every set of numbers `λ` with
`λ A ⊆ s`. -/
theorem HasFTaylorSeriesUpToOn.contDiffOn_mkD_dilation {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : G → F}
    {p : G → FormalMultilinearSeries ℝ G F} {s A : Set G} [CompactSpace A]
    (hf : HasFTaylorSeriesUpToOn n f p s) (hs : Convex ℝ s) {J : Set ℝ}
    (hJ : ∀ c ∈ J, ∀ x : A, c • (x : G) ∈ s) :
    ContDiffOn ℝ n (fun c : ℝ ↦ mkD (fun x : A ↦ f (c • (x : G))) 0) J := by
  let ι : C(A, G) := ⟨Subtype.val, continuous_subtypeVal⟩
  have h := (hf.contDiffOn_mkD_comp hs 0).comp (f := fun c : ℝ ↦ c • ι) (s := J) (by fun_prop)
    fun c hc x ↦ by simpa only [ι, smul_apply, coe_mk] using hJ c hc x
  simpa only [Function.comp_def, ι, smul_apply, coe_mk] using h
