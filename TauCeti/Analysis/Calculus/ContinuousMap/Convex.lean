/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Superposition on continuous maps with values in a convex set

Let `K` be a compact space, `s` a convex subset of a real normed space `E`, and `f : E → F` a map
with a Taylor series up to order `n` on `s`. The set `s` need not be open, and `f` need not have a
smooth extension to a neighbourhood of `s`. The superposition operator `h ↦ f ∘ h` is of class
`C^n`, in the uniform norm, on the set of the continuous maps `h : K → E` with values in `s`.

The operator is totalized by `ContinuousMap.mkD`, since `f ∘ h` need not be continuous when `h`
leaves `s`. The corresponding statement at a single map whose range lies in an open set is
`ContinuousMap.contDiffAt_mkD_comp`.

## Main results

* `ContinuousOn.mkD_comp_apply`: the totalized composition of a map continuous on `s` with a
  continuous map with values in `s` is the pointwise composition.
* `ContinuousOn.continuousOn_mkD_comp`: superposition with a map continuous on a set `s` is
  continuous on the continuous maps with values in `s`.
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

variable {K : Type*} [TopologicalSpace K]

/-- If `f` is continuous on `s` and the continuous map `h` has values in `s`, then the totalized
composition `mkD (f ∘ h) default` has the values of `f ∘ h`. -/
theorem ContinuousOn.mkD_comp_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (hf : ContinuousOn f s) {h : C(K, X)} (hh : ∀ t, h t ∈ s)
    (default : C(K, Y)) (t : K) : mkD (fun t ↦ f (h t)) default t = f (h t) :=
  mkD_apply_of_continuous (hf.comp_continuous h.continuous hh)

/-- If `f` is continuous on `s`, then `h ↦ f ∘ h` is continuous, in the compact-open topology, on
the set of the continuous maps with values in `s`. -/
theorem ContinuousOn.continuousOn_mkD_comp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {s : Set X} (hf : ContinuousOn f s) (default : C(K, Y)) :
    ContinuousOn (fun h : C(K, X) ↦ mkD (fun t ↦ f (h t)) default) {h | ∀ t, h t ∈ s} := by
  -- The operator factors through `C(K, s)`, whose topology is induced from `C(K, X)`.
  let j (h : {h : C(K, X) | ∀ t, h t ∈ s}) : C(K, s) :=
    ⟨fun t ↦ ⟨h.val t, h.property t⟩, by fun_prop⟩
  have hj : Continuous j := (isInducing_postcomp
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(s, X)) .subtypeVal).continuous_iff.2
      continuous_subtypeVal
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuous_postcomp ⟨s.domRestrict f, hf.domRestrict⟩).comp hj).congr fun h ↦ ?_
  exact ContinuousMap.ext fun t ↦ (hf.mkD_comp_apply h.property default t).symm

variable [CompactSpace K]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the continuous maps with values in a convex set `s` on which `f` has the continuous
derivative `f'`, the operator `h ↦ f ∘ h` has at `g` the derivative `k ↦ (t ↦ f' (g t) (k t))`. -/
private theorem hasFDerivWithinAt_mkD_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E} (hs : Convex ℝ s)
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
