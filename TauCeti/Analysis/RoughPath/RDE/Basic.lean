/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.RoughPath.RoughIntegral.ContinuousIntegrand
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Rough differential equations and their consistency with ordinary ones

Let `(X, XX)` be a rough path on `[0, T]` with values in `ℝ^d` and let `f : W → ℝ^d →L[ℝ] W` be a
field of linear maps, that is, `d` vector fields on `W`. A path `Y` solves the *rough differential
equation* `dY = f(Y) dX`, `Y 0 = ξ`, on `[0, T]` when `(Y, f(Y))` is controlled by `X` and
`Y t = ξ + ∫_0^t f(Y) dX`, where the rough integral is taken with the Gubinelli derivative
`s ↦ Df(Y s) ∘ f(Y s)` of `f(Y)`.

When the driver is the canonical lift of a `C¹` path `X`, this is the ordinary differential
equation `Y' t = f(Y t) (X' t)`, with one-sided derivatives at the ends of `[0, T]`. Both
directions are proved for locally Lipschitz `f` and without completeness of `W`. For the direction
from the rough equation to the ordinary one, the rough integral is the Riemann integral
`∫_0^t f(Y r) (X' r) dr`, because `f(Y)` is continuous and `Df(Y) ∘ f(Y)` is bounded on `[0, T]`,
and the fundamental theorem of calculus applies. If `W` is not complete, this integral is taken in
the completion of `W`, and the equation itself forces its values to lie in `W`. For the converse,
`f(Y)` is Lipschitz on `[0, T]`, so the increments `Y v - Y u` are within `O((v - u) ^ 2)` of the
compensated increments, and the uniqueness half of the sewing lemma applies.

## Main declarations

* `TauCeti.rdeDeriv f Y`: the Gubinelli derivative `s ↦ Df(Y s) ∘ f(Y s)` of `f(Y)` along a path
  `Y` with Gubinelli derivative `f(Y)`.
* `TauCeti.IsRDESolution α T f X XX ξ Y`: `Y` solves `dY = f(Y) d(X, XX)`, `Y 0 = ξ`, on `[0, T]`.
* `TauCeti.IsRDESolution.isControlled`, `TauCeti.IsRDESolution.eq_add_roughIntegral`: the two
  properties that define a solution.
* `TauCeti.roughIntegral_self`, `TauCeti.roughIntegral_const_zero`: the rough integral over
  `[s, s]`, and of a constant integrand.
* `TauCeti.IsRDESolution.apply_zero`: a solution has the prescribed value at `0`.
* `TauCeti.isRDESolution_const_iff`: for a constant field `f₀` the solution is
  `ξ + f₀ (X t - X 0)`, whatever the second level of the driver.
* `TauCeti.hasDerivWithinAt_of_isRDESolution_canonicalLift`: a solution driven by the canonical
  lift of a `C¹` path solves the ordinary differential equation.
* `TauCeti.isRDESolution_canonicalLift_of_hasDerivWithinAt`: the converse.
* `TauCeti.isRDESolution_canonicalLift_iff`: the two notions of solution agree.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, (8.6), p. 137.
-/

public section

noncomputable section

open Filter Set Topology UniformSpace UniformSpace.Completion

namespace TauCeti

open RoughPath

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Gubinelli derivative `s ↦ Df(Y s) ∘ f(Y s)` of `f(Y)`, for a path `Y` with Gubinelli
derivative `f(Y)`. It is `0` at times `s` at which `f` is not differentiable at `Y s`. -/
def rdeDeriv (f : W → Vec d →L[ℝ] W) (Y : ℝ → W) (s : ℝ) : Vec d →L[ℝ] Vec d →L[ℝ] W :=
  (fderiv ℝ f (Y s)).comp (f (Y s))

theorem rdeDeriv_def (f : W → Vec d →L[ℝ] W) (Y : ℝ → W) (s : ℝ) :
    rdeDeriv f Y s = (fderiv ℝ f (Y s)).comp (f (Y s)) :=
  (rfl)

@[simp]
theorem rdeDeriv_apply (f : W → Vec d →L[ℝ] W) (Y : ℝ → W) (s : ℝ) (x : Vec d) :
    rdeDeriv f Y s x = fderiv ℝ f (Y s) (f (Y s) x) :=
  (rfl)

/-- The Gubinelli derivative of a constant field along a path is `0`. -/
@[simp]
theorem rdeDeriv_const (f₀ : Vec d →L[ℝ] W) (Y : ℝ → W) : rdeDeriv (fun _ ↦ f₀) Y = 0 := by
  ext s
  simp

/-- `Y` solves the rough differential equation `dY = f(Y) d(X, XX)` with `Y 0 = ξ` on `[0, T]`:
`(Y, f(Y))` is controlled by `X` with exponent `α`, and `Y t = ξ + ∫_0^t f(Y) dX`, the rough
integral of `f(Y)` with Gubinelli derivative `rdeDeriv f Y`. For `T < 0` every `Y` is a solution. -/
def IsRDESolution (α T : ℝ) (f : W → Vec d →L[ℝ] W) (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d)
    (ξ : W) (Y : ℝ → W) : Prop :=
  IsControlled α T X Y (fun s ↦ f (Y s)) ∧
    ∀ t ∈ Icc 0 T, Y t = ξ + roughIntegral X XX (fun s ↦ f (Y s)) (rdeDeriv f Y) 0 t

variable {α T : ℝ} {f : W → Vec d →L[ℝ] W} {X : ℝ → Vec d} {XX : ℝ → ℝ → Ten2 d} {ξ : W}
  {Y : ℝ → W}

theorem isRDESolution_iff :
    IsRDESolution α T f X XX ξ Y ↔ IsControlled α T X Y (fun s ↦ f (Y s)) ∧
      ∀ t ∈ Icc 0 T, Y t = ξ + roughIntegral X XX (fun s ↦ f (Y s)) (rdeDeriv f Y) 0 t :=
  Iff.rfl

namespace IsRDESolution

/-- A solution of a rough differential equation is controlled by the driver, with Gubinelli
derivative `f(Y)`. -/
theorem isControlled (hY : IsRDESolution α T f X XX ξ Y) :
    IsControlled α T X Y fun s ↦ f (Y s) :=
  (isRDESolution_iff.1 hY).1

/-- The integral equation satisfied by a solution of a rough differential equation. -/
theorem eq_add_roughIntegral (hY : IsRDESolution α T f X XX ξ Y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Y t = ξ + roughIntegral X XX (fun s ↦ f (Y s)) (rdeDeriv f Y) 0 t :=
  (isRDESolution_iff.1 hY).2 t ht

end IsRDESolution

/-- The rough integral over a trivial interval `[s, s]` is `0` if the second level vanishes at
`(s, s)`, as it does for a rough path. -/
theorem roughIntegral_self {Z : ℝ → Vec d →L[ℝ] W} {Z' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} {s : ℝ}
    (hXX : XX s s = 0) : roughIntegral X XX Z Z' s s = 0 := by
  rw [roughIntegral_def, sewing_def]
  exact (tendsto_const_nhds.congr fun n ↦ by
    simp [dyadicSum_def, roughIncrement_def, hXX]).limUnder_eq

/-- The rough integral of a constant integrand `f₀` with Gubinelli derivative `0` is
`f₀ (X t - X s)`, whatever the second level. -/
theorem roughIntegral_const_zero (X : ℝ → Vec d) (XX : ℝ → ℝ → Ten2 d) (f₀ : Vec d →L[ℝ] W)
    (s t : ℝ) : roughIntegral X XX (fun _ ↦ f₀) 0 s t = f₀ (X t - X s) := by
  rw [roughIntegral_def, sewing_def]
  refine (tendsto_const_nhds.congr fun n ↦ ?_).limUnder_eq
  simp only [dyadicSum_eq_sum_dyadicNode, roughIncrement_def, Pi.zero_apply, contract2_zero_left,
    add_zero, map_sub]
  rw [Finset.sum_range_sub fun k ↦ f₀ (X (dyadicNode s t n k)), dyadicNode_zero,
    dyadicNode_two_pow]

/-- For a constant field `f₀`, the solution of the rough differential equation is
`Y t = ξ + f₀ (X t - X 0)`: constant fields do not see the second level of the driver. -/
theorem isRDESolution_const_iff {f₀ : Vec d →L[ℝ] W} :
    IsRDESolution α T (fun _ ↦ f₀) X XX ξ Y ↔ ∀ t ∈ Icc 0 T, Y t = ξ + f₀ (X t - X 0) := by
  simp only [isRDESolution_iff, rdeDeriv_const, roughIntegral_const_zero]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨0, by simp⟩, 0, fun s hs t ht ↦ ?_⟩, h⟩⟩
  rw [h s hs, h t ht]
  simp

/-- A solution of a rough differential equation starts at the prescribed initial value. -/
theorem IsRDESolution.apply_zero (hY : IsRDESolution α T f X XX ξ Y) (hT : 0 ≤ T)
    (hXX : XX 0 0 = 0) : Y 0 = ξ := by
  rw [hY.eq_add_roughIntegral (left_mem_Icc.2 hT), roughIntegral_self hXX, add_zero]

/-- For a locally Lipschitz `f`, `rdeDeriv f Y` is bounded on `[0, T]` along a path `Y` that is
continuous there. -/
private theorem exists_norm_rdeDeriv_le (hf : LocallyLipschitz f) (hY : ContinuousOn Y (Icc 0 T)) :
    ∃ C, ∀ s ∈ Icc 0 T, ‖rdeDeriv f Y s‖ ≤ C := by
  obtain ⟨K, U, hU, hK⟩ :=
    (isCompact_Icc.image_of_continuousOn hY).exists_mem_nhdsSet_lipschitzOnWith fun y _ ↦ hf y
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.comp_continuousOn hY)
  refine ⟨K * D, fun s hs ↦ ?_⟩
  rw [rdeDeriv_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    (norm_fderiv_le_of_lipschitzOn ℝ (mem_nhdsSet_iff_forall.1 hU _ (mem_image_of_mem Y hs)) hK)
    (hD s hs) (norm_nonneg _) K.coe_nonneg)

/-- All divergent sequences have the same value of `limUnder`. -/
private theorem exists_forall_limUnder_eq (W : Type*) [TopologicalSpace W] [Nonempty W] :
    ∃ c : W, ∀ u : ℕ → W, (∀ w, ¬Tendsto u atTop (𝓝 w)) → limUnder atTop u = c :=
  -- `limUnder` chooses a point that is a limit; here the property chosen from is always false.
  ⟨Classical.epsilon fun _ ↦ False, fun _ hu ↦
    congrArg Classical.epsilon (funext fun w ↦ eq_false (hu w))⟩

/-- For a solution of the rough differential equation driven by the canonical lift of a `C¹` path,
let `I r = ∫_0^r f(Y) dX`, with values in the completion of `W`. If `I r` lies in `W`, then
`Y r = ξ + I r`, and at all other times `Y r` has the same value `c`. -/
private theorem IsRDESolution.exists_eq_const_of_ne (hf : LocallyLipschitz f)
    (hX : ContDiff ℝ 1 X) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y)
    (hYc : ContinuousOn Y (Icc 0 T)) :
    let J : W →ₗᵢ[ℝ] Completion W := toComplₗᵢ
    let I : ℝ → Completion W := fun r ↦ ∫ u in 0..r, J (f (Y u) (deriv X u))
    ∃ c, ∀ r ∈ Icc 0 T, (∀ w, J w = I r → J (Y r) = J ξ + I r) ∧
      (J (Y r) ≠ J ξ + I r → Y r = c) := by
  intro J I
  obtain ⟨c, hc⟩ := exists_forall_limUnder_eq W
  refine ⟨ξ + c, fun r hr ↦ ?_⟩
  -- The dyadic sums over `[0, r]` converge to `I r` in the completion, so they converge in `W` if
  -- and only if `I r` lies in `W`.
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
  obtain ⟨C, hC⟩ := exists_norm_rdeDeriv_le hf hYc
  have hlim := tendsto_map_dyadicSum_roughIncrement_canonicalLift J.toContinuousLinearMap hX hr.1
    ((hf.continuous.comp_continuousOn hYc).mono hsub) ⟨C, fun u hu ↦ hC u (hsub hu)⟩
  have hmem (w : W) (hw : J w = I r) : J (Y r) = J ξ + I r := by
    have h : Tendsto (dyadicSum (roughIncrement X (canonicalLift X) (fun s ↦ f (Y s))
        (rdeDeriv f Y)) 0 r) atTop (𝓝 w) :=
      J.isometry.isEmbedding.tendsto_nhds_iff.2 (hw ▸ hlim)
    rw [hY.eq_add_roughIntegral hr, roughIntegral_def, sewing_def, h.limUnder_eq, map_add, hw]
  refine ⟨hmem, fun h ↦ ?_⟩
  rw [hY.eq_add_roughIntegral hr, roughIntegral_def, sewing_def, hc _ fun w hw ↦ h ?_]
  exact hmem w (tendsto_nhds_unique ((J.continuous.tendsto w).comp hw) hlim)

/-- A solution of the rough differential equation driven by the canonical lift of a `C¹` path
satisfies the integral equation, with the integral taken in the completion of `W`. -/
private theorem IsRDESolution.toCompl_eq_add_integral (hf : LocallyLipschitz f)
    (hX : ContDiff ℝ 1 X) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y)
    (hYc : ContinuousOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let J : W →ₗᵢ[ℝ] Completion W := toComplₗᵢ
    J (Y t) = J ξ + ∫ r in 0..t, J (f (Y r) (deriv X r)) := by
  intro J
  obtain ⟨c, hc⟩ := hY.exists_eq_const_of_ne hf hX hYc
  have hJc : ContinuousOn (fun r ↦ J (f (Y r) (deriv X r))) (Icc 0 T) :=
    J.continuous.comp_continuousOn ((hf.continuous.comp_continuousOn hYc).clm_apply
      (hX.continuous_deriv le_rfl).continuousOn)
  set I : ℝ → Completion W := fun r ↦ ∫ u in 0..r, J (f (Y u) (deriv X u))
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (ht.1.trans ht.2)
  have ht' : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hIc : ContinuousOn I (Icc 0 T) := fun r hr ↦
    (hJc.hasDerivWithinAt_integral h0 hr).continuousWithinAt
  -- Let `a` be the last time in `[0, t]` at which the identity holds. If `a < t`, then `Y` is
  -- constant on `[a, t]`, so `I t - I a` lies in `W`, and so does `I t`.
  by_contra hne
  set S : Set ℝ := Icc 0 t ∩ (fun r ↦ J (Y r) - (J ξ + I r)) ⁻¹' {0}
  have hS : IsClosed S := (((J.continuous.comp_continuousOn hYc).sub
    (continuousOn_const.add hIc)).mono ht').preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have h0S : (0 : ℝ) ∈ S :=
    ⟨left_mem_Icc.2 ht.1, sub_eq_zero.2 ((hc 0 h0).1 0 (by simp [I]))⟩
  have hSb : BddAbove S := bddAbove_Icc.mono inter_subset_left
  obtain ⟨haI, haS⟩ := hS.csSup_mem ⟨0, h0S⟩ hSb
  set a := sSup S
  have haS : J (Y a) = J ξ + I a := sub_eq_zero.1 haS
  have hat : a < t := haI.2.lt_of_ne fun h ↦ hne (h ▸ haS)
  have hsub : Icc a t ⊆ Icc 0 T := (Icc_subset_Icc_left haI.1).trans ht'
  have hconst : EqOn Y (fun _ ↦ c) (Icc a t) := EqOn.of_subset_closure (s := Ioc a t)
    (fun r hr ↦ (hc r (hsub (Ioc_subset_Icc_self hr))).2 fun h ↦ hr.1.not_ge
      (le_csSup hSb ⟨⟨haI.1.trans hr.1.le, hr.2⟩, sub_eq_zero.2 h⟩))
    (hYc.mono hsub) continuousOn_const Ioc_subset_Icc_self (closure_Ioc hat.ne).ge
  have hint : ∫ u in a..t, J (f (Y u) (deriv X u)) = J (f c (X t)) - J (f c (X a)) := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ J (f c (deriv X u))) fun u hu ↦ by
      simp only [hconst (uIcc_of_le hat.le ▸ hu)]]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (J.toContinuousLinearMap.comp (f c)).hasFDerivAt.comp_hasDerivAt u
        (hX.differentiable one_ne_zero u).hasDerivAt)
      (((J.toContinuousLinearMap.comp (f c)).continuous.comp
        (hX.continuous_deriv le_rfl)).intervalIntegrable _ _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hJc.mono (uIcc_subset_Icc h0 (ht' haI))).intervalIntegrable
    (hJc.mono (uIcc_subset_Icc (ht' haI) ht)).intervalIntegrable
  refine hne ((hc t ht).1 (Y a - ξ + (f c (X t) - f c (X a))) ?_)
  rw [map_add, map_sub, map_sub, haS, ← hint, add_sub_cancel_left]
  exact hadd

/-- **Consistency of rough and ordinary differential equations.** A solution of the rough
differential equation driven by the canonical lift of a `C¹` path `X`, for a locally Lipschitz `f`,
solves the ordinary differential equation `Y' t = f(Y t) (X' t)` on `[0, T]`. -/
theorem hasDerivWithinAt_of_isRDESolution_canonicalLift (hα : 0 < α) (hf : LocallyLipschitz f)
    (hX : ContDiff ℝ 1 X) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (deriv X t)) (Icc 0 T) t := by
  intro t ht
  -- `Y` is Hölder with exponent `min α 1`, hence continuous.
  obtain ⟨C, hC⟩ := (hY.isControlled.of_exponent_le (min_le_left α 1)).exists_norm_sub_le
    (by positivity) (isHolderRoughPath_canonicalLift (min_le_right α 1) hX).1.holder
  have hYc : ContinuousOn Y (Icc 0 T) := continuousOn_of_norm_sub_le_mul_rpow (by positivity) hC
  let J : W →ₗᵢ[ℝ] Completion W := toComplₗᵢ
  have hJ : HasDerivWithinAt (fun r ↦ J (Y r)) (J (f (Y t) (deriv X t))) (Icc 0 T) t :=
    (((J.continuous.comp_continuousOn ((hf.continuous.comp_continuousOn hYc).clm_apply
      (hX.continuous_deriv le_rfl).continuousOn)).hasDerivWithinAt_integral
        (left_mem_Icc.2 (ht.1.trans ht.2)) ht).const_add (J ξ)).congr_of_mem
          (fun r hr ↦ hY.toCompl_eq_add_integral hf hX hYc hr) ht
  -- The embedding `J` of `W` in its completion is isometric, so `Y` itself is differentiable.
  rw [hasDerivWithinAt_iff_isLittleO] at hJ ⊢
  refine (hJ.norm_left.congr_left fun r ↦ ?_).of_norm_left
  rw [← map_smul, ← map_sub, ← map_sub, J.norm_map]

/-- A solution of the ordinary differential equation `Y' t = f(Y t) (X' t)` on `[0, T]`, for a `C¹`
path `X` and a locally Lipschitz `f`, is controlled by `X` with Gubinelli derivative `f(Y)`, for
every exponent `α ≤ 1`. -/
private theorem isControlled_of_hasDerivWithinAt (hα : α ≤ 1) (hf : LocallyLipschitz f)
    (hX : ContDiff ℝ 1 X)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (deriv X t)) (Icc 0 T) t) :
    IsControlled α T X Y fun s ↦ f (Y s) := by
  have hYc : ContinuousOn Y (Icc 0 T) := fun t ht ↦ (hY t ht).continuousWithinAt
  have hX' : ContinuousOn (deriv X) (Icc 0 T) := (hX.continuous_deriv le_rfl).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX'
  -- `Y` has a bounded derivative on `[0, T]`, so `Y` and `f(Y)` are Lipschitz there.
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous.comp_continuousOn hYc).clm_apply hX')
  obtain ⟨K, hK⟩ := (hf.locallyLipschitzOn (s := Y '' Icc 0 T)).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hYc)
  have hLip (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖f (Y t) - f (Y s)‖ ≤ K * N * |t - s| := by
    rw [mul_assoc]
    exact (hK.norm_sub_le (mem_image_of_mem Y ht) (mem_image_of_mem Y hs)).trans
      (mul_le_mul_of_nonneg_left
        ((convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hY hN hs ht) K.coe_nonneg)
  refine IsControlled.of_exponent_le (α := 1) ⟨⟨K * N, by simpa using hLip⟩, K * N * M,
    fun s hs t ht ↦ ?_⟩ hα
  have hsub : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs ht
  have hL0 : 0 ≤ K * N := mul_nonneg K.coe_nonneg ((norm_nonneg _).trans (hN s hs))
  -- The remainder `r ↦ Y r - f(Y s) (X r)` has derivative `(f(Y r) - f(Y s)) (X' r)`.
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ Y r - f (Y s) (X r)) (C := K * N * |t - s| * M)
    (fun r hr ↦ ((hY r (hsub hr)).mono hsub).sub ((f (Y s)).hasFDerivAt.comp_hasDerivWithinAt r
      (hX.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt))
    (fun r hr ↦ by
      rw [← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hLip s hs r (hsub hr)).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hL0)) (hM r (hsub hr))
        (norm_nonneg _) (by positivity))) left_mem_uIcc right_mem_uIcc
  rw [mul_one, Real.rpow_two]
  calc ‖Y t - Y s - f (Y s) (X t - X s)‖
      = ‖Y t - f (Y s) (X t) - (Y s - f (Y s) (X s))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ K * N * |t - s| * M * |t - s| := h
    _ = K * N * M * |t - s| ^ 2 := by ring

/-- A solution of the ordinary differential equation `Y' t = f(Y t) (X' t)`, `Y 0 = ξ`, on
`[0, T]`, for a `C¹` path `X` and a locally Lipschitz `f`, solves the rough differential equation
driven by the canonical lift of `X`, for every exponent `α ≤ 1`. -/
theorem isRDESolution_canonicalLift_of_hasDerivWithinAt (hα : α ≤ 1) (hf : LocallyLipschitz f)
    (hX : ContDiff ℝ 1 X) (hY₀ : Y 0 = ξ)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (deriv X t)) (Icc 0 T) t) :
    IsRDESolution α T f X (canonicalLift X) ξ Y := by
  refine isRDESolution_iff.2 ⟨isControlled_of_hasDerivWithinAt hα hf hX hY, fun t ht ↦ ?_⟩
  obtain ⟨R, hR⟩ := (isControlled_of_hasDerivWithinAt le_rfl hf hX hY).remainder
  obtain ⟨K, hK⟩ := (isHolderRoughPath_canonicalLift (T := T) le_rfl hX).1.holder₂
  obtain ⟨C, hC⟩ := exists_norm_rdeDeriv_le hf fun t ht ↦ (hY t ht).continuousWithinAt
  -- The increments of `Y` are additive and within `O((v - u) ^ 2)` of the compensated ones.
  rw [roughIntegral_def, ← eq_sewing (I := fun u v ↦ Y v - Y u) (a := 0) (b := T) (γ := 2 * 1)
    (K := R + d ^ 2 * C * K) (by norm_num) (fun u v w _ _ _ _ ↦ by abel) (fun u v hu huv hv ↦ ?_)
    le_rfl ht.1 ht.2, hY₀, add_sub_cancel]
  have huI : u ∈ Icc 0 T := ⟨hu, huv.trans hv⟩
  have hvI : v ∈ Icc 0 T := ⟨hu.trans huv, hv⟩
  have hRuv := hR u huI v hvI
  have hKuv := hK u huI v hvI
  have hC0 : 0 ≤ C := (norm_nonneg (rdeDeriv f Y u)).trans (hC u huI)
  rw [abs_of_nonneg (sub_nonneg.2 huv)] at hRuv hKuv
  rw [roughIncrement_def, ← sub_sub, add_mul, mul_assoc _ K]
  refine (norm_sub_le _ _).trans (add_le_add hRuv ((norm_contract2_le _ _).trans ?_))
  gcongr
  exact hC u huI

/-- For `0 < α ≤ 1`, a `C¹` path `X` and a locally Lipschitz `f`, the solutions of the rough
differential equation driven by the canonical lift of `X` are the solutions of the ordinary
differential equation `Y' t = f(Y t) (X' t)`, `Y 0 = ξ`, on `[0, T]`. -/
theorem isRDESolution_canonicalLift_iff (hα : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    (hf : LocallyLipschitz f) (hX : ContDiff ℝ 1 X) :
    IsRDESolution α T f X (canonicalLift X) ξ Y ↔
      Y 0 = ξ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (deriv X t)) (Icc 0 T) t :=
  ⟨fun h ↦ ⟨h.apply_zero hT (canonicalLift_self X 0),
    hasDerivWithinAt_of_isRDESolution_canonicalLift hα hf hX h⟩,
    fun h ↦ isRDESolution_canonicalLift_of_hasDerivWithinAt hα1 hf hX h.1 h.2⟩

end TauCeti
