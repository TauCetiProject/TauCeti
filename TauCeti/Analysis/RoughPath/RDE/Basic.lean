/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.RoughPath.RoughIntegral.ContinuousIntegrand
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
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
directions allow incomplete `W` and assume a bounded `rdeDeriv f Y`. The converse also assumes
that `f(Y)` is β-Hölder in time for `0 < β ≤ 1` and `α ≤ β`. Local Lipschitz regularity of `f`
along the trajectory suffices for both directions when `α ≤ 1`.
From the rough equation to the ordinary one,
the rough integral is the Riemann integral
`∫_0^t f(Y r) (X' r) dr`, because `f(Y)` is continuous and `Df(Y) ∘ f(Y)` is bounded on `[0, T]`,
and the fundamental theorem of calculus applies. If `W` is not complete, this integral is taken in
the completion of `W`, and the equation itself forces its values to lie in `W`. For the converse,
a bounded derivative of `X` suffices.
The increments `Y v - Y u` are within `O((v - u) ^ (β + 1))` of the
compensated increments, and the uniqueness half of the sewing lemma applies.

## Main declarations

* `TauCeti.rdeDeriv f Y`: the Gubinelli derivative `s ↦ Df(Y s) ∘ f(Y s)` of `f(Y)` along a path
  `Y` with Gubinelli derivative `f(Y)`.
* `TauCeti.IsRDESolution α T f X XX ξ Y`: `Y` solves `dY = f(Y) d(X, XX)`, `Y 0 = ξ`, on `[0, T]`.
* `TauCeti.IsRDESolution.isControlled`, `TauCeti.IsRDESolution.eq_add_roughIntegral`: the two
  properties that define a solution.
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

open scoped NNReal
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

/-- For a constant field `f₀`, the solution of the rough differential equation is
`Y t = ξ + f₀ (X t - X 0)`: constant fields do not see the second level of the driver. -/
theorem isRDESolution_const_iff {f₀ : Vec d →L[ℝ] W} :
    IsRDESolution α T (fun _ ↦ f₀) X XX ξ Y ↔ ∀ t ∈ Icc 0 T, Y t = ξ + f₀ (X t - X 0) := by
  simp only [isRDESolution_iff, rdeDeriv_const, roughIntegral_const_zero]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨0, by simp⟩, 0, fun s hs t ht ↦ ?_⟩, h⟩⟩
  rw [h s hs, h t ht]
  simp

/-- A solution of a rough differential equation starts at the prescribed initial value.
For `h : IsHolderRoughPath α T X XX` and `h₀ : 0 ∈ Icc 0 T`, the diagonal hypothesis follows
by `simpa using h.chen 0 h₀ 0 h₀ 0 h₀`. -/
theorem IsRDESolution.apply_zero (hY : IsRDESolution α T f X XX ξ Y) (hT : 0 ≤ T)
    (hXX : XX 0 0 = 0) : Y 0 = ξ := by
  rw [hY.eq_add_roughIntegral (left_mem_Icc.2 hT), roughIntegral_self hXX, add_zero]

variable {X' : ℝ → Vec d}

/-- A field locally Lipschitz at each point of a continuous trajectory is Lipschitz on
its image and its Gubinelli derivative is bounded there. -/
private theorem exists_lipschitzOnWith_and_norm_rdeDeriv_le
    (hf : ∀ y ∈ Y '' Icc 0 T, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 y, LipschitzOnWith K f V)
    (hY : ContinuousOn Y (Icc 0 T)) :
    ∃ K, LipschitzOnWith K f (Y '' Icc 0 T) ∧ ∃ C, ∀ s ∈ Icc 0 T, ‖rdeDeriv f Y s‖ ≤ C := by
  obtain ⟨K, U, hU, hK⟩ :=
    (isCompact_Icc.image_of_continuousOn hY).exists_mem_nhdsSet_lipschitzOnWith hf
  have hc := hK.continuousOn.comp hY (mapsTo_image Y _ |>.mono_right (subset_of_mem_nhdsSet hU))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨K, hK.mono (subset_of_mem_nhdsSet hU), K * D, fun s hs ↦ ?_⟩
  rw [rdeDeriv_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    (norm_fderiv_le_of_lipschitzOn ℝ (mem_nhdsSet_iff_forall.1 hU _ (mem_image_of_mem Y hs)) hK)
    (hD s hs) (norm_nonneg _) K.coe_nonneg)

/-- For a solution of the rough differential equation driven by the canonical lift of a `C¹` path,
let `I r = ∫_0^r f(Y) dX`, with values in the completion of `W`. If `I r` lies in `W`, then
`Y r = ξ + I r`, and at all other times `Y r` has the same value `c`. -/
private theorem IsRDESolution.exists_eq_const_of_ne
    (hfc : ContinuousOn (fun s ↦ f (Y s)) (Icc 0 T))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ‖rdeDeriv f Y s‖ ≤ C)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ContinuousOn X' (Icc 0 T)) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y) :
    let J : W →ₗᵢ[ℝ] Completion W := toComplₗᵢ
    let I : ℝ → Completion W := fun r ↦ ∫ u in 0..r, J (f (Y u) (X' u))
    ∃ c, ∀ r ∈ Icc 0 T, (∀ w, J w = I r → J (Y r) = J ξ + I r) ∧
      (J (Y r) ≠ J ξ + I r → Y r = c) := by
  intro J I
  refine ⟨ξ + Classical.choice inferInstance, fun r hr ↦ ?_⟩
  -- The dyadic sums over `[0, r]` converge to `I r` in the completion, so they converge in `W` if
  -- and only if `I r` lies in `W`.
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
  obtain ⟨C, hC⟩ := hb
  have hlim := tendsto_map_dyadicSum_roughIncrement_canonicalLift J.toContinuousLinearMap hr.1
    (fun u hu ↦ (hX u (hsub hu)).mono hsub) (hX'.mono hsub) (hfc.mono hsub)
    ⟨C, fun u hu ↦ hC u (hsub hu)⟩
  have hmem (w : W) (hw : J w = I r) : J (Y r) = J ξ + I r := by
    have h : Tendsto (dyadicSum (roughIncrement X (canonicalLift X) (fun s ↦ f (Y s))
        (rdeDeriv f Y)) 0 r) atTop (𝓝 w) :=
      J.isometry.isEmbedding.tendsto_nhds_iff.2 (hw ▸ hlim)
    rw [hY.eq_add_roughIntegral hr, roughIntegral_def, sewing_def, h.limUnder_eq, map_add, hw]
  refine ⟨hmem, fun h ↦ ?_⟩
  rw [hY.eq_add_roughIntegral hr, roughIntegral_def, sewing_def,
    limUnder_of_not_tendsto (not_exists.2 fun w hw ↦ h ?_)]
  exact hmem w (tendsto_nhds_unique ((J.continuous.tendsto w).comp hw) hlim)

/-- A solution of the rough differential equation driven by the canonical lift of a `C¹` path
satisfies the integral equation, with the integral taken in the completion of `W`. -/
private theorem IsRDESolution.toCompl_eq_add_integral
    (hfc : ContinuousOn (fun s ↦ f (Y s)) (Icc 0 T))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ‖rdeDeriv f Y s‖ ≤ C)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ContinuousOn X' (Icc 0 T)) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y)
    (hYc : ContinuousOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let J : W →ₗᵢ[ℝ] Completion W := toComplₗᵢ
    J (Y t) = J ξ + ∫ r in 0..t, J (f (Y r) (X' r)) := by
  intro J
  obtain ⟨c, hc⟩ := hY.exists_eq_const_of_ne hfc hb hX hX'
  have hJc : ContinuousOn (fun r ↦ J (f (Y r) (X' r))) (Icc 0 T) :=
    J.continuous.comp_continuousOn (hfc.clm_apply hX')
  set I : ℝ → Completion W := fun r ↦ ∫ u in 0..r, J (f (Y u) (X' u))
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
  have hint : ∫ u in a..t, J (f (Y u) (X' u)) = J (f c (X t)) - J (f c (X a)) := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ J (f c (X' u))) fun u hu ↦ by
      simp only [hconst (uIcc_of_le hat.le ▸ hu)]]
    let L := J.toContinuousLinearMap.comp (f c)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u ↦ L (X u)) hat.le
      (L.continuous.comp_continuousOn ((HasDerivWithinAt.continuousOn hX).mono hsub))
      (fun u hu ↦ L.hasFDerivAt.comp_hasDerivAt u (((hX u (hsub (Ioo_subset_Icc_self hu))).mono
        hsub).hasDerivAt (Icc_mem_nhds hu.1 hu.2)))
      ((L.continuous.comp_continuousOn hX').mono (uIcc_subset_Icc (ht' haI) ht)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hJc.mono (uIcc_subset_Icc h0 (ht' haI))).intervalIntegrable
    (hJc.mono (uIcc_subset_Icc (ht' haI) ht)).intervalIntegrable
  refine hne ((hc t ht).1 (Y a - ξ + (f c (X t) - f c (X a))) ?_)
  rw [map_add, map_sub, map_sub, haS, ← hint, add_sub_cancel_left, hadd]

private theorem IsRDESolution.continuousOn_canonicalLift (hα : 0 < α)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ContinuousOn X' (Icc 0 T)) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y) :
    ContinuousOn Y (Icc 0 T) := by
  obtain ⟨_, hLip⟩ :=
    (convex_Icc 0 T).exists_lipschitzOnWith_of_hasDerivWithinAt isCompact_Icc hX hX'
  -- `Y` is Hölder with exponent `min α 1`, hence continuous.
  obtain ⟨C, hC⟩ := (hY.isControlled.of_exponent_le (min_le_left α 1)).exists_norm_sub_le
    (by positivity) (holder_bounds_canonicalLift (min_le_right α 1) hLip).1
  exact continuousOn_of_norm_sub_le_mul_rpow (by positivity) hC

/-- **Consistency of rough and ordinary differential equations.** A solution of the rough
differential equation driven by the canonical lift of a `C¹` path `X`, with bounded
`rdeDeriv f Y`, solves the ordinary differential equation `Y' t = f(Y t) (X' t)` on `[0, T]`. -/
theorem hasDerivWithinAt_of_isRDESolution_canonicalLift_of_bounded (hα : 0 < α)
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ‖rdeDeriv f Y s‖ ≤ C)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ContinuousOn X' (Icc 0 T)) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (X' t)) (Icc 0 T) t := by
  intro t ht
  have hYc := hY.continuousOn_canonicalLift hα hX hX'
  obtain ⟨_, hD⟩ := hY.isControlled.deriv_holder
  have hfc : ContinuousOn (fun s ↦ f (Y s)) (Icc 0 T) :=
    continuousOn_of_norm_sub_le_mul_rpow hα hD
  let J : W →ₗᵢ[ℝ] Completion W := toComplₗᵢ
  have hJ : HasDerivWithinAt (fun r ↦ J (Y r)) (J (f (Y t) (X' t))) (Icc 0 T) t :=
    (((J.continuous.comp_continuousOn (hfc.clm_apply hX')).hasDerivWithinAt_integral
        (left_mem_Icc.2 (ht.1.trans ht.2)) ht).const_add (J ξ)).congr_of_mem
          (fun r hr ↦ hY.toCompl_eq_add_integral hfc hb hX hX' hYc hr) ht
  -- The embedding `J` of `W` in its completion is isometric, so `Y` itself is differentiable.
  rw [hasDerivWithinAt_iff_isLittleO] at hJ ⊢
  refine (hJ.norm_left.congr_left fun r ↦ ?_).of_norm_left
  rw [← map_smul, ← map_sub, ← map_sub, J.norm_map]

/-- **Consistency of rough and ordinary differential equations.** A solution of the rough
differential equation driven by the canonical lift of a `C¹` path `X`, for `f` locally Lipschitz
along `Y`, solves the ordinary differential equation `Y' t = f(Y t) (X' t)` on `[0, T]`. -/
theorem hasDerivWithinAt_of_isRDESolution_canonicalLift (hα : 0 < α)
    (hf : ∀ y ∈ Y '' Icc 0 T, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 y, LipschitzOnWith K f V)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ContinuousOn X' (Icc 0 T)) (hY : IsRDESolution α T f X (canonicalLift X) ξ Y) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (X' t)) (Icc 0 T) t := by
  obtain ⟨_, _, hb⟩ := exists_lipschitzOnWith_and_norm_rdeDeriv_le hf
    (hY.continuousOn_canonicalLift hα hX hX')
  exact hasDerivWithinAt_of_isRDESolution_canonicalLift_of_bounded hα hb hX hX' hY

/-- The ODE gives a remainder of order `β + 1`, even for discontinuous bounded `X'`. -/
private theorem norm_remainder_le_of_hasDerivWithinAt
    {K β M : ℝ≥0} (hf : HolderOnWith K β (f ∘ Y) (Icc 0 T))
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ∀ r ∈ Icc 0 T, ‖X' r‖₊ ≤ M)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (X' t)) (Icc 0 T) t)
    (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖Y t - Y s - f (Y s) (X t - X s)‖ ≤ (K : ℝ) * M * |t - s| ^ ((β : ℝ) + 1) := by
  have hsub : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs ht
  -- The remainder `r ↦ Y r - f(Y s) (X r)` has derivative `(f(Y r) - f(Y s)) (X' r)`.
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ Y r - f (Y s) (X r)) (C := K * |t - s| ^ (β : ℝ) * M)
    (fun r hr ↦ ((hY r (hsub hr)).mono hsub).sub ((f (Y s)).hasFDerivAt.comp_hasDerivWithinAt r
      ((hX r (hsub hr)).mono hsub)))
    (fun r hr ↦ by
      rw [← sub_apply]
      have hdist : dist r s ≤ |t - s| := by
        rw [Real.dist_eq]
        exact abs_sub_left_of_mem_uIcc hr
      have h := hf.dist_le_of_le (hsub hr) hs hdist
      rw [dist_eq_norm] at h
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul h (NNReal.coe_le_coe.mpr (hX' r (hsub hr))) (norm_nonneg _) (by positivity)))
    left_mem_uIcc right_mem_uIcc
  calc ‖Y t - Y s - f (Y s) (X t - X s)‖
      = ‖Y t - f (Y s) (X t) - (Y s - f (Y s) (X s))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ K * |t - s| ^ (β : ℝ) * M * |t - s| := h
    _ = _ := by rw [Real.rpow_add_one' (abs_nonneg _) (by positivity)]; ring

/-- An ODE solution for a driver with bounded derivative solves the rough equation when
`f(Y)` is β-Hölder in time and `rdeDeriv f Y` is bounded. -/
theorem isRDESolution_canonicalLift_of_hasDerivWithinAt_of_holderOnWith
    {K β M : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1) (hα : α ≤ β)
    (hf : HolderOnWith K β (f ∘ Y) (Icc 0 T))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ‖rdeDeriv f Y s‖ ≤ C)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ∀ r ∈ Icc 0 T, ‖X' r‖₊ ≤ M) (hY₀ : Y 0 = ξ)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (X' t)) (Icc 0 T) t) :
    IsRDESolution α T f X (canonicalLift X) ξ Y := by
  have hR := norm_remainder_le_of_hasDerivWithinAt hf hX hX' hY
  have hβ' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have hctrl : IsControlled β T X Y (f ∘ Y) := by
    refine ⟨⟨K, fun s hs t ht ↦ ?_⟩,
      (K : ℝ) * M * T ^ ((β : ℝ) + 1 - 2 * β), fun s hs t ht ↦ ?_⟩
    · simpa only [dist_eq_norm, Real.norm_eq_abs] using hf.dist_le ht hs
    · rw [mul_assoc]
      refine (hR s hs t ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_sub_mul_rpow_of_le (abs_nonneg _)
        (by simpa using abs_sub_le_of_le_of_le ht.1 ht.2 hs.1 hs.2) (by linarith) (by positivity)
  refine isRDESolution_iff.2 ⟨hctrl.of_exponent_le hα, fun t ht ↦ ?_⟩
  have hLip := (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hX hX'
  obtain ⟨A, hA⟩ := (holder_bounds_canonicalLift
    (show ((β : ℝ) + 1) / 2 ≤ 1 by linarith) hLip).2
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hA
  obtain ⟨C, hC⟩ := hb
  -- The increments of `Y` are additive and within `O((v - u) ^ (β + 1))` of the compensated ones.
  rw [roughIntegral_def, ← eq_sewing (I := fun u v ↦ Y v - Y u) (a := 0) (b := T) (γ := (β : ℝ) + 1)
    (K := (K : ℝ) * M + d ^ 2 * C * A) (by simpa using hβ)
    (fun u v w _ _ _ _ ↦ by abel) (fun u v hu huv hv ↦ ?_)
    le_rfl ht.1 ht.2, hY₀, add_sub_cancel]
  have huI : u ∈ Icc 0 T := ⟨hu, huv.trans hv⟩
  have hvI : v ∈ Icc 0 T := ⟨hu.trans huv, hv⟩
  have hRuv := hR u huI v hvI
  have hAuv := hA u huI v hvI
  have hC0 : 0 ≤ C := (norm_nonneg (rdeDeriv f Y u)).trans (hC u huI)
  rw [abs_of_nonneg (sub_nonneg.2 huv)] at hRuv hAuv
  rw [roughIncrement_def, ← sub_sub, add_mul, mul_assoc _ A]
  refine (norm_sub_le _ _).trans (add_le_add hRuv ((norm_contract2_le _ _).trans ?_))
  gcongr
  exact hC u huI

/-- A solution of the ordinary differential equation `Y' t = f(Y t) (X' t)`, `Y 0 = ξ`, on
`[0, T]`, for `X` with bounded derivative and `f` locally Lipschitz along `Y`, solves the rough
differential equation driven by the canonical lift of `X`, for every exponent `α ≤ 1`. -/
theorem isRDESolution_canonicalLift_of_hasDerivWithinAt {M : ℝ≥0} (hα : α ≤ 1)
    (hf : ∀ y ∈ Y '' Icc 0 T, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 y, LipschitzOnWith K f V)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ∀ r ∈ Icc 0 T, ‖X' r‖₊ ≤ M) (hY₀ : Y 0 = ξ)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (X' t)) (Icc 0 T) t) :
    IsRDESolution α T f X (canonicalLift X) ξ Y := by
  have hYc := HasDerivWithinAt.continuousOn hY
  obtain ⟨_, hK, hb⟩ := exists_lipschitzOnWith_and_norm_rdeDeriv_le hf hYc
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image
    (hK.continuousOn.comp hYc (mapsTo_image Y _)).nnNorm
  have hL := (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hY
    (C := D * M) fun r hr ↦ ((f (Y r)).le_opNNNorm _).trans
      (mul_le_mul' (hD (mem_image_of_mem _ hr)) (hX' r hr))
  exact isRDESolution_canonicalLift_of_hasDerivWithinAt_of_holderOnWith one_pos le_rfl
    (by simpa using hα) (hK.comp hL (mapsTo_image Y _)).holderOnWith hb hX hX' hY₀ hY

/-- For `0 < α ≤ β ≤ 1`, a `C¹` path `X` with `f(Y)` β-Hölder in time and `rdeDeriv f Y` bounded,
the rough equation driven by the canonical lift of `X` is equivalent to the ordinary equation
`Y' t = f(Y t) (X' t)`, `Y 0 = ξ`, on `[0, T]`. -/
theorem isRDESolution_canonicalLift_iff_of_holderOnWith {K β : ℝ≥0}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hT : 0 ≤ T)
    (hf : HolderOnWith K β (f ∘ Y) (Icc 0 T))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ‖rdeDeriv f Y s‖ ≤ C)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ContinuousOn X' (Icc 0 T)) :
    IsRDESolution α T f X (canonicalLift X) ξ Y ↔
      Y 0 = ξ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (X' t)) (Icc 0 T) t :=
  ⟨fun h ↦ ⟨h.apply_zero hT (canonicalLift_self X 0),
    hasDerivWithinAt_of_isRDESolution_canonicalLift_of_bounded hα hb hX hX' h⟩,
    fun h ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hX'.nnNorm
      exact isRDESolution_canonicalLift_of_hasDerivWithinAt_of_holderOnWith
        (NNReal.coe_pos.mp (hα.trans_le hαβ)) hβ1 hαβ hf hb hX
        (fun _ hr ↦ hM (mem_image_of_mem _ hr)) h.1 h.2⟩

/-- For `0 < α ≤ 1`, a `C¹` path `X` and `f` locally Lipschitz along `Y`,
the rough equation driven by the canonical lift of `X` is equivalent to the ordinary equation
`Y' t = f(Y t) (X' t)`, `Y 0 = ξ`, on `[0, T]`. -/
theorem isRDESolution_canonicalLift_iff (hα : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    (hf : ∀ y ∈ Y '' Icc 0 T, ∃ K : ℝ≥0, ∃ V ∈ 𝓝 y, LipschitzOnWith K f V)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hX' : ContinuousOn X' (Icc 0 T)) :
    IsRDESolution α T f X (canonicalLift X) ξ Y ↔
      Y 0 = ξ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (f (Y t) (X' t)) (Icc 0 T) t :=
  ⟨fun h ↦ ⟨h.apply_zero hT (canonicalLift_self X 0),
    hasDerivWithinAt_of_isRDESolution_canonicalLift hα hf hX hX' h⟩,
    fun h ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hX'.nnNorm
      exact isRDESolution_canonicalLift_of_hasDerivWithinAt hα1 hf hX
        (fun _ hr ↦ hM (mem_image_of_mem _ hr)) h.1 h.2⟩

end TauCeti
