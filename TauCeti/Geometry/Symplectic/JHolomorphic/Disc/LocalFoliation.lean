/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.StandardFrame.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Pencil
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Prod
import TauCeti.Analysis.Complex.CauchyRiemann.Derivative
import TauCeti.Analysis.Complex.LineComplement
import TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame.HausdorffMeasure

/-!
# Charts foliated by pseudoholomorphic discs, one of them meeting a set of finite area countably

Let `E` be a finite-dimensional real normed space of dimension at least `4`, such as a chart of an
almost complex four-manifold, let `J : E → (E →L[ℝ] E)` be an almost complex structure of class `C³`
near a point `p`, and let `Z ⊆ E` have finite two-dimensional Hausdorff measure near `p`. This file
constructs a `C¹` chart `e (w, z)` at `p = e (0, 0)`, with `w` in a real normed space `N` of
dimension `dim E - 2` and `z ∈ ℂ`, all of whose slices `z ↦ e (w, z)` are `J`-holomorphic, and whose
slice through `p` meets `Z` in countably many points
(`TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable`). It is the coordinate
form of the foliation by `J`-holomorphic discs in which Taubes reads a pseudoholomorphic curve off
its intersections with the leaves.

A real-linear frame `ℂⁿ → E` carrying `i` to `J(p)`
(`ContDiffAt.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top`) reduces to a
complex inner product space `F` with `J` standard at `p = 0`. There:

* **Discs with varying centre.** The frame `A(x) = (1 - J(x) i) / 2` of `F`
  (`TauCeti.standardFrame`) satisfies `A(x) i = J(x) A(x)` and `A(0) = 1`. The structure read in
  the affine coordinates `y ↦ x + A(x) y` is standard at `y = 0`, for every centre `x` near `0`. So
  `exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_mul_add` applies to this
  family of structures, and carrying its discs back by these coordinates gives `J`-holomorphic discs
  `V_{x, ξ}` with `V_{x, ξ}(0) = x`, for jet parameters `‖ξ‖ ≤ 1`. Each is `C¹`, and for `‖ξ‖ < 1`
  they are jointly `C¹` in the centre, the jet parameter and the point
  (`ContDiffAt.exists_pos_exists_isNearLinearDiscFamily_and_contDiffOn`). The parameter `ξ` is the
  first jet in the moving frame: the derivative of `V_{x, ξ}` at `0` in the direction `1` is
  `A(x) ξ`, which is `ξ` itself for `x = 0`. For every centre the discs depend on `ξ` like the
  complex lines `z ↦ x + z ξ`, up to a relative error `1/4`.
* **The central disc.** The discs `V_{0, ξ}` are close to the complex lines `z ↦ z ξ`
  (`TauCeti.IsNearLinearDiscFamily`), so one of them with `ξ ≠ 0` meets `Z` in countably many
  points (`TauCeti.IsNearLinearDiscFamily.exists_ne_zero_forall_norm_le_of_mem`).
* **The chart.** For a real-linear `ι : N → F` onto a complement of `ℂ ξ`, the map
  `(w, z) ↦ V_{ι w, ξ}(z)` has derivative `(w, z) ↦ ι w + z ξ` at the origin, and the inverse
  function theorem makes it a chart. The jet parameter `ξ` is the same for all its slices, but their
  first jets `A(ι w) ξ` vary with `w`.

## Main results

* `ContDiffAt.exists_pos_exists_isNearLinearDiscFamily_and_contDiffOn`: the `J`-holomorphic discs
  with varying centre, for jet parameters `‖ξ‖ ≤ 1`, jointly `C¹` in all parameters for `‖ξ‖ < 1`.
* `TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable`: a chart at `p` with
  `J`-holomorphic slices, the one through `p` meeting `Z` countably often.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public section

noncomputable section

open Complex Metric Set Filter MeasureTheory Module Function
open scoped ENNReal Topology ContDiff

namespace TauCeti

section Frame

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The frame `A(x) = (1 - J(x) J(0)) / 2`, which is `(1 - J(x) i) / 2` when `J` is standard at
`0`. -/
private abbrev frame (J : F → F →L[ℝ] F) (x : F) : F →L[ℝ] F :=
  standardFrame J 0 (.refl ℝ F) x

variable {J : F → F →L[ℝ] F}

private theorem frame_apply_I_smul (hJ0 : ∀ v, J 0 v = I • v) {x : F}
    (hx : ∀ v, J x (J x v) = -v) (v : F) : frame J x (I • v) = J x (frame J x v) :=
  congr($(comp_standardFrame (Φ₁ := .refl ℝ F) (ContinuousLinearMap.ext hx)
    (ContinuousLinearMap.ext fun v ↦ by simp [hJ0])) v).symm

private theorem frame_zero (hJ0 : ∀ v, J 0 v = I • v) : frame J 0 = 1 :=
  standardFrame_self (ContinuousLinearMap.ext fun v ↦ by simp [hJ0, smul_smul])

/-- The structure `J` read at the point `x`, in the frame `A(x)` centred there. -/
private def centredStructure (J : F → F →L[ℝ] F) (x y : F) : F →L[ℝ] F :=
  Ring.inverse (frame J x) * (J (x + frame J x y) * frame J x)

private theorem frame_centredStructure {x : F} (hx : IsUnit (frame J x)) (y v : F) :
    frame J x (centredStructure J x y v) = J (x + frame J x y) (frame J x v) := by
  have h : frame J x * centredStructure J x y = J (x + frame J x y) * frame J x := by
    rw [centredStructure, Ring.mul_inverse_cancel_left _ _ hx]
  exact congr($h v)

/-- The structure read at the point `0` is the structure itself. -/
private theorem centredStructure_zero (hJ0 : ∀ v, J 0 v = I • v) (y : F) :
    centredStructure J 0 y = J y := by
  rw [centredStructure, frame_zero hJ0, Ring.inverse_one, one_mul, mul_one, one_apply_eq_self,
    zero_add]

variable [CompleteSpace F]

private theorem eventually_isUnit_frame (hJ : ContinuousAt J 0) (hJ0 : ∀ v, J 0 v = I • v) :
    ∀ᶠ x in 𝓝 (0 : F), IsUnit (frame J x) :=
  hJ.eventually_isUnit_standardFrame (ContinuousLinearMap.ext fun v ↦ by simp [hJ0, smul_smul])

private theorem contDiffAt_centredStructure (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) : ContDiffAt ℝ 3 (uncurry (centredStructure J)) (0, 0) := by
  have hA : ContDiffAt ℝ 3 (fun q : F × F ↦ frame J q.1) (0, 0) :=
    ContDiffAt.comp (g := frame J) ((0 : F), (0 : F)) hJ.standardFrame contDiffAt_fst
  have hinv : ContDiffAt ℝ 3 (fun q : F × F ↦ Ring.inverse (frame J q.1)) (0, 0) :=
    hA.inverse (by rw [frame_zero hJ0]; exact isUnit_one)
  refine hinv.mul (ContDiffAt.mul ?_ hA)
  refine ContDiffAt.comp ((0 : F), (0 : F)) (by simpa using hJ) ?_
  exact contDiffAt_fst.add (hA.clm_apply contDiffAt_snd)

/-- The structures read in the frames `A(x)`, for `x` near `0`, are standard at the centre. -/
private theorem eventually_centredStructure_zero_apply (hJ : ContinuousAt J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) :
    ∀ᶠ x in 𝓝 (0 : F), ∀ v, centredStructure J x 0 v = I • v := by
  filter_upwards [eventually_isUnit_frame hJ hJ0, hJJ] with x hx hJx v
  apply (ContinuousLinearMap.isUnit_iff_bijective.1 hx).injective
  rw [frame_centredStructure hx, map_zero, add_zero, frame_apply_I_smul hJ0 hJx]

/-- The structures read in the frames `A(x)`, for `x` near `0`, square to `-1` near the centre. -/
private theorem eventually_centredStructure_centredStructure_apply (hJ : ContinuousAt J 0)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) :
    ∀ᶠ q in 𝓝 ((0 : F), (0 : F)), ∀ v,
      centredStructure J q.1 q.2 (centredStructure J q.1 q.2 v) = -v := by
  have hc : ContinuousAt (fun q : F × F ↦ q.1 + frame J q.1 q.2) (0, 0) :=
    continuousAt_fst.add ((ContinuousAt.comp (g := frame J) (x := ((0 : F), (0 : F)))
      hJ.standardFrame continuousAt_fst).clm_apply continuousAt_snd)
  have hunit : ∀ᶠ x in 𝓝 (0 : F), IsUnit (frame J x) :=
    hJ.eventually_isUnit_standardFrame (ContinuousLinearMap.ext hJJ.self_of_nhds)
  filter_upwards [continuousAt_fst.eventually hunit,
    hc.eventually (by simpa using hJJ)] with q hq hJq v
  apply (ContinuousLinearMap.isUnit_iff_bijective.1 hq).injective
  rw [frame_centredStructure hq, frame_centredStructure hq, hJq, map_neg]

omit [CompleteSpace F] in
/-- An operator within `1/16` of the identity changes an approximation `a - b ≈ w` of relative
error `1/8` to one of relative error `1/4`. -/
private theorem norm_add_apply_sub_add_apply_sub_le {A : F →L[ℝ] F} (hA : ‖A - 1‖ ≤ 16⁻¹)
    {x a b w : F} (h : ‖a - b - w‖ ≤ 8⁻¹ * ‖w‖) : ‖x + A a - (x + A b) - w‖ ≤ 4⁻¹ * ‖w‖ := by
  have hsplit : x + A a - (x + A b) - w = (a - b - w) + (A - 1) (a - b - w) + (A - 1) w := by
    simp only [_root_.sub_apply, one_apply_eq_self, map_sub]
    abel
  have h₁ := (A - 1).le_of_opNorm_le hA (a - b - w)
  have h₂ := (A - 1).le_of_opNorm_le hA w
  rw [hsplit]
  refine norm_add₃_le.trans ?_
  linarith [norm_nonneg w]

/-- Near `0` the frames `A(x)` are invertible and close to the identity, and `J` is `C³`. -/
private theorem eventually_isUnit_frame_and_contDiffAt_and_norm_sub_le
    (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v) :
    ∀ᶠ x in 𝓝 (0 : F), IsUnit (frame J x) ∧ ContDiffAt ℝ 3 J x ∧ ‖frame J x - 1‖ ≤ 16⁻¹ := by
  have hnear : ∀ᶠ x in 𝓝 (0 : F), ‖frame J x - 1‖ < 16⁻¹ := by
    have h : ContinuousAt (frame J) 0 := hJ.continuousAt.standardFrame
    simpa [frame_zero hJ0, dist_eq_norm] using Metric.continuousAt_iff'.1 h 16⁻¹ (by norm_num)
  exact (eventually_isUnit_frame hJ.continuousAt hJ0).and ((hJ.eventually (by simp)).and
    (hnear.mono fun _ ↦ le_of_lt))

end Frame

section Family

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The `J`-holomorphic discs with varying centre.** For a `C³` almost complex structure `J` near
`0`, standard at `0`, there are maps `V x ξ` on a common disc of radius `ε`, for `‖x‖ < δ` and
`‖ξ‖ ≤ 1`, of class `C¹` and solving `∂ₛu + J(u) ∂ₜu = 0` with `V x ξ 0 = x`. For `‖ξ‖ < 1` they
are jointly `C¹` in `(x, ξ, z)`. The parameter `ξ` is the first jet read in a moving frame: the
derivative of `V x ξ` at `0` in the direction `1` is `A(x) ξ` for the frame
`A(x) = (1 - J(x) J(0)) / 2` (`TauCeti.standardFrame`), with `A(0) = 1`. The discs through `0` are
close to the complex lines `z ↦ z ξ` within `κ` (`TauCeti.IsNearLinearDiscFamily`), and for all
centres `V x ξ z - V x ξ' z` is within `‖ξ - ξ'‖ ‖z‖ / 4` of `z (ξ - ξ')`. If the complex line
`z ↦ z ξ` is `J`-holomorphic on the closed disc of radius `2 ε ≤ 1`, then `V 0 ξ` is this line on
the disc of radius `ε`. -/
theorem _root_.ContDiffAt.exists_pos_exists_isNearLinearDiscFamily_and_contDiffOn
    {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∃ ε > 0, 2 * ε ≤ 1 ∧ ∃ V : F → F → ℂ → F,
      IsNearLinearDiscFamily (V 0) ε κ ∧
      (∀ x ∈ ball (0 : F) δ, ∀ ξ : F, ‖ξ‖ ≤ 1 → ContDiffOn ℝ 1 (V x ξ) (ball 0 ε) ∧ V x ξ 0 = x ∧
        fderiv ℝ (V x ξ) 0 1 = standardFrame J 0 (.refl ℝ F) x ξ ∧
        ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ (V x ξ) z 1 + J (V x ξ z) (fderiv ℝ (V x ξ) z I) = 0) ∧
      (∀ x ∈ ball (0 : F) δ, ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ε,
        ‖V x ξ z - V x ξ' z - z • (ξ - ξ')‖ ≤ 4⁻¹ * ‖ξ - ξ'‖ * ‖z‖) ∧
      (∀ ξ : F, ‖ξ‖ ≤ 1 → (∀ z ∈ closedBall (0 : ℂ) (2 * ε), J (z • ξ) ξ = I • ξ) →
        ∀ z ∈ ball (0 : ℂ) ε, V 0 ξ z = z • ξ) ∧
      ContDiffOn ℝ 1 (fun q : (F × F) × ℂ ↦ V q.1.1 q.1.2 q.2)
        ((ball 0 δ ×ˢ ball 0 1) ×ˢ ball 0 ε) := by
  have := FiniteDimensional.completeSpace ℂ F
  have hF : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hA0 : frame J 0 = 1 := frame_zero hJ0
  obtain ⟨δ₀, hδ₀, ε, hε, hε1, -, -, u, hu, -, -, hjet, hline, hsmooth⟩ :=
    exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_mul_add (n := 1)
      ((contDiffAt_centredStructure hJ hJ0).of_le (by norm_num))
      (eventually_centredStructure_zero_apply hJ.continuousAt hJ0 hJJ)
      (eventually_centredStructure_centredStructure_apply hJ.continuousAt hJJ) hκ
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_isUnit_frame_and_contDiffAt_and_norm_sub_le hJ hJ0)
  have hsub₀ : ball (0 : F) (min δ₀ δ₁) ⊆ ball 0 δ₀ := ball_subset_ball (min_le_left _ _)
  have hsub₁ : ball (0 : F) (min δ₀ δ₁) ⊆ ball 0 δ₁ := ball_subset_ball (min_le_right _ _)
  -- The derivative of `x + A(x) u` is `A(x)` applied to that of `u`.
  have hfd {x ξ : F} (hx : x ∈ ball 0 (min δ₀ δ₁)) (hξ : ‖ξ‖ ≤ 1) {z : ℂ} (hz : z ∈ ball 0 ε) :
      fderiv ℝ (fun z ↦ x + frame J x (u x ξ z)) z = frame J x ∘L fderiv ℝ (u x ξ) z := by
    have hd : DifferentiableAt ℝ (u x ξ) z :=
      ((hu x (ball_subset_closedBall (hsub₀ hx)) ξ hξ).1.differentiableOn one_ne_zero z
        hz).differentiableAt (isOpen_ball.mem_nhds hz)
    exact (((frame J x).hasFDerivAt.comp z hd.hasFDerivAt).const_add x).fderiv
  have hfam (x : F) (hx : x ∈ ball 0 (min δ₀ δ₁)) : IsNearLinearDiscFamily (u x) ε κ := by
    have hx := ball_subset_closedBall (hsub₀ hx)
    exact ⟨fun ξ hξ ↦ (hu x hx ξ hξ).1.differentiableOn one_ne_zero,
      fun ξ hξ ↦ (hu x hx ξ hξ).2.1, fun ξ hξ ↦ (hu x hx ξ hξ).2.2.2.2, hjet x hx⟩
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ε, hε, hε1, fun x ξ z ↦ x + frame J x (u x ξ z), ?_,
    fun x hx ξ hξ ↦ ⟨?_, ?_, ?_, fun z hz ↦ ?_⟩, fun x hx ξ ξ' hξ hξ' z hz ↦ ?_,
    fun ξ hξ hξJ z hz ↦ ?_, ?_⟩
  · simpa [hA0] using hfam 0 (mem_ball_self (lt_min hδ₀ hδ₁))
  · exact contDiffOn_const.add ((frame J x).contDiff.comp_contDiffOn
      (hu x (ball_subset_closedBall (hsub₀ hx)) ξ hξ).1)
  · simp [(hu x (ball_subset_closedBall (hsub₀ hx)) ξ hξ).2.1]
  · rw [hfd hx hξ (mem_ball_self hε), ContinuousLinearMap.comp_apply,
      (hu x (ball_subset_closedBall (hsub₀ hx)) ξ hξ).2.2.1]
  · -- `A(x)` carries the Cauchy–Riemann equation of the centred structure to that of `J`.
    rw [hfd hx hξ hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← frame_centredStructure (hball x (hsub₁ hx)).1, ← map_add,
      (hu x (ball_subset_closedBall (hsub₀ hx)) ξ hξ).2.2.2.1 z hz, map_zero]
  · -- The discs of the centred structures differ by `z (ξ - ξ')` up to `‖ξ - ξ'‖ ‖z‖ / 8`.
    have hzξ : ‖z • (ξ - ξ')‖ = ‖ξ - ξ'‖ * ‖z‖ := by rw [norm_smul, mul_comm]
    have h := (hfam x hx).norm_sub_sub_smul_sub_le hξ hξ' hz
    rw [mul_assoc, ← hzξ] at h ⊢
    exact norm_add_apply_sub_add_apply_sub_le (hball x (hsub₁ hx)).2.2 h
  · simp [hA0, hline 0 (mem_closedBall_self hδ₀.le) ξ hξ (fun w hw ↦ by
      rw [centredStructure_zero hJ0, hξJ w hw]) z hz]
  · have hfst : ContDiffOn ℝ 1 (fun q : (F × F) × ℂ ↦ q.1.1)
        ((ball 0 (min δ₀ δ₁) ×ˢ ball 0 1) ×ˢ ball 0 ε) := by fun_prop
    have hA : ContDiffOn ℝ 1 (frame J) (ball 0 δ₁) := fun x hx ↦
      ((hball x hx).2.1.standardFrame.of_le (by norm_num)).contDiffWithinAt
    exact hfst.add ((hA.comp hfst fun q hq ↦ hsub₁ hq.1.1).clm_apply
      ((hsmooth one_ne_zero hF).2.mono
        (prod_mono (prod_mono hsub₀ subset_rfl) subset_rfl)))

end Family

section Chart

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [MeasurableSpace F] [BorelSpace F]

/-- `TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable` in a complex inner
product space `F`, at a point where the structure is multiplication by `i`. -/
private theorem exists_openPartialHomeomorph_slice_and_countable (hF : 2 ≤ finrank ℂ F)
    (hN : finrank ℝ N + 2 = finrank ℝ F) {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 3 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {Z : Set F} {r : ℝ}
    (hr : 0 < r) (hZ : μH[2] (Z ∩ ball 0 r) ≠ ⊤) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) F, 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ q ∈ e.source, fderiv ℝ (fun z ↦ e (q.1, z)) q.2 1 +
        J (e q) (fderiv ℝ (fun z ↦ e (q.1, z)) q.2 I) = 0) ∧
      {z | (0, z) ∈ e.source ∧ e (0, z) ∈ Z}.Countable := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ N := Module.finite_of_finrank_pos (by
    rw [finrank_real_of_complex] at hN
    omega)
  obtain ⟨δ, hδ, ε₀, hε₀, -, V, hfam, hV, -, -, hVC⟩ :=
    hJ.exists_pos_exists_isNearLinearDiscFamily_and_contDiffOn hJ0 hJJ (κ := 16⁻¹) (by norm_num)
  obtain ⟨ε, hεε₀, -, ξ, hξ, hξ0, hcount, ρ₁, ρ₂, hρ₁, hρ₁₂, hρ₂, -⟩ :=
    hfam.exists_ne_zero_forall_norm_le_of_mem hF hε₀ hr hZ
  have hε : 0 < ε := by linarith
  have hεsub : ball (0 : ℂ) ε ⊆ ball 0 ε₀ := ball_subset_ball hεε₀
  obtain ⟨ι, hι⟩ := exists_bijective_coprod_smulRight hN hξ0
  -- The discs with jet parameter `ξ` centred at the points `ι w` of a complement of `ℂ ξ`.
  set g : N × ℂ → F := fun q ↦ V (ι q.1) ξ q.2
  set S : Set (N × ℂ) := (ι ⁻¹' ball 0 δ) ×ˢ ball 0 ε
  have hS : IsOpen S := (isOpen_ball.preimage ι.continuous).prod isOpen_ball
  have h0S : (0 : N × ℂ) ∈ S := ⟨by simpa using hδ, mem_ball_self hε⟩
  have hg : ContDiffOn ℝ 1 g S := hVC.comp (t := (ball 0 δ ×ˢ ball 0 1) ×ˢ ball 0 ε₀)
    (f := fun q : N × ℂ ↦ ((ι q.1, ξ), q.2)) (by fun_prop)
    fun q hq ↦ ⟨⟨hq.1, mem_ball_zero_iff.2 hξ⟩, hεsub hq.2⟩
  have hg0 (w : N) (hw : ι w ∈ ball 0 δ) : g (w, 0) = ι w := (hV _ hw ξ hξ.le).2.1
  -- At the origin the discs have derivative `z ↦ z ξ` and the centres move along `ι`.
  have hDι : fderiv ℝ (fun w ↦ g (w, 0)) 0 = ι :=
    ((ι.hasFDerivAt (x := 0)).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_ball.preimage ι.continuous).mem_nhds h0S.1] with w hw
      using hg0 w hw)).fderiv
  have hW : HasFDerivAt (fun z ↦ g (0, z)) ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ) 0 := by
    have hgV : (fun z ↦ g (0, z)) = V 0 ξ := by simp [g]
    have hd : DifferentiableAt ℝ (V 0 ξ) 0 :=
      (hfam.differentiableOn ξ hξ.le).differentiableAt (ball_mem_nhds 0 hε₀)
    rw [hgV]
    obtain ⟨-, -, hV1, hCR⟩ := hV 0 (mem_ball_self hδ) ξ hξ.le
    replace hCR := hCR 0 (mem_ball_self hε₀)
    rw [hfam.apply_zero ξ hξ.le, hJ0] at hCR
    simpa [hV1, frame_zero hJ0] using hd.hasFDerivAt_smulRight_of_cauchyRiemann hCR
  obtain ⟨e, he, h0e, heS, heC, heC'⟩ := hg.exists_openPartialHomeomorph_of_bijective_coprod hS h0S
    le_rfl hW (by simpa only [Prod.snd_zero, Prod.fst_zero, hDι] using hι)
  refine ⟨e, h0e, ?_, heC, heC', fun q hq ↦ ?_, hcount.mono fun z hz ↦ mem_inter (heS hz.1).2 ?_⟩
  · rw [he]
    simpa [← Prod.mk_zero_zero] using hg0 0 h0S.1
  · rw [he]
    exact (hV _ (heS hq).1 ξ hξ.le).2.2.2 _ (hεsub (heS hq).2)
  · simpa [he, g] using hz.2

/-- **A chart foliated by `J`-holomorphic discs, one of them meeting `Z` countably often.** Let `E`
be a finite-dimensional real normed space of dimension at least `4`, and `N` one of dimension
`dim E - 2`. Let `J : E → (E →L[ℝ] E)` be of class `C³` near `p` with `J(x)² = -1` near `p`, and let
`Z ⊆ E` have finite two-dimensional Hausdorff measure in a ball about `p`. Then there is a `C¹`
chart `e` with `C¹` inverse from a neighbourhood of `0` in `N × ℂ` onto a neighbourhood of
`p = e 0`, all of whose slices `z ↦ e (w, z)` solve the Cauchy–Riemann equation
`∂ₛu + J(u) ∂ₜu = 0`, and whose slice through `p` meets `Z` in countably many points. -/
theorem exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hE : 4 ≤ finrank ℝ E) (hN : finrank ℝ N + 2 = finrank ℝ E)
    {J : E → E →L[ℝ] E} {p : E} (hJ : ContDiffAt ℝ 3 J p)
    (hJJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v) {Z : Set E} {r : ℝ} (hr : 0 < r)
    (hZ : μH[2] (Z ∩ ball p r) ≠ ⊤) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) E, 0 ∈ e.source ∧ e 0 = p ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ q ∈ e.source, fderiv ℝ (fun z ↦ e (q.1, z)) q.2 1 +
        J (e q) (fderiv ℝ (fun z ↦ e (q.1, z)) q.2 I) = 0) ∧
      {z | (0, z) ∈ e.source ∧ e (0, z) ∈ Z}.Countable := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  -- A complex frame `Φ : ℂⁿ → E` with `J(p) Φ = Φ i`, and `J` read through `A x = p + Φ x`.
  obtain ⟨n, Φ, J', -, hJ', hJ'0, hJJ', htr, r', hr', -, hZ'⟩ :=
    hJ.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top hJJ hr
      zero_le_two hZ
  have hEF := Φ.toLinearEquiv.finrank_eq
  obtain ⟨e, h0, he0, heC, heC', hCR, hcount⟩ := exists_openPartialHomeomorph_slice_and_countable
    (N := N) (by rw [finrank_real_of_complex] at hEF; omega) (hN.trans hEF.symm) hJ' hJ'0 hJJ' hr'
    hZ'
  set A : EuclideanSpace ℂ (Fin n) ≃ₜ E := Φ.toHomeomorph.trans (Homeomorph.addLeft p)
  have hA (x) : A x = p + Φ x := by simp [A]
  have hA' (x : E) : A.symm x = Φ.symm (x - p) := by
    rw [Homeomorph.symm_apply_eq, hA]
    simp
  have heA (q : N × ℂ) : e.transHomeomorph A q = p + Φ (e q) := by simp [hA]
  have hsrc : (e.transHomeomorph A).source = e.source := by simp
  refine ⟨e.transHomeomorph A, by rwa [hsrc], by simp [heA, he0], ?_, ?_, fun q hq ↦ ?_, ?_⟩
  · rw [hsrc]
    exact (contDiffOn_const.add (Φ.contDiff.comp_contDiffOn heC)).congr fun q _ ↦ heA q
  · refine (heC'.comp (t := e.target) (Φ.symm.contDiff.comp
      (contDiff_id.sub (contDiff_const (c := p)))).contDiffOn fun x hx ↦ ?_).congr fun x _ ↦ ?_
    · simpa [hA'] using hx
    · simp [hA']
  · rw [hsrc] at hq
    simp only [heA]
    exact (htr (fun z ↦ e (q.1, z)) q.2).2 (hCR q hq)
  · simpa only [hsrc, heA, mem_preimage] using hcount

end Chart

end TauCeti
