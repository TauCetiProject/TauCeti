/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit
import TauCeti.Analysis.ODE.Riccati
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Fatou

/-!
# Holomorphic curves in a compact subset of an exact symplectic manifold

Let `ω = dα` be an exact two-form on a manifold `M`, tamed by a smooth almost complex structure
`J₀`, and let `Q ⊆ M` be compact. The manifold itself need not be compact, and never is when it is a
nonempty exact symplectic manifold without boundary of positive dimension: the main example is the
completion of a Liouville domain, with `Q` a sublevel set of the radial coordinate. This file proves
that holomorphic planes in `Q` are constant, and draws the consequences for the compactness of
solutions of the Floer equation with values in `Q`. No bound on any energy is assumed.

**Planes and cylinders in `Q` are constant.** Let `u : ℝ × ℝ → Q` be a `J₀`-holomorphic cylinder, of
period one in `t`, and let `a s` be the integral of `α` along the loop `u(s, ·)`. By Stokes' formula
`a' s = ∫₀¹ ω(∂ₛu, ∂ₜu) dt`. On the compact set `Q` tameness gives a constant `C` with
`α(v)² ≤ C ω(v, J₀ v)` (`TauCeti.SmoothTwoForm.Tames.exists_forall_sq_apply_le`), and
`ω(∂ₜu, J₀ ∂ₜu) = ω(∂ₛu, ∂ₜu)`, so by the Cauchy–Schwarz inequality `a² ≤ C a'` on the whole line.
Only `a = 0` satisfies this (`TauCeti.eq_zero_of_sq_le_mul_deriv`), so `a' = 0`, the area density
vanishes, and `u` is constant
(`TauCeti.SmoothTwoForm.Tames.apply_eq_of_periodic_of_mextDeriv_eq`). A plane is a cylinder in
the coordinate `log z / 2π`, so it is constant too
(`TauCeti.SmoothTwoForm.Tames.apply_eq_of_mextDeriv_eq`). A plane of finite area would extend to a
sphere, whose area vanishes by exactness; the argument above needs neither the finiteness of the
area nor the removal of the singularity at infinity.

**Floer solutions in `Q` do not bubble.** If the Floer energy densities of solutions with values in
`Q` were unbounded near a point of the domain, rescaling them would produce a nonconstant
holomorphic plane in `Q`. So:

* the energy densities of all solutions on an open set `U ⊆ ℝ × ℝ` with values in `Q` satisfy a
  common bound on every compact subset of `U`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_floerEnergyDensity_le_of_mextDeriv_eq`);
* every sequence of solutions on `U` with values in `Q` has a subsequence converging in `C¹` on
  compact subsets of `U` to a solution (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_tendstoLocallyUniformlyOn_comp_subseq_of_mextDeriv_eq`).

As in `TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity`, sizes in `M` are measured
through a `C¹` map `e : M → F` into a normed space, injective on `Q`. For closed manifolds, where
`ω` is at most weakly exact, the exclusion of bubbles is in
`TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact`; it uses finite energy.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (exactness excludes bubbles).
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer cylinders in the completion of a Liouville domain).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.4 (the isoperimetric inequality for loops) and
  Section 4.6 (bubbling off).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped Interval Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- Near every point the square of a one-form is at most a multiple of the energy form
`ω(v, J₀ v)`. -/
private theorem Tames.exists_mem_nhds_forall_sq_apply_le (hJ₀ : ω.Tames J₀)
    (β : SmoothForm I M ℝ 1) (α : M) :
    ∃ V ∈ 𝓝 α, ∃ C ≥ 0, ∀ x ∈ V, ∀ v : TangentSpace I x,
      (β.val x fun _ ↦ v) ^ 2 ≤ C * SmoothBundleForm.eval₂ ω x v (J₀ x v) := by
  have hω := hJ₀.isNondegenerate
  set φ := extChartAt I α
  set T := trivializationAt E (TangentSpace I) α
  obtain ⟨r, hr, B, -, hball, hβ⟩ := β.isSmoothForm.exists_ball_norm_inChartAt_le α
  -- In the chart at `α` the form `β` is bounded and the energy form is coercive on a closed ball.
  have hK : closedBall (φ α) (r / 2) ⊆ ball (φ α) r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨c, hc, _, hcC⟩ := hω.exists_pos_forall_mul_norm_sq_le_eval₂_le_mul_norm_sq α
    (P := ℝ) (J := fun _ ↦ J₀.almostComplexStructureAt) (isCompact_singleton (x := 0))
    (isCompact_closedBall (φ α) (r / 2)) (hK.trans hball)
    ((Floer.contDiffOn_almostComplexInChartAt_const (n := 0) J₀ α).continuousOn.mono
      (prod_mono (subset_univ _) (hK.trans hball)))
    (fun _ _ y _ ↦ hω.tames_iff.1 hJ₀ _)
  refine ⟨φ.source ∩ φ ⁻¹' closedBall (φ α) (r / 2), inter_mem (extChartAt_source_mem_nhds α)
    ((continuousAt_extChartAt α).preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hr))),
    B ^ 2 / c, by positivity, fun x ⟨hxs, hxK⟩ ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ φ.target, φ.symm y = x := ⟨φ x, φ.map_source hxs, φ.left_inv hxs⟩
  rw [mem_preimage, φ.right_inv hy] at hxK
  intro v
  have hyb : φ.symm y ∈ T.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  obtain ⟨ξ, rfl⟩ : ∃ ξ, T.symmL ℝ (φ.symm y) ξ = v :=
    ⟨_, Trivialization.symmL_continuousLinearMapAt _ hyb v⟩
  have hlow := (hcC 0 rfl y hxK ξ).1
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hlow
  have hup : ‖β.val (φ.symm y) fun _ ↦ T.symmL ℝ (φ.symm y) ξ‖ ≤ B * ‖ξ‖ := by
    have h : β.val (φ.symm y) (fun _ ↦ T.symmL ℝ (φ.symm y) ξ) =
        RoughForm.inChartAt β.val α y fun _ ↦ ξ := by
      rw [RoughForm.inChartAt_apply, TangentBundle.symmL_trivializationAt
        (extChartAt_source (I := I) α ▸ φ.map_target hy), φ.right_inv hy]
      rfl
    rw [h]
    simpa using (RoughForm.inChartAt β.val α y).le_of_opNorm_le (hβ y (hK hxK)) fun _ ↦ ξ
  rw [Real.norm_eq_abs] at hup
  calc (β.val (φ.symm y) fun _ ↦ T.symmL ℝ (φ.symm y) ξ) ^ 2 ≤ (B * ‖ξ‖) ^ 2 :=
        sq_le_sq.2 (hup.trans (le_abs_self _))
    _ = B ^ 2 / c * (c * ‖ξ‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/-- **A one-form is bounded by the energy form on a compact set.** Let the two-form `ω` tame the
smooth almost complex structure `J₀`, and let `β` be a smooth one-form. On a compact set `Q` there
is a constant `C` with `β(v)² ≤ C ω(v, J₀ v)` for all tangent vectors `v` at the points of `Q`. -/
theorem Tames.exists_forall_sq_apply_le (hJ₀ : ω.Tames J₀) (β : SmoothForm I M ℝ 1) {Q : Set M}
    (hQ : IsCompact Q) :
    ∃ C ≥ 0, ∀ x ∈ Q, ∀ v : TangentSpace I x,
      (β.val x fun _ ↦ v) ^ 2 ≤ C * SmoothBundleForm.eval₂ ω x v (J₀ x v) := by
  refine hQ.induction_on (p := fun S ↦ ∃ C ≥ 0, ∀ x ∈ S, ∀ v : TangentSpace I x,
      (β.val x fun _ ↦ v) ^ 2 ≤ C * SmoothBundleForm.eval₂ ω x v (J₀ x v))
    ⟨0, le_rfl, fun _ hx ↦ absurd hx (notMem_empty _)⟩
    (fun _ _ hst ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx ↦ h x (hst hx)⟩)
    (fun _ _ ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩ ↦ ⟨C₁ + C₂, by positivity, fun x hx v ↦ ?_⟩)
    fun α _ ↦ ?_
  · have h0 := hJ₀.eval₂_nonneg x v
    rw [add_mul]
    rcases hx with hx | hx
    · exact (h₁ x hx v).trans (le_add_of_nonneg_right (by positivity))
    · exact (h₂ x hx v).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨V, hV, h⟩ := hJ₀.exists_mem_nhds_forall_sq_apply_le β α
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩

/-! ### Holomorphic cylinders and planes with values in a compact set -/

section Cylinder

variable {α : SmoothForm I M ℝ 1} {u : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Along a `J₀`-holomorphic map the energy form of `∂ₜu` is the area density `ω(∂ₛu, ∂ₜu)`. -/
private theorem eval₂_mfderiv_eq (hhol : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0))) (z : ℝ × ℝ) :
    SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1))
        (J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1))) =
      ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  rw [← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap, hhol,
    ← J₀.almostComplexStructureAt_apply, ← J₀.almostComplexStructureAt_apply,
    AlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_left, neg_neg]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The derivative of the action of the loops of a cylinder.** For `ω = dα` and a `C²` cylinder
`u` of period one in `t`, the integral of `α` along the loop `u(s, ·)` has derivative
`∫ ω(∂ₛu, ∂ₜu) dt`, by Stokes' formula. -/
private theorem hasDerivAt_pathIntegral_slice (hα : mextDeriv α.val = ω.val)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t)) (p s : ℝ) :
    HasDerivAt (fun s ↦ pathIntegral α.val (fun t ↦ u (s, t)) p (p + 1))
      (∫ t in p..p + 1, mpullback 𝓘(ℝ, ℝ × ℝ) I u ω.val (s, t) ![(1, 0), (0, 1)]) s := by
  have hc := continuous_integral_mpullback (ω.isSmoothForm.of_le (by simp))
    (hu.of_le one_le_two) p (p + 1)
  refine ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add
    (pathIntegral α.val (fun t ↦ u (0, t)) p (p + 1))).congr_of_eventuallyEq
      (.of_forall fun s ↦ ?_)
  have h := rectangleIntegral_mextDeriv (α.isSmoothForm.of_le (by simp)) hu (0, p) (s, p + 1)
  simp only [hper, sub_self, sub_zero, hα, rectangleIntegral_def] at h
  exact (add_eq_of_eq_sub' h).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **The isoperimetric inequality for the loops of a holomorphic cylinder.** If
`α(v)² ≤ C ω(v, J₀ v)` along a `J₀`-holomorphic map `u`, the square of the integral of `α` along a
loop `u(s, ·)` is at most `C ∫ ω(∂ₛu, ∂ₜu) dt`, by the Cauchy–Schwarz inequality. -/
private theorem sq_pathIntegral_slice_le (hhol : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0))) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {C : ℝ} (hC : ∀ z, ∀ v : TangentSpace I (u z),
      (α.val (u z) fun _ ↦ v) ^ 2 ≤ C * SmoothBundleForm.eval₂ ω (u z) v (J₀ (u z) v))
    (p s : ℝ) :
    pathIntegral α.val (fun t ↦ u (s, t)) p (p + 1) ^ 2 ≤
      C * ∫ t in p..p + 1, mpullback 𝓘(ℝ, ℝ × ℝ) I u ω.val (s, t) ![(1, 0), (0, 1)] := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) I 1 fun t ↦ u (s, t) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hα := (α.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity hc
  have hω := (ω.isSmoothForm.of_le (by simp)).continuous_mpullback_apply hu ![(1, 0), (0, 1)]
  have hω : Continuous fun t ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u ω.val (s, t) ![(1, 0), (0, 1)] :=
    hω.comp (Continuous.prodMk_right s)
  have hp : p ≤ p + 1 := by linarith
  rw [pathIntegral_def, intervalIntegral.integral_of_le hp, intervalIntegral.integral_of_le hp,
    ← integral_const_mul]
  refine (sq_setIntegral_le_measureReal_mul_setIntegral_sq _ _ (by simp)
    ((hα.pow 2).integrableOn_Ioc)).trans ?_
  simp only [Measure.real, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one,
    ENNReal.toReal_one, one_mul]
  refine setIntegral_mono ((hα.pow 2).integrableOn_Ioc)
    ((hω.const_smul C).integrableOn_Ioc) fun t ↦ ?_
  have hv : Manifold.curveVelocity I (fun t ↦ u (s, t)) t =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) (0, 1) :=
    Manifold.curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t))
      ((hu (s, t)).mdifferentiableAt one_ne_zero)
  exact (hC (s, t) _).trans_eq (congrArg (C * ·) ((congrArg (fun v ↦
    SmoothBundleForm.eval₂ ω (u (s, t)) v (J₀ (u (s, t)) v)) hv).trans
      ((eval₂_mfderiv_eq hhol (s, t)).trans (mpullback_apply_pair _ _ _ _ _).symm)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Where the area density of a `J₀`-holomorphic map integrates to zero over a segment `{s} × [t,
t + 1]`, the derivative of the map vanishes at `(s, t)`. -/
private theorem Tames.mfderiv_eq_zero_of_integral_eq_zero (hJ₀ : ω.Tames J₀)
    (hhol : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0))) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {s t : ℝ}
    (h0 : ∫ t in t..t + 1, mpullback 𝓘(ℝ, ℝ × ℝ) I u ω.val (s, t) ![(1, 0), (0, 1)] = 0) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) = 0 := by
  have hω := ((ω.isSmoothForm.of_le (by simp)).continuous_mpullback_apply hu
    ![(1, 0), (0, 1)]).comp (Continuous.prodMk_right s)
  have heq (r : ℝ) : mpullback 𝓘(ℝ, ℝ × ℝ) I u ω.val (s, r) ![(1, 0), (0, 1)] =
      SmoothBundleForm.eval₂ ω (u (s, r)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, r) (0, 1))
        (J₀ (u (s, r)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, r) (0, 1))) :=
    (mpullback_apply_pair _ _ _ _ _).trans (eval₂_mfderiv_eq hhol (s, r)).symm
  have h₂ : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) (0, 1) = 0 := by
    by_contra hne
    refine (intervalIntegral.integral_pos (lt_add_one t) hω.continuousOn
      (fun r _ ↦ ?_) ⟨t, left_mem_Icc.2 (le_add_of_nonneg_right zero_le_one), ?_⟩).ne' h0
    · exact (hJ₀.eval₂_nonneg _ _).trans_eq (heq r).symm
    · exact (SmoothTwoForm.tames_iff.1 hJ₀ _ _ hne).trans_eq (heq t).symm
  have h₁ : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) (1, 0) = 0 := by
    rw [hhol, ← J₀.almostComplexStructureAt_apply] at h₂
    exact (AlmostComplexStructure.map_eq_zero_iff _).1 h₂
  exact ContinuousLinearMap.prod_ext (ContinuousLinearMap.ext_ring h₁)
    (ContinuousLinearMap.ext_ring h₂)

/-- **Holomorphic cylinders in a compact subset of an exact manifold are constant.** Let `ω = dα`
tame the smooth almost complex structure `J₀`, and let `Q ⊆ M` be compact. Then every `C¹` map
`u : ℝ × ℝ → M` of period one in `t`, with values in `Q`, solving the Cauchy–Riemann equation
`∂ₜu = J₀(u) ∂ₛu`, is constant. Its area is not assumed to be finite. -/
theorem Tames.apply_eq_of_periodic_of_mextDeriv_eq (hJ₀ : ω.Tames J₀)
    (hα : mextDeriv α.val = ω.val) {Q : Set M} (hQ : IsCompact Q)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (huQ : ∀ z, u z ∈ Q)
    (hhol : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal))
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) (z w : ℝ × ℝ) : u z = u w := by
  have hu2 := (contMDiff_of_mfderiv_stdComplexLineImag_eq hu hhol).of_le
    (by simp : (2 : WithTop ℕ∞) ≤ _)
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq] at hhol
  obtain ⟨C, -, hC⟩ := hJ₀.exists_forall_sq_apply_le α hQ
  -- The action `a` of the loops satisfies `a² ≤ C a'`, so it vanishes, and so does `a'`.
  refine (hu.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero (fun z ↦ ?_) z w
  have hA := hasDerivAt_pathIntegral_slice hα hu2 hper z.2
  have hA0 := eq_zero_of_sq_le_mul_deriv hA
    (sq_pathIntegral_slice_le hhol hu (fun z v ↦ hC _ (huQ z) v) z.2)
  exact hJ₀.mfderiv_eq_zero_of_integral_eq_zero hhol hu
    ((funext hA0 ▸ hA z.1).unique (hasDerivAt_const z.1 0))

/-- **Holomorphic planes in a compact subset of an exact manifold are constant.** Let `ω = dα` tame
the smooth almost complex structure `J₀`, and let `Q ⊆ M` be compact. Then every `C¹` map
`u : ℝ × ℝ → M` with values in `Q` solving the Cauchy–Riemann equation `∂ₜu = J₀(u) ∂ₛu` is
constant. Its area is not assumed to be finite. For a closed weakly exact manifold and a plane of
finite area see `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_eq_of_isWeaklyExact`. -/
theorem Tames.apply_eq_of_mextDeriv_eq [T2Space M] (hJ₀ : ω.Tames J₀)
    (hα : mextDeriv α.val = ω.val) {Q : Set M} (hQ : IsCompact Q)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (huQ : ∀ z, u z ∈ Q)
    (hhol : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J₀ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)) (z w : ℝ × ℝ) : u z = u w := by
  -- The plane is a cylinder in the coordinate `log z / 2π`.
  set f : ℂ → ℂ := fun w ↦ Complex.exp (2 * Real.pi * w)
  have hf (w : ℂ) : HasDerivAt f (Complex.exp (2 * Real.pi * w) * (2 * Real.pi)) w := by
    simpa using ((hasDerivAt_id' w).const_mul (2 * Real.pi : ℂ)).cexp
  have hφ : ContDiff ℝ 1 (Complex.realChart f) := Complex.contDiff_realChart (by fun_prop)
  have hconst := hJ₀.apply_eq_of_periodic_of_mextDeriv_eq hα hQ (hu.comp hφ.contMDiff)
    (fun z ↦ huQ _) (fun z ↦ ?_) (fun s t ↦ congrArg u ?_)
  · -- This cylinder is constant and covers the plane without the origin.
    have hne (p : ℝ × ℝ) (hp : p ≠ 0) : u p = u (Complex.realChart f 0) := by
      have h0 : Complex.equivRealProdCLM.symm p ≠ 0 := by simpa using hp
      have hp' : Complex.realChart f (Complex.equivRealProdCLM
          (Complex.log (Complex.equivRealProdCLM.symm p) / (2 * Real.pi))) = p := by
        rw [Complex.realChart_equivRealProdCLM]
        simp only [f, mul_div_cancel₀ _
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))]
        rw [Complex.exp_log h0, ContinuousLinearEquiv.apply_symm_apply]
      rw [← hp']
      exact hconst _ _
    have hc : u = fun _ ↦ u (Complex.realChart f 0) :=
      Continuous.ext_on (dense_compl_singleton (0 : ℝ × ℝ)) hu.continuous continuous_const
        fun p hp ↦ hne p hp
    rw [hc]
  · -- The composite with a holomorphic function is holomorphic.
    have hl := isComplexLinearMap_fderiv_realChart (z := z) (hf _)
    rw [mfderiv_comp z ((hu _).mdifferentiableAt one_ne_zero)
      ((hφ.contMDiff _).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv]
    have hj := (isComplexLinearMap_iff_apply _ _ _).1 hl stdComplexLineReal
    rw [AlmostComplexStructure.product_apply_stdComplexLineReal] at hj
    have hD := (isComplexLinearMap_iff_apply _ _ _).1
      (isComplexLinearMap_mfderiv_of_stdComplexLineImag_eq (hhol (Complex.realChart f z)))
      (fderiv ℝ (Complex.realChart f) z stdComplexLineReal)
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.realChart f z)) hj).trans
      (hD.trans (J₀.almostComplexStructureAt_apply _ _))
  · rw [Complex.realChart_mk, Complex.realChart_mk]
    refine congrArg _ ((congrArg Complex.exp ?_).trans (Complex.exp_periodic _))
    push_cast
    ring

end Cylinder

/-! ### Floer solutions with values in a compact set -/

section Floer

variable [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
  {α : SmoothForm I M ℝ 1} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}
  {U : Set (ℝ × ℝ)}

/-- The energy densities of Floer solutions with values in a compact subset of an exact manifold do
not blow up at a point of the domain: rescaling would produce a nonconstant holomorphic plane. -/
private theorem IsNondegenerate.not_tendsto_floerEnergyDensity_atTop_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hU : IsOpen U)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U)
    (hJs : ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z₀ x v = J₀ x v)
    {u : ℕ → ℝ × ℝ → M} {z : ℕ → ℝ × ℝ}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U) (huQ : ∀ n, MapsTo (u n) U Q)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) (hz : Tendsto z atTop (𝓝 z₀)) :
    ¬Tendsto (fun n ↦ ω.floerEnergyDensity Ks Kt (u n) (z n)) atTop atTop := by
  intro hblow
  obtain ⟨J₀, hJ₀⟩ := hJs
  have hJ₀t : ω.Tames J₀ := SmoothTwoForm.tames_iff.2 fun x v hv ↦ by
    simpa only [hJ₀, IsNondegenerate.symplecticFormAt_apply] using hJt z₀ hz₀ x v hv
  -- On a compact disc about `z₀` the data satisfy uniform bounds at the points of `Q`.
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  have hmono (x : M) : closedBall z₀ r ×ˢ (extChartAt I x).target ⊆
      U ×ˢ (extChartAt I x).target := prod_mono hrU subset_rfl
  obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
    (isCompact_closedBall z₀ r) hQ (fun x _ ↦ (hJ x).continuousOn.mono (hmono x))
    (fun x _ ↦ (hXs x).continuousOn.mono (hmono x))
    (fun x _ ↦ (hXt x).continuousOn.mono (hmono x)) (fun y hy x _ ↦ hJt y (hrU hy) x) he
  have hsub : ball z₀ r ⊆ closedBall z₀ r := ball_subset_closedBall
  have hmono' (x : M) : ball z₀ r ×ˢ (extChartAt I x).target ⊆ U ×ˢ (extChartAt I x).target :=
    prod_mono (hsub.trans hrU) subset_rfl
  -- The rescaled solutions converge to a nonconstant `J₀`-holomorphic plane in `Q`.
  obtain ⟨_, -, hbub⟩ := hω.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂ hQ
    (fun x _ ↦ he.mdifferentiable one_ne_zero x) he_inj isOpen_ball (mem_ball_self hr)
    (fun x _ ↦ (hJ x).mono (hmono' x)) (fun x _ ↦ (hXs x).mono (hmono' x))
    (fun x _ ↦ (hXt x).mono (hmono' x)) (fun y hy ↦ hJt y (hrU (hsub hy))) hc
    (fun y hy ↦ hJc y (hsub hy)) (fun y hy x hx ↦ (hB y (hsub hy) x hx).1)
    (fun y hy x hx ↦ (hB y (hsub hy) x hx).2) hJ₀
  obtain ⟨-, -, -, v, -, -, -, -, -, hv, hvQ, hhol, ⟨w, w', hne⟩, -⟩ := hbub
    (fun n ↦ (hu n).mono (hsub.trans hrU)) (fun n ↦ (huQ n).mono_left (hsub.trans hrU))
    (fun n ↦ (ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hU
      ((hu n).of_le (by simp)) (fun x ↦ (hXs x).continuousOn)
      fun x ↦ (hXt x).continuousOn).mono (hsub.trans hrU))
    (fun n y hy ↦ hfl n y (hrU (hsub hy))) hz hblow
  exact hne (hJ₀t.apply_eq_of_mextDeriv_eq hα hQ (hv.of_le (by simp)) hvQ hhol w w')

/-- **An a priori bound for Floer solutions in a compact subset of an exact manifold.**
Let `ω = dα` be a nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact.
Let `K = K_s ds + K_t dt` be a perturbation on an open set `U ⊆ ℝ × ℝ` whose Hamiltonian vector
fields are `C¹` in the charts of `M`, and let `J(z, x)` be almost complex structures tamed by `ω`
and `C¹` in the charts of `M`, with every frozen structure `J(z, ·)` a smooth almost complex
structure. Let `e : M → F` be a `C¹` map into a normed space, injective on `Q`.

For every compact set `D ⊆ U` there is a constant `A` bounding on `D` the Floer energy density of
every smooth solution `u` of the Floer equation `(du - X_K)^{0,1} = 0` on `U` with values in `Q`. No
bound on the energy of `u` is needed. -/
theorem IsNondegenerate.exists_forall_floerEnergyDensity_le_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hU : IsOpen U)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJs : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDU : D ⊆ U) :
    ∃ A, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u U → MapsTo u U Q →
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      ∀ y ∈ D, ω.floerEnergyDensity Ks Kt u y ≤ A := by
  by_contra! hcon
  choose u hu huQ hfl z hz hlt using fun n : ℕ ↦ hcon n
  obtain ⟨z₀, hz₀, φ, hφ, hlim⟩ := hD.tendsto_subseq hz
  refine hω.not_tendsto_floerEnergyDensity_atTop_of_mextDeriv_eq hα hQ hU hJ hXs hXt hJt he he_inj
    (hDU hz₀) (hJs z₀ (hDU hz₀)) (fun n ↦ hu (φ n)) (fun n ↦ huQ (φ n)) (fun n ↦ hfl (φ n)) hlim
    (tendsto_atTop_mono (fun n ↦ (hlt (φ n)).le)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))

/-- **Compactness of Floer solutions in a compact subset of an exact manifold.**
Let `ω = dα` be a nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact.
Let `K = K_s ds + K_t dt` be a perturbation on an open set `U ⊆ ℝ × ℝ` whose Hamiltonian vector
fields are `C¹` in the charts of `M`, and let `J(z, x)` be almost complex structures tamed by `ω`
and `C¹` in the charts of `M`, with every frozen structure `J(z, ·)` a smooth almost complex
structure. Let `e : M → F` be a `C¹` map into a normed space, injective on `Q`.

Let `uₙ` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` on `U` with values in `Q`.
Then there are a subsequence `φ` and a map `v` such that

* `v` is `C¹` on `U` with values in `Q`, and along `φ` the solutions converge to `v` on `U`, locally
  uniformly after applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `x ∈ Q`, the derivatives of the coordinate expressions
  `extChartAt I x ∘ u_{φ n}` converge to the derivative of `extChartAt I x ∘ v` locally uniformly
  on the open set of points of `U` at which `v` lies in the source of the chart at `x`;
* `v` solves the Floer equation on `U`;
* no energy is created: if the `uₙ` have integrable Floer energy density on a measurable set
  `S ⊆ U`, such as a strip, and Floer energy over it at most `E₀`, so does `v`.

No bubbling occurs, and no bound on the energies of the `uₙ` is needed. -/
theorem IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hU : IsOpen U)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJs : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U) (huQ : ∀ n, MapsTo (u n) U Q)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U ∧
      MapsTo v U Q ∧ TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop U ∧
      (∀ z ∈ U, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ x ∈ Q, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ u (φ n)))
        (fderiv ℝ (extChartAt I x ∘ v)) atTop (U ∩ v ⁻¹' (extChartAt I x).source)) ∧
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
      ∀ ⦃S : Set (ℝ × ℝ)⦄ ⦃E₀ : ℝ⦄, MeasurableSet S → S ⊆ U →
        (∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) S) →
        (∀ n, ∫ y in S, ω.floerEnergyDensity Ks Kt (u n) y ≤ E₀) →
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) S ∧
          ∫ y in S, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  have hbd (C : Set (ℝ × ℝ)) (hC : IsCompact C) (hCU : C ⊆ U) :
      ∃ A, ∀ n, ∀ z ∈ C, ω.floerEnergyDensity Ks Kt (u n) z ≤ A := by
    obtain ⟨A, hA⟩ := hω.exists_forall_floerEnergyDensity_le_of_mextDeriv_eq hα hQ hU hJ hXs hXt
      hJt hJs he he_inj hC hCU
    exact ⟨A, fun n ↦ hA (hu n) (huQ n) (hfl n)⟩
  have hud (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ U) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u n) z :=
    ((hu n).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hed := he.mdifferentiable one_ne_zero
  -- The bounds on the energy densities bound the derivatives of the `e ∘ uₙ` on compact sets.
  obtain ⟨φ, hφ, v, hv, hvQ, hconv, hpt⟩ :=
    hQ.exists_strictMono_tendstoLocallyUniformlyOn_comp_of_norm_fderiv_le
      he.continuous.continuousOn he_inj hU (u := u)
      (fun n z hz ↦ (mdifferentiableAt_iff_differentiableAt.1
        ((hed _).comp z (hud n hz))).differentiableWithinAt) huQ fun C hC hCU ↦ by
        have hmono (x : M) : C ×ˢ (extChartAt I x).target ⊆ U ×ˢ (extChartAt I x).target :=
          prod_mono hCU subset_rfl
        obtain ⟨A, hA⟩ := hbd C hC hCU
        obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
          hC hQ (fun x _ ↦ (hJ x).continuousOn.mono (hmono x))
          (fun x _ ↦ (hXs x).continuousOn.mono (hmono x))
          (fun x _ ↦ (hXt x).continuousOn.mono (hmono x)) (fun y hy x _ ↦ hJt y (hCU hy) x) he
        exact ⟨2 * (√(A / c) + B), fun n z hz ↦
          have hzQ := huQ n (hCU hz)
          hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc (hed _) (hud n (hCU hz))
            (hJc z hz _ hzQ) (hB z hz _ hzQ).1 (hB z hz _ hzQ).2 (hfl n z (hCU hz)) (hA n z hz)⟩
  obtain ⟨hv1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
    hU hQ (fun x _ ↦ hJ x) (fun x _ ↦ hXs x) (fun x _ ↦ hXt x) he.continuous.continuousOn he_inj
    hJt (fun n ↦ hu (φ n)) (fun n ↦ huQ (φ n)) (fun n ↦ hfl (φ n))
    (fun C hC hCU ↦ (hbd C hC hCU).imp fun _ hA n ↦ hA (φ n)) hv hvQ hconv hpt
  refine ⟨φ, v, hφ, hv1, hvQ, hconv, hpt, hdconv, hvfl, fun S E₀ hS hSU hint hE ↦ ?_⟩
  -- The energy densities converge pointwise, so Fatou's lemma bounds the energy of the limit.
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo hQ
    (fun x _ ↦ (hXs x).continuousOn) (fun x _ ↦ (hXt x).continuousOn)
    he.continuous.continuousOn he_inj hU subset_rfl
    (fun n z hz ↦ (hud (φ n) hz).mdifferentiableWithinAt) (fun n ↦ huQ (φ n)) hv1 hvQ hconv hdconv
  exact integrableOn_and_setIntegral_le_of_tendsto (l := atTop) (U := fun _ ↦ S)
    (F := fun n ↦ ω.floerEnergyDensity Ks Kt (u (φ n))) (.of_forall fun _ ↦ hS)
    (.of_forall fun n ↦ hint (φ n)) (.of_forall fun n ↦ (ae_restrict_iff' hS).2 <| .of_forall
      fun y hy ↦ floerEnergyDensity_nonneg hω (hJt y (hSU hy) _) (hfl (φ n) y (hSU hy)))
    (.of_forall fun n ↦ hE (φ n)) ((ae_restrict_iff' hS).2 <| .of_forall fun y hy ↦
      ⟨.of_forall fun _ ↦ hy, hdens.tendsto_at (hSU hy)⟩)

end Floer

end TauCeti.SmoothTwoForm
