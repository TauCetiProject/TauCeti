/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Normed.Operator.ClosedRange.Transversal
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Isolation of rigid connecting trajectories modulo translation

Let `u` be a nonstationary connecting trajectory of the Floer equation between nondegenerate
one-periodic orbits. Its translates `(s, t) ↦ u(s + c, t)` are connecting trajectories, so the
linearized operator `D_u` on `W^{1,2}` has the element `∂_s u` in its kernel. This file shows that
if the kernel is no larger, then every connecting trajectory close to `u` is a translate of `u`
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_forall_exists_comp_add_eq`).

The proof does not use surjectivity of `D_u`, but only that its range is closed.

* **Slice.** The function `c ↦ ∫ ⟪∂_s u(z), v(z + (c, 0)) - u(z)⟫` has derivative
  `∫ ‖∂_s u‖² > 0` at `c = 0` when `v = u`. By the intermediate value theorem it vanishes at a small
  `c` when `v` is uniformly close to `u`
  (`TauCeti.Floer.exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero`). So, after a small
  translation of `v`, the difference `v - u` is orthogonal to `∂_s u`.
* **Linear estimate.** On the orthogonal complement of `∂_s u` the operator `D_u` is bounded below,
  because its range is closed and its kernel is the line spanned by `∂_s u`.
* **Uniqueness on the slice.** The difference `v - u` decays exponentially, so it lies in `W^{1,2}`.
  Since `u` and `v` solve the same equation, `D_u (v - u)` is the quadratic remainder, whose norm is
  at most a multiple of `sup ‖v - u‖` times the norm of `v - u`. When the supremum is small, this
  contradicts the linear estimate unless `v = u`
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_forall_eq_of_integral_inner_eq_zero`).

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math.
  **41** (1988), 775–813, on the spaces of trajectories as zero sets of Fredholm sections.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal Manifold RealInnerProductSpace

namespace TauCeti

open CylinderSobolev
open StripSobolev (jet stripMeasure)

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A map of the plane whose derivative is bounded by `M` moves by at most `M |c|` under the
translation by `c` in the `s` direction. -/
private theorem norm_comp_add_sub_le_mul_abs {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M) (z : ℝ × ℝ) (c : ℝ) : ‖u (z + (c, 0)) - u z‖ ≤ M * |c| := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun x _ ↦ hu.differentiable one_ne_zero x) (fun x _ ↦ hM x) convex_univ
    (mem_univ z) (mem_univ (z + (c, 0)))
  rwa [add_sub_cancel_left, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg c),
    Real.norm_eq_abs] at h

/-- **Translation moves the `L²` pairing with `∂_s u`.** The integral of
`⟪∂_s u(z), u(z + (c, 0)) - u(z)⟫` over the strip has derivative `∫ ‖∂_s u‖²` at `c = 0`. -/
private theorem hasDerivAt_integral_inner_comp_add_sub {u : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M)
    (hint : Integrable (fun z ↦ fderiv ℝ u z (1, 0)) stripMeasure) :
    HasDerivAt (fun c : ℝ ↦ ∫ z, ⟪fderiv ℝ u z (1, 0), u (z + (c, 0)) - u z⟫ ∂stripMeasure)
      (∫ z, ⟪fderiv ℝ u z (1, 0), fderiv ℝ u z (1, 0)⟫ ∂stripMeasure) 0 := by
  set w : ℝ × ℝ → V := fun z ↦ fderiv ℝ u z (1, 0)
  have hwc : Continuous w := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwM (z : ℝ × ℝ) : ‖w z‖ ≤ M := ((fderiv ℝ u z).unit_le_opNorm _ (by simp)).trans (hM z)
  have hzero (z : ℝ × ℝ) : z + ((0 : ℝ), (0 : ℝ)) = z := add_zero z
  have hadd (c : ℝ) : Continuous fun z : ℝ × ℝ ↦ z + (c, 0) := by fun_prop
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stripMeasure) (x₀ := (0 : ℝ))
    (F := fun c z ↦ ⟪w z, u (z + (c, 0)) - u z⟫) (F' := fun c z ↦ ⟪w z, w (z + (c, 0))⟫)
    (bound := fun z ↦ M * ‖w z‖) univ_mem (.of_forall fun c ↦
      (hwc.inner ((hu.continuous.comp (hadd c)).sub hu.continuous)).aestronglyMeasurable)
    (by simp only [hzero, sub_self, inner_zero_right]; exact integrable_zero _ _ _)
    (hwc.inner (hwc.comp (hadd 0))).aestronglyMeasurable
    (.of_forall fun z c _ ↦ (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hwM _) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    (hint.norm.const_mul M) (.of_forall fun z c _ ↦ ?_)).2
  · simp only [hzero] at h
    exact h
  · have hline : HasDerivAt (fun c : ℝ ↦ z + (c, (0 : ℝ))) (1, 0) c :=
      ((hasDerivAt_id c).prodMk (hasDerivAt_const c (0 : ℝ))).const_add z
    exact (innerSL ℝ (w z)).hasFDerivAt.comp_hasDerivAt c
      (((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt c hline).sub_const (u z))

/-- If `∂_s u` is bounded, integrable and not almost everywhere zero on the strip, the integral of
`⟪∂_s u(z), u(z + (c, 0)) - u(z)⟫` takes a positive value at some `c ∈ (0, ε)` and a negative value
at some `c ∈ (-ε, 0)`. -/
private theorem exists_integral_inner_comp_add_sub_pos_neg {u : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M)
    (hint : Integrable (fun z ↦ fderiv ℝ u z (1, 0)) stripMeasure)
    (hne : ¬(fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ a ∈ Ioo 0 ε, 0 < ∫ z, ⟪fderiv ℝ u z (1, 0), u (z + (a, 0)) - u z⟫ ∂stripMeasure) ∧
      ∃ b ∈ Ioo (-ε) 0, ∫ z, ⟪fderiv ℝ u z (1, 0), u (z + (b, 0)) - u z⟫ ∂stripMeasure < 0 := by
  set w : ℝ × ℝ → V := fun z ↦ fderiv ℝ u z (1, 0)
  have hwc : Continuous w := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsq : Integrable (fun z ↦ ⟪w z, w z⟫) stripMeasure :=
    (hint.norm.const_mul M).mono' (hwc.inner hwc).aestronglyMeasurable (.of_forall fun z ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((fderiv ℝ u z).unit_le_opNorm _ (by simp)).trans (hM z)) (norm_nonneg _)))
  have hpos : 0 < ∫ z, ⟪w z, w z⟫ ∂stripMeasure := by
    refine (integral_nonneg fun z ↦ real_inner_self_nonneg).lt_of_ne' fun h0 ↦ hne ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z ↦ real_inner_self_nonneg) hsq).1 h0]
      with z hz
    exact inner_self_eq_zero.1 hz
  set G : ℝ → ℝ := fun c ↦ ∫ z, ⟪w z, u (z + (c, 0)) - u z⟫ ∂stripMeasure
  have hslope := (hasDerivAt_iff_tendsto_slope.1
    (hasDerivAt_integral_inner_comp_add_sub hu hM hint)).eventually (lt_mem_nhds hpos)
  have hG0 : G 0 = 0 := by
    have hzero (z : ℝ × ℝ) : z + ((0 : ℝ), (0 : ℝ)) = z := add_zero z
    simp only [G, hzero, sub_self, inner_zero_right, integral_zero]
  have hsl (c : ℝ) : G c = c * slope G 0 c := by
    simpa [hG0] using (sub_smul_slope G 0 c).symm
  obtain ⟨a, haS, ha⟩ := ((hslope.filter_mono (nhdsGT_le_nhdsNE 0)).and
    (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨b, hbS, hb⟩ := ((hslope.filter_mono (nhdsLT_le_nhdsNE 0)).and
    (Ioo_mem_nhdsLT (neg_lt_zero.2 hε))).exists
  exact ⟨⟨a, ha, (mul_pos ha.1 haS).trans_eq (hsl a).symm⟩,
    b, hb, (hsl b).trans_lt (mul_neg_of_neg_of_pos hb.2 hbS)⟩

/-- If `v` is `η`-close to `u` and `|c| ≤ ε`, the pairing of a vector `a` with
`v(z + (c, 0)) - u(z)` is at most `(η + M ε) ‖a‖`, where `M` bounds the derivative of `u`. -/
private theorem norm_inner_comp_add_sub_le {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M) {η ε c : ℝ} (hvu : ∀ z, ‖v z - u z‖ ≤ η) (hc : |c| ≤ ε) (a : V)
    (z : ℝ × ℝ) : ‖⟪a, v (z + (c, 0)) - u z⟫‖ ≤ (η + M * ε) * ‖a‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc _ ≤ ‖v (z + (c, 0)) - u (z + (c, 0))‖ + ‖u (z + (c, 0)) - u z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (hvu _) ((norm_comp_add_sub_le_mul_abs hu hM z c).trans
        (mul_le_mul_of_nonneg_left hc ((norm_nonneg _).trans (hM 0))))

/-- **The slice condition can be achieved by a small translation.** Let `u` be a `C¹` map of the
plane with bounded derivative, whose derivative `∂_s u` is integrable on the strip `ℝ × [0, 1]` and
does not vanish almost everywhere there. For every `ε > 0`, each continuous map `v` that is
uniformly close enough to `u` has a translate `v(· + (c, 0))` with `|c| ≤ ε` for which
`v(· + (c, 0)) - u` is `L²`-orthogonal to `∂_s u` on the strip. -/
theorem exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero {u : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ u z‖ ≤ M)
    (hint : Integrable (fun z ↦ fderiv ℝ u z (1, 0)) stripMeasure)
    (hne : ¬(fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ v : ℝ × ℝ → V, Continuous v → (∀ z, ‖v z - u z‖ ≤ η) →
      ∃ c, |c| ≤ ε ∧ ∫ z, ⟪fderiv ℝ u z (1, 0), v (z + (c, 0)) - u z⟫ ∂stripMeasure = 0 := by
  set w : ℝ × ℝ → V := fun z ↦ fderiv ℝ u z (1, 0)
  have hwc : Continuous w := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- For `v = u`, the integral takes both signs for small `c`.
  set G : (ℝ × ℝ → V) → ℝ → ℝ := fun v c ↦ ∫ z, ⟪w z, v (z + (c, 0)) - u z⟫ ∂stripMeasure
  have hadd (c : ℝ) : Continuous fun z : ℝ × ℝ ↦ z + (c, 0) := by fun_prop
  have hGm {v : ℝ × ℝ → V} (hv : Continuous v) (c : ℝ) :
      AEStronglyMeasurable (fun z ↦ ⟪w z, v (z + (c, 0)) - u z⟫) stripMeasure :=
    (hwc.inner ((hv.comp (hadd c)).sub hu.continuous)).aestronglyMeasurable
  obtain ⟨⟨a, ha, hGa⟩, b, hb, hGb⟩ := exists_integral_inner_comp_add_sub_pos_neg hu hM hint hne hε
  change 0 < G u a at hGa
  change G u b < 0 at hGb
  set I := ∫ z, ‖w z‖ ∂stripMeasure
  have : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  set m := min (G u a) (-G u b)
  have hm : 0 < m := lt_min hGa (neg_pos.2 hGb)
  refine ⟨m / (I + 1), by positivity, fun v hv hvu ↦ ?_⟩
  set η := m / (I + 1)
  have hη : 0 < η := by positivity
  have hηI : η * I < m := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  -- The integrand for `v` is dominated on bounded sets of translations.
  have hdom {v' : ℝ × ℝ → V} (hv' : ∀ z, ‖v' z - u z‖ ≤ η) (z : ℝ × ℝ) {c : ℝ} (hc : |c| ≤ ε) :
      ‖⟪w z, v' (z + (c, 0)) - u z⟫‖ ≤ (η + M * ε) * ‖w z‖ :=
    norm_inner_comp_add_sub_le hu hM hv' hc (w z) z
  have hii {v' : ℝ × ℝ → V} (hc' : Continuous v') (hv' : ∀ z, ‖v' z - u z‖ ≤ η) {c : ℝ}
      (hc : |c| ≤ ε) : Integrable (fun z ↦ ⟪w z, v' (z + (c, 0)) - u z⟫) stripMeasure :=
    (hint.norm.const_mul _).mono' (hGm hc' c) (.of_forall fun z ↦ hdom hv' z hc)
  have hclose {c : ℝ} (hc : |c| ≤ ε) : |G v c - G u c| ≤ η * I := by
    rw [← integral_sub (hii hv hvu hc) (hii hu.continuous (by simp [hη.le]) hc),
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint.norm.const_mul η) (.of_forall fun z ↦ ?_)
    rw [← inner_sub_right, sub_sub_sub_cancel_right, mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hvu _) (norm_nonneg _))
  have hba : b ≤ a := (hb.2.trans ha.1).le
  have habs {c : ℝ} (hc : c ∈ Icc b a) : |c| ≤ ε :=
    abs_le.2 ⟨by linarith [hc.1, hb.1], by linarith [hc.2, ha.2]⟩
  have hcont : ContinuousOn (G v) (Icc b a) :=
    continuousOn_of_dominated (fun c _ ↦ hGm hv c)
      (fun c hc ↦ .of_forall fun z ↦ hdom hvu z (habs hc)) (hint.norm.const_mul _)
      (.of_forall fun z ↦ (continuous_const.inner ((hv.comp (by fun_prop)).sub
        continuous_const)).continuousOn)
  have h1 := abs_le.1 (hclose (habs (right_mem_Icc.2 hba)))
  have h2 := abs_le.1 (hclose (habs (left_mem_Icc.2 hba)))
  obtain ⟨c, hc, hGc⟩ := intermediate_value_Icc hba hcont (show (0 : ℝ) ∈ Icc (G v b) (G v a) from
    ⟨by linarith [min_le_right (G u a) (-G u b), h2.2],
      by linarith [min_le_left (G u a) (-G u b), h1.1]⟩)
  exact ⟨c, habs hc, hGc⟩

end Floer

namespace SymplecticForm.IsConnectingTrajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- **The linearized operator is bounded below transversally to translation.** If the kernel of the
linearized operator `D_u` at a nonstationary connecting trajectory `u` has dimension one, then
`‖x‖ ≤ C ‖D_u x‖` for all `x` in `W^{1,2}` that are `L²`-orthogonal to `∂_s u`. -/
private theorem exists_pos_forall_norm_le_mul_norm_floerSobolevOperator
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hker : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).ker = 1) :
    ∃ C > 0, ∀ x : W1p V 2, ∫ z, ⟪fderiv ℝ u z (1, 0), valueL 2 x z⟫ ∂stripMeasure = 0 →
      ‖x‖ ≤ C * ‖ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          u x‖ := by
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x hx ↦ (hJc t x hx).tames
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hJ1 := hJ.of_le one_le_two
  have hu1 := h.contDiff_nat 1
  have hcl := hK.isClosed
  have hw : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) 2 stripMeasure :=
    h.memLp_fderiv_apply_one_zero hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁ two_ne_zero
  obtain ⟨hδ₀, hδ₁⟩ := h.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁
    hnd₁
  obtain ⟨x, hx, hxv⟩ := ω.exists_mem_ker_floerSobolevOperator_valueL_eq hL hH2 hx₀ hnd₀ hx₁ hnd₁
    hJ1 (fun t ↦ hJc _ _ (h.left_mem hcl t)) (fun t ↦ hJc _ _ (h.right_mem hcl t))
    (h.contDiff_nat 3) (fun z ↦ hJc _ _ (h.mem z)) (fun s t ↦ h.periodic s t)
    h.floerOperator_eq_zero h.tendstoUniformly_atBot.tendstoUniformlyOn
    h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁ hw
  have hclosed := ω.isClosed_range_floerSobolevOperator hL hH2 hx₀ hnd₀ hx₁ hnd₁ hJ1
    (fun t ↦ hJc _ _ (h.left_mem hcl t)) (fun t ↦ hJc _ _ (h.right_mem hcl t)) hu1
    (fun z ↦ hJc _ _ (h.mem z)) h.tendstoUniformly_atBot.tendstoUniformlyOn
    h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁
  -- The pairing with `∂_s u` in `L²`, which does not vanish on `∂_s u` itself.
  set W := hw.toLp fun z ↦ fderiv ℝ u z (1, 0)
  set ℓ : W1p V 2 →L[ℝ] ℝ := (innerSL ℝ W).comp (valueL 2)
  have hℓ (y : W1p V 2) : ℓ y = ∫ z, ⟪fderiv ℝ u z (1, 0), valueL 2 y z⟫ ∂stripMeasure := by
    refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
    filter_upwards [hw.coeFn_toLp] with z hz
    rw [hz]
    rfl
  have hW : W ≠ 0 := fun hW ↦ h.not_fderiv_apply_one_zero_ae_eq_zero hns
    (hw.coeFn_toLp.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 hW))
  have hℓx : ℓ x ≠ 0 := by
    change ⟪W, valueL 2 x⟫ ≠ 0
    rw [hxv]
    exact inner_self_ne_zero.2 hW
  obtain ⟨C, hC, hCx⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_finrank_ker_eq_one _
    hclosed hker hx hℓx
  exact ⟨C, hC, fun y hy ↦ hCx y ((hℓ y).trans hy)⟩

/-- The defect `∂_t u - X_{H_t}(u)` of a connecting trajectory in a compact set is bounded on the
strip `ℝ × [0, 1]`. -/
private theorem exists_forall_norm_fderiv_stdComplexLineImag_sub_le
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    ∃ B, 0 ≤ B ∧ ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ u z stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z)‖ ≤ B := by
  obtain ⟨M, hM⟩ := h.exists_forall_norm_fderiv_le hH hHper hJ hK hJt
  obtain ⟨X, hX⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous.continuousOn
  refine ⟨|M + X|, abs_nonneg _, fun z hz ↦ (norm_sub_le _ _).trans
    ((add_le_add (((fderiv ℝ u z).unit_le_opNorm _ ?_).trans (hM z))
      (hX (z.2, u z) ⟨hz, h.mem z⟩)).trans (le_abs_self _))⟩
  simp [stdComplexLineImag_eq]

/-- **The linearized operator is quadratically small on differences of trajectories.** If `v` is a
connecting trajectory with the same ends as `u` and `‖v - u‖ ≤ ε` is small, then the element `x` of
`W^{1,2}` represented by `v - u` satisfies `‖D_u x‖ ≤ A ε ‖x‖`, where `A` depends only on `u`. -/
private theorem exists_pos_forall_norm_floerSobolevOperator_le_mul
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ δ > 0, ∃ A, 0 ≤ A ∧ ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → ∀ ε ≤ δ,
      (∀ z, ‖v z - u z‖ ≤ ε) → ∀ x : W1p V 2,
        ((x : Lp (V × V × V) 2 stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) →
          ‖ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ H w.2) u x‖ ≤ A * ε * ‖x‖ := by
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x hx ↦ (hJc t x hx).tames
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hu1 := h.contDiff_nat 1
  obtain ⟨hδ₀, hδ₁⟩ := h.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁
    hnd₁
  have hM := ω.memLp_floerJetCoeff hH2 (hJ.of_le one_le_two) hu1
    h.tendstoUniformly_atBot.tendstoUniformlyOn h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁
  obtain ⟨B, hB, hd⟩ := h.exists_forall_norm_fderiv_stdComplexLineImag_sub_le hH2 hHper hJ hK hJt
  obtain ⟨δ, hδ, Cq, hq⟩ :=
    ω.exists_pos_forall_norm_floerOperator_add_sub_floerOperator_sub_floerLinearization_le
      (P := ℝ) (K := Icc (0 : ℝ) 1 ×ˢ K) (isCompact_Icc.prod hK)
      (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0) (Kt := H)
      (fun _ _ ↦ hJ.contDiffAt) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hH.contDiffAt)
  set A := |Cq| * (2 + B)
  have hA : 0 ≤ A := by positivity
  refine ⟨δ, hδ, A, hA, fun v hv ε hεδ hvu x hxj ↦ ?_⟩
  set ξ : ℝ × ℝ → V := v - u
  have hξ : ContDiff ℝ 1 ξ := (hv.contDiff_nat 1).sub hu1
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_floerSobolevOperator ω hM x, hxj,
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ hz
  rw [h₁, h₂, floerJetCoeff_jet]
  have hqz := hq Prod.snd u ξ z (hu1.differentiable (by simp) z)
    (hξ.differentiable one_ne_zero z) ⟨hz.2, h.mem z⟩ ((hvu z).trans hεδ)
  have huv : u + ξ = v := add_sub_cancel u v
  rw [huv, hv.floerOperator_eq_zero z, h.floerOperator_eq_zero z, sub_zero, zero_sub,
    norm_neg] at hqz
  refine hqz.trans ?_
  have hdz := hd z hz.2
  have hj0 : ‖ξ z‖ ≤ ‖jet ξ z‖ := by
    rw [StripSobolev.jet_apply, Prod.norm_mk]
    exact le_max_left _ _
  have hj1 : ‖fderiv ℝ ξ z stdComplexLineImag‖ ≤ ‖jet ξ z‖ := by
    rw [stdComplexLineImag_eq, StripSobolev.jet_apply, Prod.norm_mk, Prod.norm_mk]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hξε : ‖ξ z‖ ≤ ε := hvu z
  have hε : 0 ≤ ε := (norm_nonneg _).trans hξε
  calc _ ≤ |Cq| * (‖ξ z‖ ^ 2 * (1 + B) + ‖ξ z‖ * ‖fderiv ℝ ξ z stdComplexLineImag‖) := by
        refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
        gcongr
    _ ≤ |Cq| * (ε * ‖jet ξ z‖ * (1 + B) + ε * ‖jet ξ z‖) := by
        rw [sq]
        gcongr
    _ = A * ε * ‖jet ξ z‖ := by ring
    _ = A * ε * ‖(x : Lp (V × V × V) 2 stripMeasure) z‖ := by rw [h₂]

/-- **Uniqueness of rigid trajectories on the slice.** Let `u` be a nonstationary connecting
trajectory whose linearized operator has one-dimensional kernel. A connecting trajectory `v` with
the same ends that is uniformly close to `u`, and for which `v - u` is `L²`-orthogonal to `∂_s u` on
the strip `ℝ × [0, 1]`, is equal to `u`. -/
theorem exists_pos_forall_eq_of_integral_inner_eq_zero
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hker : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).ker = 1) :
    ∃ ε > 0, ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → (∀ z, ‖v z - u z‖ ≤ ε) →
      ∫ z, ⟪fderiv ℝ u z (1, 0), v z - u z⟫ ∂stripMeasure = 0 → v = u := by
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x hx ↦ (hJc t x hx).tames
  obtain ⟨C, hC, hCx⟩ := h.exists_pos_forall_norm_le_mul_norm_floerSobolevOperator hns hH hHper hJ
    hJper hK hJc hL hx₀ hnd₀ hx₁ hnd₁ hker
  obtain ⟨δ, hδ, A, hA, hquad⟩ := h.exists_pos_forall_norm_floerSobolevOperator_le_mul hH hHper hJ
    hJper hK hJc hL hx₀ hnd₀ hx₁ hnd₁
  refine ⟨min δ (1 / (2 * (C * A + 1))), lt_min hδ (by positivity), fun v hv hvu hslice ↦ ?_⟩
  set ε := min δ (1 / (2 * (C * A + 1)))
  have hε : 0 < ε := lt_min hδ (by positivity)
  -- `ξ = v - u` defines an element `x` of `W^{1,2}`.
  set ξ : ℝ × ℝ → V := v - u
  have hξ : ContDiff ℝ 2 ξ := (hv.contDiff_nat 2).sub (h.contDiff_nat 2)
  have hξper (s t : ℝ) : ξ (s, t + 1) = ξ (s, t) :=
    congrArg₂ (· - ·) (hv.periodic s t) (h.periodic s t)
  obtain ⟨κ, hκ, B, hB⟩ := h.exists_pos_norm_jet_sub_le_exp hv hH hHper hJ hJper hK hJt hL
    hx₀ hnd₀ hx₁ hnd₁
  obtain ⟨hj, hmem, -⟩ := exists_mem_W1p_norm_le ENNReal.ofNat_ne_top hξ hξper
    ((memLp_exp_neg_mul_abs hκ 2 two_ne_zero).const_mul B) hB
  set x : W1p V 2 := ⟨_, hmem⟩
  have hxj : ((x : Lp (V × V × V) 2 stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet ξ :=
    hj.coeFn_toLp
  have hxv : valueL 2 x =ᵐ[stripMeasure] ξ := by
    filter_upwards [coeFn_valueL x, hxj] with z h₁ h₂
    rw [h₁, h₂, StripSobolev.jet_apply]
  -- `D_u ξ` is quadratically small, since `u` and `v` solve the same equation.
  have hsmall := hquad v hv ε (min_le_left _ _) hvu x hxj
  -- So `x` vanishes, by the estimate transversal to translation.
  have hx := hCx x <| by
    refine (integral_congr_ae ?_).trans hslice
    filter_upwards [hxv] with z hz
    rw [hz]
    rfl
  have hx0 : ‖x‖ = 0 := by
    have hCA : C * A * ε ≤ 1 / 2 := by
      calc C * A * ε ≤ (C * A + 1) * (1 / (2 * (C * A + 1))) :=
            mul_le_mul (by linarith) (min_le_right _ _) hε.le (by positivity)
        _ = 1 / 2 := by field_simp
    nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_left hsmall hC.le,
      mul_le_mul_of_nonneg_right hCA (norm_nonneg x)]
  have hξ0 : ξ = 0 := by
    refine eq_zero_of_ae_eq_zero hξ.continuous hξper ?_
    rw [norm_eq_zero.1 hx0, map_zero] at hxv
    exact hxv.symm.trans (Lp.coeFn_zero V 2 stripMeasure)
  exact sub_eq_zero.1 hξ0

/-- **Rigid connecting trajectories are isolated modulo translation.** Let `u` be a nonstationary
connecting trajectory in the compact set `K` between nondegenerate one-periodic orbits, and suppose
that the kernel of its linearized operator on `W^{1,2}` has dimension one. Then every connecting
trajectory with the same ends that is uniformly close enough to `u` is a translate of `u` in the
`s` direction. -/
theorem exists_pos_forall_exists_comp_add_eq
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hker : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).ker = 1) :
    ∃ ε > 0, ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → (∀ z, ‖v z - u z‖ ≤ ε) →
      ∃ c : ℝ, ∀ z, v (z + (c, 0)) = u z := by
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x hx ↦ (hJc t x hx).tames
  have hu1 := h.contDiff_nat 1
  obtain ⟨ε, hε, huniq⟩ := h.exists_pos_forall_eq_of_integral_inner_eq_zero hns hH hHper hJ hJper
    hK hJc hL hx₀ hnd₀ hx₁ hnd₁ hker
  obtain ⟨M, hM⟩ := h.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨η, hη, hslice⟩ := Floer.exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero hu1
    hM (memLp_one_iff_integrable.1 (h.memLp_fderiv_apply_one_zero hH hHper hJ hJper hK hJt hL hx₀
      hnd₀ hx₁ hnd₁ one_ne_zero)) (h.not_fderiv_apply_one_zero_ae_eq_zero hns)
    (ε := ε / (2 * (M + 1))) (by positivity)
  refine ⟨min η (ε / 2), lt_min hη (half_pos hε), fun v hv hvu ↦ ?_⟩
  obtain ⟨c, hc, hvc⟩ := hslice v (hv.contDiff_nat 1).continuous
    fun z ↦ (hvu z).trans (min_le_left _ _)
  refine ⟨c, fun z ↦ congrFun (huniq _ (hv.comp_add_right c) (fun z ↦ ?_) hvc) z⟩
  -- The translate of `v` is still close to `u`, since `∂_s u` is bounded.
  have hMc : M * |c| ≤ ε / 2 := by
    calc M * |c| ≤ (M + 1) * (ε / (2 * (M + 1))) :=
          mul_le_mul (by linarith) hc (abs_nonneg _) (by linarith)
      _ = ε / 2 := by field_simp
  linarith [norm_sub_le_norm_sub_add_norm_sub (v (z + (c, 0))) (u (z + (c, 0))) (u z),
    (hvu (z + (c, 0))).trans (min_le_right _ _), Floer.norm_comp_add_sub_le_mul_abs hu1 hM z c]

end SymplecticForm.IsConnectingTrajectory

end TauCeti
