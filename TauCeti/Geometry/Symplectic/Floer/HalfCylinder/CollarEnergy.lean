/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Tameness
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.TameMetric
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# Energy of Floer half-cylinders near their boundary

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, let `H_t` be a time-dependent
Hamiltonian and `J_t` almost complex structures tamed by `ω`. This file studies solutions
`u : [a, b] × (ℝ ⧸ ℤ) → M` of the Floer equation `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` whose
boundary loop `u(b, ·)` lies in the set where the covector `α` vanishes. The example to have in mind
is the Liouville form of a cotangent bundle, which vanishes along the zero section.

Let `ρ ≥ 0` be the energy density of `u`. If `u` takes values in a compact set `Q`, then

`∫_{[a, b] × [0, 1]} ρ ≤ C (b - a) (1 + ∫₀¹ ρ(a, t) dt)`

for a constant `C` depending only on `ω`, `α`, `H`, `J` and `Q`. As `α` vanishes along `u(b, ·)`,
the energy identity reads

`∫_{[a, b] × [0, 1]} ρ = -∫₀¹ α(∂_t u(a, t)) dt + ∫₀¹ (H_t(u(b, t)) - H_t(u(a, t))) dt`.

Since `α` vanishes at `u(b, t)`, its size at `u(a, t)` is at most a multiple of the length of the
curve `u(·, t)`, and the square of this length is at most a multiple of `(b - a) ∫ ρ(s, t) ds`. So
`|α(∂_t u(a, t))|` is at most `∫ ρ(s, t) ds / 8` plus a multiple of `(b - a) (1 + ρ(a, t))`. The
Hamiltonian term is estimated in the same way, and the multiples of `∫ ρ` are absorbed on the left.

For the energy `E(h)` of the collar `[b - h, b] × [0, 1]` this is the differential inequality
`E(h) ≤ C h (1 + E'(h))`, which integrates to `E(h) ≤ h ^ μ (2 + E(1))` with `μ > 0`. So the energy
of a family of such half-cylinders with bounded energy does not concentrate along the boundary.
No bound on the derivatives of `u` is assumed.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_mul`: the
  collar inequality.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_rpow_mul`:
  the power decay of the energy of collars.

## References

* D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Sections 4.4 and 4.5, for the isoperimetric argument on discs and
  annuli, of which the argument here is the analogue for a collar.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 4, for the half-cylinders in a
  cotangent bundle.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped Interval Manifold

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {P : Type*} [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {D : Set P} {Q : Set M}

/-- Near a point `x₀` the energy form `ω(v, J v)` bounds the square of the chart coordinates
of `v`. -/
private theorem IsNondegenerate.exists_forall_mul_norm_chart_sq_le (hω : ω.IsNondegenerate)
    (hD : IsCompact D)
    (hJ : ∀ x, ContinuousOn (Floer.almostComplexInChartAt I x J) (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (x₀ : M) :
    ∃ r > 0, closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧ ∃ c > 0,
      ∀ z ∈ D, ∀ x ∈ (extChartAt I x₀).source,
        extChartAt I x₀ x ∈ closedBall (extChartAt I x₀ x₀) r → ∀ v : TangentSpace I x,
          c * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v‖ ^ 2 ≤
            hω.symplecticFormAt x v (J z x v) := by
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x₀)
  obtain ⟨c, hc, _, hcb⟩ := hω.exists_pos_forall_mul_norm_sq_le_eval₂_le_mul_norm_sq x₀ hD
    (isCompact_closedBall _ r) hrt ((hJ x₀).mono (prod_mono subset_rfl hrt))
    fun z hz y _ ↦ hJt z hz _
  refine ⟨r, hr, hrt, c, hc, fun z hz x hx hxr v ↦ ?_⟩
  have hxT := TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hx
  have h := (hcb z hz _ hxr
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v)).1
  rwa [(extChartAt I x₀).left_inv hx, Trivialization.symmL_continuousLinearMapAt _ hxT,
    ← hω.symplecticFormAt_apply] at h

/-- On a compact set, the energy form `ω(v, J v)` bounds the square of the differential of a
Hamiltonian `K z`, uniformly in the parameter `z`. -/
private theorem IsNondegenerate.exists_forall_sq_mvfderiv_le (hω : ω.IsNondegenerate)
    (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x, ContinuousOn (Floer.almostComplexInChartAt I x J) (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {K : P → M → ℝ}
    (hX : ∀ x, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x K)
      (D ×ˢ (extChartAt I x).target)) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ Q, ∀ v : TangentSpace I x,
      mvfderiv I (K z) x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v) := by
  have h0 {z : P} (hz : z ∈ D) (x : M) (v : TangentSpace I x) :
      0 ≤ hω.symplecticFormAt x v (J z x v) :=
    SymplecticForm.Tames.symplecticForm_apply_apply_self_nonneg (hJt z hz x) v
  refine hQ.induction_on (p := fun S ↦ ∃ C ≥ 0, ∀ z ∈ D, ∀ x ∈ S, ∀ v : TangentSpace I x,
      mvfderiv I (K z) x v ^ 2 ≤ C * hω.symplecticFormAt x v (J z x v))
    ⟨0, le_rfl, fun _ _ _ hx ↦ absurd hx (notMem_empty _)⟩
    (fun _ _ hst ⟨C, hC, h⟩ ↦ ⟨C, hC, fun z hz x hx ↦ h z hz x (hst hx)⟩)
    (fun _ _ ⟨C₁, hC₁, h₁⟩ ⟨C₂, _, h₂⟩ ↦ ⟨max C₁ C₂, le_max_of_le_left hC₁, fun z hz x hx v ↦
      hx.elim (fun hx ↦ (h₁ z hz x hx v).trans <|
          mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 hz x v))
        fun hx ↦ (h₂ z hz x hx v).trans <|
          mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 hz x v)⟩) fun x₀ _ ↦ ?_
  obtain ⟨r, hr, hrt, c, hc, hcb⟩ := hω.exists_forall_mul_norm_chart_sq_le hD hJ hJt x₀
  set φ := extChartAt I x₀
  set T := trivializationAt E (TangentSpace I) x₀
  have hB := isCompact_closedBall (φ x₀) r
  obtain ⟨B₁, hB₁⟩ := hB.exists_bound_of_continuousOn
    ((ω.isSmoothForm.continuousOn_inChartAt x₀).mono hrt)
  obtain ⟨B₂, hB₂⟩ := (hD.prod hB).exists_bound_of_continuousOn
    ((hX x₀).mono (prod_mono subset_rfl hrt))
  refine ⟨φ.source ∩ φ ⁻¹' closedBall (φ x₀) r, mem_nhdsWithin_of_mem_nhds
    (inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (closedBall_mem_nhds _ hr))),
    (B₁ * B₂) ^ 2 / c, by positivity, fun z hz x ⟨hxs, hxr⟩ v ↦ ?_⟩
  have hxT : x ∈ T.baseSet :=
    TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hxs
  set a := T.continuousLinearMapAt ℝ x v
  -- In the chart, `dK(v) = ω(X_K, v)` is the coordinate expression of `ω` on bounded vectors.
  have hv : mvfderiv I (K z) x v = RoughForm.inChartAt (ω : RoughForm I M ℝ 2) x₀ (φ x)
      ![ω.hamiltonianVectorFieldInChartAt x₀ K (z, φ x), a] := by
    rw [ω.inChartAt_apply_eq_eval₂ (φ.map_source hxs), hamiltonianVectorFieldInChartAt_apply,
      φ.left_inv hxs, Trivialization.symmL_continuousLinearMapAt _ hxT,
      Trivialization.symmL_continuousLinearMapAt _ hxT, hω.eval₂_hamiltonianVectorField]
  have hle : |mvfderiv I (K z) x v| ≤ B₁ * B₂ * ‖a‖ := by
    rw [hv, ← Real.norm_eq_abs]
    refine ((ContinuousAlternatingMap.le_opNorm _ _).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (hB₁ _ hxr) (hB₂ (z, φ x) ⟨hz, hxr⟩)
        (norm_nonneg _) ((norm_nonneg _).trans (hB₁ _ hxr))) (norm_nonneg a))
    simp [Fin.prod_univ_two, mul_assoc]
  calc mvfderiv I (K z) x v ^ 2 ≤ (B₁ * B₂ * ‖a‖) ^ 2 := sq_le_sq.2 (hle.trans (le_abs_self _))
    _ = (B₁ * B₂) ^ 2 / c * (c * ‖a‖ ^ 2) := by field_simp
    _ ≤ _ := by gcongr; exact hcb z hz x hxs hxr v

/-- A `C¹` curve with `‖G'‖² ≤ k` on `[a, b]` satisfies `‖G b - G a‖² ≤ (b - a) ∫ k`. -/
private theorem norm_sub_sq_le_mul_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {G : ℝ → V} (hG : ContDiff ℝ 1 G) {k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hk : ContinuousOn k (Icc a b)) (hle : ∀ s ∈ Icc a b, ‖deriv G s‖ ^ 2 ≤ k s) :
    ‖G b - G a‖ ^ 2 ≤ (b - a) * ∫ s in a..b, k s := by
  have hG' := hG.continuous_deriv le_rfl
  rw [← intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hG.differentiable one_ne_zero s)
    (hG'.intervalIntegrable a b)]
  have h1 := intervalIntegral.norm_integral_le_integral_norm (f := deriv G) (μ := volume) hab
  have h2 := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume) (fun s ↦ ‖deriv G s‖)
    (Ioc a b) (by simp) ((hG'.norm.pow 2).integrableOn_Ioc)
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)] at h2
  refine ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hab))
  exact intervalIntegral.integral_mono_on hab ((hG'.norm.pow 2).intervalIntegrable a b)
    (hk.intervalIntegrable_of_Icc hab) hle

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A one-form at a point of a chart source, in terms of its coordinate expression. -/
private theorem apply_eq_inChartAt_apply (β : RoughForm I M ℝ 1) (x₀ : M) {x : M}
    (hx : x ∈ (extChartAt I x₀).source) (v : TangentSpace I x) :
    β x (fun _ ↦ v) = RoughForm.inChartAt β x₀ (extChartAt I x₀ x)
      fun _ ↦ (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt I x₀).target, (extChartAt I x₀).symm y = x :=
    ⟨_, (extChartAt I x₀).map_source hx, (extChartAt I x₀).left_inv hx⟩
  obtain ⟨ξ, rfl⟩ : ∃ ξ, (trivializationAt E (TangentSpace I) x₀).symmL ℝ
      ((extChartAt I x₀).symm y) ξ = v :=
    ⟨_, Trivialization.symmL_continuousLinearMapAt _
      (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy) v⟩
  rw [Trivialization.continuousLinearMapAt_symmL _
    (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy), (extChartAt I x₀).right_inv hy,
    RoughForm.inChartAt_apply, TangentBundle.symmL_trivializationAt
      (extChartAt_source (I := I) x₀ ▸ (extChartAt I x₀).map_target hy),
    (extChartAt I x₀).right_inv hy]
  -- The two sides differ by the unfolding of `extChartAt_coe_symm` in the base point.
  rfl

/-- Near `x₀`, the values of a one-form `α` are bounded by a `C¹` function on `M` which vanishes
where `α` does: the coefficients of `α` in the chart at `x₀`, cut off. -/
private theorem exists_contMDiff_forall_abs_apply_le [T2Space M] (α : SmoothForm I M ℝ 1) (x₀ : M) :
    ∃ F : M → E [⋀^Fin 1]→L[ℝ] ℝ, ContMDiff I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) 1 F ∧
      (∀ x, α.val x = 0 → F x = 0) ∧ ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace I x,
        |α.val x fun _ ↦ v| ≤
          ‖F x‖ * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v‖ := by
  set φ := extChartAt I x₀
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  refine ⟨fun x ↦ χ x • RoughForm.inChartAt α.val x₀ (φ x), ?_, fun x hx ↦ ?_, ?_⟩
  · have h := α.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rw [(isOpen_extChartAt_target x₀).interior_eq] at h
    exact (χ.contMDiff_smul (h.contMDiffOn.comp contMDiffOn_extChartAt fun y hy ↦
      φ.map_source (by rwa [extChartAt_source]))).of_le (by exact_mod_cast le_top)
  · by_cases hxs : x ∈ φ.source
    · have h : RoughForm.inChartAt α.val x₀ (φ x) = 0 := by
        ext w
        rw [RoughForm.inChartAt_apply, φ.left_inv hxs, hx]
        rfl
      simp only [h, smul_zero]
    · have h : χ x = 0 := notMem_support.1 fun h ↦ hxs <| by
        rw [extChartAt_source]; exact χ.support_subset_source h
      simp only [h, zero_smul]
  · filter_upwards [extChartAt_source_mem_nhds (I := I) x₀, χ.eventuallyEq_one] with x hxs hχ v
    rw [hχ, Pi.one_apply, one_smul, apply_eq_inChartAt_apply α.val x₀ hxs v, ← Real.norm_eq_abs]
    exact (ContinuousAlternatingMap.le_opNorm _ _).trans_eq
      (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; rfl)

/-- The case of `exists_forall_sq_apply_le_mul_integral` for curves starting near a point. -/
private theorem IsNondegenerate.exists_mem_nhds_forall_sq_apply_le_mul_integral [T2Space M]
    (hω : ω.IsNondegenerate) (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x, ContinuousOn (Floer.almostComplexInChartAt I x J) (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (α : SmoothForm I M ℝ 1) (x₀ : M) :
    ∃ V ∈ 𝓝 x₀, ∃ C ≥ 0, ∀ z ∈ D, ∀ ⦃γ : ℝ → M⦄ ⦃g : ℝ → ℝ⦄ ⦃a b : ℝ⦄, a ≤ b →
      ContMDiff 𝓘(ℝ, ℝ) I 1 γ → γ a ∈ V → (∀ s ∈ Icc a b, γ s ∈ Q) → ContinuousOn g (Icc a b) →
      (∀ s ∈ Icc a b, hω.symplecticFormAt (γ s) (Manifold.curveVelocity I γ s)
        (J z (γ s) (Manifold.curveVelocity I γ s)) ≤ g s) → α.val (γ b) = 0 →
      ∀ v : TangentSpace I (γ a), (α.val (γ a) fun _ ↦ v) ^ 2 ≤
        C * ((b - a) * ∫ s in a..b, g s) * hω.symplecticFormAt (γ a) v (J z (γ a) v) := by
  obtain ⟨r, hr, hrt, c, hc, hcb⟩ := hω.exists_forall_mul_norm_chart_sq_le hD hJ hJt x₀
  set φ := extChartAt I x₀
  set T := trivializationAt E (TangentSpace I) x₀
  obtain ⟨F, hF, hF0, hFα⟩ := exists_contMDiff_forall_abs_apply_le α x₀
  obtain ⟨c', hc', hFb⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le hD hQ (fun x _ ↦ hJ x)
    (fun z hz x _ ↦ hJt z hz x) hF
  refine ⟨φ.source ∩ φ ⁻¹' closedBall (φ x₀) r ∩
      {y | ∀ v : TangentSpace I y, |α.val y fun _ ↦ v| ≤ ‖F y‖ * ‖T.continuousLinearMapAt ℝ y v‖},
    inter_mem (inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (closedBall_mem_nhds _ hr)))
      hFα, (c * c')⁻¹, by positivity, ?_⟩
  rintro z hz γ g a b hab hγ ⟨⟨hxs, hxr⟩, hαv⟩ hγQ hg hle hb v
  set A := T.continuousLinearMapAt ℝ (γ a) v
  have hFa : ‖F (γ a)‖ ^ 2 ≤ (b - a) * ∫ s in a..b, c'⁻¹ * g s := by
    have h := norm_sub_sq_le_mul_integral (hF.comp hγ).contDiff hab (hg.const_mul c'⁻¹)
      fun s hs ↦ by
        rw [Manifold.deriv_comp_curve (hF.mdifferentiableAt one_ne_zero)
          (hγ.mdifferentiableAt one_ne_zero), ← div_eq_inv_mul, le_div_iff₀' hc']
        exact (hFb z hz _ (hγQ s hs) _).trans (hle s hs)
    simpa [hF0 _ hb] using h
  rw [intervalIntegral.integral_const_mul] at hFa
  have hA : ‖A‖ ^ 2 ≤ c⁻¹ * hω.symplecticFormAt (γ a) v (J z (γ a) v) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hc]
    exact hcb z hz _ hxs hxr v
  calc (α.val (γ a) fun _ ↦ v) ^ 2 ≤ (‖F (γ a)‖ * ‖A‖) ^ 2 :=
        sq_le_sq.2 ((hαv v).trans (le_abs_self _))
    _ = ‖F (γ a)‖ ^ 2 * ‖A‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul hFa hA (sq_nonneg _) ((sq_nonneg _).trans hFa)
    _ = _ := by rw [mul_inv]; ring

/-- Let `γ : [a, b] → Q` be a curve ending at a point where the one-form `α` vanishes, whose
velocity `γ'` satisfies `ω(γ', J γ') ≤ g`. Then `α(v)² ≤ C (b - a) (∫ g) ω(v, J v)` for tangent
vectors `v` at `γ(a)`, where `C` only depends on `ω`, `J`, `α` and the compact set `Q`. -/
private theorem IsNondegenerate.exists_forall_sq_apply_le_mul_integral [T2Space M]
    (hω : ω.IsNondegenerate) (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x, ContinuousOn (Floer.almostComplexInChartAt I x J) (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (α : SmoothForm I M ℝ 1) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ ⦃γ : ℝ → M⦄ ⦃g : ℝ → ℝ⦄ ⦃a b : ℝ⦄, a ≤ b → ContMDiff 𝓘(ℝ, ℝ) I 1 γ →
      (∀ s ∈ Icc a b, γ s ∈ Q) → ContinuousOn g (Icc a b) →
      (∀ s ∈ Icc a b, hω.symplecticFormAt (γ s) (Manifold.curveVelocity I γ s)
        (J z (γ s) (Manifold.curveVelocity I γ s)) ≤ g s) → α.val (γ b) = 0 →
      ∀ v : TangentSpace I (γ a), (α.val (γ a) fun _ ↦ v) ^ 2 ≤
        C * ((b - a) * ∫ s in a..b, g s) * hω.symplecticFormAt (γ a) v (J z (γ a) v) := by
  choose V hV C hC h using
    hω.exists_mem_nhds_forall_sq_apply_le_mul_integral hD hQ hJ hJt α
  obtain ⟨t, -, hQt⟩ := hQ.elim_nhds_subcover V fun x _ ↦ hV x
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x _ ↦ hC x,
    fun z hz γ g a b hab hγ hγQ hg hle hb v ↦ ?_⟩
  obtain ⟨x, hx, hxV⟩ := mem_iUnion₂.1 (hQt (hγQ a (left_mem_Icc.2 hab)))
  have h0 (y : M) (w : TangentSpace I y) : 0 ≤ hω.symplecticFormAt y w (J z y w) :=
    SymplecticForm.Tames.symplecticForm_apply_apply_self_nonneg (hJt z hz y) w
  refine (h x z hz hab hγ hxV hγQ hg hle hb v).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun y _ ↦ hC y) hx) ?_) (h0 _ v)
  exact mul_nonneg (sub_nonneg.2 hab)
    (intervalIntegral.integral_nonneg hab fun s hs ↦ (h0 _ _).trans (hle s hs))

section Collar

variable {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {a b t C₁ C₂ : ℝ}

private theorem abs_le_add_of_sq_le {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : x ^ 2 ≤ A * B) :
    |x| ≤ A / 8 + 2 * B :=
  abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (A / 8 - 2 * B)]) (by positivity)

omit [I.Boundaryless] in
/-- Where the differential of `K` is bounded by the energy form, so is the energy form of its
Hamiltonian vector field. -/
private theorem IsNondegenerate.symplecticFormAt_hamiltonianVectorField_le
    (hω : ω.IsNondegenerate) {x : M} {K : M → ℝ}
    {j : AlmostComplexStructure (TangentSpace I x)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : TangentSpace I x, mvfderiv I K x v ^ 2 ≤ C * hω.symplecticFormAt x v (j v)) :
    hω.symplecticFormAt x (ω.hamiltonianVectorField K x) (j (ω.hamiltonianVectorField K x)) ≤
      C := by
  set X := ω.hamiltonianVectorField K x
  set q := hω.symplecticFormAt x X (j X)
  have h1 : mvfderiv I K x (j X) = q := by
    rw [← hω.eval₂_hamiltonianVectorField, ← hω.symplecticFormAt_apply]
  have h2 : hω.symplecticFormAt x (j X) (j (j X)) = q := by
    rw [AlmostComplexStructure.apply_apply]
    exact (map_neg _ _).trans ((hω.symplecticFormAt x).neg_eq (j X) X)
  have h3 := h (j X)
  rw [h1, h2] at h3
  by_contra! hlt
  nlinarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The energy density of a solution is the energy form `ω(v, J v)` of the velocity `v = ∂_s u` of
the curve `u(·, t)`. -/
private theorem IsNondegenerate.symplecticFormAt_curveVelocity_eq_floerEnergyDensity
    (hω : ω.IsNondegenerate) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {s : ℝ}
    (hfl : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineReal +
      J t (u (s, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag -
        ω.hamiltonianVectorField (H t) (u (s, t))) = 0) :
    hω.symplecticFormAt (u (s, t)) (Manifold.curveVelocity I (fun s ↦ u (s, t)) s)
        (J t (u (s, t)) (Manifold.curveVelocity I (fun s ↦ u (s, t)) s)) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  have hv := Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ u (s, t))
    ((hu (s, t)).mdifferentiableAt one_ne_zero)
  rw [← stdComplexLineReal_eq] at hv
  have h := hω.floerEnergyDensity_eq_symplecticFormAt
    (isComplexLinearMap_perturbedMFDeriv_zero_left_iff (Kt := fun w ↦ H w.2).2 hfl)
  rw [hv]
  simpa [perturbedMFDeriv_apply_stdComplexLineReal, hamiltonianVectorField_const] using h.symm

omit [I.Boundaryless] in
/-- The bound on `α(∂_t u)` at a point `(a, t)`, from a bound on `α` and on `dH_t` at `u(a, t)` in
terms of the energy form. -/
private theorem IsNondegenerate.abs_apply_curveVelocity_le (hω : ω.IsNondegenerate)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hR : 0 ≤ R)
    (hJt : (hω.symplecticFormAt (u (a, t))).Tames (J t (u (a, t))))
    (hfl : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineReal +
      J t (u (a, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag -
        ω.hamiltonianVectorField (H t) (u (a, t))) = 0)
    (hα : ∀ v : TangentSpace I (u (a, t)), (α.val (u (a, t)) fun _ ↦ v) ^ 2 ≤
      C₁ * R * hω.symplecticFormAt (u (a, t)) v (J t (u (a, t)) v))
    (hH : ∀ v : TangentSpace I (u (a, t)), mvfderiv I (H t) (u (a, t)) v ^ 2 ≤
      C₂ * hω.symplecticFormAt (u (a, t)) v (J t (u (a, t)) v)) :
    |α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t| ≤
      R / 8 + 4 * C₁ *
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t) + C₂) := by
  have hv := Manifold.curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t))
    ((hu (a, t)).mdifferentiableAt one_ne_zero)
  rw [← stdComplexLineImag_eq] at hv
  rw [hv]
  -- Split `∂_t u = η + X` with `X = X_{H_t}(u)`; the energy density is the energy form of `η`.
  set X := ω.hamiltonianVectorField (H t) (u (a, t))
  have hη := hα (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag - X)
  have hρ := hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) hJt hfl
  rw [← hω.floerEnergyDensity_zero_left_eq_symplecticFormAt (Kt := fun w ↦ H w.2) hfl] at hη
  have hX := (hα X).trans <| mul_le_mul_of_nonneg_left
    (hω.symplecticFormAt_hamiltonianVectorField_le hC₂ hH) (mul_nonneg hC₁ hR)
  have e1 := abs_le_add_of_sq_le (half_pos one_pos |>.le |> mul_nonneg hR)
    (mul_nonneg (mul_nonneg zero_le_two hC₁) hρ) (hη.trans_eq (by ring))
  have e2 := abs_le_add_of_sq_le (half_pos one_pos |>.le |> mul_nonneg hR)
    (mul_nonneg (mul_nonneg zero_le_two hC₁) hC₂) (hX.trans_eq (by ring))
  have hadd : (α.val (u (a, t)) fun _ ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag) =
      (α.val (u (a, t)) fun _ ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag - X) +
        α.val (u (a, t)) fun _ ↦ X := by
    have h := (α.val (u (a, t))).map_update_add (fun _ ↦ 0) 0
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (a, t) stdComplexLineImag - X) X
    simp only [Function.update_eq_const_of_subsingleton, sub_add_cancel] at h
    exact h
  refine hadd ▸ (abs_add_le _ _).trans ?_
  linarith

omit [I.Boundaryless] in
/-- The variation of `H_t` along the curve `u(·, t)`, from a bound on `dH_t` in terms of the energy
form. -/
private theorem IsNondegenerate.abs_sub_le_integral_floerEnergyDensity (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hab : a ≤ b) (hC₂ : 0 ≤ C₂)
    (hJt : ∀ s ∈ Icc a b, (hω.symplecticFormAt (u (s, t))).Tames (J t (u (s, t))))
    (hfl : ∀ s ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineReal +
      J t (u (s, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) stdComplexLineImag -
        ω.hamiltonianVectorField (H t) (u (s, t))) = 0)
    (hHC : ∀ s ∈ Icc a b, ∀ v : TangentSpace I (u (s, t)), mvfderiv I (H t) (u (s, t)) v ^ 2 ≤
      C₂ * hω.symplecticFormAt (u (s, t)) v (J t (u (s, t)) v)) :
    |H t (u (b, t)) - H t (u (a, t))| ≤
      (∫ s in a..b, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) / 8 +
        2 * C₂ * (b - a) := by
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  have hρ : Continuous ρ :=
    hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH) hu
  have hHt : ContMDiff I 𝓘(ℝ, ℝ) 1 (H t) := hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 fun s ↦ u (s, t) :=
    hu.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hc : ContDiff ℝ 1 (H t ∘ fun s ↦ u (s, t)) := (hHt.comp hγ).contDiff
  change |(H t ∘ fun s ↦ u (s, t)) b - (H t ∘ fun s ↦ u (s, t)) a| ≤ _
  rw [← intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ (hc.differentiable one_ne_zero) s)
    ((hc.continuous_deriv le_rfl).intervalIntegrable _ _), ← Real.norm_eq_abs]
  have : Continuous fun s ↦ ρ (s, t) := hρ.comp (by fun_prop)
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ ρ (s, t) / 8 + 2 * C₂) hab
    (.of_forall fun s hs ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
  · have hs' := Ioc_subset_Icc_self hs
    rw [Real.norm_eq_abs, Manifold.deriv_comp_curve
      ((hHt _).mdifferentiableAt one_ne_zero) ((hγ _).mdifferentiableAt one_ne_zero)]
    refine abs_le_add_of_sq_le (hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2)
      (hJt s hs') (hfl s hs')) hC₂ ?_
    exact (hHC s hs' _).trans_eq (by
      rw [hω.symplecticFormAt_curveVelocity_eq_floerEnergyDensity hu (hfl s hs'), mul_comm])
  · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (by simp), intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- The integral of a continuous function over a rectangle, as an integral in `s` of integrals in
`t`. -/
private theorem setIntegral_Icc_prod_eq {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, f z = ∫ s in a..b, ∫ t in 0..1, f (s, t) := by
  rw [Measure.volume_eq_prod, setIntegral_prod f hf.integrableOn_Icc_prod_Icc,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private theorem setIntegral_Icc_prod_eq_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, f z = ∫ t in 0..1, ∫ s in a..b, f (s, t) := by
  rw [setIntegral_Icc_prod_eq hf hab,
    intervalIntegral_intervalIntegral_swap (F := fun t s ↦ f (s, t))]
  exact ((hf.comp continuous_swap).continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

omit [I.Boundaryless] in
/-- The energy identity over a collar whose boundary loop lies in the zero set of `α`, as an
integral over `t`. -/
private theorem IsNondegenerate.setIntegral_floerEnergyDensity_eq_integral_of_apply_eq_zero
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) :
    IntervalIntegrable (fun t ↦
        -(α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t) +
          (H t (u (b, t)) - H t (u (a, t)))) volume 0 1 ∧
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
        ∫ t in 0..1, (-(α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t) +
          (H t (u (b, t)) - H t (u (a, t)))) := by
  have hb0 : pathIntegral α.val (fun t ↦ u (b, t)) 0 1 = 0 := by
    rw [pathIntegral_def, intervalIntegral.integral_congr (g := fun _ ↦ 0),
      intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hb t ht]
    rfl
  have hαc : Continuous fun t ↦ α.val (u (a, t)) fun _ ↦
      Manifold.curveVelocity I (fun t ↦ u (a, t)) t :=
    (α.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity
      ((hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id).contMDiff)
  have hHc (s : ℝ) : Continuous fun t ↦ H t (u (s, t)) :=
    hH.continuous.comp (continuous_id.prodMk (hu.continuous.comp (by fun_prop)))
  refine ⟨(hαc.neg.add ((hHc b).sub (hHc a))).intervalIntegrable _ _, ?_⟩
  rw [hω.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq hα hH hu hper hab, hb0,
    pathIntegral_def, intervalIntegral.integral_add (f := fun t ↦ -(α.val (u (a, t)) fun _ ↦
      Manifold.curveVelocity I (fun t ↦ u (a, t)) t))
    (g := fun t ↦ H t (u (b, t)) - H t (u (a, t))) (hαc.neg.intervalIntegrable _ _)
    (((hHc b).sub (hHc a)).intervalIntegrable _ _), intervalIntegral.integral_neg,
    intervalIntegral.integral_sub ((hHc b).intervalIntegrable _ _)
      ((hHc a).intervalIntegrable _ _)]
  ring

omit [I.Boundaryless] in
/-- The collar inequality for one map `u`, from the pointwise bounds on `α` and on `dH_t`. -/
private theorem IsNondegenerate.setIntegral_floerEnergyDensity_le_mul
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hρ0 : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1,
      |α.val (u (a, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ u (a, t)) t| +
          |H t (u (b, t)) - H t (u (a, t))| ≤
        (∫ s in a..b, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) / 4 +
          (b - a) * (4 * C₁ * ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t) +
            (4 * C₁ * C₂ + 2 * C₂))) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
      2 * (4 * C₁ * (1 + C₂) + 2 * C₂) * (b - a) *
        (1 + ∫ t in 0..1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t)) := by
  obtain ⟨hint, hE⟩ :=
    hω.setIntegral_floerEnergyDensity_eq_integral_of_apply_eq_zero hα hH hu hper hab hb
  have hρ : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
      (hu.of_le one_le_two)
  have hE0 := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc) hρ0
  have hE' := setIntegral_Icc_prod_eq_swap hρ hab
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  set R : ℝ → ℝ := fun t ↦ ∫ s in a..b, ρ (s, t)
  have hRc : Continuous R :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s ↦ ρ (s, t)) (hρ.comp continuous_swap) a b
  have : Continuous fun t ↦ ρ (a, t) := hρ.comp (by fun_prop)
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint
    (Continuous.intervalIntegrable (u := fun t ↦ R t / 4 + (b - a) * (4 * C₁ * ρ (a, t) +
      (4 * C₁ * C₂ + 2 * C₂))) (by fun_prop) _ _) fun t ht ↦
      (add_le_add (neg_le_abs _) (le_abs_self _)).trans (hle t ht)
  rw [← hE, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div, ← hE',
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul] at hmono
  have hI : 0 ≤ ∫ t in (0 : ℝ)..1, ρ (a, t) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hρ0 _ ⟨left_mem_Icc.2 hab, ht⟩
  set i := ∫ t in (0 : ℝ)..1, ρ (a, t)
  -- The terms that are missing on the left are nonnegative.
  have h1 : 4 * C₁ * i + (4 * C₁ * C₂ + 2 * C₂) ≤ (4 * C₁ * (1 + C₂) + 2 * C₂) * (1 + i) := by
    have : 0 ≤ C₁ * C₂ * i := by positivity
    have : 0 ≤ C₂ * i := by positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
  have h3 : 0 ≤ (b - a) * (4 * C₁ * i + (4 * C₁ * C₂ + 2 * C₂)) :=
    mul_nonneg (sub_nonneg.2 hab) (by positivity)
  linarith [h2, h3]

/-- **The collar inequality for Floer half-cylinders.** Let `ω = dα` be a nondegenerate exact
two-form on `M`, `H` a `C¹` time-dependent Hamiltonian, `J_t` almost complex structures tamed by `ω`
and continuous in `(t, x)` for `t ∈ [0, 1]`, and `Q ⊆ M` compact. There is a constant `C` such that,
for every `C²` map `u`, `1`-periodic in `t`, which takes values in `Q` on `[a, b] × [0, 1]`, solves
the Floer equation `∂_s u + J_t (∂_t u - X_{H_t}(u)) = 0` there, and has its boundary loop
`u(b, ·)` in the set where the covector `α` vanishes, the energy density `ρ` of `u` satisfies

`∫_{[a, b] × [0, 1]} ρ ≤ C (b - a) (1 + ∫₀¹ ρ(a, t) dt)`. -/
theorem IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_mul [T2Space M]
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJ : ∀ x, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (Icc 0 1 ×ˢ (extChartAt I x).target))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (hω.symplecticFormAt x).Tames (J t x)) :
    ∃ C ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a ≤ b → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u →
      (∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) → (∀ z ∈ Icc a b ×ˢ Icc 0 1, u z ∈ Q) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
        J z.2 (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
          ω.hamiltonianVectorField (H z.2) (u z)) = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
        C * (b - a) *
          (1 + ∫ t in 0..1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (a, t)) := by
  have hX (x : M) : ContinuousOn (ω.hamiltonianVectorFieldInChartAt x H)
      (Icc 0 1 ×ˢ (extChartAt I x).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (fun z _ x ↦ by simpa using hH (z, x))
      x).continuousOn
  obtain ⟨C₁, hC₁, h₁⟩ := hω.exists_forall_sq_apply_le_mul_integral isCompact_Icc hQ hJ hJt α
  obtain ⟨C₂, hC₂, h₂⟩ := hω.exists_forall_sq_mvfderiv_le isCompact_Icc hQ hJ hJt hX
  refine ⟨2 * (4 * C₁ * (1 + C₂) + 2 * C₂), by positivity,
    fun u a b hab hu hper huQ hfl hb ↦ ?_⟩
  have hu1 := hu.of_le one_le_two
  have hρ0 (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc 0 1) :=
    hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJt _ hz.2 _) (hfl z hz)
  refine hω.setIntegral_floerEnergyDensity_le_mul hα hH hu hper hab hb hC₁ hC₂ hρ0 fun t ht ↦ ?_
  have ha : ((a, t) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc 0 1 := ⟨left_mem_Icc.2 hab, ht⟩
  have hρ : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH) hu1
  have hR := intervalIntegral.integral_nonneg (μ := volume) hab fun s hs ↦ hρ0 (s, t) ⟨hs, ht⟩
  have hp := h₁ t ht hab (hu1.comp (contDiff_id.prodMk contDiff_const).contMDiff)
    (fun s hs ↦ huQ (s, t) ⟨hs, ht⟩)
    (hρ.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, t))).continuousOn
    (fun s hs ↦ (hω.symplecticFormAt_curveVelocity_eq_floerEnergyDensity hu1
      (hfl (s, t) ⟨hs, ht⟩)).le) (hb t ht)
  have e1 := hω.abs_apply_curveVelocity_le (C₁ := C₁ * (b - a)) hu1
    (mul_nonneg hC₁ (sub_nonneg.2 hab)) hC₂ hR (hJt t ht _) (hfl _ ha)
    (fun v ↦ (hp v).trans_eq (by rw [← mul_assoc]; rfl)) (h₂ t ht _ (huQ _ ha))
  have e2 := hω.abs_sub_le_integral_floerEnergyDensity hH hu1 hab hC₂ (fun s _ ↦ hJt t ht _)
    (fun s hs ↦ hfl (s, t) ⟨hs, ht⟩) fun s hs ↦ h₂ t ht _ (huQ (s, t) ⟨hs, ht⟩)
  linarith

/-- **Energy does not concentrate at the boundary of Floer half-cylinders.** In the setting of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_mul`, there
is an exponent `μ > 0`, depending only on `ω`, `α`, `H`, `J` and the compact set `Q`, such that the
energy `E(h)` over the collar `[b - h, b] × [0, 1]` of every solution `u` on `[b - 1, b] × [0, 1]`
with values in `Q` and boundary loop in the zero set of the covector `α` satisfies
`E(h) ≤ h ^ μ (2 + E(1))` for `0 < h ≤ 1`. -/
theorem IsNondegenerate.exists_forall_setIntegral_floerEnergyDensity_le_rpow_mul [T2Space M]
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJ : ∀ x, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (Icc 0 1 ×ˢ (extChartAt I x).target))
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (hω.symplecticFormAt x).Tames (J t x)) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ⦃u : ℝ × ℝ → M⦄ ⦃b : ℝ⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u →
      (∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) → (∀ z ∈ Icc (b - 1) b ×ˢ Icc 0 1, u z ∈ Q) →
      (∀ z ∈ Icc (b - 1) b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
        J z.2 (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
          ω.hamiltonianVectorField (H z.2) (u z)) = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, α.val (u (b, t)) = 0) → ∀ ⦃h : ℝ⦄, h ∈ Ioc 0 1 →
      ∫ z in Icc (b - h) b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
        h ^ μ * (2 + ∫ z in Icc (b - 1) b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    hω.exists_forall_setIntegral_floerEnergyDensity_le_mul hα hQ hH hJ hJt
  refine ⟨(C₀ + 2)⁻¹, by positivity, fun u b hu hper huQ hfl hb h hh ↦ ?_⟩
  have hρ : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
    hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
      (hu.of_le one_le_two)
  have hcollar (r : ℝ) (hr : r ∈ Icc h 1) := h₀ (sub_le_self b (hh.1.le.trans hr.1)) hu hper
    (fun z hz ↦ huQ z ⟨⟨(sub_le_sub_left hr.2 b).trans hz.1.1, hz.1.2⟩, hz.2⟩)
    (fun z hz ↦ hfl z ⟨⟨(sub_le_sub_left hr.2 b).trans hz.1.1, hz.1.2⟩, hz.2⟩) hb
  have hI0 (r : ℝ) (hr : r ∈ Icc h 1) := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun t ht ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2)
      (hJt t ht (u (b - r, t))) (hfl (b - r, t)
        ⟨⟨sub_le_sub_left hr.2 b, sub_le_self b (hh.1.le.trans hr.1)⟩, ht⟩)
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  -- The energy `∫_{b - r}^b g` of the collar of width `r` has derivative `g (b - r)`.
  set g : ℝ → ℝ := fun s ↦ ∫ t in 0..1, ρ (s, t)
  have hg : Continuous g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t ↦ ρ (s, t)) hρ 0 1
  have hd (r : ℝ) : HasDerivAt (fun r ↦ (∫ s in b - r..b, g s) + 2 * r) (g (b - r) + 2) r := by
    have h1 := (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable (b - r) b)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).comp r ((hasDerivAt_id r).const_sub b)
    exact (h1.add ((hasDerivAt_id r).const_mul 2)).congr_deriv (by simp)
  have hmono := monotoneOn_div_rpow_of_mul_le_mul_deriv (α := (C₀ + 2)⁻¹) (convex_Icc h 1)
    (fun r hr ↦ hh.1.trans_le hr.1) (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
    (fun r _ ↦ hd r) fun r hr ↦ by
      have hr' := interior_subset hr
      have hr0 : 0 ≤ r := hh.1.le.trans hr'.1
      have h1 := hcollar r hr'
      rw [setIntegral_Icc_prod_eq hρ (sub_le_self b hr0), sub_sub_cancel] at h1
      have h2 : 0 ≤ r * g (b - r) := mul_nonneg hr0 (hI0 r hr')
      rw [inv_mul_le_iff₀ (by positivity)]
      change _ ≤ C₀ * r * (1 + g (b - r)) at h1
      nlinarith [mul_nonneg hC₀ hr0]
  have h1 := hmono (left_mem_Icc.2 hh.2) (right_mem_Icc.2 hh.2) hh.2
  simp only [Real.one_rpow, div_one, mul_one] at h1
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hh.1 _), mul_comm] at h1
  rw [setIntegral_Icc_prod_eq hρ (sub_le_self b hh.1.le),
    setIntegral_Icc_prod_eq hρ (sub_le_self b zero_le_one)]
  linarith [hh.1]

end Collar

end TauCeti.SmoothTwoForm
