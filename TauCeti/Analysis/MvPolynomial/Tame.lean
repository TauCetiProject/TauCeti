/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Gradient
import TauCeti.Topology.Compactness.Compact

/-!
# Tame polynomials

Tameness controls the gradient at infinity, where information about the critical points
alone does not suffice to study the topology of the fibres. We use the ℓ² norm of the evaluated
formal partial derivatives over a normed commutative ring. The growth criterion applies over
the real or complex numbers.

* `MvPolynomial.isTame_iff_exists_isCompact` gives the compact neighbourhood formulation
  of tameness. For pointwise equal polynomial functions over an infinite integral domain,
  import `Mathlib.Algebra.MvPolynomial.Funext` and rewrite by `MvPolynomial.funext`
  to transport tameness.
* `MvPolynomial.exists_pos_mul_pow_le_norm_evalGradient` gives a quantitative bound at
  infinity when the leading form defines a smooth projective hypersurface.
* `MvPolynomial.isTame_of_smooth_homogeneousComponent` deduces tameness in this case.

The definition and leading-form criterion follow S. A. Broughton, *Milnor numbers and the
topology of polynomial hypersurfaces*, Invent. Math. 92 (1988), Definition 3.1 and
Proposition 3.2(b), pp. 225–226.
-/

public section

open Filter Topology Bornology

namespace MvPolynomial

variable {ι 𝕜 : Type*} [Fintype ι]

section

variable [NormedCommRing 𝕜] {f : MvPolynomial ι 𝕜}

/-- A polynomial is **tame** if its gradient is bounded away from zero at infinity. -/
def IsTame (f : MvPolynomial ι 𝕜) : Prop :=
  ∃ ε > 0, ∀ᶠ z in cocompact (ι → 𝕜), ε ≤ ‖f.evalGradient z‖

/-- The eventual lower bound characterizing tameness. -/
theorem isTame_iff (f : MvPolynomial ι 𝕜) :
    f.IsTame ↔ ∃ ε > 0, ∀ᶠ z in cocompact (ι → 𝕜), ε ≤ ‖f.evalGradient z‖ := Iff.rfl

/-- Broughton's compact neighbourhood formulation. The same compact set can contain
all critical points in its interior and witness the exterior gradient estimate. -/
theorem isTame_iff_exists_isCompact (f : MvPolynomial ι 𝕜) :
    f.IsTame ↔ ∃ K : Set (ι → 𝕜), IsCompact K ∧
      (∀ z, (∀ i, eval z (pderiv i f) = 0) → z ∈ interior K) ∧
      ∃ ε > 0, ∀ z ∉ K, ε ≤ Real.sqrt (∑ i, ‖eval z (pderiv i f)‖ ^ 2) := by
  simp_rw [← evalGradient_eq_zero_iff, ← evalGradient_apply, ← PiLp.norm_eq_of_L2]
  constructor
  · rintro ⟨ε, hε, h⟩
    obtain ⟨K, hK, hbound⟩ := mem_cocompact.mp h
    have hsub : {z | ‖f.evalGradient z‖ < ε} ⊆ K := by
      intro z hz
      by_contra hzk
      have hle : ε ≤ ‖f.evalGradient z‖ := hbound hzk
      exact hle.not_gt hz
    refine ⟨K, hK, fun z hz ↦ ?_, ε, hε, fun _ hz ↦ hbound hz⟩
    apply interior_maximal hsub (isOpen_lt f.continuous_evalGradient.norm continuous_const)
    simpa [hz] using hε
  · rintro ⟨K, hK, -, ε, hε, h⟩
    exact ⟨ε, hε, by filter_upwards [hK.compl_mem_cocompact] with z hz using h z hz⟩

/-- The critical locus of a tame polynomial is compact. -/
theorem IsTame.isCompact_criticalLocus (hf : f.IsTame) :
    IsCompact {z | ∀ i, eval z (pderiv i f) = 0} := by
  obtain ⟨K, hK, hcrit, -⟩ := (isTame_iff_exists_isCompact f).mp hf
  refine hK.of_isClosed_subset ?_ fun z hz ↦ interior_subset (hcrit z hz)
  simp_rw [← evalGradient_eq_zero_iff]
  exact isClosed_eq f.continuous_evalGradient continuous_const

/-- Translating the target preserves tameness. -/
@[simp]
theorem isTame_sub_C_iff (f : MvPolynomial ι 𝕜) (a : 𝕜) :
    (f - C a).IsTame ↔ f.IsTame := by
  simp [isTame_iff]

/-- Every nonconstant affine polynomial is tame. -/
theorem isTame_of_totalDegree_eq_one (hf : f.totalDegree = 1) : f.IsTame := by
  have hn := evalGradient_ne_zero_of_totalDegree_eq_one hf 0
  exact ⟨_, norm_pos_iff.mpr hn, Eventually.of_forall fun z ↦
    (congrArg norm (evalGradient_eq_of_totalDegree_le_one hf.le 0 z)).le⟩

end

variable [RCLike 𝕜] {f : MvPolynomial ι 𝕜}

/-- Uniform growth in all directions when the degree-`d + 1` part has no projective
singularities. Smoothness is stated by the Jacobian criterion on nonzero zeros of the form.
Both the gradient norm and the radius are Euclidean. -/
theorem exists_pos_mul_pow_le_norm_evalGradient {d : ℕ} (hd : f.totalDegree ≤ d + 1)
    (hs : ∀ z ≠ (0 : ι → 𝕜), eval z (homogeneousComponent (d + 1) f) = 0 →
      ∃ i, eval z (pderiv i (homogeneousComponent (d + 1) f)) ≠ 0) :
    ∃ c > 0, ∃ R : ℝ, ∀ z : EuclideanSpace 𝕜 ι, R ≤ ‖z‖ →
      c * ‖z‖ ^ d ≤ ‖f.evalGradient z‖ := by
  let g := homogeneousComponent (d + 1) f
  have hK := isCompact_sphere (0 : EuclideanSpace 𝕜 ι) 1
  have hpos : ∀ u ∈ Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1, 0 < ‖g.evalGradient u‖ := by
    intro u hu
    apply norm_pos_iff.mpr
    intro hz
    have hu0 : u.ofLp ≠ 0 := by
      rw [Ne, WithLp.ofLp_eq_zero]
      exact ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
    have he := (homogeneousComponent_isHomogeneous (d + 1) f).eval_eq_zero_of_evalGradient_eq_zero
      (Nat.succ_pos d) hz
    obtain ⟨i, hi⟩ := hs u hu0 he
    exact hi ((evalGradient_eq_zero_iff g u).mp hz i)
  obtain ⟨a, ha, hmin⟩ := hK.exists_forall_le'
    (g.continuous_evalGradient.comp (PiLp.continuous_ofLp 2 _)).norm.continuousOn hpos
  have hev : ∀ᶠ r in cobounded 𝕜, ∀ u ∈ Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1,
      a / 2 < ‖(r ^ d)⁻¹ • f.evalGradient (r • u.ofLp)‖ := by
    refine hK.eventually_forall_of_forall_eventually_prod fun u hu ↦ ?_
    have ht := tendsto_pow_inv_smul_evalGradient_smul hd
      (tendsto_fst (f := cobounded 𝕜) (g := 𝓝 u))
      (((PiLp.continuous_ofLp 2 _).tendsto u).comp tendsto_snd)
    exact ht.norm.eventually_const_lt ((half_lt_self ha).trans_le (hmin u hu))
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  refine ⟨a / 2, half_pos ha, max R 1, fun z hz ↦ ?_⟩
  have hz0 := zero_lt_one.trans_le ((le_max_right _ _).trans hz)
  let r : 𝕜 := ‖z‖
  have hr : ‖r‖ = ‖z‖ := RCLike.norm_of_nonneg hz0.le
  have hr0 := norm_pos_iff.mp (hr.symm ▸ hz0 : 0 < ‖r‖)
  have h := hR (x := r) (hr.symm ▸ (le_max_left _ _).trans hz : R ≤ ‖r‖) (r⁻¹ • z)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := 𝕜) (norm_pos_iff.mp hz0)))
  rw [WithLp.ofLp_smul, smul_inv_smul₀ hr0, norm_smul, norm_inv, norm_pow, hr,
    ← div_eq_inv_mul] at h
  exact ((lt_div_iff₀ (pow_pos hz0 d)).mp h).le

/-- **Broughton's criterion.** A polynomial with smooth projective leading hypersurface
is tame. The degree-one case is allowed. -/
theorem isTame_of_smooth_homogeneousComponent {d : ℕ} (hd : f.totalDegree ≤ d + 1)
    (hs : ∀ z ≠ (0 : ι → 𝕜), eval z (homogeneousComponent (d + 1) f) = 0 →
      ∃ i, eval z (pderiv i (homogeneousComponent (d + 1) f)) ≠ 0) : f.IsTame := by
  obtain ⟨c, hc, R, hR⟩ := exists_pos_mul_pow_le_norm_evalGradient hd hs
  refine ⟨c, hc, ?_⟩
  -- The inverse homeomorphism equips the same coordinates with the Euclidean norm.
  have ht : Tendsto (fun z : ι → 𝕜 ↦ ‖WithLp.toLp 2 z‖) (cocompact _) atTop := by
    simpa only [← Homeomorph.coe_symm_toEquiv, PiLp.toEquiv_homeomorph,
      WithLp.equiv_symm_apply, Function.comp_def] using tendsto_norm_cocompact_atTop.comp
        (PiLp.homeomorph 2 (fun _ : ι ↦ 𝕜)).symm.isClosedEmbedding.tendsto_cocompact
  filter_upwards [ht.eventually_ge_atTop (max 1 R)] with z hz
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hz
  have h := hR (WithLp.toLp 2 z) h₂
  rw [WithLp.ofLp_toLp] at h
  exact (le_mul_of_one_le_right hc.le (one_le_pow₀ h₁)).trans h

/-- Sums of positive powers in separate variables are tame, even with different exponents.
In particular this applies to the polynomials defining Fermat fibres. -/
theorem isTame_sum_X_pow {k : ι → ℕ} (hk : ∀ i, 0 < k i) :
    (∑ i, (X i : MvPolynomial ι 𝕜) ^ k i).IsTame := by
  classical
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖z i‖ := by
    by_contra! h
    exact hz.not_gt ((pi_norm_lt_iff zero_lt_one).mpr h)
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  rw [evalGradient_apply, map_sum, Finset.sum_eq_single i]
  · have hki : 1 ≤ (k i : ℝ) := by exact_mod_cast hk i
    simpa [pderiv_pow, norm_mul] using
      one_le_mul_of_one_le_of_one_le hki (one_le_pow₀ (n := k i - 1) hi)
  · intro j _ hj
    rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero]
  · simp

end MvPolynomial
