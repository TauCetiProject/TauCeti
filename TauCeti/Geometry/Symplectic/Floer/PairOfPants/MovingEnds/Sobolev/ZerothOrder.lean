/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing

/-!
# Zeroth-order terms on a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, of nonzero
scales `a i`, with an output end at `∞`; let `φ_e` be the chart of its end `e`
(`TauCeti.Floer.movingEndChart`) and `ρ` its cylindrical weight (`TauCeti.Floer.movingEndsWeight`).
A first-order operator `∂s + i ∂t + C(z)` on the sphere has the zeroth-order term `(√ρ)⁻¹ C` on
conformal jets, and its zeroth-order term read along `φ_e` is `i conj(φ_e') C(φ_e)`. This file
compares the two.

## Main results

* `TauCeti.Floer.norm_inv_sqrt_movingEndsWeight_smul_le`: beyond the height `0` of an end the term
  on conformal jets is at most the term read along the chart.
* `TauCeti.Floer.exists_isCompact_forall_norm_inv_sqrt_movingEndsWeight_smul_sub_le`: two terms with
  the same limits on some ends come together there, off compact subsets of the sphere.
* `TauCeti.Floer.memLp_inv_sqrt_movingEndsWeight_smul_of_tendstoUniformlyOn`: a term that is
  continuous on the sphere and converges on every end is essentially bounded on conformal jets.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on Cauchy–Riemann operators on punctured spheres.
-/

public section

open Complex Function Set Filter MeasureTheory TauCeti.ThricePuncturedSphere
open scoped Topology ENNReal Real ComplexConjugate

namespace TauCeti.Floer

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Beyond the height `0` of an end, the term `(√ρ)⁻¹ x` on conformal jets, for the cylindrical
weight `ρ`, is at most the term `i conj(φ') x` read along the chart `φ` of the end. -/
theorem norm_inv_sqrt_movingEndsWeight_smul_le {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (x : E) :
    ‖(√(movingEndsWeight c (movingEndChart c a e ζ)))⁻¹ • x‖ ≤
      ‖(I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) ζ (1, 0)))) • x‖ := by
  have h := (movingEndBandChart c a e ha).norm_inv_sqrt_smul_le_norm_I_mul_conj_smul
    (ρ := movingEndsWeight c) (ζ := ζ)
    (by simpa using one_le_movingEndBandChart_scale_mul_sqrt e ha hζ) x
  simpa only [movingEndBandChart_chart] using h

variable {C C' : ℝ × ℝ → E} {S : Option ι → ℝ → E}

omit [Fintype ι] in
/-- Off the truncation `Σ_T`, `T ≥ 0`, a point of the sphere is the image under the chart of some
end of a point `(σ, t)` with `σ > T` and `t ∈ [0, 1)`. -/
private theorem exists_movingEndChart_eq_of_notMem_puncturedSphereTruncation
    (ha : ∀ i, a i ≠ 0) {T : ℝ} (hT : 0 ≤ T) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠ c i)
    (hzT : z ∉ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T) :
    ∃ (e : Option ι) (ζ : ℝ × ℝ), T < ζ.1 ∧ ζ.2 ∈ Ico (0 : ℝ) 1 ∧ movingEndChart c a e ζ = z := by
  rw [mem_preimage_puncturedSphereTruncation_iff ha hT] at hzT
  obtain ⟨e, he⟩ : ∃ e, T < movingEndCoord c a e z := by
    by_contra! h
    exact hzT ⟨hz, h⟩
  obtain ⟨ζ, hζ₁, hζ₂, hζ⟩ := exists_mem_Ico_movingEndChart_eq (hT.trans_lt he)
  exact ⟨e, ζ, he.trans_eq hζ₁.symm, hζ₂, hζ⟩

/-- **Zeroth-order terms with the same limits on some ends come together there.** Let the
zeroth-order terms `C` and `C'` on a sphere with moving input ends, read along the charts `φ_e` as
`i conj(φ_e') C(φ_e)`, converge to the same limits on every end `e` of a set `A` of ends. Then for
all `ε > 0` and `T` the terms `(√ρ)⁻¹ C` and `(√ρ)⁻¹ C'` on conformal jets are within `ε` of each
other off a compact subset of the sphere, at the points below the height `T` of the ends outside
`A`. -/
theorem exists_isCompact_forall_norm_inv_sqrt_movingEndsWeight_smul_sub_le (ha : ∀ i, a i ≠ 0)
    {A : Set (Option ι)}
    (hC : ∀ e ∈ A, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C (movingEndChart c a e (s, t))) (S e) atTop (Icc 0 1))
    (hC' : ∀ e ∈ A, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C' (movingEndChart c a e (s, t))) (S e) atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ K, IsCompact K ∧ K ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} ∧
      ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, z ∉ K →
        (∀ e ∉ A, movingEndCoord c a e z < T) →
          ‖(√(movingEndsWeight c z))⁻¹ • (C z - C' z)‖ ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun e : Option ι ↦
    eventually_imp_distrib_left.2 fun he : e ∈ A ↦
      (Metric.tendstoUniformlyOn_iff.1 (hC e he) _ (half_pos hε)).and
        (Metric.tendstoUniformlyOn_iff.1 (hC' e he) _ (half_pos hε)))
  refine ⟨equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (max (max N T) 0),
    isCompact_preimage_puncturedSphereTruncation c a _,
    preimage_puncturedSphereTruncation_subset ha _, fun z hz hzK hzA ↦ ?_⟩
  -- Off the truncation the point is far out on some end, which belongs to `A`.
  obtain ⟨e, ζ, hζ₁, hζ₂, rfl⟩ :=
    exists_movingEndChart_eq_of_notMem_puncturedSphereTruncation ha (le_max_right _ _) hz hzK
  obtain ⟨⟨hNe, hTe⟩, h0e⟩ := by simpa only [max_lt_iff] using hζ₁
  have heA : e ∈ A := by
    by_contra h
    have := hzA e h
    rw [movingEndCoord_movingEndChart fun i _ ↦ ha i] at this
    exact this.not_gt hTe
  obtain ⟨h, h'⟩ := hN ζ.1 hNe.le e heA
  have h₁ := h ζ.2 (Ico_subset_Icc_self hζ₂)
  have h₂ := h' ζ.2 (Ico_subset_Icc_self hζ₂)
  refine (norm_inv_sqrt_movingEndsWeight_smul_le (fun i _ ↦ ha i) h0e _).trans ?_
  rw [smul_sub, ← dist_eq_norm]
  exact ((dist_triangle_left _ _ _).trans_lt (add_lt_add h₁ h₂)).le.trans_eq (add_halves ε)

/-- **A continuous zeroth-order term that converges on the ends is bounded.** Let `C` be a field on
a sphere with moving input ends, continuous off the centers of the input ends, for instance of
real-linear operators of a complex vector space, such that on every end `e`, with chart `φ_e`,
`i conj(φ_e'(s, t)) C(φ_e(s, t))` converges to `S_e(t)` as `s → ∞`, uniformly over `t ∈ [0, 1]`.
Then the zeroth-order term `(√ρ)⁻¹ C` on conformal jets, for the cylindrical weight `ρ`, is
essentially bounded. -/
theorem memLp_inv_sqrt_movingEndsWeight_smul_of_tendstoUniformlyOn (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hC : ContinuousOn C {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hend : ∀ e, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C (movingEndChart c a e (s, t))) (S e) atTop (Icc 0 1)) :
    MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) := by
  have hw := isWeight_movingEndsWeight c
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_all.2 fun e ↦ Metric.tendstoUniformlyOn_iff.1 (hend e) 1 one_pos)
  -- The limits are continuous on `[0, 1]`, as uniform limits of continuous paths.
  have hS (e : Option ι) : ContinuousOn (S e) (Icc 0 1) := by
    refine (hend e).continuousOn (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop 1] with s hs
    have hd : Continuous fun t : ℝ ↦ fderiv ℝ (movingEndChart c a e) (s, t) (1, 0) :=
      (((contDiff_movingEndChart c a e (n := 1)).continuous_fderiv one_ne_zero).comp
        (by fun_prop : Continuous fun t : ℝ ↦ (s, t))).clm_apply continuous_const
    have hφ : Continuous fun t : ℝ ↦ movingEndChart c a e (s, t) :=
      (contDiff_movingEndChart c a e (n := 0)).continuous.comp (by fun_prop)
    exact (by fun_prop : Continuous fun t : ℝ ↦ I * conj (equivRealProdCLM.symm
      (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))).continuousOn.smul
        (hC.comp hφ.continuousOn fun t _ ↦
          movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hs)
  choose B hB using fun e ↦ isCompact_Icc.exists_bound_of_continuousOn (hS e)
  have hcont : ContinuousOn (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z)
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} :=
    (hw.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hw.pos z hz)).ne').smul hC
  -- Over a truncation the term is bounded by compactness.
  obtain ⟨B', hB'⟩ := (isCompact_preimage_puncturedSphereTruncation c a
    (max N 0)).exists_bound_of_continuousOn
      (hcont.mono (preimage_puncturedSphereTruncation_subset ha _))
  refine memLp_top_of_bound (hcont.aestronglyMeasurable hw.isOpen.measurableSet)
    (max B' (∑ e, |B e| + 1)) ?_
  filter_upwards [ae_restrict_mem hw.isOpen.measurableSet] with z hz
  by_cases hzK : z ∈ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (max N 0)
  · exact le_max_of_le_left (hB' z hzK)
  -- Far out on an end it is at most the term read along the chart, which is close to its limit.
  obtain ⟨e, ζ, hζ₁, hζ₂, rfl⟩ :=
    exists_movingEndChart_eq_of_notMem_puncturedSphereTruncation ha (le_max_right _ _) hz hzK
  obtain ⟨hNe, h0e⟩ := max_lt_iff.1 hζ₁
  have h := hN ζ.1 hNe.le e ζ.2 (Ico_subset_Icc_self hζ₂)
  refine le_max_of_le_right ((norm_inv_sqrt_movingEndsWeight_smul_le (fun i _ ↦ ha i) h0e _).trans
    ((norm_le_norm_add_norm_sub (S e ζ.2) _).trans
      (add_le_add ?_ (dist_eq_norm (S e ζ.2) _ ▸ h.le))))
  exact ((hB e _ (Ico_subset_Icc_self hζ₂)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun e ↦ |B e|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e))

end TauCeti.Floer
