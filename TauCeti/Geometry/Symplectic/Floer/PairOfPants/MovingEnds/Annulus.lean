/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder

/-!
# The end annuli of a sphere with moving input ends

For a sphere with moving input ends, with centers `c i` and scales `a i`, let `Σ_R` be its
truncations (`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`) and `ψ_e` the charts of its
ends `e` (`TauCeti.Floer.movingEndChart`), the input ends `some i` and the output end `none`. This
file splits integrals over `Σ_R` into a fixed core and annuli of the ends, as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus` does for the pair of pants, and reads
the integral of a two-form over an annulus as an integral over a rectangle.

For `1 ≤ T ≤ R` the truncation `Σ_R` is the disjoint union of `Σ_T` and of the annuli
`ψ_e((T, R] × [0, 1))` of its ends, if the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and
lie in the disc `‖w‖ ≤ 2 exp (2π)`. Only the core depends on the centers and the scales in an
essential way, and over a compact set of centers and scales the truncations at a fixed height form
a compact family. This is how integrals along solutions of the Floer equation on the spheres of a
family, such as the one that proves the associativity of the pair-of-pants product, are bounded
uniformly in the family and in `R`.

## Main results

In the namespace `TauCeti.Floer`:

* `isCompact_setOf_mem_preimage_puncturedSphereTruncation`: the truncations at a fixed height of
  the spheres of a compact family form a compact set of pairs of a parameter and a point.
* `preimage_puncturedSphereTruncation_union_iUnion_image_movingEndChart` and
  `pairwise_disjoint_image_movingEndChart`: the truncation `Σ_R` as `Σ_T` and disjoint annuli.
* `setIntegral_preimage_puncturedSphereTruncation_eq_add_sum`: the splitting of integrals over
  `Σ_R`, and `norm_setIntegral_preimage_puncturedSphereTruncation_le`: the resulting bound over all
  truncations from bounds over the core and the annuli.
* `setIntegral_image_movingEndChart_eq_rectangleIntegral`: the integral of `u^* φ` over an annulus
  is that of `φ` over `u ∘ ψ_e` on a rectangle.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product.
-/

public section

open Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold Real

namespace TauCeti.Floer

open TauCeti.Complex (det_fderiv_realChart_nonneg)
open TauCeti.ThricePuncturedSphere.Puncture

variable {ι : Type*} {c a : ι → ℂ}

/-! ### Truncations over a compact family -/

/-- **The truncations of a compact family of spheres form a compact set.** For centers and scales
which are continuous in a parameter `p` on a compact set `A`, the pairs `(p, z)` of a parameter
`p ∈ A` and a point `z` of the truncation `Σ_R` of the sphere at `p` form a compact set. -/
theorem isCompact_setOf_mem_preimage_puncturedSphereTruncation {P : Type*} [TopologicalSpace P]
    {A : Set P} (hA : IsCompact A) {c a : P → ι → ℂ} (hc : ContinuousOn c A)
    (ha : ContinuousOn a A) (R : ℝ) :
    IsCompact {q : P × (ℝ × ℝ) | q.1 ∈ A ∧
      q.2 ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c q.1) (a q.1) R} := by
  set D : Set (P × (ℝ × ℝ)) :=
    A ×ˢ (Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (2 * Real.exp (2 * π * R)))
  have hD : IsCompact D := hA.prod
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
  -- Over `A` the conditions at the input ends are closed.
  have hcl (i : ι) : ∃ t : Set (P × (ℝ × ℝ)), IsClosed t ∧
      {q : P × (ℝ × ℝ) | ‖a q.1 i‖ * Real.exp (-(2 * π * R)) / 2 ≤
        ‖Complex.equivRealProdCLM.symm q.2 - c q.1 i‖} ∩ D = t ∩ D := by
    have hc' : ContinuousOn (fun q : P × (ℝ × ℝ) ↦ c q.1 i) D :=
      (continuousOn_pi.1 hc i).comp continuousOn_fst fun q hq ↦ hq.1
    have ha' : ContinuousOn (fun q : P × (ℝ × ℝ) ↦ a q.1 i) D :=
      (continuousOn_pi.1 ha i).comp continuousOn_fst fun q hq ↦ hq.1
    have hf : ContinuousOn (fun q : P × (ℝ × ℝ) ↦ ‖Complex.equivRealProdCLM.symm q.2 - c q.1 i‖ -
        ‖a q.1 i‖ * Real.exp (-(2 * π * R)) / 2) D :=
      ((Complex.equivRealProdCLM.symm.continuous.comp continuous_snd).continuousOn.sub hc').norm.sub
        ((ha'.norm.mul continuousOn_const).div_const 2)
    obtain ⟨t, ht, h⟩ := continuousOn_iff_isClosed.1 hf (Ici 0) isClosed_Ici
    refine ⟨t, ht, h ▸ ?_⟩
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, sub_nonneg]
  choose t ht hteq using hcl
  convert hD.inter_right (isClosed_iInter ht) using 1
  ext q
  have h (i : ι) := Set.ext_iff.1 (hteq i) q
  simp only [mem_inter_iff, mem_ofPred_eq] at h
  simp only [mem_ofPred_eq, mem_preimage, mem_puncturedSphereTruncation, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hq, hin, hout⟩
    have hqD : q ∈ D := ⟨hq, by simpa using hout⟩
    exact ⟨hqD, fun i ↦ ((h i).1 ⟨hin i, hqD⟩).1⟩
  · rintro ⟨hqD, hq⟩
    exact ⟨hqD.1, fun i ↦ ((h i).2 ⟨hq i, hqD⟩).1, by simpa using hqD.2⟩

/-! ### The truncation as a core and end annuli -/

/-- The annulus `ψ_e((T, R] × [0, 1))` of the end `e` consists of the points at height in `(T, R]`
on this end, for `T ≥ 0` and nonzero scale if `e` is an input end. -/
theorem mem_image_movingEndChart_Ioc_prod_Ico_iff {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0)
    {T R : ℝ} (hT : 0 ≤ T) {z : ℝ × ℝ} :
    z ∈ movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1) ↔ movingEndCoord c a e z ∈ Ioc T R := by
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [movingEndCoord_movingEndChart ha]
    exact hζ.1
  · intro h
    obtain ⟨ζ, hζ₁, hζ₂, rfl⟩ := exists_mem_Ico_movingEndChart_eq (hT.trans_lt h.1)
    exact ⟨ζ, ⟨hζ₁ ▸ h, hζ₂⟩, rfl⟩

/-- The annuli `ψ_e((T, R] × [0, 1))`, `T ≥ 0`, are measurable. -/
theorem measurableSet_image_movingEndChart_Ioc_prod_Ico {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {T R : ℝ} (hT : 0 ≤ T) :
    MeasurableSet (movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1)) := by
  have h : movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1) = movingEndCoord c a e ⁻¹' Ioc T R :=
    Set.ext fun _ ↦ mem_image_movingEndChart_Ioc_prod_Ico_iff ha hT
  rw [h]
  exact measurable_movingEndCoord c a e measurableSet_Ioc

section Split

variable (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
  (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {T R : ℝ}
include ha hsep hout

/-- Beyond the height `1`, the annuli of different ends are disjoint. -/
theorem pairwise_disjoint_image_movingEndChart (hT : 1 ≤ T) (R : ℝ) :
    Pairwise (Disjoint on fun e ↦ movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1)) := by
  intro e e' hee'
  refine disjoint_left.2 fun z hz hz' ↦ ?_
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  rw [mem_image_movingEndChart_Ioc_prod_Ico_iff (fun i _ ↦ ha i) hT₀] at hz hz'
  exact (movingEndCoord_le_one_of_ne hsep hout hee' (hT.trans_lt hz.1)).not_gt (hT.trans_lt hz'.1)

/-- For `1 ≤ T ≤ R` the truncation `Σ_R` is the union of `Σ_T` and of the annuli
`ψ_e((T, R] × [0, 1))` of its ends. -/
theorem preimage_puncturedSphereTruncation_union_iUnion_image_movingEndChart (hT : 1 ≤ T)
    (hTR : T ≤ R) :
    Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T ∪
        ⋃ e, movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1) =
      Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R := by
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  ext z
  simp only [mem_union, mem_iUnion,
    mem_image_movingEndChart_Ioc_prod_Ico_iff (fun i _ ↦ ha i) hT₀,
    mem_preimage_puncturedSphereTruncation_iff ha hT₀,
    mem_preimage_puncturedSphereTruncation_iff ha (hT₀.trans hTR)]
  constructor
  · rintro (⟨hz, h⟩ | ⟨e, h⟩)
    · exact ⟨hz, fun e ↦ (h e).trans hTR⟩
    · refine ⟨?_, fun e' ↦ ?_⟩
      · obtain ⟨ζ, hζ, rfl⟩ := exists_movingEndChart_eq (hT₀.trans_lt h.1)
        exact movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout
          (hζ ▸ hT.trans_lt h.1)
      · rcases eq_or_ne e e' with rfl | hee'
        · exact h.2
        · exact (movingEndCoord_le_one_of_ne hsep hout hee' (hT.trans_lt h.1)).trans
            (hT.trans hTR)
  · rintro ⟨hz, h⟩
    by_cases hz' : ∀ e, movingEndCoord c a e z ≤ T
    · exact .inl ⟨hz, hz'⟩
    · obtain ⟨e, he⟩ := not_forall.1 hz'
      exact .inr ⟨e, not_le.1 he, h e⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} [Fintype ι]

/-- **The truncation as a smaller truncation and end annuli.** For `1 ≤ T ≤ R`, the integral over
`Σ_R` of a function integrable on it is the integral over `Σ_T` plus those over the annuli
`ψ_e((T, R] × [0, 1))` of the ends. -/
theorem setIntegral_preimage_puncturedSphereTruncation_eq_add_sum (hT : 1 ≤ T) (hTR : T ≤ R)
    (hf : IntegrableOn f (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R)) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, f z =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T, f z) +
        ∑ e, ∫ z in movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1), f z := by
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hm (e : Option ι) := measurableSet_image_movingEndChart_Ioc_prod_Ico (c := c) (R := R)
    (e := e) (fun i _ ↦ ha i) hT₀
  rw [← preimage_puncturedSphereTruncation_union_iUnion_image_movingEndChart ha hsep hout hT hTR]
    at hf ⊢
  have hf' := hf.right_of_union
  rw [setIntegral_union (disjoint_iUnion_right.2 fun e ↦ disjoint_left.2 fun z hz hz' ↦ ?_)
      (.iUnion hm) hf.left_of_union hf',
    integral_iUnion_fintype hm (pairwise_disjoint_image_movingEndChart ha hsep hout hT R)
      fun e ↦ hf'.mono_set
        (subset_iUnion (fun e ↦ movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1)) e)]
  rw [mem_image_movingEndChart_Ioc_prod_Ico_iff (fun i _ ↦ ha i) hT₀] at hz'
  exact (((mem_preimage_puncturedSphereTruncation_iff ha hT₀).1 hz).2 e).not_gt hz'.1

/-- **Integrals over truncations through a core and end annuli.** Let `T ≥ 1`, and let `f` be
integrable on every truncation of a sphere with moving input ends. If the integrals of `f` over the
truncations `Σ_R` with `R ≤ T` are at most `C` in norm, and those over the annuli
`ψ_e((T, R] × [0, 1))` of the end `e` at most `C' e`, then the integrals over all truncations are at
most `max C (C + ∑ e, C' e)`. -/
theorem norm_setIntegral_preimage_puncturedSphereTruncation_le (hT : 1 ≤ T)
    (hf : ∀ R, IntegrableOn f
      (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R)) {C : ℝ}
    {C' : Option ι → ℝ}
    (hC : ∀ R ≤ T, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R,
      f z‖ ≤ C)
    (hC' : ∀ e R, T ≤ R → ‖∫ z in movingEndChart c a e '' (Ioc T R ×ˢ Ico 0 1), f z‖ ≤ C' e)
    (R : ℝ) :
    ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R, f z‖ ≤
      max C (C + ∑ e, C' e) := by
  rcases le_total R T with hR | hR
  · exact (hC R hR).trans (le_max_left _ _)
  · rw [setIntegral_preimage_puncturedSphereTruncation_eq_add_sum ha hsep hout hT hR (hf R)]
    exact ((norm_add_le _ _).trans (add_le_add (hC T le_rfl)
      (norm_sum_le_of_le _ fun e _ ↦ hC' e R hR))).trans (le_max_right _ _)

end Split

/-! ### Two-forms over the end annuli -/

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2} {u : ℝ × ℝ → M}

/-- For a continuous two-form `φ` and a map `u` which is `C¹` on a sphere with finitely many moving
input ends of nonzero scales, the pullback `u^* φ` is integrable over each truncation `Σ_R`. -/
theorem integrableOn_preimage_puncturedSphereTruncation_apply_mfderiv [Finite ι]
    (ha : ∀ i, a i ≠ 0) (hφ : IsSmoothForm I 0 φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (movingEndsDomain c)) (R : ℝ) :
    IntegrableOn (fun z ↦ φ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a R) :=
  ((hφ.continuousOn_apply_mfderiv (isOpen_movingEndsDomain c) hu (1, 0) (0, 1)).mono
    (preimage_puncturedSphereTruncation_subset ha R)).integrableOn_compact
    (isCompact_preimage_puncturedSphereTruncation c a R)

/-- The end charts of a sphere with moving input ends preserve the orientation. -/
theorem det_fderiv_movingEndChart_nonneg (c a : ι → ℂ) (e : Option ι) (ζ : ℝ × ℝ) :
    0 ≤ (fderiv ℝ (movingEndChart c a e) ζ).det := by
  cases e with
  | none => rw [movingEndChart_none]; exact (det_fderiv_positiveEndChart_pos inf ζ).le
  | some i =>
    rw [movingEndChart_some]
    exact det_fderiv_realChart_nonneg (hasDerivAt_add_mul_cylindricalEndLift _ _ _)

/-- **The integral of a two-form over an end annulus.** Let `u` be `C¹` on an open set `U` that
contains the end `e` of a sphere with moving input ends beyond the height `T`. For `T < b ≤ R`, the
integral of `u^* φ` over the annulus `ψ_e((b, R] × [0, 1))` is the integral of the continuous
two-form `φ` over `u ∘ ψ_e` on `[b, R] × [0, 1]`. -/
theorem setIntegral_image_movingEndChart_eq_rectangleIntegral (hφ : IsSmoothForm I 0 φ)
    {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) {T b R : ℝ}
    (hUe : ∀ ζ : ℝ × ℝ, T < ζ.1 → movingEndChart c a e ζ ∈ U) (hTb : T < b) (hbR : b ≤ R) :
    ∫ z in movingEndChart c a e '' (Ioc b R ×ˢ Ico 0 1), φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      rectangleIntegral φ (u ∘ movingEndChart c a e) (b, 0) (R, 1) := by
  -- Near the rectangle, `u ∘ ψ_e` agrees with a `C¹` map of the whole plane.
  obtain ⟨m, hm, hmb⟩ := exists_between hTb
  obtain ⟨v, hv, -, hvu⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod (n := 1)
    (u := u ∘ movingEndChart c a e) hm
    (hu.comp (contDiff_movingEndChart c a e).contMDiff.contMDiffOn fun ζ hζ ↦ hUe ζ hζ.1)
    fun s t ↦ by simp only [comp_apply, movingEndChart_add_one]
  rw [integral_apply_mfderiv_image φ (measurableSet_Ioc.prod measurableSet_Ico)
      (injOn_movingEndChart ha _)
      (fun ζ _ ↦ (contDiff_movingEndChart c a e (n := 1)).differentiable one_ne_zero ζ)
      (fun ζ _ ↦ det_fderiv_movingEndChart_nonneg c a e ζ)
      fun ζ hζ ↦ (hu.contMDiffAt (hU.mem_nhds (hUe ζ (hTb.trans hζ.1.1)))).mdifferentiableAt
        one_ne_zero,
    ← hφ.setIntegral_eq_rectangleIntegral_of_eqOn hv (Prod.mk_le_mk.2 ⟨hbR, zero_le_one⟩)
      fun ζ hζ ↦ (hvu ζ (hmb.trans_le hζ.1.1)).symm]
  refine setIntegral_congr_set ?_
  rw [← Icc_prod_Icc, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ico_ae_eq_Icc

end TauCeti.Floer
