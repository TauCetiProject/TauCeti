/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.LinearAlgebra.Pi.Finsum

/-!
# Seeley extension in fixed local frames

To extend a time-dependent section across time zero we can work in each fibre separately.
Rescale Seeley's reflection so its cutoff samples only times in `[0,T]`. At each negative
time the sum is finite, locally uniformly in time. Thus even on fibres without a chosen norm
the extension commutes with every time-independent linear change of frame.

The smoothness argument compares with `seeleyExtension` on a half-space after spatial
localization. This gives joint regularity through time zero in each chart.

## References

* R. T. Seeley, *Extension of `C^∞` functions defined in a half space*,
  Proc. Amer. Math. Soc. **15** (1964), 625–626.
-/

public section

open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace TauCeti.HalfSpaceExtension

variable {T t : ℝ}

private theorem slabCutoff_eq_zero (hT : 0 < T) {N k : ℕ} (hN : T ≤ -2 ^ N * t)
    (hk : N ≤ k) : Real.smoothTransition (2 + 2 ^ k * (2 * t / T)) = 0 := by
  have ht : t ≤ 0 := (neg_of_mul_pos_right (hT.trans_le hN) (by simp)).le
  have hcut : T ≤ -2 ^ k * t := hN.trans
    (mul_le_mul_of_nonpos_right (neg_le_neg (pow_le_pow_right₀ one_le_two hk)) ht)
  apply Real.smoothTransition.zero_of_nonpos
  field_simp
  linarith

section Algebra

variable {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]

/-- Linear extension across zero with cutoff at time `T`. For `T > 0` its restriction to
`(-∞,T]` depends only on the input on `[0,T]`. It leaves all nonnegative times unchanged. -/
def seeleySlabExtension (T : ℝ) : (ℝ → V) →ₗ[ℝ] (ℝ → V) :=
  LinearMap.pi fun t ↦ if 0 ≤ t then LinearMap.proj t else
    ∑ᶠ k : ℕ, seeleyCoeff k • Real.smoothTransition (2 + 2 ^ k * (2 * t / T)) •
      (LinearMap.proj (-2 ^ k * t) : (ℝ → V) →ₗ[ℝ] V)

@[simp] theorem seeleySlabExtension_of_nonneg (f : ℝ → V) (ht : 0 ≤ t) :
    seeleySlabExtension T f t = f t := by
  simp [seeleySlabExtension, ht]

/-- At negative times the weighted projection formula holds for every cutoff parameter. -/
theorem seeleySlabExtension_eq_finsum_proj_of_neg (f : ℝ → V) (ht : t < 0) :
    seeleySlabExtension T f t =
      (∑ᶠ k : ℕ, seeleyCoeff k • Real.smoothTransition (2 + 2 ^ k * (2 * t / T)) •
        (LinearMap.proj (-2 ^ k * t) : (ℝ → V) →ₗ[ℝ] V)) f := by
  rw [seeleySlabExtension, LinearMap.pi_apply, ite_eq_right ht.not_ge]

private theorem slabSupport_subset (hT : 0 < T) {N : ℕ} (hN : T ≤ -2 ^ N * t)
    (u : ℕ → V) :
    Function.support (fun k : ℕ ↦ seeleyCoeff k •
      Real.smoothTransition (2 + 2 ^ k * (2 * t / T)) • u k) ⊆ ↑(Finset.range N) := by
  intro k hk
  by_contra h
  have hNk : N ≤ k := by simpa using h
  exact hk (by simp only [slabCutoff_eq_zero hT hN hNk, zero_smul, smul_zero])

/-- For a positive slab length the reflected values have finite support at negative times. -/
@[simp] theorem seeleySlabExtension_of_neg (f : ℝ → V) (hT : 0 < T) (ht : t < 0) :
    seeleySlabExtension T f t = ∑ᶠ k : ℕ, seeleyCoeff k •
      Real.smoothTransition (2 + 2 ^ k * (2 * t / T)) • f (-2 ^ k * t) := by
  obtain ⟨N, hN⟩ := exists_lt_neg_two_pow_mul T ht
  have hs := (Finset.range N).finite_toSet.subset (slabSupport_subset hT hN.le
    (fun k ↦ (LinearMap.proj (-2 ^ k * t) : (ℝ → V) →ₗ[ℝ] V)))
  rw [seeleySlabExtension_eq_finsum_proj_of_neg f ht]
  simpa using (LinearMap.applyₗ (R := ℝ) (M₂ := V) f).toAddMonoidHom.map_finsum hs

/-- Any truncation reaching the cutoff suffices. The same truncation works at all
earlier times. -/
theorem seeleySlabExtension_eq_sum (f : ℝ → V) (hT : 0 < T) {N : ℕ}
    (hN : T ≤ -2 ^ N * t) :
    seeleySlabExtension T f t = ∑ k ∈ Finset.range N, seeleyCoeff k •
      Real.smoothTransition (2 + 2 ^ k * (2 * t / T)) • f (-2 ^ k * t) := by
  have ht : t < 0 := neg_of_mul_pos_right (hT.trans_le hN) (by simp)
  rw [seeleySlabExtension_of_neg f hT ht]
  exact finsum_eq_sum_of_support_subset _ (slabSupport_subset hT hN (fun k ↦ f (-2 ^ k * t)))

/-- On a neighbourhood of a negative time a single finite reflection formula works
simultaneously for all input curves. -/
theorem exists_seeleySlabExtension_eq_sum (hT : 0 < T) (ht : t < 0) :
    ∃ N : ℕ, ∀ᶠ s in 𝓝 t, ∀ f : ℝ → V,
      seeleySlabExtension T f s = ∑ k ∈ Finset.range N, seeleyCoeff k •
        Real.smoothTransition (2 + 2 ^ k * (2 * s / T)) • f (-2 ^ k * s) := by
  obtain ⟨N, h⟩ := exists_lt_neg_two_pow_mul T ht
  refine ⟨N, ?_⟩
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
    (lt_mem_nhds h)] with s hs f using seeleySlabExtension_eq_sum f hT (le_of_lt hs)

/-- Extension commutes with every fixed linear map at every time. -/
theorem _root_.LinearMap.map_seeleySlabExtension (L : V →ₗ[ℝ] W) (f : ℝ → V) :
    L (seeleySlabExtension T f t) = seeleySlabExtension T (fun s ↦ L (f s)) t := by
  rcases le_or_gt 0 t with ht | ht
  · simp [ht]
  simp only [seeleySlabExtension_eq_finsum_proj_of_neg _ ht, smul_smul]
  rw [LinearMap.finsum_smul_proj_apply, LinearMap.finsum_smul_proj_apply]
  split <;> simp [map_sum]

/-- Values on the original slab determine the whole extension up to time `T`. -/
theorem seeleySlabExtension_congr {f g : ℝ → V} (hT : 0 < T) (h : EqOn f g (Icc 0 T))
    (ht : t ≤ T) : seeleySlabExtension T f t = seeleySlabExtension T g t := by
  rcases le_or_gt 0 t with ht₀ | ht₀
  · simpa only [seeleySlabExtension_of_nonneg _ ht₀] using h (show t ∈ Icc 0 T from
      ⟨ht₀, ht⟩)
  obtain ⟨N, hN⟩ := exists_lt_neg_two_pow_mul T ht₀
  have hcut := hN.le
  rw [seeleySlabExtension_eq_sum f hT hcut, seeleySlabExtension_eq_sum g hT hcut]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : -2 ^ k * t ≤ T
  · rw [h ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) ht₀.le, hk⟩]
  rw [slabCutoff_eq_zero hT (le_of_not_ge hk) le_rfl, zero_smul, zero_smul]

/-- Compatibility on a frame overlap. The linear map may be chosen separately at each
spatial point and the coordinate representatives need agree only on the original slab. -/
theorem _root_.LinearMap.map_seeleySlabExtension_of_eqOn
    (L : V →ₗ[ℝ] W) {f : ℝ → V} {g : ℝ → W}
    (hT : 0 < T) (h : EqOn (L ∘ f) g (Icc 0 T)) (ht : t ≤ T) :
    L (seeleySlabExtension T f t) = seeleySlabExtension T g t := by
  rw [L.map_seeleySlabExtension]
  exact seeleySlabExtension_congr hT h ht

/-- Extending a curve of sections commutes with evaluation in each fibre. -/
@[simp] theorem seeleySlabExtension_apply_apply {M : Type*} {A : M → Type*}
    [∀ x, AddCommMonoid (A x)] [∀ x, Module ℝ (A x)] (σ : ℝ → (x : M) → A x) (x : M) :
    seeleySlabExtension T σ t x = seeleySlabExtension T (fun s ↦ σ s x) t :=
  (LinearMap.proj x).map_seeleySlabExtension σ

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Comparison with the half-space operator in the time coordinate `2t/T`. -/
theorem seeleySlabExtension_eq_seeleyExtension (f : ℝ × E → F) (hT : 0 < T) (z : ℝ × E) :
    seeleySlabExtension T (fun s ↦ f (s, z.2)) z.1 =
      seeleyExtension (fun w : ℝ × E ↦ f (T * w.1 / 2, w.2)) (2 * z.1 / T, z.2) := by
  rcases le_or_gt 0 z.1 with ht | ht
  · have h : 0 ≤ (2 * z.1 / T, z.2).1 := div_nonneg (by positivity) hT.le
    rw [seeleySlabExtension_of_nonneg _ ht, seeleyExtension_of_nonneg _ h]
    congr 2
    field_simp
  have h : (2 * z.1 / T, z.2).1 < 0 := div_neg_of_neg_of_pos (by linarith) hT
  obtain ⟨N, hN⟩ := exists_lt_neg_two_pow_mul T ht
  have hcut := hN.le
  rw [seeleySlabExtension_eq_sum _ hT hcut, seeleyExtension_of_neg _ h,
    tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [timeScale_apply]
    have he : T * (-2 ^ k * (2 * z.1 / T)) / 2 = -2 ^ k * z.1 := by field_simp
    rw [he]
  intro k hk
  have hNk : N ≤ k := by simpa using hk
  simp only [slabCutoff_eq_zero hT hcut hNk, zero_smul, smul_zero]

variable [CompleteSpace F] {n : ℕ∞}

/-- Joint regularity up to the original terminal face, across the initial face and at
all negative times. No bounds on spatial derivatives at infinity are required. -/
theorem contDiffOn_seeleySlabExtension_univ {f : ℝ × E → F} (hT : 0 < T)
    (hf : ContDiffOn ℝ n f (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ n (fun z : ℝ × E ↦ seeleySlabExtension T (fun s ↦ f (s, z.2)) z.1)
      (Iic T ×ˢ univ) := by
  obtain ⟨g, hg, he⟩ := exists_contDiff_eqOn_Icc_prod hf
  have hg' : ContDiff ℝ n (fun w : ℝ × E ↦ g (T * w.1 / 2, w.2)) :=
    hg.comp (((contDiff_const.mul contDiff_fst).div_const 2).prodMk contDiff_snd)
  have h := (contDiff_seeleyExtension hg'.contDiffOn).comp
    ((((contDiff_const (c := (2 : ℝ))).mul contDiff_fst).div_const T).prodMk contDiff_snd)
  refine h.contDiffOn.congr fun z hz ↦ ?_
  rw [Function.comp_apply, ← seeleySlabExtension_eq_seeleyExtension g hT z]
  exact seeleySlabExtension_congr hT (fun _ hs ↦ (he ⟨hs, mem_univ _⟩).symm) hz.1

/-- Seeley extension is jointly `Cⁿ` in a spatial chart. The input need only be regular
on the closed time slab over that chart. -/
theorem contDiffOn_seeleySlabExtension [HasContDiffBump E] {U : Set E} (hU : IsOpen U)
    {f : ℝ × E → F} (hT : 0 < T) (hf : ContDiffOn ℝ n f (Icc 0 T ×ˢ U)) :
    ContDiffOn ℝ n (fun z : ℝ × E ↦ seeleySlabExtension T (fun s ↦ f (s, z.2)) z.1)
      (Iic T ×ˢ U) := by
  refine contDiffOn_of_locally_contDiffOn fun z hz ↦ ?_
  obtain ⟨R, hR, hsub⟩ := nhds_basis_ball.mem_iff.mp (hU.mem_nhds hz.2)
  obtain ⟨χ, hχs⟩ := exists_contDiffBump_tsupport_subset_ball z.2 hR
  have hs : tsupport χ ⊆ U := hχs.trans hsub
  have hχ : ContDiffOn ℝ n (fun w : ℝ × E ↦ χ w.2 • f w) (Icc 0 T ×ˢ univ) := by
    refine contDiffOn_smul_of_tsupport_subset (U := univ ×ˢ U)
      (χ.contDiff.comp contDiff_snd).contDiffOn
      (hf.mono fun w hw ↦ ⟨hw.1.1, hw.2.2⟩) (isOpen_univ.prod hU) ?_
    exact fun w hw ↦ ⟨mem_univ _, hs (tsupport_comp_subset_preimage χ continuous_snd hw)⟩
  refine ⟨univ ×ˢ ball z.2 χ.rIn, isOpen_univ.prod isOpen_ball,
    ⟨mem_univ _, mem_ball_self χ.rIn_pos⟩, ?_⟩
  refine ((contDiffOn_seeleySlabExtension_univ hT hχ).mono
    (t := (Iic T ×ˢ U) ∩ (univ ×ˢ ball z.2 χ.rIn))
    (fun w hw ↦ ⟨hw.1.1, mem_univ _⟩)).congr fun w hw ↦ ?_
  simp only [χ.one_of_mem_closedBall (ball_subset_closedBall hw.2.2), one_smul]

/-- The ambient space-time jet at the initial face is the one-sided jet of the input.
This includes mixed spatial and temporal derivatives. -/
theorem iteratedFDeriv_seeleySlabExtension_zero [HasContDiffBump E] {U : Set E}
    (hU : IsOpen U) {f : ℝ × E → F} (hT : 0 < T) (hf : ContDiffOn ℝ n f (Icc 0 T ×ˢ U))
    {x : E} (hx : x ∈ U) {m : ℕ} (hm : (m : ℕ∞) ≤ n) :
    iteratedFDeriv ℝ m (fun z : ℝ × E ↦ seeleySlabExtension T (fun s ↦ f (s, z.2)) z.1)
      (0, x) = iteratedFDerivWithin ℝ m f (Icc 0 T ×ˢ U) (0, x) := by
  have he : EqOn (fun z : ℝ × E ↦ seeleySlabExtension T (fun s ↦ f (s, z.2)) z.1)
      f (Icc 0 T ×ˢ U) := fun z hz ↦ seeleySlabExtension_of_nonneg _ hz.1.1
  have hx' : (0, x) ∈ Icc 0 T ×ˢ U := ⟨left_mem_Icc.mpr hT.le, hx⟩
  have hd := (contDiffOn_seeleySlabExtension hU hT hf).contDiffAt
    (prod_mem_nhds (Iic_mem_nhds hT) (hU.mem_nhds hx))
  rw [← iteratedFDerivWithin_congr he hx',
    iteratedFDerivWithin_eq_iteratedFDeriv ((uniqueDiffOn_Icc hT).prod hU.uniqueDiffOn)
      (hd.of_le (by exact_mod_cast hm)) hx']

end TauCeti.HalfSpaceExtension
