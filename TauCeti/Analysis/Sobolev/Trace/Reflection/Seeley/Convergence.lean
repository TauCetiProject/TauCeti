/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Convergence of localized Seeley extensions

A fixed smooth cutoff localizes a family of functions near a flat boundary. Uniform convergence
of the relative derivatives on the cutoff support gives uniform convergence of the ordinary
derivatives of the Seeley extensions, including across the boundary.
-/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace TauCeti.HalfSpaceExtension

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "S" => upperHalfSpace E

private theorem seeleyExtension_sub [CompleteSpace F] {f g : ℝ × E → F}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    seeleyExtension (f - g) = seeleyExtension f - seeleyExtension g := by
  have hneg : seeleyExtension (-g) = -seeleyExtension g := by
    rw [← neg_one_smul ℝ g, seeleyExtension_smul, neg_one_smul]
  rw [sub_eq_add_neg, seeleyExtension_add hf hg.neg, hneg, ← sub_eq_add_neg]

private theorem contDiffOn_smul_of_tsupport_subset {n : ℕ∞} {U : Set (ℝ × E)}
    (hU : IsOpen U) {χ : ℝ × E → ℝ} (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ⊆ U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ n f (S ∩ U)) :
    ContDiffOn ℝ n (fun x ↦ χ x • f x) S := by
  refine contDiffOn_of_locally_contDiffOn fun x _ ↦ ?_
  by_cases hx : x ∈ U
  · exact ⟨U, hU, hx, hχ.contDiffOn.smul hf⟩
  · refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl, fun hx' ↦ hx (hχU hx'), ?_⟩
    refine (contDiffOn_const (c := (0 : F))).congr fun y hy ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport hy.2, zero_smul]

private theorem iteratedFDerivWithin_smul_eq_zero_of_notMem_tsupport {χ : ℝ × E → ℝ}
    {f : ℝ × E → F} {x : ℝ × E} (hx : x ∉ tsupport χ) (m : ℕ) :
    iteratedFDerivWithin ℝ m (fun z ↦ χ z • f z) S x = 0 := by
  have hzero : (fun z ↦ χ z • f z) =ᶠ[𝓝[S] x] (0 : ℝ × E → F) := by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx).filter_mono nhdsWithin_le_nhds]
      with y hy
    simp [hy]
  rw [hzero.iteratedFDerivWithin_eq (by simp [image_eq_zero_of_notMem_tsupport hx]) m]
  simp

private theorem tendstoUniformlyOn_iteratedFDerivWithin_smul_zero {l : Filter ι} {n : ℕ∞}
    {U K : Set (ℝ × E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {χ : ℝ × E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    {f : ι → ℝ × E → F} (hf : ∀ i, ContDiffOn ℝ n (f i) (S ∩ U))
    (hconv : ∀ m : ℕ, (m : ℕ∞) ≤ n →
      TendstoUniformlyOn (fun i x ↦ iteratedFDerivWithin ℝ m (f i) S x)
        (fun _ ↦ 0) l (S ∩ K)) {m : ℕ} (hm : (m : ℕ∞) ≤ n) :
    TendstoUniformlyOn (fun i x ↦ iteratedFDerivWithin ℝ m (fun y ↦ χ y • f i y) S x)
      (fun _ ↦ 0) l S := by
  let D := S ∩ U
  let L := fun y ↦ χ y • ContinuousLinearMap.id ℝ F
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_upperHalfSpace (E := E)).inter hU
  have hL : ContDiffOn ℝ m L D := ((hχ.of_le (by simp)).smul contDiff_const).contDiffOn
  have hKD : S ∩ K ⊆ D := inter_subset_inter_right _ hKU
  have hcomp := hL.tendstoUniformlyOn_iteratedFDerivWithin_clm_apply_comp
    (τ := id) (t := D) contDiffOn_id hD hD (mapsTo_id _) (hK.inter_left isClosed_upperHalfSpace) hKD
    (Eventually.of_forall fun i ↦ (hf i).of_le (by exact_mod_cast hm)) (fun j hj ↦ by
      refine (hconv j (le_trans (by exact_mod_cast hj) hm)).congr (.of_forall fun i x hx ↦ ?_)
      exact (iteratedFDerivWithin_inter_open hU (hKU hx.2)).symm)
  rw [Metric.tendstoUniformlyOn_iff] at hcomp ⊢
  intro ε hε
  filter_upwards [hcomp ε hε] with i hi x hx
  by_cases h : x ∈ K
  · rw [← iteratedFDerivWithin_inter_open hU (hKU h)]
    simpa only [L, id_eq, smul_apply, ContinuousLinearMap.id_apply] using hi x ⟨hx, h⟩
  · rw [iteratedFDerivWithin_smul_eq_zero_of_notMem_tsupport (fun hs ↦ h (hχK hs))]
    simpa using hε

private theorem tendstoUniformlyOn_iteratedFDerivWithin_sub_zero {l : Filter ι} {n : ℕ∞}
    {U K : Set (ℝ × E)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ι → ℝ × E → F} {f₀ : ℝ × E → F}
    (hf : ∀ i, ContDiffOn ℝ n (f i) (S ∩ U)) (hf₀ : ContDiffOn ℝ n f₀ (S ∩ U))
    (hconv : ∀ m : ℕ, (m : ℕ∞) ≤ n →
      TendstoUniformlyOn (fun i x ↦ iteratedFDerivWithin ℝ m (f i) S x)
        (fun x ↦ iteratedFDerivWithin ℝ m f₀ S x) l (S ∩ K))
    (j : ℕ) (hj : (j : ℕ∞) ≤ n) :
    TendstoUniformlyOn (fun i x ↦ iteratedFDerivWithin ℝ j (f i - f₀) S x)
      (fun _ ↦ 0) l (S ∩ K) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv j hj) ε hε] with i hi x hx
  have hx' : x ∈ S ∩ U := ⟨hx.1, hKU hx.2⟩
  have hD : UniqueDiffOn ℝ (S ∩ U) := uniqueDiffOn_upperHalfSpace.inter hU
  have he := iteratedFDerivWithin_sub_apply ((hf i x hx').of_le (by exact_mod_cast hj))
    ((hf₀ x hx').of_le (by exact_mod_cast hj)) hD hx'
  simp only [iteratedFDerivWithin_inter_open hU hx'.2] at he
  rw [dist_zero_left, he, ← dist_eq_norm, dist_comm]
  exact hi x hx

variable [CompleteSpace F]

private theorem norm_iteratedFDeriv_seeleyExtension_le_uniform {n : ℕ∞} {g : ℝ × E → F}
    (hg : ContDiffOn ℝ n g S) {m : ℕ} (hm : (m : ℕ∞) ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ x ∈ S, ‖iteratedFDerivWithin ℝ m g S x‖ ≤ C)
    (hcut : ∀ x ∈ S, ‖iteratedFDerivWithin ℝ m (seeleyCutoff g) S x‖ ≤ C)
    (x : ℝ × E) :
    ‖iteratedFDeriv ℝ m (seeleyExtension g) x‖ ≤
      max 1 (∑' k, |seeleyCoeff k| * ((2 : ℝ) ^ k) ^ m) * C := by
  by_cases hx : 0 ≤ x.1
  · rw [iteratedFDeriv_seeleyExtension_of_nonneg hg hx hm]
    exact (hu x (mem_upperHalfSpace.2 hx)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _) hC)
  · exact (norm_iteratedFDeriv_seeleyExtension_le_of_neg hg (lt_of_not_ge hx) hm hcut).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)

/-- A fixed compactly supported smooth cutoff preserves derivative convergence under Seeley
extension. Only the relative derivatives on the compact set containing the cutoff support need
to converge. The extensions converge uniformly in every derivative through order `n` on the
whole ambient space. -/
theorem tendstoUniformlyOn_iteratedFDeriv_seeleyExtension_smul {l : Filter ι} {n : ℕ∞}
    {U K : Set (ℝ × E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {χ : ℝ × E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    {f : ι → ℝ × E → F} {f₀ : ℝ × E → F}
    (hf : ∀ i, ContDiffOn ℝ n (f i) (S ∩ U)) (hf₀ : ContDiffOn ℝ n f₀ (S ∩ U))
    (hconv : ∀ m : ℕ, (m : ℕ∞) ≤ n →
      TendstoUniformlyOn (fun i x ↦ iteratedFDerivWithin ℝ m (f i) S x)
        (fun x ↦ iteratedFDerivWithin ℝ m f₀ S x) l (S ∩ K)) :
    ∀ m : ℕ, (m : ℕ∞) ≤ n →
      TendstoUniformlyOn
        (fun i x ↦ iteratedFDeriv ℝ m (seeleyExtension (fun y ↦ χ y • f i y)) x)
        (fun x ↦ iteratedFDeriv ℝ m (seeleyExtension (fun y ↦ χ y • f₀ y)) x) l univ := by
  intro m hm
  let d := fun i x ↦ f i x - f₀ x
  let g := fun i x ↦ χ x • f i x
  let g₀ := fun x ↦ χ x • f₀ x
  have hχU := hχK.trans hKU
  have hg (i : ι) : ContDiffOn ℝ n (g i) S :=
    contDiffOn_smul_of_tsupport_subset hU (hχ.of_le (by simp)) hχU (hf i)
  have hg₀ : ContDiffOn ℝ n g₀ S :=
    contDiffOn_smul_of_tsupport_subset hU (hχ.of_le (by simp)) hχU hf₀
  have hd₀ := tendstoUniformlyOn_iteratedFDerivWithin_sub_zero hU hKU hf hf₀ hconv
  have hd := tendstoUniformlyOn_iteratedFDerivWithin_smul_zero hU hK hKU hχ hχK
    (fun i ↦ (hf i).sub hf₀) hd₀ hm
  let θ := fun x : ℝ × E ↦ Real.smoothTransition (2 - x.1)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)
  have hcut := tendstoUniformlyOn_iteratedFDerivWithin_smul_zero hU hK hKU (hθ.mul hχ)
    (tsupport_mul_subset_right.trans hχK) (fun i ↦ (hf i).sub hf₀) hd₀ hm
  let C := max 1 (∑' k, |seeleyCoeff k| * ((2 : ℝ) ^ k) ^ m)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε / (2 * C) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hd _ hδ,
    Metric.tendstoUniformlyOn_iff.1 hcut _ hδ] with i hi hic x _
  have hχd : (fun y ↦ χ y • d i y) = g i - g₀ := funext fun y ↦ smul_sub _ _ _
  have hcutd : (fun y ↦ (θ y * χ y) • d i y) = seeleyCutoff (g i - g₀) := by
    funext y
    rw [← hχd, seeleyCutoff_apply, mul_smul]
  have h := norm_iteratedFDeriv_seeleyExtension_le_uniform (g := g i - g₀)
    ((hg i).sub hg₀) hm hδ.le (fun y hy ↦ by
      rw [← hχd]
      simpa only [dist_zero_left] using (hi y hy).le) (fun y hy ↦ by
      rw [← hcutd]
      simpa only [dist_zero_left] using (hic y hy).le) x
  have hgi := (contDiff_seeleyExtension (hg i)).of_le (show (m : WithTop ℕ∞) ≤ n from by
    exact_mod_cast hm)
  have hgf := (contDiff_seeleyExtension hg₀).of_le (show (m : WithTop ℕ∞) ≤ n from by
    exact_mod_cast hm)
  rw [seeleyExtension_sub ((hg i).continuousOn) hg₀.continuousOn,
    iteratedFDeriv_sub_apply hgi.contDiffAt hgf.contDiffAt] at h
  rw [dist_comm, dist_eq_norm]
  refine h.trans_lt ?_
  calc C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
    _ < ε := by linarith

/-- One fixed cutoff produces extensions for a convergent family of local half-space data.
All extensions agree with their input on one smaller half-ball, and their ordinary derivatives
through order `n` converge uniformly, including on the flat side. -/
theorem exists_contDiff_eqOn_tendstoUniformlyOn_iteratedFDeriv_upperHalfSpace
    [FiniteDimensional ℝ E] {l : Filter ι} {n : ℕ∞} {R : ℝ} (hR : 0 < R)
    {f : ι → ℝ × E → F} {f₀ : ℝ × E → F}
    (hf : ∀ i, ContDiffOn ℝ n (f i) (S ∩ ball 0 R))
    (hf₀ : ContDiffOn ℝ n f₀ (S ∩ ball 0 R))
    (hconv : ∀ m : ℕ, (m : ℕ∞) ≤ n →
      TendstoUniformlyOn (fun i x ↦ iteratedFDerivWithin ℝ m (f i) S x)
        (fun x ↦ iteratedFDerivWithin ℝ m f₀ S x) l (S ∩ closedBall 0 (R / 2))) :
    ∃ r > 0, r < R ∧ ∃ (g : ι → ℝ × E → F) (g₀ : ℝ × E → F),
      (∀ i, ContDiff ℝ n (g i) ∧ EqOn (g i) (f i) (S ∩ ball 0 r)) ∧
      ContDiff ℝ n g₀ ∧ EqOn g₀ f₀ (S ∩ ball 0 r) ∧
      ∀ m : ℕ, (m : ℕ∞) ≤ n →
        TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (g i)) (iteratedFDeriv ℝ m g₀) l univ := by
  let χ : ContDiffBump (0 : ℝ × E) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let G := fun v : ℝ × E → F ↦ seeleyExtension (fun x ↦ χ x • v x)
  have hχK : tsupport χ ⊆ closedBall 0 (R / 2) := χ.tsupport_eq.subset
  have hKU : closedBall (0 : ℝ × E) (R / 2) ⊆ ball 0 R :=
    closedBall_subset_ball (by linarith)
  have hor {v : ℝ × E → F} (hv : ContDiffOn ℝ n v (S ∩ ball 0 R)) :
      ContDiff ℝ n (G v) ∧ EqOn (G v) v (S ∩ ball 0 (R / 4)) := by
    refine ⟨contDiff_seeleyExtension (contDiffOn_smul_of_tsupport_subset isOpen_ball
      χ.contDiff (hχK.trans hKU) hv), fun x hx ↦ ?_⟩
    change seeleyExtension (fun y ↦ χ y • v y) x = v x
    rw [seeleyExtension_of_nonneg _ (mem_upperHalfSpace.1 hx.1),
      χ.one_of_mem_closedBall (ball_subset_closedBall hx.2), one_smul]
  exact ⟨R / 4, by positivity, by linarith, G ∘ f, G f₀, fun i ↦ hor (hf i),
    (hor hf₀).1, (hor hf₀).2, tendstoUniformlyOn_iteratedFDeriv_seeleyExtension_smul
      isOpen_ball (isCompact_closedBall 0 _) hKU χ.contDiff hχK hf hf₀ hconv⟩

end TauCeti.HalfSpaceExtension
