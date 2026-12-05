/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Cutoff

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

variable [CompleteSpace F]

private theorem norm_iteratedFDeriv_seeleyExtension_le_uniform {n : ℕ∞} {g : ℝ × E → F}
    (hg : ContDiffOn ℝ n g S) {m : ℕ} (hm : (m : ℕ∞) ≤ n) {C : ℝ}
    (hu : ∀ x ∈ S, ‖iteratedFDerivWithin ℝ m g S x‖ ≤ C)
    (hcut : ∀ x ∈ S, ‖iteratedFDerivWithin ℝ m (seeleyCutoff g) S x‖ ≤ C)
    (x : ℝ × E) :
    ‖iteratedFDeriv ℝ m (seeleyExtension g) x‖ ≤
      max 1 (∑' k, |seeleyCoeff k| * ((2 : ℝ) ^ k) ^ m) * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0 (mem_upperHalfSpace.2 le_rfl))
  by_cases hx : 0 ≤ x.1
  · rw [iteratedFDeriv_seeleyExtension_of_nonneg hg hx hm]
    exact (hu x (mem_upperHalfSpace.2 hx)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _) hC)
  · exact (norm_iteratedFDeriv_seeleyExtension_le_of_neg hg (lt_of_not_ge hx) hm hcut).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)

/-- If the derivatives of order `m` within the half-space of a family `g i` and of its Seeley
cutoffs tend to zero uniformly on the half-space, then the ordinary derivatives of order `m` of the
Seeley extensions tend to zero uniformly on the whole ambient space. -/
theorem tendstoUniformlyOn_iteratedFDeriv_seeleyExtension_zero {l : Filter ι} {n : ℕ∞}
    {g : ι → ℝ × E → F} (hg : ∀ i, ContDiffOn ℝ n (g i) S) {m : ℕ} (hm : (m : ℕ∞) ≤ n)
    (hd : TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ m (g i) S) (fun _ ↦ 0) l S)
    (hcut : TendstoUniformlyOn (fun i ↦ iteratedFDerivWithin ℝ m (seeleyCutoff (g i)) S)
      (fun _ ↦ 0) l S) :
    TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (seeleyExtension (g i))) (fun _ ↦ 0) l univ := by
  -- `norm_iteratedFDeriv_seeleyExtension_le_uniform` bounds the extension by `C` times the larger
  -- of the two relative derivative bounds, so it suffices to make both smaller than `ε / (2 * C)`.
  let C := max 1 (∑' k, |seeleyCoeff k| * ((2 : ℝ) ^ k) ^ m)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hd hcut ⊢
  intro ε hε
  filter_upwards [hd _ (by positivity : 0 < ε / (2 * C)),
    hcut _ (by positivity : 0 < ε / (2 * C))] with i hi hic x _
  rw [dist_zero_left]
  calc _ ≤ C * (ε / (2 * C)) := norm_iteratedFDeriv_seeleyExtension_le_uniform (hg i) hm
        (fun y hy ↦ by simpa only [dist_zero_left] using (hi y hy).le)
        (fun y hy ↦ by simpa only [dist_zero_left] using (hic y hy).le) x
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := by linarith

/-- A fixed compactly supported cutoff of class `Cⁿ` preserves derivative convergence under
Seeley extension. Only the relative derivatives on the compact set containing the cutoff
support need to converge. The extensions converge uniformly through order `n` on the
whole ambient space. -/
theorem tendstoUniformlyOn_iteratedFDeriv_seeleyExtension_smul {l : Filter ι} {n : ℕ∞}
    {U K : Set (ℝ × E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {χ : ℝ × E → ℝ} (hχ : ContDiff ℝ n χ) (hχK : tsupport χ ⊆ K)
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
  let g := fun i x ↦ χ x • f i x
  let g₀ := fun x ↦ χ x • f₀ x
  have hχU := hχK.trans hKU
  have hmn : (m : WithTop ℕ∞) ≤ n := by exact_mod_cast hm
  have hg (i : ι) : ContDiffOn ℝ n (g i) S :=
    contDiffOn_smul_of_tsupport_subset hχ.contDiffOn (hf i) hU hχU
  have hg₀ : ContDiffOn ℝ n g₀ S := contDiffOn_smul_of_tsupport_subset hχ.contDiffOn hf₀ hU hχU
  have hd₀ (j : ℕ) (hj : j ≤ m) := tendstoUniformlyOn_iteratedFDerivWithin_sub_zero
    uniqueDiffOn_upperHalfSpace inter_subset_left
    (.of_forall fun i x hx ↦ (contDiffWithinAt_inter (hU.mem_nhds (hKU hx.2))).1
      ((hf i x ⟨hx.1, hKU hx.2⟩).of_le (le_trans (by exact_mod_cast hj) hmn)))
    (fun x hx ↦ (contDiffWithinAt_inter (hU.mem_nhds (hKU hx.2))).1
      ((hf₀ x ⟨hx.1, hKU hx.2⟩).of_le (le_trans (by exact_mod_cast hj) hmn)))
    (hconv j (le_trans (by exact_mod_cast hj) hm))
  -- Both the extension and its cutoff part are cutoffs `c • (f i - f₀)` with `c` supported in `K`.
  have hloc {c : ℝ × E → ℝ} (hc : ContDiff ℝ n c) (hcK : tsupport c ⊆ K) :=
    (hc.of_le hmn).contDiffOn.tendstoUniformlyOn_iteratedFDerivWithin_smul_of_tsupport_subset
      uniqueDiffOn_upperHalfSpace isClosed_upperHalfSpace hU hK hKU hcK
      (.of_forall fun i ↦ ((hf i).sub hf₀).of_le hmn) hd₀
  let θ := fun x : ℝ × E ↦ Real.smoothTransition (2 - x.1)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)
  have hd := hloc hχ hχK
  have hcut := hloc ((hθ.of_le (by simp)).mul hχ) (tsupport_mul_subset_right.trans hχK)
  have hχd (i : ι) : (fun y ↦ χ y • (f i y - f₀ y)) = g i - g₀ :=
    funext fun y ↦ by simp only [g, g₀, Pi.sub_apply, smul_sub]
  have hcutd (i : ι) : (fun y ↦ (θ y * χ y) • (f i y - f₀ y)) = seeleyCutoff (g i - g₀) :=
    funext fun y ↦ by
      simp only [θ, g, g₀, seeleyCutoff_apply, Pi.sub_apply, mul_smul, smul_sub]
  have h := tendstoUniformlyOn_iteratedFDeriv_seeleyExtension_zero (g := fun i ↦ g i - g₀)
    (fun i ↦ (hg i).sub hg₀) hm
    (hd.congr (.of_forall fun i x _ ↦ by rw [hχd i]))
    (hcut.congr (.of_forall fun i x _ ↦ by rw [hcutd i]))
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with i hi x hx
  have hx := hi x hx
  rw [dist_zero_left, seeleyExtension_sub, iteratedFDeriv_sub_apply
    ((contDiff_seeleyExtension (hg i)).of_le hmn).contDiffAt
    ((contDiff_seeleyExtension hg₀).of_le hmn).contDiffAt] at hx
  rwa [dist_eq_norm, norm_sub_rev]

/-- One fixed cutoff produces extensions for a convergent family of local half-space data.
All extensions agree with their input on one smaller half-ball, and their ordinary derivatives
through order `n` converge uniformly, including on the flat side. -/
theorem exists_contDiff_eqOn_tendstoUniformlyOn_iteratedFDeriv_upperHalfSpace
    [FiniteDimensional ℝ E] {l : Filter ι} {n : ℕ∞} {a : ℝ × E} {R : ℝ} (hR : 0 < R)
    {f : ι → ℝ × E → F} {f₀ : ℝ × E → F}
    (hf : ∀ i, ContDiffOn ℝ n (f i) (S ∩ ball a R))
    (hf₀ : ContDiffOn ℝ n f₀ (S ∩ ball a R))
    (hconv : ∀ m : ℕ, (m : ℕ∞) ≤ n →
      TendstoUniformlyOn (fun i x ↦ iteratedFDerivWithin ℝ m (f i) S x)
        (fun x ↦ iteratedFDerivWithin ℝ m f₀ S x) l (S ∩ closedBall a (R / 2))) :
    ∃ r > 0, r < R ∧ ∃ (g : ι → ℝ × E → F) (g₀ : ℝ × E → F),
      (∀ i, ContDiff ℝ n (g i) ∧ EqOn (g i) (f i) (S ∩ ball a r)) ∧
      ContDiff ℝ n g₀ ∧ EqOn g₀ f₀ (S ∩ ball a r) ∧
      ∀ m : ℕ, (m : ℕ∞) ≤ n →
        TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (g i)) (iteratedFDeriv ℝ m g₀) l univ := by
  let χ : ContDiffBump a := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let G := fun v : ℝ × E → F ↦ seeleyExtension (fun x ↦ χ x • v x)
  have hχK : tsupport χ ⊆ closedBall a (R / 2) := χ.tsupport_eq.subset
  have hKU : closedBall a (R / 2) ⊆ ball a R :=
    closedBall_subset_ball (by linarith)
  have hor {v : ℝ × E → F} (hv : ContDiffOn ℝ n v (S ∩ ball a R)) :
      ContDiff ℝ n (G v) ∧ EqOn (G v) v (S ∩ ball a (R / 4)) :=
    contDiff_seeleyExtension_contDiffBump_smul_eqOn_upperHalfSpace χ
      isOpen_ball (hχK.trans hKU) hv
  exact ⟨R / 4, by positivity, by linarith, G ∘ f, G f₀, fun i ↦ hor (hf i),
    (hor hf₀).1, (hor hf₀).2, tendstoUniformlyOn_iteratedFDeriv_seeleyExtension_smul
      isOpen_ball (isCompact_closedBall a _) hKU χ.contDiff hχK hf hf₀ hconv⟩

end TauCeti.HalfSpaceExtension
