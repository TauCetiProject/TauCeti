/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Leibniz
public import TauCeti.Analysis.Holder.Iterated
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Quantitative localization of finite-order Hölder maps

A globally smooth supported cutoff turns local `C^{k,α}` data on an open convex set into an
actual bounded `C^{k,α}` map on the ambient space. Only the top source jet needs an explicit
Hölder hypothesis; the lower jets are controlled by the mean-value inequality.

Convexity of the open set is only needed near the support of the cutoff: when the `δ`-thickening
of `tsupport χ` lies in the open set, the Leibniz bound on balls of radius `δ` centred in the
support, together with the supremum bound at larger distances, makes the top derivative of the
cutoff product globally Hölder
(`TauCeti.holderWith_iteratedFDeriv_cutoff_smul_of_thickening_subset`).

This thickening result rests on the Leibniz rule `TauCeti.holderOnWith_iteratedFDeriv_smul`
(through its convex specialization `TauCeti.holderOnWith_iteratedFDeriv_smul_of_convex`), which
bounds the Hölder constant of the `k`-th derivative of `χ f` by the bounds and Hölder constants of
the derivatives of the two factors, and on
`TauCeti.dist_iteratedFDeriv_cutoff_smul_le_of_forall_mem_tsupport`, which reduces a Hölder
bound for the cutoff product to pairs of points the first of which lies in the support of `χ`.

On a proper space, a compactly supported `C^{k+1}` cutoff times a `C^k` map with globally
`β`-Hölder `k`-th derivative lies in `C_b^{k,β}` (`TauCeti.CkHolderSpace.exists_coe_eq_smul`).

On a finite-dimensional space, a smooth bump turns a `C¹` map whose derivative is `α`-Hölder on the
whole space into one that agrees with it on a given ball and whose derivative is bounded and
`β`-Hölder on the whole space for every `β ≤ min α 1`
(`ContDiff.exists_eqOn_ball_holderWith_fderiv`).
-/

public section

open Set Metric
open scoped NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The binomial Leibniz bound for a cutoff product only uses bounds on the derivatives of the
source function on the support of the cutoff. -/
theorem norm_iteratedFDeriv_cutoff_smul_le {k j : ℕ} {s : Set E} {f : E → F} {χ : E → ℝ}
    {M N : ℝ≥0} (hf : ContDiffOn ℝ k f s) (hχ : ContDiff ℝ k χ) (hs : IsOpen s)
    (hχs : tsupport χ ⊆ s) (hj : j ≤ k)
    (hfb : ∀ i ≤ k, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (hχb : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => χ y • f y) x‖ ≤ (2 : ℝ)^j * N * M := by
  by_cases hx : x ∈ tsupport χ
  · have hjorder : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
    have h := norm_iteratedFDerivWithin_smul_le hχ.contDiffOn hf hs.uniqueDiffOn (hχs hx) hjorder
    simp_rw [iteratedFDerivWithin_of_isOpen _ hs (hχs hx)] at h
    refine h.trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * N * M := by
        apply Finset.sum_le_sum
        intro i hi
        gcongr
        · exact hχb i (by have := Finset.mem_range.mp hi; omega) x
        · exact hfb (j-i) (by omega) x hx
      _ = (2 : ℝ)^j * N * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j
  · have h0 : (fun y => χ y • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    rw [(h0.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
    have hnonneg : (0 : ℝ) ≤ 2^j * N * M := by positivity
    simpa using hnonneg

/-- The top derivative of a cutoff product is globally Hölder. The constant involves only the
source jet bound, its top Hölder constant, and the cutoff jets through order `k + 1`. -/
theorem holderWith_iteratedFDeriv_cutoff_smul {k : ℕ} {s : Set E} {f : E → F} {χ : E → ℝ}
    {M N H α : ℝ≥0} (hf : ContDiffOn ℝ k f s) (hχ : ContDiff ℝ (k + 1) χ)
    (hs : IsOpen s) (hc : Convex ℝ s) (hχs : tsupport χ ⊆ s) (hα : α ≤ 1)
    (hfb : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (hχb : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N)
    (hfH : HolderOnWith H α (iteratedFDeriv ℝ k f) s) :
    HolderWith ((2 : ℝ≥0)^k * N * (H + 6 * M)) α
      (iteratedFDeriv ℝ k (fun x => χ x • f x)) := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip
  have hL : ‖L‖₊ ≤ 1 := by
    dsimp [L]
    rw [ContinuousLinearMap.opNNNorm_flip]
    exact ContinuousLinearMap.opNNNorm_lsmul_le
  have h := L.holderWith_iteratedFDeriv_of_tsupport_subset_right hf
    (hχ.of_le (by simp)) hs hχs hfb (fun i hi => hχb i (by omega))
    (fun j hj ↦ hf.holderOnWith_iteratedFDeriv_of_le hs hc hj hα hfb hfH)
    (fun j hj ↦ hχ.holderWith_iteratedFDeriv_of_le hj hα hχb)
  apply h.mono
  calc
    _ ≤ (2 : ℝ≥0)^k * 1 * (M * (3 * N) + N * (H + 3 * M)) := by
      gcongr
    _ = _ := by ring

/-- The Leibniz rule for the Hölder constant of a product `χ f` on an open set `s`: if the
derivatives through order `k` of `χ` and `f` are bounded on `s` by `N` and `M` and `α`-Hölder there
with constants `A` and `B`, then the `k`-th derivative of `χ f` is `α`-Hölder on `s` with constant
`2^k (N B + M A)`. -/
theorem holderOnWith_iteratedFDeriv_smul {k : ℕ} {s : Set E} {f : E → F} {χ : E → ℝ}
    {M N A B α : ℝ≥0} (hf : ContDiffOn ℝ k f s) (hχ : ContDiffOn ℝ k χ s) (hs : IsOpen s)
    (hfb : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (hχb : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i χ x‖ ≤ N)
    (hχH : ∀ j ≤ k, HolderOnWith A α (iteratedFDeriv ℝ j χ) s)
    (hfH : ∀ j ≤ k, HolderOnWith B α (iteratedFDeriv ℝ j f) s) :
    HolderOnWith ((2 : ℝ≥0) ^ k * (N * B + M * A)) α
      (iteratedFDeriv ℝ k (fun x ↦ χ x • f x)) s := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖₊ ≤ 1 := ContinuousLinearMap.opNNNorm_lsmul_le
  have h := L.holderOnWith_iteratedFDeriv_comp₂ hχ hf hs hχb hfb hχH hfH
  have hLf : (fun x ↦ L (χ x) (f x)) = fun x ↦ χ x • f x := by
    ext x
    simp [L]
  rw [hLf] at h
  refine h.mono_const ?_
  calc
    _ ≤ (2 : ℝ≥0) ^ k * 1 * (N * B + M * A) := by gcongr
    _ = _ := by ring

/-- On a convex open set `s` on which `f` is `C^k`, with derivatives through order `k` bounded
by `M` and `k`-th derivative `α`-Hölder with constant `H`, the `k`-th derivative of the product
`χ f` with a `C^{k+1}` function `χ` whose derivatives through order `k + 1` are bounded by `N` is
`α`-Hölder on `s` with constant `2^k N (H + 6 M)`. -/
theorem holderOnWith_iteratedFDeriv_smul_of_convex {k : ℕ} {s : Set E} {f : E → F}
    {χ : E → ℝ} {M N H α : ℝ≥0} (hf : ContDiffOn ℝ k f s) (hχ : ContDiff ℝ (k + 1) χ)
    (hs : IsOpen s) (hc : Convex ℝ s) (hα : α ≤ 1)
    (hfb : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (hχb : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N)
    (hfH : HolderOnWith H α (iteratedFDeriv ℝ k f) s) :
    HolderOnWith ((2 : ℝ≥0) ^ k * N * (H + 6 * M)) α
      (iteratedFDeriv ℝ k (fun x ↦ χ x • f x)) s := by
  refine (holderOnWith_iteratedFDeriv_smul hf (hχ.contDiffOn.of_le (by simp)) hs hfb
    (fun j hj y _ ↦ hχb j (by omega) y)
    (fun j hj ↦ (hχ.holderWith_iteratedFDeriv_of_le hj hα hχb).holderOnWith s)
    (fun j hj ↦ hf.holderOnWith_iteratedFDeriv_of_le hs hc hj hα hfb hfH)).mono_const
    (le_of_eq ?_)
  ring

/-- A bound on the `k`-th derivative of a cutoff product `χ f` between points at distance less
than `ρ` holds as soon as it holds whenever the first point lies in the support of `χ`, since the
derivative vanishes outside that support. -/
theorem dist_iteratedFDeriv_cutoff_smul_le_of_forall_mem_tsupport {k : ℕ} {f : E → F}
    {χ : E → ℝ} {C ρ r : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ tsupport χ, ∀ y, dist x y < ρ →
      dist (iteratedFDeriv ℝ k (fun x ↦ χ x • f x) x)
        (iteratedFDeriv ℝ k (fun x ↦ χ x • f x) y) ≤ C * dist x y ^ r)
    {x y : E} (hxy : dist x y < ρ) :
    dist (iteratedFDeriv ℝ k (fun x ↦ χ x • f x) x)
      (iteratedFDeriv ℝ k (fun x ↦ χ x • f x) y) ≤ C * dist x y ^ r := by
  have hzero : ∀ x ∉ tsupport χ, iteratedFDeriv ℝ k (fun x ↦ χ x • f x) x = 0 := fun x hx ↦
    Function.notMem_support.1 fun h ↦
      hx (tsupport_smul_subset_left _ _ (support_iteratedFDeriv_subset k h))
  by_cases hx : x ∈ tsupport χ
  · exact h x hx y hxy
  by_cases hy : y ∈ tsupport χ
  · rw [dist_comm x y, dist_comm (iteratedFDeriv ℝ k _ x)]
    exact h y hy x (by rwa [dist_comm])
  rw [hzero x hx, hzero y hy, dist_self]
  positivity

/-- The `k`-th derivative of a cutoff product `χ f` is globally `α`-Hölder when the
`δ`-thickening of the support of the cutoff lies in an open set `s` on which `f` is `C^k`, with
derivatives through order `k` bounded by `M` and `k`-th derivative `α`-Hölder with constant `H`.
No convexity of `s` is needed: the lower derivatives of `f` are only used on balls of radius `δ`
centred in the support of `χ`. -/
theorem holderWith_iteratedFDeriv_cutoff_smul_of_thickening_subset {k : ℕ} {s : Set E}
    {f : E → F} {χ : E → ℝ} {M N H α δ : ℝ≥0} (hf : ContDiffOn ℝ k f s)
    (hχ : ContDiff ℝ (k + 1) χ) (hs : IsOpen s) (hδ : 0 < δ)
    (hχs : thickening δ (tsupport χ) ⊆ s) (hα : α ≤ 1)
    (hfb : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (hχb : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N)
    (hfH : HolderOnWith H α (iteratedFDeriv ℝ k f) s) :
    HolderWith ((2 : ℝ≥0) ^ k * N * (H + 6 * M + 2 * M * δ ^ (-(α : ℝ)))) α
      (iteratedFDeriv ℝ k (fun x ↦ χ x • f x)) := by
  have hts : tsupport χ ⊆ s := (self_subset_thickening (by exact_mod_cast hδ) _).trans hχs
  -- On a ball of radius `δ` centred in the support, the Leibniz rule gives a Hölder bound.
  have hball : ∀ x ∈ tsupport χ, HolderOnWith ((2 : ℝ≥0) ^ k * N * (H + 6 * M)) α
      (iteratedFDeriv ℝ k (fun x ↦ χ x • f x)) (ball x δ) := fun x hx ↦ by
    have hB : ball x δ ⊆ s := (ball_subset_thickening hx _).trans hχs
    exact holderOnWith_iteratedFDeriv_smul_of_convex (hf.mono hB) hχ isOpen_ball
      (convex_ball x δ) hα (fun j hj y hy ↦ hfb j hj y (hB hy)) hχb (hfH.mono hB)
  have hbd : ∀ x, ‖iteratedFDeriv ℝ k (fun x ↦ χ x • f x) x‖ ≤ (2 : ℝ) ^ k * N * M :=
    norm_iteratedFDeriv_cutoff_smul_le hf (hχ.of_le (by simp)) hs hts le_rfl
      (fun i hi y hy ↦ hfb i hi y (hts hy))
      (fun i hi ↦ hχb i (by omega))
  have h := HolderOnWith.of_dist_lt_of_dist_le (s := univ) (r := α) (D := 2 * 2 ^ k * N * M) hδ
    (K := (2 : ℝ≥0) ^ k * N * (H + 6 * M))
    (f := iteratedFDeriv ℝ k (fun x ↦ χ x • f x))
    (fun x _ y _ hxy ↦ dist_iteratedFDeriv_cutoff_smul_le_of_forall_mem_tsupport
      (by positivity) (fun x hx y hxy ↦ (hball x hx).dist_le
        (mem_ball_self (by exact_mod_cast hδ)) (by rwa [mem_ball, dist_comm])) hxy)
    (fun x _ y _ _ ↦ (dist_le_norm_add_norm _ _).trans (by
      push_cast
      linarith [hbd x, hbd y]))
  refine holderOnWith_univ.mp (h.mono_const (le_of_eq ?_))
  ring

/-- **Localizing a `C^{1,α}` map to a ball.** On a finite-dimensional space, a `C¹` map whose
derivative is `α`-Hölder agrees on the ball `B(c, r)` with a `C¹` map whose derivative is `β`-Hölder
on the whole space and bounded by some `M`, for every `β ≤ min α 1`: the product `χ f` with a smooth
bump `χ` equal to one on the ball. The cutoff is what allows the smaller exponent, since an
`α`-Hölder derivative may grow like `‖x‖^α` and so need not be `β`-Hölder for `β < α`. -/
theorem _root_.ContDiff.exists_eqOn_ball_holderWith_fderiv [FiniteDimensional ℝ E] {f : E → F}
    (hf : ContDiff ℝ 1 f) {K α β : ℝ≥0} (hK : HolderWith K α (fderiv ℝ f)) (hβα : β ≤ α)
    (hβ1 : β ≤ 1) (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ (g : E → F) (K' M : ℝ≥0), ContDiff ℝ 1 g ∧ EqOn g f (ball c r) ∧
      HolderWith K' β (fderiv ℝ g) ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ M := by
  let χ : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have hχs : tsupport χ ⊆ ball c (3 * r) := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (show 2 * r < 3 * r by linarith)
  have hcpt : IsCompact (closedBall c (3 * r)) := isCompact_closedBall c _
  -- The derivatives of `χ` through order two are bounded, being continuous with compact support.
  have hbd (i : ℕ) (hi : i ≤ 2) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ C :=
    (χ.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      (hχ.continuous_iteratedFDeriv (by exact_mod_cast hi))
  obtain ⟨N₀, hN₀⟩ := hbd 0 (by norm_num)
  obtain ⟨N₁, hN₁⟩ := hbd 1 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := hbd 2 le_rfl
  have hN : ∀ i ≤ 1 + 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ (max (max N₀ N₁) N₂).toNNReal := by
    intro i hi x
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    interval_cases i
    · exact (hN₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hN₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hN₂ x).trans (le_max_right _ _)
  -- On the ball, `f` and `Df` are bounded and `Df` is `β`-Hölder.
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ :=
    hcpt.exists_bound_of_continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn
  have hM : ∀ i ≤ 1, ∀ x ∈ ball c (3 * r), ‖iteratedFDeriv ℝ i f x‖ ≤ (max M₀ M₁).toNNReal := by
    intro i hi x hx
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    interval_cases i
    · simpa using (hM₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
    · simpa using (hM₁ x (ball_subset_closedBall hx)).trans (le_max_right _ _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ x ∈ ball c (3 * r), ∀ y ∈ ball c (3 * r), edist x y ≤ D :=
    ⟨_, fun _ hx _ hy => Metric.edist_le_diam_of_mem isBounded_ball hx hy⟩
  have hcurry :
      iteratedFDeriv ℝ 1 f = (continuousMultilinearCurryFin1 ℝ E F).symm ∘ fderiv ℝ f := by
    rw [fderiv_eq_continuousMultilinearCurryFin1_comp (𝕜 := ℝ) f, ← Function.comp_assoc,
      LinearIsometryEquiv.symm_comp_self, Function.id_comp]
  have hH := holderWith_iteratedFDeriv_cutoff_smul (k := 1) (by simpa using hf.contDiffOn) hχ
    isOpen_ball (convex_ball c _) hχs hβ1 hM hN (hcurry ▸
      (continuousMultilinearCurryFin1 ℝ E F).symm.isometry.comp_holderOnWith
        ((hK.holderOnWith _).of_le hD hβα))
  -- The derivative of `χ f` is continuous with compact support, so it is bounded.
  have hg : ContDiff ℝ 1 fun x => χ x • f x := (hχ.of_le one_le_two).smul hf
  obtain ⟨M, hM⟩ := (χ.hasCompactSupport.smul_right (f' := f)).fderiv (𝕜 := ℝ)
    |>.exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  refine ⟨fun x => χ x • f x, _, M.toNNReal, hg, fun x hx => ?_,
    (fderiv_eq_continuousMultilinearCurryFin1_comp (𝕜 := ℝ) (fun x => χ x • f x)) ▸
      (continuousMultilinearCurryFin1 ℝ E F).isometry.comp_holderWith hH,
    fun x => (hM x).trans (Real.le_coe_toNNReal _)⟩
  simp [χ.one_of_mem_closedBall (ball_subset_closedBall hx)]

namespace CkHolderSpace

variable {k : ℕ} {s : Set E} {f : E → F} {χ : E → ℝ} {M N H α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hχ : ContDiff ℝ (k + 1) χ)
    (hs : IsOpen s) (hc : Convex ℝ s) (hχs : tsupport χ ⊆ s) (hα : α ≤ 1)
    (hfb : ∀ i ≤ k, ∀ x ∈ s, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ M)
    (hχb : ∀ i ≤ k + 1, ∀ x, ‖_root_.iteratedFDeriv ℝ i χ x‖ ≤ N)
    (hfH : HolderOnWith H α (_root_.iteratedFDeriv ℝ k f) s)

/-- Globalize local `C^{k,α}` data by multiplication by a supported `C^{k + 1}` cutoff.
The result is the actual product, with its actual iterated Fréchet derivatives. -/
noncomputable def cutoff : CkHolderSpace k α E F :=
  ofContDiff (fun x => χ x • f x)
    (hf.contDiff_smul_of_tsupport_subset hs (hχ.of_le (by simp)).contDiffOn hχs)
    (fun j hj => ⟨(2 : ℝ)^j * N * M,
      norm_iteratedFDeriv_cutoff_smul_le hf (hχ.of_le (by simp)) hs hχs hj
        (fun i hi y hy ↦ hfb i hi y (hχs hy))
        (fun i hi => hχb i (by omega))⟩)
    ⟨_, holderWith_iteratedFDeriv_cutoff_smul hf hχ hs hc hχs hα hfb hχb hfH⟩

@[simp]
theorem coe_cutoff : ⇑(cutoff hf hχ hs hc hχs hα hfb hχb hfH) = fun x => χ x • f x := by
  exact coe_ofContDiff _ _ _ _

@[simp]
theorem cutoff_apply (x : E) : cutoff hf hχ hs hc hχs hα hfb hχb hfH x = χ x • f x :=
  congrFun (coe_cutoff hf hχ hs hc hχs hα hfb hχb hfH) x

/-- Every derivative field of the localized map satisfies the quantitative Leibniz bound. -/
theorem norm_iteratedFDeriv_cutoff_le {j : ℕ} (hj : j ≤ k) (x : E) :
    ‖_root_.iteratedFDeriv ℝ j (cutoff hf hχ hs hc hχs hα hfb hχb hfH) x‖ ≤
      (2 : ℝ)^j * N * M := by
  rw [coe_cutoff]
  exact norm_iteratedFDeriv_cutoff_smul_le hf (hχ.of_le (by simp)) hs hχs hj
    (fun i hi y hy ↦ hfb i hi y (hχs hy)) (fun i hi => hχb i (by omega)) x

/-- The complete native supremum-plus-top-seminorm is controlled by local data. -/
theorem norm_cutoff_le : ‖cutoff hf hχ hs hc hχs hα hfb hχb hfH‖ ≤
    (2 : ℝ)^k * N * (H + (k + 7) * M) := by
  let u := cutoff hf hχ hs hc hχs hα hfb hχb hfH
  have hb (i : Fin (k + 1)) : ‖u.iteratedFDeriv i‖ ≤ (2 : ℝ)^k * N * M := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    rw [coe_iteratedFDeriv]
    exact (norm_iteratedFDeriv_cutoff_le hf hχ hs hc hχs hα hfb hχb hfH
      (by omega : i.val ≤ k) x).trans (by
        gcongr
        · norm_num
        · omega)
  have hh : (nnHolderNorm α (_root_.iteratedFDeriv ℝ k u) : ℝ) ≤
      (2 : ℝ)^k * N * (H + 6 * M) := by
    have h := (holderWith_iteratedFDeriv_cutoff_smul hf hχ hs hc hχs hα hfb hχb hfH).nnholderNorm_le
    rw [coe_cutoff]
    exact_mod_cast h
  rw [norm_eq]
  calc
    _ ≤ ∑ _ : Fin (k + 1), ((2 : ℝ)^k * N * M) + (2 : ℝ)^k * N * (H + 6 * M) :=
      add_le_add (Finset.sum_le_sum fun i _ => hb i) hh
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- The localized map has topological support inside that of the cutoff. -/
theorem tsupport_cutoff_subset : tsupport (cutoff hf hχ hs hc hχs hα hfb hχb hfH) ⊆
    tsupport χ := by
  rw [coe_cutoff]
  exact tsupport_smul_subset_left _ _

/-- Localization lands in the native submodule supported in the local domain. -/
theorem cutoff_mem_supported : cutoff hf hχ hs hc hχs hα hfb hχb hfH ∈
    supportedCkHolderSubmodule k α s := by
  rw [mem_supportedCkHolderSubmodule_iff]
  intro x hx
  rw [cutoff_apply, image_eq_zero_of_notMem_tsupport (fun h => hx (hχs h)), zero_smul]

/-- Where the cutoff is one on a neighborhood, localization preserves every actual derivative,
including derivatives beyond the regularity assumed in the construction. -/
theorem iteratedFDeriv_cutoff_eq {x : E} (hχone : χ =ᶠ[𝓝 x] 1) (j : ℕ) :
    _root_.iteratedFDeriv ℝ j (cutoff hf hχ hs hc hχs hα hfb hχb hfH) x =
      _root_.iteratedFDeriv ℝ j f x := by
  rw [coe_cutoff]
  have h : (fun y => χ y • f y) =ᶠ[𝓝 x] f := by
    filter_upwards [hχone] with y hy
    simp [hy]
  exact (h.iteratedFDeriv ℝ j).self_of_nhds

end CkHolderSpace

/-- **A cutoff times a `C^{k,β}` map lies in `C_b^{k,β}`.** For `β ≤ 1`, a `C^k` map `f` on a
proper space whose `k`-th derivative is `β`-Hölder, and a compactly supported `C^{k+1}` function
`χ`, the map `x ↦ χ(x) • f(x)` lies in `C_b^{k,β}`. -/
theorem CkHolderSpace.exists_coe_eq_smul [ProperSpace E] (k : ℕ) {C β : ℝ≥0} (hβ : β ≤ 1)
    {f : E → F} {χ : E → ℝ} (hf : ContDiff ℝ k f)
    (hD : HolderWith C β (_root_.iteratedFDeriv ℝ k f))
    (hχ : ContDiff ℝ (k + 1) χ) (hχc : HasCompactSupport χ) :
    ∃ g : CkHolderSpace k β E F, ⇑g = fun x ↦ χ x • f x := by
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_ball (0 : E)
  obtain ⟨M, -, hM⟩ := hf.contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    isOpen_univ (isCompact_closedBall (0 : E) R) (subset_univ _)
  obtain ⟨N, -, hN⟩ := hχc.exists_bound_iteratedFDeriv_of_contDiff (n := k + 1)
    (by exact_mod_cast hχ)
  exact ⟨CkHolderSpace.cutoff (M := M.toNNReal) (N := N.toNNReal) hf.contDiffOn
    hχ isOpen_ball (convex_ball 0 R) hR hβ
    (fun i hi x hx ↦ (hM i hi x (ball_subset_closedBall hx)).trans (Real.le_coe_toNNReal M))
    (fun i hi x ↦ (hN i hi x).trans (Real.le_coe_toNNReal N)) (hD.holderOnWith _),
    CkHolderSpace.coe_cutoff ..⟩

end TauCeti
