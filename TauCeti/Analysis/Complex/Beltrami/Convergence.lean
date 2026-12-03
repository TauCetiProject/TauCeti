/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Isothermal
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.Beltrami.HigherHolder
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Holder.LowOrder
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Isothermal charts for converging almost complex structures

Let `J_m → J` be fields of almost complex structures on the plane, tame near a point `c`, whose
scalar Beltrami coefficients `μ_m` converge uniformly near `c` to the coefficient `μ` of `J` and
are `α`-Hölder there with one constant for all `m`, for some `0 < α ≤ 1`. This file proves that the
isothermal charts of `TauCeti.Beltrami.exists_isothermal_chart` can be chosen on one fixed
neighbourhood `V` of `c` for all large `m`, converging to an isothermal chart of `J`: uniformly on
`V`, together with their derivatives
(`TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn`).

This is the interior chart step of the uniform estimates for pseudoholomorphic maps with varying
domain structures `j_m → j`: read in such charts, the structures `j_m` all become the standard one
on a fixed disc, and the charts and their derivatives converge, so that bounds and limits transfer
through them uniformly in `m`.

The proof runs the construction of `TauCeti.Beltrami.exists_isothermal_chart` for all `m` at once,
with one normalization and one cutoff scale.

* **Normalization.** The real-linear map `L = (z ↦ z + a conj z)` with `a = μ(c)` changes each
  coefficient `μ_m` to `ν_m = (μ_m - a) / (1 - conj a μ_m)`. Near `c` all the `μ_m` stay in a disc
  of radius `R < 1`, on which this Möbius map is Lipschitz, so the `ν_m` are uniformly `α`-Hölder
  and converge uniformly to `ν = (μ - a) / (1 - conj a μ)`, which vanishes at `c`.
* **Rescaling.** The cutoff and rescaled coefficient `f(w) = χ(w) ν(c + L⁻¹(ε w))` is small in
  `C^{0,α}` for a small `ε` (`TauCeti.eventually_exists_holderSpace_cutoff_rescale`). With the
  same `ε`, the coefficients `f_m(w) = χ(w) ν_m(c + L⁻¹(ε w))` differ from `f` by functions that
  are bounded in `C^{0,α}` and tend to `0` uniformly, so `f_m → f` in `C^{0,β}` for `β = α / 2`
  (`TauCeti.HolderSpace.tendsto_inclusionL_of_tendsto_toBoundedContinuousFunction`).
* **Solution.** For a coefficient `g` small in `C^{0,β}` and supported in the disc of radius `2`,
  the Beltrami equation `\bar∂ψ = g ∂ψ` has the solution `ψ_g = z + T h_g`, where the source `h_g`
  and the correction `T h_g`, with its derivative, depend Lipschitz continuously on `g`
  (`TauCeti.exists_pos_lipschitzOnWith_ckHolder_beltrami_source`). Its derivative stays within
  `1/2` of the identity, so `ψ_g` is a homeomorphism of the unit disc onto an open set, whatever
  `g`: the charts share their source.

The chart of `J_m` is `z ↦ ψ_{f_m}(ε⁻¹ L(z - c))` on `V = {z | ‖ε⁻¹ L(z - c)‖ < 1}`, and it
converges to the chart `z ↦ ψ_f(ε⁻¹ L(z - c))` of `J` in `C¹` on `V`.

## Main results

* `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn`: isothermal charts for `J_m`, on a
  fixed neighbourhood of `c` for all large `m`, converging uniformly with their derivatives to an
  isothermal chart for `J`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Theorem B.4.2 (whose proof uses isothermal charts for the
  converging domain structures) and Appendix E.
* C. Wendl, *Lectures on Holomorphic Curves in Symplectic and Contact Geometry*, 2014,
  Corollary 2.110 (holomorphic discs for converging complex structures).
-/

public section

open Complex Metric Set Filter
open scoped ComplexConjugate NNReal Topology BoundedContinuousFunction

namespace TauCeti.Beltrami

/-- **A cutoff of a Hölder function read through an affine map.** Let `g` be bounded by `D` and
`α`-Hölder with constant `H` on a set `U`, and let `w ↦ c + T w` send `ball 0 3` into `U`. Cut off
by a `C¹` function `χ` supported in `closedBall 0 2`, with `χ` and its derivative bounded by `N`,
the map `w ↦ χ w • g (c + T w)` is an element of `C^{0,α}` of norm at most
`N D + N (H ‖T‖^α + 6 D)`. -/
private theorem exists_holderSpace_cutoff_comp_affine {α : ℝ≥0} (hα0 : 0 < α) (hα : α ≤ 1)
    {χ : ℂ → ℝ} {N : ℝ≥0} (hχ : ContDiff ℝ 1 χ) (hχs : tsupport χ ⊆ closedBall 0 2)
    (hχb : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N) {g : ℂ → ℂ} {U : Set ℂ} {H D : ℝ≥0}
    (hg : HolderOnWith H α g U) (hgD : ∀ z ∈ U, ‖g z‖ ≤ D) (c : ℂ) (T : ℂ →L[ℝ] ℂ)
    (hT : MapsTo (fun w ↦ c + T w) (ball 0 3) U) :
    ∃ G : HolderSpace α ℂ ℂ, (∀ w, G w = χ w • g (c + T w)) ∧
      ‖G‖ ≤ N * D + N * (H * ‖T‖₊ ^ (α : ℝ) + 6 * D) := by
  have hf : HolderOnWith (H * ‖T‖₊ ^ (α : ℝ)) α (fun w ↦ g (c + T w)) (ball (0 : ℂ) 3) :=
    hg.comp_lipschitzOnWith (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]; exact T.le_opNorm _) hT
  have hfc : ContDiffOn ℝ 0 (fun w ↦ g (c + T w)) (ball (0 : ℂ) 3) :=
    contDiffOn_zero.mpr (hf.continuousOn hα0)
  have hfD : ∀ w ∈ ball (0 : ℂ) 3, ‖g (c + T w)‖ ≤ D := fun w hw ↦ hgD _ (hT hw)
  have hH := holderWith_iteratedFDeriv_cutoff_smul (k := 0) (M := D)
    (H := H * ‖T‖₊ ^ (α : ℝ)) hfc (by simpa using hχ) isOpen_ball (convex_ball 0 3)
    (hχs.trans (closedBall_subset_ball (by norm_num))) hα
    (fun i hi w hw ↦ by
      obtain rfl : i = 0 := by omega
      simpa only [norm_iteratedFDeriv_zero] using hfD w hw)
    hχb ((holderOnWith_iteratedFDeriv_zero_iff).mpr hf)
  rw [← holderOnWith_univ, holderOnWith_iteratedFDeriv_zero_iff, holderOnWith_univ] at hH
  simp only [pow_zero, one_mul] at hH
  have hb : ∀ w, ‖χ w • g (c + T w)‖ ≤ N * D := fun w ↦ by
    by_cases hw : w ∈ ball (0 : ℂ) 3
    · rw [norm_smul]
      have hχw : ‖χ w‖ ≤ N := by simpa [norm_iteratedFDeriv_zero] using hχb 0 (by omega) w
      exact mul_le_mul hχw (hfD w hw) (norm_nonneg _) N.coe_nonneg
    · have hw' : w ∉ tsupport χ := fun h ↦ hw (closedBall_subset_ball (by norm_num) (hχs h))
      rw [image_eq_zero_of_notMem_tsupport hw', zero_smul, norm_zero]
      positivity
  set G₀ : ℂ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hH.continuous hα0) _ hb
  have hG₀ : ⇑G₀ = fun w ↦ χ w • g (c + T w) :=
    BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _
  have hG₀H : HolderWith (N * (H * ‖T‖₊ ^ (α : ℝ) + 6 * D)) α G₀ := hG₀ ▸ hH
  refine ⟨HolderSpace.ofBoundedContinuousFunction G₀ hG₀H.memHolder, fun w ↦ by simp [hG₀], ?_⟩
  rw [HolderSpace.norm_def, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have h₁ : ‖G₀‖ ≤ N * D :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hH.continuous hα0) (by positivity) hb
  have h₂ : (nnHolderNorm α G₀ : ℝ) ≤ N * (H * ‖T‖₊ ^ (α : ℝ) + 6 * D) := by
    exact_mod_cast hG₀H.nnholderNorm_le
  linarith

/-- **A chart on the unit disc.** A differentiable map `ψ` of the plane whose derivative stays
within `1/2` of the identity on `closedBall 0 2` restricts to an open partial homeomorphism with
source exactly the unit disc. -/
private theorem exists_openPartialHomeomorph_source_eq_ball {ψ : ℂ → ℂ}
    (hψ : Differentiable ℝ ψ)
    (hψ' : ∀ z ∈ closedBall (0 : ℂ) 2, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ⇑e = ψ ∧ e.source = ball 0 1 := by
  have hA : ApproximatesLinearOn ψ ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ))
      (ball 0 1) (1 / 2) := fun x hx y hy ↦ by
    have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
    simpa using (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ hψ z) (fun z hz ↦ hψ' z (hsub hz)) hy hx
  have hc : Subsingleton ℂ ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id, inv_one]
    norm_num
  exact ⟨hA.toOpenPartialHomeomorph ψ (ball 0 1) hc isOpen_ball, rfl, rfl⟩

/-- **The normalized Beltrami equation gives an isothermal derivative.** Let `J` be tame with
Beltrami coefficient `μ_J`, and let `‖a‖ < 1`. If `ψ` solves at `w` the Beltrami equation whose
coefficient is the normalized coefficient `(μ_J - a) / (1 - conj a μ_J)`, then for every real `r`,
`dψ_w ∘ (z ↦ r (z + a conj z))` carries `J` to multiplication by `i`. -/
private theorem fderiv_smul_linearMap_apply_eq_I_mul {J : AlmostComplexStructure ℂ}
    (hJ : stdComplexSymplecticForm.Tames J) {a : ℂ} (ha : ‖a‖ < 1) {ψ : ℂ → ℂ} {w : ℂ}
    (hq : ‖((coefficientEquiv ⟨J, hJ⟩).val - a) /
      (1 - conj a * (coefficientEquiv ⟨J, hJ⟩).val)‖ < 1)
    (hbel : conjWirtingerDeriv ψ w 1 = ((coefficientEquiv ⟨J, hJ⟩).val - a) /
      (1 - conj a * (coefficientEquiv ⟨J, hJ⟩).val) * wirtingerDeriv ψ w 1) (r : ℝ) (v : ℂ) :
    fderiv ℝ ψ w (r • linearMap a (J v)) = I * fderiv ℝ ψ w (r • linearMap a v) := by
  set J' := coefficientEquiv.symm ⟨_, hq⟩
  have hJ' : (coefficientEquiv ⟨J'.val, J'.property⟩).val =
      ((coefficientEquiv ⟨J, hJ⟩).val - a) / (1 - conj a * (coefficientEquiv ⟨J, hJ⟩).val) := by
    simp [J']
  have hden : 1 - conj a * (coefficientEquiv ⟨J, hJ⟩).val ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (coefficientEquiv ⟨J, hJ⟩).property.le ha
  have hcoef : (coefficientEquiv ⟨J'.val, J'.property⟩).val *
      (1 - conj a * (coefficientEquiv ⟨J, hJ⟩).val) = (coefficientEquiv ⟨J, hJ⟩).val - a := by
    rw [hJ', div_mul_cancel₀ _ hden]
  have hlin := (isComplexLinear_iff_conjWirtingerDeriv_eq J'.val J'.property ψ w).mpr
    (by rw [hJ']; exact hbel)
  have hkey := ((isComplexLinear_comp_linearMap_iff J J'.val hJ J'.property hcoef
    (fderiv ℝ ψ w)).mpr hlin).apply v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
    AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul] at hkey
  rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, hkey,
    Complex.real_smul, Complex.real_smul]
  ring

/-- **Converging coefficients near a point.** If `μ_m → μ` uniformly on `ball c ρ` and `μ` is
continuous at `c` with `‖μ c‖ < R`, then on a smaller ball around `c` the values of `μ`, and
eventually those of all the `μ_m`, have norm at most `R`. -/
private theorem exists_forall_norm_le_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {μ : ℂ → ℂ} {μs : ι → ℂ → ℂ} {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hμc : ContinuousAt μ c)
    (hR : ‖μ c‖ < R) (hconv : TendstoUniformlyOn μs μ l (ball c ρ)) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ (∀ z ∈ ball c ρ₂, ‖μ z‖ ≤ R) ∧
      ∀ᶠ m in l, ∀ z ∈ ball c ρ₂, ‖μs m z‖ ≤ R := by
  set η := (R - ‖μ c‖) / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hηR : ‖μ c‖ + 2 * η = R := by simp only [η]; ring
  obtain ⟨ρ₁, hρ₁, hρ₁μ⟩ := Metric.continuousAt_iff.mp hμc η hη
  have hμη : ∀ z ∈ ball c (min ρ₁ ρ), ‖μ z‖ < ‖μ c‖ + η := fun z hz ↦ by
    have h₁ := hρ₁μ (lt_of_lt_of_le hz (min_le_left _ _))
    rw [dist_eq_norm] at h₁
    linarith [norm_sub_norm_le (μ z) (μ c)]
  refine ⟨min ρ₁ ρ, lt_min hρ₁ hρ, min_le_right _ _, fun z hz ↦ ?_, ?_⟩
  · linarith [hμη z hz]
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv η hη] with m hm z hz
    have h₁ := hm z (ball_subset_ball (min_le_right _ _) hz)
    rw [dist_eq_norm] at h₁
    linarith [hμη z hz, norm_sub_norm_le (μs m z) (μ z), norm_sub_rev (μ z) (μs m z)]

/-- **Normalizing converging coefficients.** Let `μ_m → μ` uniformly on `ball c ρ`, with the `μ_m`
eventually `α`-Hölder there with one constant, and let `‖a‖ < 1` for `a = μ c`. Then on a smaller
ball around `c` the normalized coefficients `(μ_m - a) / (1 - conj a μ_m)` are eventually
`α`-Hölder with one constant `K`, as is `(μ - a) / (1 - conj a μ)`, and they converge uniformly to
it there. -/
private theorem exists_holderOnWith_tendstoUniformlyOn_moebius {ι : Type*} {l : Filter ι}
    [l.NeBot] {α C : ℝ≥0} (hα0 : 0 < α) {μ : ℂ → ℂ} {μs : ι → ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (ha : ‖μ c‖ < 1) (hμs : ∀ᶠ m in l, HolderOnWith C α (μs m) (ball c ρ))
    (hconv : TendstoUniformlyOn μs μ l (ball c ρ)) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ K : ℝ≥0,
      HolderOnWith K α (fun z ↦ (μ z - μ c) / (1 - conj (μ c) * μ z)) (ball c ρ₂) ∧
      (∀ᶠ m in l,
        HolderOnWith K α (fun z ↦ (μs m z - μ c) / (1 - conj (μ c) * μs m z)) (ball c ρ₂)) ∧
      TendstoUniformlyOn (fun m z ↦ (μs m z - μ c) / (1 - conj (μ c) * μs m z))
        (fun z ↦ (μ z - μ c) / (1 - conj (μ c) * μ z)) l (ball c ρ₂) := by
  set a := μ c
  have hμ : HolderOnWith C α μ (ball c ρ) :=
    HolderOnWith.of_tendsto (fun z hz ↦ hconv.tendsto_at hz) hμs
  -- Near `c`, all the coefficients stay in the disc of radius `R < 1`.
  set R := (1 + ‖a‖) / 2
  have hR : R < 1 := by simp only [R]; linarith
  obtain ⟨ρ₂, hρ₂, hρ₂ρ', hμR, hμsR⟩ := exists_forall_norm_le_of_tendstoUniformlyOn hρ
    ((hμ.continuousOn hα0).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ)))
    (show ‖a‖ < R by simp only [R]; linarith) hconv
  have hρ₂ρ : ball c ρ₂ ⊆ ball c ρ := ball_subset_ball hρ₂ρ'
  -- The Möbius map `q` of the unit disc sending `a` to `0` is Lipschitz with constant `K` on the
  -- disc of radius `R`.
  set q : ℂ → ℂ := fun t ↦ (t - a) / (1 - conj a * t)
  set K : ℝ≥0 := ((1 - R) ^ 2)⁻¹.toNNReal
  have hq : LipschitzOnWith K q (closedBall 0 R) :=
    lipschitzOnWith_unitDiscMoebiusFormula_of_norm_le_one ha.le hR
  have hqcomp (g : ℂ → ℂ) (hg : HolderOnWith C α g (ball c ρ₂))
      (hgR : ∀ z ∈ ball c ρ₂, ‖g z‖ ≤ R) : HolderOnWith (K * C) α (q ∘ g) (ball c ρ₂) := by
    have h := (holderOnWith_one.mpr hq).comp hg fun z hz ↦ mem_closedBall_zero_iff.mpr (hgR z hz)
    simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using h
  refine ⟨ρ₂, hρ₂, hρ₂ρ', K * C, hqcomp μ (hμ.mono hρ₂ρ) hμR, ?_, ?_⟩
  · filter_upwards [hμs, hμsR] with m hm hmR
    exact hqcomp (μs m) (hm.mono hρ₂ρ) hmR
  · refine Metric.tendstoUniformlyOn_iff.mpr fun r hr ↦ ?_
    filter_upwards [hμsR, Metric.tendstoUniformlyOn_iff.mp hconv (r / (K + 1)) (by positivity)]
      with m hmR hmr z hz
    rw [dist_comm]
    refine (hq.dist_le_mul _ (mem_closedBall_zero_iff.mpr (hmR z hz)) _
      (mem_closedBall_zero_iff.mpr (hμR z hz))).trans_lt ?_
    calc (K : ℝ) * dist (μs m z) (μ z) ≤ K * (r / (K + 1)) := by
          rw [dist_comm]
          gcongr
          exact (hmr z (hρ₂ρ hz)).le
      _ < r := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Cutoffs of uniformly converging Hölder functions.** Let `g_m → g` uniformly on `U`, all
`α`-Hölder there with one constant `H` (eventually in `m`), and let `w ↦ c + T w` send `ball 0 3`
into `U`. With `χ` as in `exists_holderSpace_cutoff_comp_affine`, the differences
`w ↦ χ w • (g_m (c + T w) - g (c + T w))` are eventually elements `G_m` of `C^{0,α}`, bounded in
norm, and the `G_m` vanish off `closedBall 0 2` and tend to `0` uniformly. -/
private theorem exists_tendsto_holderSpace_cutoff_sub {ι : Type*} {l : Filter ι} {α : ℝ≥0}
    (hα0 : 0 < α) (hα : α ≤ 1) {χ : ℂ → ℝ} {N : ℝ≥0} (hχ : ContDiff ℝ 1 χ)
    (hχs : tsupport χ ⊆ closedBall 0 2) (hχb : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N)
    {g : ℂ → ℂ} {gs : ι → ℂ → ℂ} {U : Set ℂ} {H : ℝ≥0} (hg : HolderOnWith H α g U)
    (hgs : ∀ᶠ m in l, HolderOnWith H α (gs m) U) (hconv : TendstoUniformlyOn gs g l U) (c : ℂ)
    (T : ℂ →L[ℝ] ℂ) (hT : MapsTo (fun w ↦ c + T w) (ball 0 3) U) :
    ∃ (B : ℝ) (Gs : ι → HolderSpace α ℂ ℂ),
      (∀ᶠ m in l, (∀ w, Gs m w = χ w • (gs m (c + T w) - g (c + T w))) ∧ ‖Gs m‖ ≤ B) ∧
      (∀ m, ∀ w ∉ closedBall (0 : ℂ) 2, Gs m w = 0) ∧
      Tendsto (fun m ↦ (Gs m).toBoundedContinuousFunction) l (𝓝 0) := by
  classical
  have hclose (r : ℝ) (hr : 0 < r) : ∀ᶠ m in l, ∀ z ∈ U, ‖gs m z - g z‖ < r := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv r hr] with m hm z hz
    rw [← dist_eq_norm, dist_comm]
    exact hm z hz
  have hχ0 (w : ℂ) (hw : w ∉ closedBall (0 : ℂ) 2) : χ w = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hw (hχs h)
  set B : ℝ := N * 1 + N * ((H + H) * ‖T‖₊ ^ (α : ℝ) + 6 * 1)
  have hGex : ∀ᶠ m in l, ∃ G : HolderSpace α ℂ ℂ,
      (∀ w, G w = χ w • (gs m (c + T w) - g (c + T w))) ∧ ‖G‖ ≤ B := by
    filter_upwards [hgs, hclose 1 one_pos] with m hm hm1
    obtain ⟨G, hG, hGn⟩ := exists_holderSpace_cutoff_comp_affine hα0 hα hχ hχs hχb (hm.sub hg)
      (D := 1) (fun z hz ↦ by simpa using (hm1 z hz).le) c T hT
    exact ⟨G, fun w ↦ by simp [hG w], by simpa [B] using hGn⟩
  set Gs : ι → HolderSpace α ℂ ℂ := fun m ↦
    if hm : ∃ G : HolderSpace α ℂ ℂ,
      (∀ w, G w = χ w • (gs m (c + T w) - g (c + T w))) ∧ ‖G‖ ≤ B then hm.choose else 0
  have hGs : ∀ᶠ m in l,
      (∀ w, Gs m w = χ w • (gs m (c + T w) - g (c + T w))) ∧ ‖Gs m‖ ≤ B := by
    filter_upwards [hGex] with m hm
    simp only [Gs, hm, ↓reduceDIte]
    exact hm.choose_spec
  refine ⟨B, Gs, hGs, fun m w hw ↦ ?_, Metric.tendsto_nhds.mpr fun r hr ↦ ?_⟩
  · simp only [Gs]
    split_ifs with hm
    · rw [hm.choose_spec.1 w, hχ0 w hw, zero_smul]
    · rfl
  · -- Off `ball 0 3` the cutoff vanishes, and on it `‖G_m‖ ≤ N r'` once `‖g_m - g‖ < r'` on `U`.
    set r' := r / (2 * (N + 1))
    have hr' : 0 < r' := by positivity
    filter_upwards [hGs, hclose r' hr'] with m hm hmr
    rw [dist_zero_right]
    refine lt_of_le_of_lt (BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun w ↦ ?_)
      (show N * r' < r by
        simp only [r']
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [N.coe_nonneg])
    rw [HolderSpace.toBoundedContinuousFunction_apply, hm.1 w]
    by_cases hw : w ∈ ball (0 : ℂ) 3
    · rw [norm_smul]
      have hχw : ‖χ w‖ ≤ N := by simpa [norm_iteratedFDeriv_zero] using hχb 0 (by omega) w
      exact mul_le_mul hχw (hmr _ (hT hw)).le (norm_nonneg _) N.coe_nonneg
    · rw [hχ0 w fun h ↦ hw (closedBall_subset_ball (by norm_num) h), zero_smul, norm_zero]
      positivity

/-- **Into the supported `C^{0,β}` space.** Let `f` and `G_m` be elements of `C^{0,α}` vanishing
off `closedBall 0 2`, with the `G_m` eventually bounded in norm and tending to `0` uniformly, and
let `β < α`. Then `f` and the `f + G_m` are elements `F` and `F_m` of `C^{0,β}` supported in
`closedBall 0 2`, with `‖F‖ ≤ 3 ‖f‖` and `F_m → F`. -/
private theorem exists_supported_tendsto {ι : Type*} {l : Filter ι} {α β : ℝ≥0} (hβα : β < α)
    {f : HolderSpace α ℂ ℂ} {Gs : ι → HolderSpace α ℂ ℂ} {B : ℝ}
    (hf : ∀ w ∉ closedBall (0 : ℂ) 2, f w = 0)
    (hGs0 : ∀ m, ∀ w ∉ closedBall (0 : ℂ) 2, Gs m w = 0) (hGsB : ∀ᶠ m in l, ‖Gs m‖ ≤ B)
    (hGs : Tendsto (fun m ↦ (Gs m).toBoundedContinuousFunction) l (𝓝 0)) :
    ∃ (F : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2))
      (Fs : ι → supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2)),
      ‖F‖ ≤ 3 * ‖f‖ ∧ Tendsto Fs l (𝓝 F) ∧ (∀ w, (F : CkHolderSpace 0 β ℂ ℂ) w = f w) ∧
      ∀ m w, (Fs m : CkHolderSpace 0 β ℂ ℂ) w = f w + Gs m w := by
  set Φ : HolderSpace β ℂ ℂ ≃ₗᵢ[ℝ] CkHolderSpace 0 β ℂ ℂ :=
    (CkHolderSpace.equivHolderSpace (α := β) (E := ℂ) (F := ℂ)).symm
  have hΦw (G : HolderSpace β ℂ ℂ) (w : ℂ) : Φ G w = G w := by
    simp [Φ, CkHolderSpace.coe_equivHolderSpace_symm]
  have hfS : Φ (HolderSpace.inclusionL hβα.le f) ∈
      supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2) :=
    mem_supportedCkHolderSubmodule_iff.mpr fun w hw ↦ by
      rw [hΦw, HolderSpace.inclusionL_apply, hf w hw]
  have hFS (m : ι) : Φ (HolderSpace.inclusionL hβα.le (f + Gs m)) ∈
      supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2) :=
    mem_supportedCkHolderSubmodule_iff.mpr fun w hw ↦ by
      rw [hΦw, HolderSpace.inclusionL_apply, HolderSpace.add_apply, hGs0 m w hw, hf w hw,
        add_zero]
  refine ⟨⟨_, hfS⟩, fun m ↦ ⟨_, hFS m⟩, ?_, ?_, fun w ↦ by simp [hΦw], fun m w ↦ by simp [hΦw]⟩
  · calc ‖(⟨_, hfS⟩ : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2))‖
          = ‖HolderSpace.inclusionL hβα.le f‖ := Φ.norm_map _
      _ ≤ 3 * ‖f‖ := (HolderSpace.inclusionL hβα.le).le_of_opNorm_le
          (HolderSpace.norm_inclusionL_le_three hβα.le) f
  · refine tendsto_subtype_rng.mpr (Φ.continuous.tendsto _ |>.comp
      (HolderSpace.tendsto_inclusionL_of_tendsto_toBoundedContinuousFunction hβα
        (K := ‖f‖ + B) ?_ ?_))
    · filter_upwards [hGsB] with m hm
      exact (norm_add_le _ _).trans (by linarith)
    · simpa [HolderSpace.toBoundedContinuousFunction_add] using
        (tendsto_const_nhds (x := f.toBoundedContinuousFunction)).add hGs

/-- **Rescaled coefficients.** Let `g_m → g` uniformly on `ball c ρ`, all `α`-Hölder there with one
constant (eventually in `m`), with `g c = 0`, and let `M` be real-linear and `β < α`. For every
`δ > 0` there are a scale `ε > 0` and elements `F` and `F_m` of `C^{0,β}` supported in
`closedBall 0 2`, with `‖F‖ < δ` and `F_m → F`, which on the unit disc are the rescalings
`w ↦ g (c + M (ε w))` and, eventually, `w ↦ g_m (c + M (ε w))`. -/
private theorem exists_rescaled_tendsto {ι : Type*} {l : Filter ι} {α β K : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβα : β < α) {g : ℂ → ℂ} {gs : ι → ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : HolderOnWith K α g (ball c ρ)) (hg0 : g c = 0)
    (hgs : ∀ᶠ m in l, HolderOnWith K α (gs m) (ball c ρ))
    (hconv : TendstoUniformlyOn gs g l (ball c ρ)) (M : ℂ →L[ℝ] ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), MapsTo (fun w ↦ c + M (ε • w)) (ball 0 1) (ball c ρ) ∧
      ∃ (F : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2))
        (Fs : ι → supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2)),
        ‖F‖ < δ ∧ Tendsto Fs l (𝓝 F) ∧
        (∀ w ∈ ball (0 : ℂ) 1, (F : CkHolderSpace 0 β ℂ ℂ) w = g (c + M (ε • w))) ∧
        ∀ᶠ m in l, ∀ w ∈ ball (0 : ℂ) 1,
          (Fs m : CkHolderSpace 0 β ℂ ℂ) w = gs m (c + M (ε • w)) := by
  -- Read through `w ↦ c + M w` on a small ball, `g` vanishes at `0`, so its cutoff rescalings by
  -- small `ε` are small in `C^{0,α}`.
  set ρ₃ := ρ / (‖M‖ + 1)
  have hρ₃ : 0 < ρ₃ := div_pos hρ (by positivity)
  have hmaps (T : ℂ →L[ℝ] ℂ) {r : ℝ} (hr : ‖T‖ * r < ρ) :
      MapsTo (fun w ↦ c + T w) (ball (0 : ℂ) r) (ball c ρ) := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (T.le_opNorm w).trans_lt ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le
      (norm_nonneg T)).trans_lt hr)
  have hMρ₃ : ‖M‖ * ρ₃ < ρ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg M]
  have hgM : HolderOnWith (K * ‖M‖₊ ^ (α : ℝ)) α (fun w ↦ g (c + M w)) (ball 0 ρ₃) :=
    hg.comp_lipschitzOnWith (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]; exact M.le_opNorm _)
      (hmaps M hMρ₃)
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχs : tsupport χ = closedBall (0 : ℂ) 2 := χ.tsupport_eq
  have hχ1 (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : χ w = 1 :=
    χ.one_of_mem_closedBall (ball_subset_closedBall hw)
  obtain ⟨N, hN0, hN⟩ := HasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    χ.hasCompactSupport (χ.contDiff (n := 1))
  lift N to ℝ≥0 using hN0
  have hsmall := (eventually_exists_holderSpace_cutoff_rescale hα0 hα1 hρ₃ hgM (by simpa using hg0)
    (χ.contDiff (n := 1)) χ.hasCompactSupport (δ := δ / 3) (by positivity)).and
    (eventually_norm_mul_lt 3 hρ₃)
  obtain ⟨ε, ⟨⟨f, hf, hfw, hfδ⟩, hε3⟩, hε⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ ∧ 0 < ε).exists
  -- With `T = ε M`, the cutoffs of `g_m (c + T w)` differ from `f` by functions `G_m` bounded in
  -- `C^{0,α}` and tending to `0` uniformly.
  set T : ℂ →L[ℝ] ℂ := ε • M
  have hTw (w : ℂ) : T w = M (ε • w) := by simp only [T, smul_apply, map_smul]
  have hT3 : MapsTo (fun w ↦ c + T w) (ball (0 : ℂ) 3) (ball c ρ) := hmaps T (by
    nlinarith [norm_smul_le ε M, mul_le_mul_of_nonneg_left hε3.le (norm_nonneg M)])
  obtain ⟨B, Gs, hGs, hGs0, hGs_tendsto⟩ := exists_tendsto_holderSpace_cutoff_sub (l := l) hα0 hα1
    (χ.contDiff (n := 1)) hχs.le hN hg hgs hconv c T hT3
  -- In `C^{0,β}`, supported in `closedBall 0 2`, the coefficients `f + G_m` tend to `f`.
  have hf0 (w : ℂ) (hw : w ∉ closedBall (0 : ℂ) 2) : f w = 0 :=
    mem_supportedHolderSubmodule_iff.mp hf w (by rwa [hχs])
  obtain ⟨F, Fs, hFn, hFs, hFw, hFsw⟩ := exists_supported_tendsto hβα hf0 hGs0
    (hGs.mono fun _ hm ↦ hm.2) hGs_tendsto
  refine ⟨ε, hε, fun w hw ↦ by simpa [hTw] using hT3 (ball_subset_ball (by norm_num) hw),
    F, Fs, by linarith, hFs, fun w hw ↦ by simp [hFw, hfw, hχ1 w hw], ?_⟩
  filter_upwards [hGs] with m hm w hw
  simp [hFsw, hm.1 w, hfw, hχ1 w hw, hTw]

/-- **Beltrami charts on the unit disc.** For `0 < β < 1` there are `δ₀ ∈ (0, 1/2]`, a constant
`C` and, for each coefficient `F` of `C^{0,β}` supported in `closedBall 0 2` with `‖F‖ < δ₀`, a
chart `Ψ F` with source the unit disc, `C¹` with invertible derivative there, solving the Beltrami
equation `\bar∂ψ = F ∂ψ`, such that the charts and their derivatives depend Lipschitz continuously
on `F` on the unit disc, with constant `C`. -/
private theorem exists_beltramiCharts {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ 1 / 2 ∧ ∃ (C : ℝ≥0)
      (Ψ : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2) →
        OpenPartialHomeomorph ℂ ℂ),
      ∀ F ∈ ball 0 δ₀, (Ψ F).source = ball 0 1 ∧ ContDiff ℝ 1 (Ψ F) ∧
        (∀ w, conjWirtingerDeriv (Ψ F) w 1 =
          (F : CkHolderSpace 0 β ℂ ℂ) w * wirtingerDeriv (Ψ F) w 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, (fderiv ℝ (Ψ F) w).IsInvertible) ∧
        ∀ F' ∈ ball 0 δ₀, ∀ w ∈ ball (0 : ℂ) 1, dist (Ψ F w) (Ψ F' w) ≤ C * ‖F - F'‖ ∧
          dist (fderiv ℝ (Ψ F) w) (fderiv ℝ (Ψ F') w) ≤ C * ‖F - F'‖ := by
  set S := supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2)
  obtain ⟨δ, hδ, C, h, -, hsrc, hdiff⟩ :=
    exists_pos_lipschitzOnWith_ckHolder_beltrami_source 0 hβ0 hβ1 (0 : ℂ) 2
  -- Below `δ₀` the solutions are within `1/2` of the identity in `C¹` on `closedBall 0 2`.
  set δ₀ : ℝ := min δ (1 / (2 * (C + 1)))
  have hδ₀ : 0 < δ₀ := lt_min hδ (by positivity)
  have hCδ₀ : ((C : ℝ) + 1) * δ₀ ≤ 1 / 2 := by
    calc ((C : ℝ) + 1) * δ₀ ≤ (C + 1) * (1 / (2 * (C + 1))) := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  set ψ : S → ℂ → ℂ := fun F z ↦ z + cauchyTransform (⇑(h F : CkHolderSpace 0 β ℂ ℂ)) z
  have hψ (F : S) (hF : F ∈ ball (0 : S) δ₀) : ContDiff ℝ 1 (ψ F) ∧
      (∀ w, conjWirtingerDeriv (ψ F) w 1 =
        (F : CkHolderSpace 0 β ℂ ℂ) w * wirtingerDeriv (ψ F) w 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 2,
        ‖fderiv ℝ (ψ F) w - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) ∧
      ∀ w ∈ closedBall (0 : ℂ) 2, (fderiv ℝ (ψ F) w).IsInvertible := by
    obtain ⟨-, hC1, -, hbel, -, hnear, -, -, hinv⟩ :=
      hsrc F (ball_subset_ball (min_le_left _ _) hF)
    refine ⟨by simpa using hC1, hbel, fun w hw ↦ (hnear w hw).trans ?_, fun w hw ↦ ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hF).le C.coe_nonneg]
    · exact (hinv w hw).elim fun L₁ hL₁ ↦ hL₁.hasFDerivAt.fderiv ▸ ⟨L₁, rfl⟩
  have : Nonempty (OpenPartialHomeomorph ℂ ℂ) := ⟨OpenPartialHomeomorph.refl ℂ⟩
  choose! Ψ hΨ using fun F (hF : F ∈ ball (0 : S) δ₀) ↦
    exists_openPartialHomeomorph_source_eq_ball ((hψ F hF).1.differentiable one_ne_zero)
      (hψ F hF).2.2.1
  have h12 : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
  refine ⟨δ₀, hδ₀, by nlinarith [C.coe_nonneg], C, Ψ, fun F hF ↦ ?_⟩
  rw [(hΨ F hF).1]
  refine ⟨(hΨ F hF).2, (hψ F hF).1, (hψ F hF).2.1, fun w hw ↦ (hψ F hF).2.2.2 w (h12 hw),
    fun F' hF' w hw ↦ ?_⟩
  -- The differences are those of the Cauchy transforms of the sources.
  rw [(hΨ F' hF').1]
  obtain ⟨hΔ, -⟩ := hdiff F (ball_subset_ball (min_le_left _ _) hF) F'
    (ball_subset_ball (min_le_left _ _) hF')
  have hψΔ : (fun x ↦ ψ F x - ψ F' x) = cauchyTransform (⇑(h F : CkHolderSpace 0 β ℂ ℂ)) -
      cauchyTransform (⇑(h F' : CkHolderSpace 0 β ℂ ℂ)) := by
    ext x
    simp [ψ]
  have h0 := hΔ 0 (by norm_num) w (h12 hw)
  have h1 := hΔ 1 le_rfl w (h12 hw)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  rw [← hψΔ] at h0 h1
  rw [dist_eq_norm, dist_eq_norm, ← fderiv_sub ((hψ F hF).1.differentiable one_ne_zero w)
    ((hψ F' hF').1.differentiable one_ne_zero w)]
  exact ⟨h0, h1⟩

/-- **Reading disc charts through the normalization.** Let `Ψ` be a family of Beltrami charts on
the unit disc as in `exists_beltramiCharts`, and let `‖a‖ < 1` and `ε > 0`. The charts
`z ↦ Ψ G (ε⁻¹ (w + a conj w))`, `w = z - c`, have the common source of the points where this lies
in the unit disc, are `C¹` there with invertible derivatives, are isothermal at `z` for every tame
structure whose normalized coefficient `(μ - a) / (1 - conj a μ)` is the value of `G` there, and
depend, with their derivatives, Lipschitz continuously on `G`. -/
private theorem exists_charts_comp_affine {β : ℝ≥0} {δ₀ : ℝ} (hδ₀1 : δ₀ ≤ 1 / 2) {C : ℝ≥0}
    {Ψ : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2) →
      OpenPartialHomeomorph ℂ ℂ}
    (hΨ : ∀ F ∈ ball 0 δ₀, (Ψ F).source = ball 0 1 ∧ ContDiff ℝ 1 (Ψ F) ∧
      (∀ w, conjWirtingerDeriv (Ψ F) w 1 =
        (F : CkHolderSpace 0 β ℂ ℂ) w * wirtingerDeriv (Ψ F) w 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (fderiv ℝ (Ψ F) w).IsInvertible) ∧
      ∀ F' ∈ ball 0 δ₀, ∀ w ∈ ball (0 : ℂ) 1, dist (Ψ F w) (Ψ F' w) ≤ C * ‖F - F'‖ ∧
        dist (fderiv ℝ (Ψ F) w) (fderiv ℝ (Ψ F') w) ≤ C * ‖F - F'‖)
    {a : ℂ} (ha : ‖a‖ < 1) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2) →
      OpenPartialHomeomorph ℂ ℂ) (C' : ℝ), ∀ G ∈ ball 0 δ₀,
      (E G).source = {z | ε⁻¹ • linearMap a (z - c) ∈ ball 0 1} ∧
      ContDiffOn ℝ 1 (E G) (E G).source ∧ (∀ z ∈ (E G).source, (fderiv ℝ (E G) z).IsInvertible) ∧
      (∀ z (Jz : AlmostComplexStructure ℂ) (hJz : stdComplexSymplecticForm.Tames Jz),
        (G : CkHolderSpace 0 β ℂ ℂ) (ε⁻¹ • linearMap a (z - c)) =
          ((coefficientEquiv ⟨Jz, hJz⟩).val - a) /
            (1 - conj a * (coefficientEquiv ⟨Jz, hJz⟩).val) →
        ∀ v, fderiv ℝ (E G) z (Jz v) = I * fderiv ℝ (E G) z v) ∧
      ∀ G' ∈ ball 0 δ₀, ∀ z ∈ (E G).source, dist (E G z) (E G' z) ≤ C' * ‖G - G'‖ ∧
        dist (fderiv ℝ (E G) z) (fderiv ℝ (E G') z) ≤ C' * ‖G - G'‖ := by
  have ha' : Complex.normSq a ≠ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  set L := linearEquiv a ha'
  set T : ℂ →L[ℝ] ℂ := ε⁻¹ • (L : ℂ →L[ℝ] ℂ)
  have hTx (x : ℂ) : T x = ε⁻¹ • linearMap a x := by simp [T, L]
  have hTinv : T.IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2 fun x y hxy ↦
      L.injective (smul_right_injective ℂ (inv_ne_zero hε.ne') (by simpa [T] using hxy))
  let A : ℂ ≃ₜ ℂ := (Homeomorph.subRight c).trans
    (L.toHomeomorph.trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')))
  have hA (z : ℂ) : A z = T (z - c) := by simp [A, T]
  set E := fun G ↦ A.toOpenPartialHomeomorph.trans (Ψ G)
  refine ⟨E, C * ‖T‖ + C, fun G hG ↦ ?_⟩
  have hEcoe (G) : ⇑(E G) = fun z ↦ Ψ G (T (z - c)) := funext fun z ↦ by simp [E, hA]
  have hEsrc (G) (hG : G ∈ ball 0 δ₀) : (E G).source = {z | T (z - c) ∈ ball 0 1} :=
    Set.ext fun z ↦ by simp [E, (hΨ G hG).1, hA]
  have hEfd (G) (hG : G ∈ ball 0 δ₀) (z : ℂ) :
      fderiv ℝ (E G) z = (fderiv ℝ (Ψ G) (T (z - c))).comp T := by
    rw [hEcoe G]
    have hd := ((hΨ G hG).2.1.differentiable one_ne_zero (T (z - c))).hasFDerivAt
    simpa [Function.comp_def] using
      (hd.comp z (T.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c))).fderiv
  refine ⟨by simp only [hEsrc G hG, hTx], ?_, fun z hz ↦ ?_, fun z Jz hJz hGz v ↦ ?_,
    fun G' hG' z hz ↦ ?_⟩
  · rw [hEcoe G]
    exact ((hΨ G hG).2.1.comp (T.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
  · rw [hEfd G hG z]
    rw [hEsrc G hG] at hz
    exact ((hΨ G hG).2.2.2.1 _ hz).comp hTinv
  · -- The Beltrami equation of `Ψ G` at `T (z - c)` makes its derivative isothermal for `Jz`.
    rw [← hTx] at hGz
    have hq : ‖((coefficientEquiv ⟨Jz, hJz⟩).val - a) /
        (1 - conj a * (coefficientEquiv ⟨Jz, hJz⟩).val)‖ < 1 := by
      rw [← hGz]
      exact ((CkHolderSpace.norm_apply_le _ _).trans_lt (mem_ball_zero_iff.mp hG)).trans_le
        (hδ₀1.trans (by norm_num))
    rw [hEfd G hG z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hTx (Jz v),
      hTx v]
    exact fderiv_smul_linearMap_apply_eq_I_mul hJz ha hq
      (by rw [← hGz]; exact (hΨ G hG).2.2.1 _) ε⁻¹ v
  · rw [hEsrc G hG] at hz
    obtain ⟨h0, h1⟩ := (hΨ G hG).2.2.2.2 G' hG' _ hz
    rw [dist_eq_norm] at h1
    have hCT : (C : ℝ) * ‖G - G'‖ ≤ (C * ‖T‖ + C) * ‖G - G'‖ := by
      nlinarith [mul_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg T)) (norm_nonneg (G - G'))]
    refine ⟨by simpa [hEcoe G, hEcoe G'] using h0.trans hCT, ?_⟩
    rw [hEfd G hG, hEfd G' hG', dist_eq_norm, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg T),
      mul_nonneg C.coe_nonneg (norm_nonneg (G - G'))]

/-- **Isothermal charts for converging structures.** Let `0 < α ≤ 1`, and let `J_m` and `J` be
fields of almost complex structures on the plane, tame on `ball c ρ`, with scalar Beltrami
coefficients `μ_m` and `μ` there. Suppose that eventually the `μ_m` are `α`-Hölder on `ball c ρ`
with one constant `C`, and that they converge to `μ` uniformly on `ball c ρ`. Then there are an
open neighbourhood `V ⊆ ball c ρ` of `c`, an isothermal chart `e` for `J` with source `V`, and
charts `e_m` which for all large `m` are isothermal for `J_m` with the same source `V`, such that
`e_m → e` and `de_m → de` uniformly on `V`. The charts are `C¹` on `V` with invertible
derivatives, and isothermal means `de_z (J z v) = i · de_z v`. -/
theorem exists_isothermal_charts_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {α C : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) {J : ℂ → AlmostComplexStructure ℂ}
    {Js : ι → ℂ → AlmostComplexStructure ℂ} {μ : ℂ → ℂ} {μs : ι → ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hJ : ∀ z ∈ ball c ρ, stdComplexSymplecticForm.Tames (J z))
    (hμJ : ∀ z (hz : z ∈ ball c ρ), μ z = (coefficientEquiv ⟨J z, hJ z hz⟩).val)
    (hJs : ∀ᶠ m in l, ∀ z ∈ ball c ρ, ∃ hz : stdComplexSymplecticForm.Tames (Js m z),
      μs m z = (coefficientEquiv ⟨Js m z, hz⟩).val)
    (hμs : ∀ᶠ m in l, HolderOnWith C α (μs m) (ball c ρ))
    (hconv : TendstoUniformlyOn μs μ l (ball c ρ)) :
    ∃ V : Set ℂ, IsOpen V ∧ c ∈ V ∧ V ⊆ ball c ρ ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : ι → OpenPartialHomeomorph ℂ ℂ),
        e.source = V ∧ ContDiffOn ℝ 1 e V ∧ (∀ z ∈ V, (fderiv ℝ e z).IsInvertible) ∧
        (∀ z ∈ V, ∀ v, fderiv ℝ e z (J z v) = I * fderiv ℝ e z v) ∧
        (∀ᶠ m in l, (es m).source = V ∧ ContDiffOn ℝ 1 (es m) V ∧
          (∀ z ∈ V, (fderiv ℝ (es m) z).IsInvertible) ∧
          ∀ z ∈ V, ∀ v, fderiv ℝ (es m) z (Js m z v) = I * fderiv ℝ (es m) z v) ∧
        TendstoUniformlyOn (fun m ↦ ⇑(es m)) e l V ∧
        TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m)) (fderiv ℝ e) l V := by
  /- Normalize the coefficients by `z ↦ z + a conj z`, `a = μ c`, rescale them by one `ε` into
  coefficients `F_m → F` small in `C^{0,β}`, `β = α / 2`, and read the Beltrami charts of `F_m` and
  `F` on the unit disc through `z ↦ ε⁻¹ ((z - c) + a conj (z - c))`. -/
  have hβα : α / 2 < α := NNReal.half_lt_self hα0.ne'
  have hc : c ∈ ball c ρ := mem_ball_self hρ
  set a := μ c
  have ha : ‖a‖ < 1 := by simpa [a, hμJ c hc] using (coefficientEquiv ⟨J c, hJ c hc⟩).property
  have ha' : Complex.normSq a ≠ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  obtain ⟨ρ₂, hρ₂, hρ₂ρ, K, hν, hνs, hνconv⟩ :=
    exists_holderOnWith_tendstoUniformlyOn_moebius hα0 hρ ha hμs hconv
  obtain ⟨δ₀, hδ₀, hδ₀1, Cs, Ψ, hΨ⟩ :=
    exists_beltramiCharts (div_pos hα0 two_pos) (hβα.trans_le hα1)
  obtain ⟨ε, hε, hmaps, F, Fs, hFn, hFs, hFw, hFsw⟩ := exists_rescaled_tendsto hα0 hα1 hβα
    hρ₂ hν (by simp) hνs hνconv ((linearEquiv a ha').symm : ℂ →L[ℝ] ℂ) hδ₀
  obtain ⟨E, C', hE⟩ := exists_charts_comp_affine hδ₀1 hΨ ha c hε
  have hFδ : F ∈ ball 0 δ₀ := mem_ball_zero_iff.mpr hFn
  have hFsδ : ∀ᶠ m in l, Fs m ∈ ball 0 δ₀ := hFs.eventually (isOpen_ball.mem_nhds hFδ)
  set V : Set ℂ := {z | ε⁻¹ • linearMap a (z - c) ∈ ball 0 1}
  -- The point of the chart domain read at `w = ε⁻¹ ((z - c) + a conj (z - c))` is `z` again.
  have hAc (z : ℂ) : c + ((linearEquiv a ha').symm : ℂ →L[ℝ] ℂ)
      (ε • ε⁻¹ • linearMap a (z - c)) = z := by
    have hL : linearMap a (z - c) = linearEquiv a ha' (z - c) := by simp
    rw [smul_inv_smul₀ hε.ne', ContinuousLinearEquiv.coe_coe, hL,
      ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hVρ : V ⊆ ball c ρ₂ := fun z hz ↦ by simpa only [hAc] using hmaps hz
  have hu : Tendsto (fun m ↦ C' * dist (Fs m) F) l (𝓝 0) := by
    simpa using (hFs.dist (tendsto_const_nhds (x := F))).const_mul C'
  refine ⟨V, (hE F hFδ).1 ▸ (E F).open_source, by simp [V], hVρ.trans (ball_subset_ball hρ₂ρ),
    E F, fun m ↦ E (Fs m), (hE F hFδ).1, (hE F hFδ).1 ▸ (hE F hFδ).2.1,
    (hE F hFδ).1 ▸ (hE F hFδ).2.2.1, fun z _ v ↦ ?_, ?_, ?_, ?_⟩
  · -- The chart of `J`.
    have hzρ := ball_subset_ball hρ₂ρ (hVρ ‹z ∈ V›)
    refine (hE F hFδ).2.2.2.1 z (J z) (hJ z hzρ) ?_ v
    rw [hFw _ ‹z ∈ V›, hAc, hμJ z hzρ]
  · -- The charts of the `J_m`.
    filter_upwards [hFsδ, hFsw, hJs] with m hmδ hmw hmJ
    obtain ⟨hsrc, hC1, hinv, hiso, -⟩ := hE (Fs m) hmδ
    refine ⟨hsrc, hsrc ▸ hC1, hsrc ▸ hinv, fun z hz v ↦ ?_⟩
    obtain ⟨hJz, hμz⟩ := hmJ z (ball_subset_ball hρ₂ρ (hVρ hz))
    refine hiso z (Js m z) hJz ?_ v
    rw [hmw _ hz, hAc, hμz]
  · -- Uniform convergence of the charts and of their derivatives.
    refine (tendstoUniformlyOn_const (E F : ℂ → ℂ) l V).congr_dist_le hu
      (hFsδ.mono fun m hmδ z hz ↦ ?_)
    simpa [dist_eq_norm, norm_sub_rev] using
      ((hE F hFδ).2.2.2.2 (Fs m) hmδ z ((hE F hFδ).1 ▸ hz)).1
  · refine (tendstoUniformlyOn_const (fderiv ℝ (E F)) l V).congr_dist_le hu
      (hFsδ.mono fun m hmδ z hz ↦ ?_)
    simpa [dist_eq_norm, norm_sub_rev] using
      ((hE F hFδ).2.2.2.2 (Fs m) hmδ z ((hE F hFδ).1 ▸ hz)).2

end TauCeti.Beltrami
