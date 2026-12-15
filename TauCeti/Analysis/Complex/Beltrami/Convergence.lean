/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Isothermal
import all TauCeti.Analysis.Complex.Beltrami.Isothermal
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.Beltrami.HigherHolder
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Holder.LowOrder
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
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

/-- **A chart on the unit disc.** A differentiable map `ψ` of the plane whose derivative stays
within `1/2` of the identity on `closedBall 0 2` restricts to an open partial homeomorphism with
source exactly the unit disc. -/
private theorem exists_openPartialHomeomorph_source_eq_ball {ψ : ℂ → ℂ}
    (hψ : Differentiable ℝ ψ)
    (hψ' : ∀ z ∈ closedBall (0 : ℂ) 2, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ⇑e = ψ ∧ e.source = ball 0 1 := by
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
  have hA : ApproximatesLinearOn ψ ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ))
      (ball 0 1) (1 / 2) :=
    (convex_ball (0 : ℂ) 1).approximatesLinearOn_of_nnnorm_fderiv_sub_le (fun z _ ↦ hψ z)
      fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, ContinuousLinearEquiv.coe_refl]
        simpa using hψ' z (hsub hz)
  have hc : Subsingleton ℂ ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id, inv_one]
    norm_num
  exact ⟨hA.toOpenPartialHomeomorph ψ (ball 0 1) hc isOpen_ball, rfl, rfl⟩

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
  obtain ⟨ρ₂, hρ₂, hρ₂ρ', hμR, hμsR⟩ :=
    ((hμ.continuousOn hα0).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
      ).exists_ball_eventually_forall_norm_le_of_tendstoUniformlyOn
      (show ‖a‖ < R by simp only [R]; linarith) hρ hconv
  have hρ₂ρ : ball c ρ₂ ⊆ ball c ρ := ball_subset_ball hρ₂ρ'
  -- The Möbius map of the unit disc sending `a` to `0` is Lipschitz with constant `K` on the
  -- disc of radius `R`.
  set K : ℝ≥0 := ((1 - R) ^ 2)⁻¹.toNNReal
  have hq : LipschitzOnWith K (fun t ↦ (t - a) / (1 - conj a * t)) (closedBall 0 R) :=
    lipschitzOnWith_unitDiscMoebiusFormula_of_norm_le_one ha.le hR
  refine ⟨ρ₂, hρ₂, hρ₂ρ', K * C,
    holderOnWith_unitDiscMoebiusFormula_comp (hμ.mono hρ₂ρ) hR ha.le hμR, ?_, ?_⟩
  · filter_upwards [hμs, hμsR] with m hm hmR
    exact holderOnWith_unitDiscMoebiusFormula_comp (hm.mono hρ₂ρ) hR ha.le hmR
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

/-- **The cutoff of a small Hölder function.** Let `h` be `α`-Hölder with constant `H` on `U` and
bounded by `1` there, and let `w ↦ c + T w` send `ball 0 3` into `U`. Cut off by a `C¹` function
`χ` supported in `closedBall 0 2`, with `χ` and its derivative bounded by `N`, the map
`w ↦ χ w • h (c + T w)` is an element of `C^{0,α}` of norm at most `N (H ‖T‖^α + 7)`. -/
private theorem exists_holderSpace_cutoff_comp_add {α : ℝ≥0} (hα0 : 0 < α) (hα : α ≤ 1)
    {χ : ℂ → ℝ} {N : ℝ≥0} (hχ : ContDiff ℝ 1 χ) (hχs : tsupport χ ⊆ closedBall 0 2)
    (hχb : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ N) {h : ℂ → ℂ} {U : Set ℂ} {H : ℝ≥0}
    (hh : HolderOnWith H α h U) (hh1 : ∀ z ∈ U, ‖h z‖ ≤ 1) (c : ℂ) (T : ℂ →L[ℝ] ℂ)
    (hT : MapsTo (fun w ↦ c + T w) (ball 0 3) U) :
    ∃ G : HolderSpace α ℂ ℂ, (∀ w, G w = χ w • h (c + T w)) ∧
      ‖G‖ ≤ N * (H * ‖T‖₊ ^ (α : ℝ) + 7) := by
  have hf := hh.comp_lipschitzOnWith
    ((isometry_add_left c).lipschitzWith.comp T.lipschitzWith).lipschitzOnWith hT
  have hfc : ContDiffOn ℝ 0 (h ∘ fun w ↦ c + T w) (ball (0 : ℂ) 3) :=
    contDiffOn_zero.mpr (hf.continuousOn hα0)
  have hfH := holderOnWith_iteratedFDeriv_zero_iff.mpr hf
  have hfb : ∀ i ≤ 0, ∀ w ∈ ball (0 : ℂ) 3,
      ‖iteratedFDeriv ℝ i (h ∘ fun w ↦ c + T w) w‖ ≤ ((1 : ℝ≥0) : ℝ) := fun i hi w hw ↦ by
    obtain rfl : i = 0 := by omega
    simpa [norm_iteratedFDeriv_zero] using hh1 _ (hT hw)
  have hχ' : ContDiff ℝ ((0 : ℕ) + 1) χ := by simpa using hχ
  have hχs3 : tsupport χ ⊆ ball (0 : ℂ) 3 := hχs.trans (closedBall_subset_ball (by norm_num))
  refine ⟨CkHolderSpace.equivHolderSpace (CkHolderSpace.cutoff hfc hχ' isOpen_ball
    (convex_ball 0 3) hχs3 hα hfb hχb hfH), fun w ↦ ?_, ?_⟩
  · rw [CkHolderSpace.equivHolderSpace_apply]
    exact CkHolderSpace.cutoff_apply hfc hχ' isOpen_ball (convex_ball 0 3) hχs3 hα hfb hχb hfH w
  · rw [LinearIsometryEquiv.norm_map]
    refine (CkHolderSpace.norm_cutoff_le hfc hχ' isOpen_ball (convex_ball 0 3) hχs3 hα hfb hχb
      hfH).trans_eq ?_
    simp

/-- **Cutoffs of uniformly converging Hölder functions.** Let `g_m → g` uniformly on `U`, all
`α`-Hölder there with one constant `H` (eventually in `m`), and let `w ↦ c + T w` send `ball 0 3`
into `U`. Cut off by a `C¹` function `χ` supported in `closedBall 0 2`, with `χ` and its derivative
bounded by `N`, the differences `w ↦ χ w • (g_m (c + T w) - g (c + T w))` are eventually elements
`G_m` of `C^{0,α}`, bounded in norm, and the `G_m` vanish off `closedBall 0 2` and tend to `0`
uniformly. -/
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
  -- The differences are cutoffs of maps bounded by `1` and Hölder on `ball 0 3`.
  set B : ℝ := N * ((H + H) * ‖T‖₊ ^ (α : ℝ) + 7)
  have hGex : ∀ᶠ m in l, ∃ G : HolderSpace α ℂ ℂ,
      (∀ w, G w = χ w • (gs m (c + T w) - g (c + T w))) ∧ ‖G‖ ≤ B := by
    filter_upwards [hgs, hclose 1 one_pos] with m hm hm1
    exact exists_holderSpace_cutoff_comp_add hα0 hα hχ hχs hχb (hm.sub hg)
      (fun z hz ↦ (hm1 z hz).le) c T hT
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
  obtain ⟨ρ₃, hρ₃, hρ₃ρ⟩ := Metric.mem_nhds_iff.mp
    ((continuous_const.add M.continuous).continuousAt.preimage_mem_nhds (x := (0 : ℂ))
      (by simpa using ball_mem_nhds c hρ))
  have hmaps : MapsTo (fun x ↦ c + M x) (ball (0 : ℂ) ρ₃) (ball c ρ) := fun x hx ↦ hρ₃ρ hx
  have hgM : HolderOnWith (K * ‖M‖₊ ^ (α : ℝ)) α (fun w ↦ g (c + M w)) (ball 0 ρ₃) := by
    have h := hg.comp_lipschitzOnWith
      ((isometry_add_left c).lipschitzWith.comp M.lipschitzWith).lipschitzOnWith hmaps
    rwa [one_mul] at h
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
  have hT3 : MapsTo (fun w ↦ c + T w) (ball (0 : ℂ) 3) (ball c ρ) := fun w hw ↦ by
    simpa only [hTw] using hmaps (smul_mem_ball_zero_of_norm_mul_lt hε3 hw)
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

/-- **Beltrami charts on the unit disc.** For `0 < β < 1` there are `δ₀ > 0`, a constant
`C` and, for each coefficient `F` of `C^{0,β}` supported in `closedBall 0 2` with `‖F‖ < δ₀`, a
chart `Ψ F` with source the unit disc, `C¹` with invertible derivative there, solving the Beltrami
equation `\bar∂ψ = F ∂ψ`, such that the charts and their derivatives depend Lipschitz continuously
on `F` on the unit disc, with constant `C`. -/
private theorem exists_beltramiCharts {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ δ₀ > (0 : ℝ), ∃ (C : ℝ≥0)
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
    calc ((C : ℝ) + 1) * δ₀ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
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
  choose! Ψ hΨ using fun F (hF : F ∈ ball (0 : S) δ₀) ↦ by
    obtain ⟨hC1, -, hnear, -⟩ := hψ F hF
    exact exists_openPartialHomeomorph_source_eq_ball (hC1.differentiable one_ne_zero) hnear
  have h12 : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
  refine ⟨δ₀, hδ₀, C, Ψ, fun F hF ↦ ?_⟩
  obtain ⟨hC1, hbel, -, hinv⟩ := hψ F hF
  obtain ⟨hΨF, hΨFs⟩ := hΨ F hF
  rw [hΨF]
  refine ⟨hΨFs, hC1, hbel, fun w hw ↦ hinv w (h12 hw), fun F' hF' w hw ↦ ?_⟩
  -- The differences are those of the Cauchy transforms of the sources.
  obtain ⟨hC1', -⟩ := hψ F' hF'
  rw [(hΨ F' hF').1]
  obtain ⟨hΔ, -⟩ := hdiff F (ball_subset_ball (min_le_left _ _) hF) F'
    (ball_subset_ball (min_le_left _ _) hF')
  have hψΔ : (fun x ↦ ψ F x - ψ F' x) = cauchyTransform (⇑(h F : CkHolderSpace 0 β ℂ ℂ)) -
      cauchyTransform (⇑(h F' : CkHolderSpace 0 β ℂ ℂ)) := by
    ext x
    simp [ψ]
  have h0 := hΔ 0 (by norm_num) w (h12 hw)
  have h1 := hΔ 1 le_rfl w (h12 hw)
  rw [norm_iteratedFDeriv_zero, ← hψΔ] at h0
  rw [norm_iteratedFDeriv_one, ← hψΔ] at h1
  rw [dist_eq_norm, dist_eq_norm, ← fderiv_sub (hC1.differentiable one_ne_zero w)
    (hC1'.differentiable one_ne_zero w)]
  exact ⟨h0, h1⟩

/-- **Reading disc charts through the normalization.** Let `Ψ` be a family of Beltrami charts on
the unit disc as in `exists_beltramiCharts`, and let `‖a‖ < 1` and `ε > 0`. The charts
`z ↦ Ψ G (ε⁻¹ (w + a conj w))`, `w = z - c`, have the common source of the points where this lies
in the unit disc, are `C¹` there with invertible derivatives, are isothermal at each `z` of the
source for every tame structure whose normalized coefficient `(μ - a) / (1 - conj a μ)` is the
value of `G` there, and depend, with their derivatives, Lipschitz continuously on `G`. -/
private theorem exists_charts_comp_affine {β : ℝ≥0} {δ₀ : ℝ} {C : ℝ≥0}
    {Ψ : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2) →
      OpenPartialHomeomorph ℂ ℂ}
    (hΨ : ∀ F ∈ ball 0 δ₀, (Ψ F).source = ball 0 1 ∧ ContDiff ℝ 1 (Ψ F) ∧
      (∀ w, conjWirtingerDeriv (Ψ F) w 1 =
        (F : CkHolderSpace 0 β ℂ ℂ) w * wirtingerDeriv (Ψ F) w 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (fderiv ℝ (Ψ F) w).IsInvertible) ∧
      ∀ F' ∈ ball 0 δ₀, ∀ w ∈ ball (0 : ℂ) 1, dist (Ψ F w) (Ψ F' w) ≤ C * ‖F - F'‖ ∧
        dist (fderiv ℝ (Ψ F) w) (fderiv ℝ (Ψ F') w) ≤ C * ‖F - F'‖)
    {a : ℂ} (ha : ‖a‖ < 1) (ha' : Complex.normSq a ≠ 1) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β (closedBall (0 : ℂ) 2) →
      OpenPartialHomeomorph ℂ ℂ) (C' : ℝ), ∀ G ∈ ball 0 δ₀,
      (E G).source = {z | ε⁻¹ • linearMap a (z - c) ∈ ball 0 1} ∧
      ContDiffOn ℝ 1 (E G) (E G).source ∧ (∀ z ∈ (E G).source, (fderiv ℝ (E G) z).IsInvertible) ∧
      (∀ z ∈ (E G).source, ∀ (Jz : AlmostComplexStructure ℂ)
        (hJz : stdComplexSymplecticForm.Tames Jz),
        (G : CkHolderSpace 0 β ℂ ℂ) (ε⁻¹ • linearMap a (z - c)) =
          ((coefficientEquiv ⟨Jz, hJz⟩).val - a) /
            (1 - conj a * (coefficientEquiv ⟨Jz, hJz⟩).val) →
        ∀ v, fderiv ℝ (E G) z (Jz v) = I * fderiv ℝ (E G) z v) ∧
      ∀ G' ∈ ball 0 δ₀, ∀ z ∈ (E G).source, dist (E G z) (E G' z) ≤ C' * ‖G - G'‖ ∧
        dist (fderiv ℝ (E G) z) (fderiv ℝ (E G') z) ≤ C' * ‖G - G'‖ := by
  set L := linearEquiv a ha'
  set T : ℂ →L[ℝ] ℂ := ε⁻¹ • (L : ℂ →L[ℝ] ℂ)
  have hL (x : ℂ) : L x = linearMap a x := by simp [L]
  -- Each chart is `Ψ G` read through `z ↦ ε⁻¹ L (z - c)`.
  have : Nonempty (OpenPartialHomeomorph ℂ ℂ) := ⟨OpenPartialHomeomorph.refl ℂ⟩
  choose! E hE using fun G (hG : G ∈ ball (0 : supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 β
      (closedBall (0 : ℂ) 2)) δ₀) ↦ by
    obtain ⟨-, hC1, -, hinv, -⟩ := hΨ G hG
    exact exists_openPartialHomeomorph_comp_affine rfl isOpen_ball hC1.contDiffOn one_ne_zero hinv
      L hε.ne' c
  have hEsrc (G) (hG : G ∈ ball 0 δ₀) :
      (E G).source = {z | ε⁻¹ • linearMap a (z - c) ∈ ball 0 1} := by
    obtain ⟨-, hEs, -⟩ := hE G hG
    ext z
    simp [hEs, (hΨ G hG).1, hL]
  refine ⟨E, C * ‖T‖ + C, fun G hG ↦ ?_⟩
  obtain ⟨-, -, hbel, -, hlip⟩ := hΨ G hG
  obtain ⟨hEcoe, hEs, hEC1, hEinv, hdE⟩ := hE G hG
  refine ⟨hEsrc G hG, hEC1, hEinv, fun z hz Jz hJz hGz v ↦ ?_, fun G' hG' z hz ↦ ?_⟩
  · -- The Beltrami equation of `Ψ G` at `ε⁻¹ L (z - c)` makes its derivative isothermal for `Jz`.
    rw [hdE z hz]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearEquiv.coe_coe, hL] at hGz ⊢
    refine apply_smul_linearMap_eq_I_mul hJz ha (fun J' hJ' hJ'q ↦ ?_) ε⁻¹ v
    rw [isComplexLinear_iff_conjWirtingerDeriv_eq J' hJ', hJ'q, ← hGz]
    exact hbel _
  · obtain ⟨hEcoe', -, -, -, hdE'⟩ := hE G' hG'
    have hz' : z ∈ (E G').source := by rwa [hEsrc G' hG', ← hEsrc G hG]
    obtain ⟨h0, h1⟩ := hlip G' hG' _ ((hEs z).mp hz).2
    rw [dist_eq_norm] at h1
    have hCT : (C : ℝ) * ‖G - G'‖ ≤ (C * ‖T‖ + C) * ‖G - G'‖ := by
      nlinarith [mul_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg T)) (norm_nonneg (G - G'))]
    refine ⟨by simpa [hEcoe, hEcoe'] using h0.trans hCT, ?_⟩
    rw [hdE z hz, hdE' z hz', dist_eq_norm, ← ContinuousLinearMap.sub_comp]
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
  obtain ⟨δ₀, hδ₀, Cs, Ψ, hΨ⟩ :=
    exists_beltramiCharts (div_pos hα0 two_pos) (hβα.trans_le hα1)
  obtain ⟨ε, hε, hmaps, F, Fs, hFn, hFs, hFw, hFsw⟩ := exists_rescaled_tendsto hα0 hα1 hβα
    hρ₂ hν (by simp) hνs hνconv ((linearEquiv a ha').symm : ℂ →L[ℝ] ℂ) hδ₀
  obtain ⟨E, C', hE⟩ := exists_charts_comp_affine hΨ ha ha' c hε
  have hFδ : F ∈ ball 0 δ₀ := mem_ball_zero_iff.mpr hFn
  obtain ⟨hEsrc, hEC1, hEinv, hEiso, hElip⟩ := hE F hFδ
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
  refine ⟨V, hEsrc ▸ (E F).open_source, by simp [V], hVρ.trans (ball_subset_ball hρ₂ρ),
    E F, fun m ↦ E (Fs m), hEsrc, hEsrc ▸ hEC1, hEsrc ▸ hEinv, fun z hz v ↦ ?_, ?_, ?_, ?_⟩
  · -- The chart of `J`.
    have hzρ := ball_subset_ball hρ₂ρ (hVρ hz)
    refine hEiso z (by rwa [hEsrc]) (J z) (hJ z hzρ) ?_ v
    rw [hFw _ hz, hAc, hμJ z hzρ]
  · -- The charts of the `J_m`.
    filter_upwards [hFsδ, hFsw, hJs] with m hmδ hmw hmJ
    obtain ⟨hsrc, hC1, hinv, hiso, -⟩ := hE (Fs m) hmδ
    refine ⟨hsrc, hsrc ▸ hC1, hsrc ▸ hinv, fun z hz v ↦ ?_⟩
    obtain ⟨hJz, hμz⟩ := hmJ z (ball_subset_ball hρ₂ρ (hVρ hz))
    refine hiso z (by rwa [hsrc]) (Js m z) hJz ?_ v
    rw [hmw _ hz, hAc, hμz]
  · -- Uniform convergence of the charts and of their derivatives.
    refine (tendstoUniformlyOn_const (E F : ℂ → ℂ) l V).congr_dist_le hu
      (hFsδ.mono fun m hmδ z hz ↦ ?_)
    simpa [dist_eq_norm, norm_sub_rev] using (hElip (Fs m) hmδ z (by rwa [hEsrc])).1
  · refine (tendstoUniformlyOn_const (fderiv ℝ (E F)) l V).congr_dist_le hu
      (hFsδ.mono fun m hmδ z hz ↦ ?_)
    simpa [dist_eq_norm, norm_sub_rev] using (hElip (Fs m) hmδ z (by rwa [hEsrc])).2

end TauCeti.Beltrami
