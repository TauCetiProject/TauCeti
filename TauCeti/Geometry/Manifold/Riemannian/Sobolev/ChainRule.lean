/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Abs
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.ContMDiffOne
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Composition with `C¹` functions in the Sobolev space `H¹`

Let `M` be a closed manifold with a smooth Riemannian metric and Sobolev space `H¹(M)`
(`TauCeti.Manifold.SobolevH1`), with Dirichlet form `D`
(`TauCeti.Manifold.SobolevH1.dirichletForm`).
For a smooth function `u`, the classical chain rule `∇(F ∘ u) = F'(u) ∇u` gives

`∫ ‖∇(F ∘ u)‖² dV = ∫ F'(u)² ‖∇u‖² dV` and `∫ ⟪∇u, ∇(G ∘ u)⟫ dV = ∫ G'(u) ‖∇u‖² dV`,

so `F'² ≤ G'` implies `D(F ∘ u, F ∘ u) ≤ D(u, G ∘ u)`. This file extends that inequality to every
`w ∈ H¹(M)`, for `C¹` functions `F` and `G` whose derivatives are bounded
(`TauCeti.Manifold.SobolevH1.exists_toLp_ae_eq_comp_and_dirichletForm_le`): the compositions
`F ∘ w` and `G ∘ w` are values of elements of `H¹(M)`, and the inequality holds for them.

This is the form of the chain rule used to test a weak equation `D(w, v) = ∫ V w v dV` against
truncated powers `v = G ∘ w` of the solution itself, as in the integrability improvement of
Brezis and Kato: the left side then controls the Dirichlet energy of `F ∘ w`, to which the Sobolev
inequality applies.

## The argument

Approximate `w` by smooth functions `uₖ` in `H¹(M)`. The `C¹` functions `F ∘ uₖ` and `G ∘ uₖ` are
values of elements `fₖ` and `gₖ` of `H¹(M)` whose energies are at most their classical energies
(`TauCeti.Manifold.SobolevH1.exists_toLp_ae_eq_and_dirichletForm_le_of_contMDiffOne`), and Green's
identity computes `D(uₖ, gₖ)` classically. Hence `D(fₖ, fₖ) ≤ D(uₖ, gₖ)`, and `gₖ` is bounded in
`H¹(M)`. Since `F` and `G` are Lipschitz, the values of `fₖ` and `gₖ` converge in `L²(M)` to
`F ∘ w` and `G ∘ w`. A bounded sequence in `H¹(M)` whose values converge in `L²(M)` converges
weakly in `H¹(M)` (`TauCeti.Manifold.SobolevH1.tendsto_inner_of_tendsto_toLp`), so
`D(uₖ, gₖ) → D(w, g)` for the limit `g`: the product of a strongly and a weakly convergent
sequence converges (`TauCeti.Manifold.SobolevH1.tendsto_dirichletForm_of_tendsto_toLp`). Lower
semicontinuity of the Dirichlet energy under `L²` convergence
(`TauCeti.Manifold.SobolevH1.exists_toLp_eq_and_dirichletForm_le_of_tendsto`) concludes.

## Main results

* `TauCeti.Manifold.SobolevH1.tendsto_inner_of_tendsto_toLp`: a bounded sequence in `H¹(M)` whose
  values converge in `L²(M)` converges weakly to the element with the limiting value.
* `TauCeti.Manifold.SobolevH1.tendsto_dirichletForm_of_tendsto_toLp`: the Dirichlet form of a
  convergent and such a weakly convergent sequence converges.
* `TauCeti.Manifold.SobolevH1.exists_toLp_ae_eq_comp_and_dirichletForm_le`: the chain rule
  inequality `D(F ∘ w, F ∘ w) ≤ D(w, G ∘ w)` on `H¹(M)` when `F'² ≤ G'` and `G'` is bounded above.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Lemma 7.5.
* H. Brezis and T. Kato, *Remarks on the Schrödinger operator with singular complex potentials*,
  J. Math. Pures Appl. 58 (1979), 137–151.
-/

public section

open Bornology Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "ν" => riemannianVolume I M

/-! ### Weak convergence from convergence of the values -/

/-- **Weak convergence in `H¹(M)` from convergence in `L²(M)`.** If `gₖ` is bounded in `H¹(M)`
and the values of `gₖ` converge in `L²(M)` to the value of `g`, then `gₖ` converges weakly to `g`
in `H¹(M)`: `⟪w, gₖ⟫ → ⟪w, g⟫` for every `w ∈ H¹(M)`. -/
theorem tendsto_inner_of_tendsto_toLp {g : ℕ → SobolevH1 I M} {g₀ : SobolevH1 I M}
    (hb : IsBounded (range g)) (hg : Tendsto (fun k ↦ toLp (g k)) atTop (𝓝 (toLp g₀)))
    (w : SobolevH1 I M) : Tendsto (fun k ↦ ⟪w, g k⟫_ℝ) atTop (𝓝 ⟪w, g₀⟫_ℝ) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (mem_range_self 0))
  -- Against a smooth function `φ`, the `H¹` pairing is the `L²` pairing of the values with
  -- `φ - Δφ`, which is continuous in the value.
  have hsmooth (φ : C^∞⟮I, M; ℝ⟯) :
      Tendsto (fun k ↦ ⟪ofSmooth φ, g k⟫_ℝ) atTop (𝓝 ⟪ofSmooth φ, g₀⟫_ℝ) := by
    have h (v : SobolevH1 I M) : ⟪ofSmooth φ, v⟫_ℝ =
        ⟪toLp v, toLp (ofSmooth (φ - smoothLaplaceBeltrami I M φ))⟫_ℝ := by
      rw [real_inner_comm, inner_ofSmooth_right, inner_toLp_ofSmooth_right]
      simp
    simp_rw [h]
    exact hg.inner tendsto_const_nhds
  -- Approximate `w` by a smooth function, uniformly against the bounded sequence.
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := B + ‖g₀‖ + 1
  have hC : 0 < C := by have := norm_nonneg g₀; linarith
  obtain ⟨φ, hφ⟩ := denseRange_ofSmooth.exists_dist_lt w (div_pos hε (mul_pos two_pos hC))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hsmooth φ) (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsplit : ⟪w, g k⟫_ℝ - ⟪w, g₀⟫_ℝ = ⟪w - ofSmooth φ, g k - g₀⟫_ℝ +
      (⟪ofSmooth φ, g k⟫_ℝ - ⟪ofSmooth φ, g₀⟫_ℝ) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hgk : ‖g k - g₀‖ ≤ C :=
    (norm_sub_le _ _).trans (by linarith [hB _ (mem_range_self k)])
  have hw : ‖w - ofSmooth φ‖ < ε / (2 * C) := by rwa [← dist_eq_norm]
  have h1 : |⟪w - ofSmooth φ, g k - g₀⟫_ℝ| ≤ ε / (2 * C) * C :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hw.le hgk (norm_nonneg _) (by positivity))
  have h2 := hN k hk
  rw [Real.dist_eq] at h2 ⊢
  rw [hsplit]
  calc _ ≤ |⟪w - ofSmooth φ, g k - g₀⟫_ℝ| + |⟪ofSmooth φ, g k⟫_ℝ - ⟪ofSmooth φ, g₀⟫_ℝ| :=
        abs_add_le _ _
    _ < ε / (2 * C) * C + ε / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = ε := by field_simp; ring

/-- **The Dirichlet form along a strongly and a weakly convergent sequence.** If `vₖ → w` in
`H¹(M)`, and `gₖ` is bounded in `H¹(M)` with values converging in `L²(M)` to the value of `g`, then
`D(vₖ, gₖ) → D(w, g)`. -/
theorem tendsto_dirichletForm_of_tendsto_toLp {v g : ℕ → SobolevH1 I M} {w g₀ : SobolevH1 I M}
    (hv : Tendsto v atTop (𝓝 w)) (hb : IsBounded (range g))
    (hg : Tendsto (fun k ↦ toLp (g k)) atTop (𝓝 (toLp g₀))) :
    Tendsto (fun k ↦ dirichletForm (v k) (g k)) atTop (𝓝 (dirichletForm w g₀)) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hb
  simp_rw [dirichletForm_apply]
  refine Tendsto.sub ?_ (((toLp.continuous.tendsto w).comp hv).inner hg)
  -- `⟪vₖ, gₖ⟫ = ⟪vₖ - w, gₖ⟫ + ⟪w, gₖ⟫`, where the first term is at most `‖vₖ - w‖ B`.
  have h0 : Tendsto (fun k ↦ ⟪v k - w, g k⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hv).mul_const B))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hB _ (mem_range_self k)) (norm_nonneg _))
  simpa [inner_sub_left] using h0.add (tendsto_inner_of_tendsto_toLp hb hg w)

/-! ### The chain rule inequality -/

omit [I.Boundaryless] [T2Space M] in
/-- If `Φ` is `c`-Lipschitz, `uₖ → w` in `H¹(M)` with `uₖ` smooth, and the value of `vₖ ∈ H¹(M)`
is `Φ ∘ uₖ`, then the values of `vₖ` converge in `L²(M)` to the class of `Φ ∘ w`. -/
private theorem exists_tendsto_toLp_comp {Φ : ℝ → ℝ} {c : ℝ≥0} (hΦ : LipschitzWith c Φ)
    {u : ℕ → C^∞⟮I, M; ℝ⟯} {w : SobolevH1 I M} (hu : Tendsto (fun k ↦ ofSmooth (u k)) atTop (𝓝 w))
    {v : ℕ → SobolevH1 I M} (hv : ∀ k, toLp (v k) =ᵐ[ν] fun x ↦ Φ (u k x)) :
    ∃ f : Lp ℝ 2 ν, f =ᵐ[ν] (fun x ↦ Φ (toLp w x)) ∧
      Tendsto (fun k ↦ toLp (v k)) atTop (𝓝 f) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Φ (toLp w x)) ν :=
    hΦ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hdom : MemLp (fun x ↦ ‖Φ 0‖ + c * ‖toLp w x‖) 2 ν :=
    (memLp_const _).add ((Lp.memLp _).norm.const_mul _)
  have hmem : MemLp (fun x ↦ Φ (toLp w x)) 2 ν := hdom.of_le hmeas (.of_forall fun x ↦ by
    have h := hΦ.dist_le_mul (toLp w x) 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ ‖Φ 0‖ + c * ‖toLp w x‖ by positivity)]
    linarith [norm_le_norm_add_norm_sub' (Φ (toLp w x)) (Φ 0)])
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT : Tendsto (fun k ↦ ‖toLp (ofSmooth (u k)) - toLp w‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((toLp.continuous.tendsto w).comp hu)
  refine squeeze_zero (g := fun k ↦ (c : ℝ) * ‖toLp (ofSmooth (u k)) - toLp w‖)
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa only [mul_zero] using hT.const_mul (c : ℝ))
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (toLp (v k)) (hmem.toLp _), hv k, hmem.coeFn_toLp,
    Lp.coeFn_sub (toLp (ofSmooth (u k))) (toLp w), toLp_ofSmooth_ae_eq (u k)]
    with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3, h5, ← dist_eq_norm, ← dist_eq_norm]
  exact hΦ.dist_le_mul _ _

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A `C¹` function with derivative bounded by `c` is `c`-Lipschitz. -/
private theorem lipschitzWith_of_abs_deriv_le {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {c : ℝ}
    (hc : ∀ t, |deriv Φ t| ≤ c) : LipschitzWith c.toNNReal Φ :=
  lipschitzWith_of_nnNorm_deriv_le (hΦ.differentiable one_ne_zero) fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal']
    exact le_max_of_le_left (hc t)

/-- The Dirichlet energy `∫ ‖∇(Φ ∘ u)‖² dV` of the composition of a smooth function `u` with a `C¹`
function `Φ` is `∫ Φ'(u)² ‖∇u‖² dV`, and Green's identity gives
`∫ (Φ ∘ u) Δ⁺u dV = ∫ Φ'(u) ‖∇u‖² dV`. -/
private theorem integral_comp_energy {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (u : C^∞⟮I, M; ℝ⟯) :
    ∫ x, ‖mgradient I (Φ ∘ u) x‖ ^ 2 ∂ν = ∫ x, deriv Φ (u x) ^ 2 * ‖mgradient I u x‖ ^ 2 ∂ν ∧
      ∫ x, Φ (u x) * -laplaceBeltrami I u x ∂ν =
        ∫ x, deriv Φ (u x) * ‖mgradient I u x‖ ^ 2 ∂ν := by
  have hgrad (x : M) : mgradient I (Φ ∘ u) x = deriv Φ (u x) • mgradient I u x :=
    mgradient_comp_deriv ((hΦ.differentiable one_ne_zero) _)
      ((u.contMDiff.mdifferentiable (by simp)) x)
  refine ⟨integral_congr_ae (.of_forall fun x ↦ ?_), ?_⟩
  · simp only [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hgreen := integral_mul_laplaceBeltrami (I := I) (f := Φ ∘ u) (g := u)
    (hΦ.comp_contMDiff (u.contMDiff.of_le (by simp))) (HasCompactSupport.of_compactSpace _)
    (u.contMDiff.of_le (by simp))
  simp only [Function.comp_apply] at hgreen
  simp_rw [mul_neg, integral_neg, hgreen, neg_neg, hgrad, inner_smul_left,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]

/-- The chain rule inequality for a smooth function `u`. If `F` and `G` are `C¹` with
`F'² ≤ G'` and `|G'| ≤ L`, there are `f, g ∈ H¹(M)` with values `F ∘ u` and `G ∘ u` such that
`D(f, f) ≤ D(u, g)` and `D(g, g) ≤ L² D(u, u)`. -/
private theorem exists_toLp_ae_eq_comp_and_dirichletForm_le_of_smooth {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) {L : ℝ} (hGabs : ∀ t, |deriv G t| ≤ L)
    (hFG : ∀ t, deriv F t ^ 2 ≤ deriv G t) (u : C^∞⟮I, M; ℝ⟯) :
    ∃ f g : SobolevH1 I M, toLp f =ᵐ[ν] F ∘ u ∧ toLp g =ᵐ[ν] G ∘ u ∧
      dirichletForm f f ≤ dirichletForm (ofSmooth u) g ∧
      dirichletForm g g ≤ L ^ 2 * dirichletForm (ofSmooth u) (ofSmooth u) := by
  obtain ⟨f, hf, hfD⟩ := exists_toLp_ae_eq_and_dirichletForm_le_of_contMDiffOne
    (hF.comp_contMDiff (u.contMDiff.of_le (by simp)) : ContMDiff I 𝓘(ℝ) 1 (F ∘ u))
  obtain ⟨g, hg, hgD⟩ := exists_toLp_ae_eq_and_dirichletForm_le_of_contMDiffOne
    (hG.comp_contMDiff (u.contMDiff.of_le (by simp)) : ContMDiff I 𝓘(ℝ) 1 (G ∘ u))
  have hgrad : Continuous fun x ↦ ‖mgradient I u x‖ ^ 2 :=
    continuous_norm_sq_mgradient (u.contMDiff.of_le (by simp))
  have hint {φ : ℝ → ℝ} (hφ : Continuous φ) :
      Integrable (fun x ↦ φ (u x) * ‖mgradient I u x‖ ^ 2) ν :=
    ((hφ.comp (map_continuous u)).mul hgrad).integrable_of_compactSpace
  -- Classically, `D(u, g) = ∫ G'(u) ‖∇u‖²`.
  have hgu : dirichletForm (ofSmooth u) g = ∫ x, deriv G (u x) * ‖mgradient I u x‖ ^ 2 ∂ν := by
    rw [dirichletForm_comm, dirichletForm_ofSmooth_right]
    refine (integral_congr_ae (hg.mono fun x hx ↦ ?_)).trans (integral_comp_energy hG u).2
    rw [hx, Function.comp_apply]
  refine ⟨f, g, hf, hg, (hfD.trans ?_), (hgD.trans ?_)⟩
  · rw [(integral_comp_energy hF u).1, hgu]
    exact integral_mono (hint ((hF.continuous_deriv le_rfl).pow 2))
      (hint (hG.continuous_deriv le_rfl)) fun x ↦
        mul_le_mul_of_nonneg_right (hFG _) (by positivity)
  · rw [(integral_comp_energy hG u).1, dirichletForm_ofSmooth]
    simp_rw [real_inner_self_eq_norm_sq, ← integral_const_mul]
    exact integral_mono (hint ((hG.continuous_deriv le_rfl).pow 2))
      ((continuous_const.mul hgrad).integrable_of_compactSpace) fun x ↦
        mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hGabs (u x)) 2) (by positivity)

/-- **The chain rule inequality on `H¹(M)`.** Let `F` and `G` be `C¹` functions on `ℝ` with
`F'² ≤ G' ≤ L`. For every `w ∈ H¹(M)` there are `f, g ∈ H¹(M)` whose values are `F ∘ w` and `G ∘ w`,
and `D(f, f) ≤ D(w, g)`: formally, `∫ ‖∇(F ∘ w)‖² = ∫ F'(w)² ‖∇w‖² ≤ ∫ G'(w) ‖∇w‖² =
∫ ⟪∇w, ∇(G ∘ w)⟫`. -/
theorem exists_toLp_ae_eq_comp_and_dirichletForm_le {F G : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) {L : ℝ} (hGL : ∀ t, deriv G t ≤ L)
    (hFG : ∀ t, deriv F t ^ 2 ≤ deriv G t) (w : SobolevH1 I M) :
    ∃ f g : SobolevH1 I M, toLp f =ᵐ[ν] (fun x ↦ F (toLp w x)) ∧
      toLp g =ᵐ[ν] (fun x ↦ G (toLp w x)) ∧ dirichletForm f f ≤ dirichletForm w g := by
  have hGabs (t : ℝ) : |deriv G t| ≤ L := by
    rw [abs_of_nonneg ((sq_nonneg _).trans (hFG t))]; exact hGL t
  have hFabs (t : ℝ) : |deriv F t| ≤ √L := Real.abs_le_sqrt ((hFG t).trans (hGL t))
  -- Smooth approximations `u k → w`, and the elements `f k`, `g k` with values `F ∘ u k`,
  -- `G ∘ u k`.
  obtain ⟨y, hy, hyw⟩ := mem_closure_iff_seq_limit.1 (denseRange_ofSmooth w)
  choose u hu using hy
  have hlim : Tendsto (fun k ↦ ofSmooth (u k)) atTop (𝓝 w) := by simpa only [hu] using hyw
  choose f g hf hg hfg hgg using fun k ↦
    exists_toLp_ae_eq_comp_and_dirichletForm_le_of_smooth hF hG hGabs hFG (u k)
  -- The values converge in `L²(M)`, since `F` and `G` are Lipschitz.
  obtain ⟨Fw, hFw, hfF⟩ := exists_tendsto_toLp_comp (lipschitzWith_of_abs_deriv_le hF hFabs) hlim hf
  obtain ⟨Gw, hGw, hgG⟩ := exists_tendsto_toLp_comp (lipschitzWith_of_abs_deriv_le hG hGabs) hlim hg
  have hcont := ((dirichletForm.continuous.clm_apply continuous_id).tendsto w).comp hlim
  obtain ⟨g₀, hg₀, -⟩ := exists_toLp_eq_and_dirichletForm_le_of_tendsto hgG
    (hcont.const_mul (L ^ 2)) hgg
  have hgb : IsBounded (range g) :=
    isBounded_range_of_tendsto_toLp_of_dirichletForm_le hgG (hcont.const_mul (L ^ 2)) hgg
  -- `D(u k, g k) → D(w, g₀)`, so the energies of `f k` stay below a sequence converging to
  -- `D(w, g₀)`.
  obtain ⟨f₀, hf₀, hf₀D⟩ := exists_toLp_eq_and_dirichletForm_le_of_tendsto hfF
    (tendsto_dirichletForm_of_tendsto_toLp hlim hgb (hg₀ ▸ hgG)) hfg
  exact ⟨f₀, g₀, hf₀ ▸ hFw, hg₀ ▸ hGw, hf₀D⟩

end TauCeti.Manifold.SobolevH1
