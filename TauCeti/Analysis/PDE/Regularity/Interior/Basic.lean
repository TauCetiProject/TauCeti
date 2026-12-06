/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Interior.Localization
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Interior `H²` regularity for Lipschitz principal coefficients

Let `a` be a coefficient field that is uniformly elliptic on `Ω` and whose bilinear forms
`x ↦ a(x)` are locally Lipschitz on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of the
divergence-form equation

`-div(a ∇u) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)` and `b, c ∈ L∞(Ω)`,

meaning `∫_Ω (⟨∇v, a ∇u⟩ + ⟨b, ∇u⟩ v + c u v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`.
No boundary condition is imposed on `u` and nothing is assumed about `∂Ω`. This file proves that
`u ∈ H²_loc(Ω)`: on every open `V` whose closure is compact and contained in `Ω`, the restriction
of `u` is the first-order part of an element of `W^{2,2}(V)`. A constant coefficient matrix is the
case of a field with Lipschitz constant zero. It also proves the corresponding estimate on balls:
if `a` is `K`-Lipschitz with constants `λ ≤ Λ` on `B(x₀, 2 r) ⊆ Ω`, and `‖b‖ ≤ β`, `|c| ≤ γ`
almost everywhere there, then the second weak derivatives of `u` on `B(x₀, r)` satisfy

`λ ‖D²u‖_{L²(B_r)} ≲ ‖f‖ + (β + K + Λ / r) ‖∇u‖ + (γ + K / r + Λ / r²) ‖u‖`,

with norms on `B(x₀, 2 r)` on the right and a constant depending only on the dimension.

## Proof outline

The lower-order terms belong to `L²`, so moving them to the right-hand side gives
`-div(a ∇u) = g` with `g = f - ⟨b, ∇u⟩ - c u ∈ L²(Ω)`. No sign or smallness condition on `b`
or `c` is needed. The whole-space theorem
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith`
does the analytic work, combined with cutoff localization to the whole space
(`TauCeti.PDE.exists_isWeakSolutionDirichlet_top_ae_eq_on_of_isCompact` and
`TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul` in
`TauCeti.Analysis.PDE.Regularity.Interior.Localization`) and extension of the coefficients
(`TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn`).

For the quantitative estimate on balls, a cutoff with `|ψ| ≤ 1`, `‖∇ψ‖ ≤ N` and `∇ψ`
`L`-Lipschitz gives a localized forcing bounded in `L²` by
`‖f‖ + 2 Λ N ‖∇u‖ + n (K N + Λ L) ‖u‖` (`TauCeti.PDE.eLpNorm_localizedForcing_le`), and the
gradient of `ψ u` is bounded by `‖∇u‖ + N ‖u‖`; the whole-space estimate then bounds `D²(ψ u)`.
On a ball the field is extended by precomposing with the radial retraction onto a closed ball,
which keeps the ellipticity constants and at most doubles the Lipschitz constant, and the cutoff
from radius `r` to `3 r / 2` has `N ≲ 1 / r` and `L ≲ 1 / r²`
(`TauCeti.exists_forall_contDiff_cutoff_closedBall`).

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn`:
  interior `H²` regularity for locally Lipschitz principal coefficients.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL`: its case of a constant
  principal coefficient.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_eqOn_one`: the
  interior `H²` estimate on the set where a given cutoff equals one.
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball`: **the
  interior `H²` estimate on balls**, with lower-order terms and explicit dependence on the radius.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_ball_and_norm_le`: the same
  estimate as a bound on the norm of `u` in `W^{2,2}(B(x₀, r))`.
* `TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_iteratedGradient_one_le`: bounded second
  weak derivatives in every pair of directions give an element of `W^{2,2}`, with a bound on its
  second derivative.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 1 (interior `H²` regularity, for
  `C¹` coefficients).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.8 (for Lipschitz coefficients).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {K : ℝ≥0}

/-! ### Interior `H²` regularity -/

/-- **Interior `H²` regularity for Lipschitz principal coefficients.** Let `a` be uniformly
elliptic on `Ω`, with `x ↦ a(x)` locally Lipschitz on `Ω` in the operator norm of its bilinear
forms, let `b, c ∈ L∞(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)`,

in the sense that `∫_Ω (⟨∇v, a ∇u⟩ + ⟨b, ∇u⟩ v + c u v) = ∫_Ω f v` for every
`v ∈ H¹₀(Ω)`, with no boundary condition on `u`. Then `u ∈ H²_loc(Ω)`: on every open `V`
whose closure is compact and contained in `Ω`, the restriction of `u` is the first-order part
of an element of `W^{2,2}(V)`.

No regularity of `∂Ω`, sign of `c`, or smallness of the lower-order terms is assumed, and the
Lipschitz bound on `a` need not be uniform on `Ω`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn [DecidableEq ι]
    {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x => matrixBilinearForm (a x))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 2, Wkp.lowerOrder 1 U =
      W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u := by
  -- Near `closure V`, the field agrees with a Lipschitz uniformly elliptic field `a'` on `ℝⁿ`.
  obtain ⟨a', K', U, hVU, hUΩ, ha', hK', haa'⟩ := ha.exists_lipschitzWith_eqOn hK hV hVΩ
  -- On `U`, the restriction of `u` solves the equation with the principal coefficient `a'`, and
  -- the lower-order terms move to the right-hand side.
  obtain ⟨g, hg, -⟩ := exists_forcing_restrictL_of_eqOn hUΩ haa'
    (memLp_energyIntegrand_of_continuous
      (fun x => ha'.opNorm_matrixBilinearForm_le (mem_univ x)) hK'.continuous _) hb hc hu
  obtain ⟨w, f', hw, -, hgrad, -⟩ := exists_isWeakSolutionDirichlet_top_ae_eq_on_of_isCompact
    (fun x => ha'.opNorm_matrixBilinearForm_le (mem_univ x)) hK' hg hV hVU
  have hVU' : (V : Set (EuclideanSpace ℝ ι)) ⊆ U := subset_closure.trans hVU
  -- On `V`, the gradient of the localized solution is that of `u`.
  have hgradV : ∀ᵐ x ∂mu.restrict V, W1p.gradient (w : W1p mu ⊤ 2) x =
      W1p.gradient (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) x := by
    filter_upwards [W1p.gradient_restrictL_ae (SetLike.coe_subset_coe.mp
        (subset_closure.trans hVΩ)) u,
      ae_restrict_of_ae_restrict_of_subset hVU' (W1p.gradient_restrictL_ae hUΩ u),
      (ae_restrict_iff' V.isOpen.measurableSet).2
        (hgrad.mono fun x hx hxV => hx (subset_closure hxV))] with x h1 h2 h3
    rw [h1, h3, h2]
  exact W1p.exists_lowerOrder_eq_of_gradient_eq_of_hasWeakLineDerivOn (EuclideanSpace.basisFun ι ℝ)
    le_top hgradV fun i j => by
      obtain ⟨G, -, hG⟩ := ha'.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith hK' hw
        (EuclideanSpace.basisFun ι ℝ j) (EuclideanSpace.basisFun ι ℝ i)
      exact ⟨G, hG⟩

/-- **Interior `H²` regularity for a constant principal coefficient.** Let `A` be a constant,
uniformly elliptic matrix, let `b, c ∈ L∞(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(Aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)`,

in the sense that `∫_Ω (⟨∇v, A ∇u⟩ + ⟨b, ∇u⟩ v + c u v) = ∫_Ω f v` for every
`v ∈ H¹₀(Ω)`, with no boundary condition on `u`. Then `u ∈ H²_loc(Ω)`: on every open `V`
whose closure is compact and contained in `Ω`, the restriction of `u` is the first-order part
of an element of `W^{2,2}(V)`. This is the constant case of
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL {A : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 2, Wkp.lowerOrder 1 U =
      W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u := by
  classical
  exact (uniformlyEllipticOn_const _ hlam hA).exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
    (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn hb hc hu hV hVΩ

/-! ### The interior `H²` estimate -/

/-- **The interior `H²` estimate, given a cutoff.** Let `a` be uniformly elliptic on the whole
space with constants `λ ≤ Λ`, with `x ↦ a(x)` `K`-Lipschitz in the operator norm of its bilinear
forms, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, with `f ∈ L²(Ω)` and
no boundary condition. Let `ψ` be smooth and compactly supported in `Ω`, with `|ψ| ≤ 1`,
`‖∇ψ‖ ≤ N` and `∇ψ` `L`-Lipschitz, and equal to one on an open `V`. Then on `V` every derivative
`∂_y u` has a weak derivative in every direction `w`, with

`‖∂_w ∂_y u‖_{L²(V)} ≤ ‖y‖ ‖w‖ (‖f‖ + (2 Λ N + K) ‖∇u‖ + (n (K N + Λ L) + K N) ‖u‖) / λ`,

the norms on the right being those of `L²(Ω)` and `n` the dimension. -/
theorem UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_eqOn_one
    [DecidableEq ι] {lam Lam N L : ℝ} (ha : UniformlyEllipticOn univ a lam Lam)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ Omega) (hP : ∀ x, |ψ x| ≤ 1) (hN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hL : ∀ x z, ‖∇ ψ x - ∇ ψ z‖ ≤ L * ‖x - z‖) {V : Opens (EuclideanSpace ℝ ι)}
    (hV : EqOn ψ 1 V) (y w : EuclideanSpace ℝ ι) :
    ∃ G : Lp ℝ 2 (mu.restrict V),
      ‖G‖ ≤ ‖y‖ * ‖w‖ * (‖f‖ + (2 * Lam * N + K) * ‖W1p.gradient u‖ +
        (Fintype.card ι * (K * N + Lam * L) + K * N) * ‖W1p.value u‖) / lam ∧
      HasWeakLineDerivOn mu V (fun x => ⟪W1p.gradient u x, y⟫_ℝ) G w := by
  have hlam := ha.pos
  have hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam := fun x =>
    ha.opNorm_matrixBilinearForm_le (mem_univ x)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have hD := norm_divMatrixGradient_le hM hK hN hL
  -- The cutoff `ψ u`, extended by zero, solves an equation on the whole space, whose forcing and
  -- gradient are bounded by those of `u`.
  obtain ⟨uψ, g, huψ, hg, -, hgrad⟩ :=
    exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul hM hK hu hψ hψc hts
  obtain ⟨G, hGle, hG⟩ := ha.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith hK huψ y w
  have hgle : ‖g‖ ≤ 1 * ‖f‖ + 2 * (Lam * N) * ‖W1p.gradient u‖ +
      Fintype.card ι * (K * N + Lam * L) * ‖W1p.value u‖ :=
    norm_le_of_ae_eq_indicator_localizedForcing le_top hM hK.continuous hψ hP hN hD
      (ae_restrict_of_ae hg)
  have hgradle : ‖W1p.gradient (uψ : W1p mu ⊤ 2)‖ ≤ ‖W1p.gradient u‖ + N * ‖W1p.value u‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (ae_restrict_of_ae hgrad), Opens.coe_top,
      Measure.restrict_univ,
      eLpNorm_indicator_eq_eLpNorm_restrict Omega.isOpen.measurableSet.nullMeasurableSet,
      ← one_mul ‖W1p.gradient u‖]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (W1p.eLpNorm_smul_gradient_add_smul_le
      hψ zero_le_one hN0 (fun x _ => hP x) (fun x _ => hN x) u)
  -- On `V`, where `ψ = 1`, the localized solution agrees with `u`.
  have hle : mu.restrict V ≤
      mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) :=
    Measure.restrict_mono (by simp) le_rfl
  have hGV := (Lp.memLp G).mono_measure hle
  refine ⟨hGV.toLp G, ?_, ?_⟩
  · rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) (eLpNorm_mono_measure _ hle)).trans
      (hGle.trans ?_)
    rw [mul_div_assoc', ← mul_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlam.le
    linarith [mul_le_mul_of_nonneg_left hgradle K.coe_nonneg]
  · have hψV : ∀ x ∈ V, ψ x = 1 ∧ ∇ ψ x = 0 := fun x hx => by
      have hev : ψ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hx) fun z hz => hV hz
      exact ⟨hev.eq_of_nhds, hev.gradient_eq.trans (gradient_fun_const x 1)⟩
    have hVΩ : (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega := fun x hx =>
      hts (subset_tsupport ψ (by simp [(hψV x hx).1]))
    refine ((hG.mono le_top).congr_ae ?_).congr_ae_deriv hGV.coeFn_toLp.symm
    filter_upwards [ae_restrict_of_ae hgrad, ae_restrict_mem V.isOpen.measurableSet] with x h1 hxV
    rw [h1, indicator_of_mem (hVΩ hxV), (hψV x hxV).1, (hψV x hxV).2, one_smul, smul_zero,
      add_zero]

/-- The arithmetic of the interior estimate on balls: with the cutoff from radius `r` to
`3 r / 2`, whose gradient and Hessian are bounded by `N = c / (r / 2)` and `L = c / (r / 2)²`, the
bound of `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_eqOn_one`
for the extended field, with Lipschitz constant `2 K`, implies the bound with `C = 4 c (n + 1)`. -/
private theorem le_of_le_ball_bound {X g Gu Vu F G V β γ c r lam Lam Y : ℝ} {K : ℝ≥0} {n : ℕ}
    (hX : X ≤ Y * (g + (2 * Lam * (c / (r / 2)) + (K * 2 : ℝ≥0)) * Gu +
      (n * ((K * 2 : ℝ≥0) * (c / (r / 2)) + Lam * (c / (r / 2) ^ 2)) +
        (K * 2 : ℝ≥0) * (c / (r / 2))) * Vu) / lam)
    (hg : g ≤ F + β * Gu + γ * Vu) (hGu : Gu ≤ G) (hVu : Vu ≤ V) (hGu0 : 0 ≤ Gu) (hVu0 : 0 ≤ Vu)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hr : 0 < r) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hY : 0 ≤ Y) :
    X ≤ Y * (F + (β + 2 * K + 4 * c * (n + 1) * Lam / r) * G +
      (γ + 4 * c * (n + 1) * K / r + 4 * c * (n + 1) * Lam / r ^ 2) * V) / lam := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc1 : 2 * Lam * (c / (r / 2)) ≤ 4 * c * (n + 1) * Lam / r := by
    rw [show 2 * Lam * (c / (r / 2)) = 4 * c * Lam / r by field_simp; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg hc hn) hLam]) hr.le
  have hc2 : n * (2 * K * (c / (r / 2)) + Lam * (c / (r / 2) ^ 2)) + 2 * K * (c / (r / 2)) ≤
      4 * c * (n + 1) * K / r + 4 * c * (n + 1) * Lam / r ^ 2 := by
    rw [show n * (2 * K * (c / (r / 2)) + Lam * (c / (r / 2) ^ 2)) + 2 * K * (c / (r / 2)) =
      4 * c * (n + 1) * K / r + 4 * c * n * Lam / r ^ 2 by field_simp; ring]
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hc hLam]) (by positivity))
  push_cast at hX
  refine hX.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hY) hlam.le)
  have hA : 0 ≤ 2 * Lam * (c / (r / 2)) + K * 2 := by positivity
  have hD : 0 ≤ n * (K * 2 * (c / (r / 2)) + Lam * (c / (r / 2) ^ 2)) + K * 2 * (c / (r / 2)) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hGu hA, mul_le_mul_of_nonneg_left hVu hD,
    mul_le_mul_of_nonneg_left hGu hβ, mul_le_mul_of_nonneg_left hVu hγ,
    mul_le_mul_of_nonneg_right hc1 (hGu0.trans hGu),
    mul_le_mul_of_nonneg_right hc2 (hVu0.trans hVu)]

/-- The two reductions behind the interior estimate on balls. Let `a` be uniformly elliptic and
`K`-Lipschitz on `S ⊇ closedBall x₀ ρ`, and let `U ⊆ closedBall x₀ ρ`. Precomposed with the radial
retraction onto `closedBall x₀ ρ`, `a` becomes a field on the whole space, uniformly elliptic with
the same constants and `2 K`-Lipschitz, that agrees with `a` on `U`. On `U` the restriction of `u`
solves the principal equation for this field with a forcing bounded by `‖f‖ + β ‖∇u‖ + γ ‖u‖`. -/
private theorem exists_forcing_restrictL_of_subset_closedBall [DecidableEq ι]
    {U : Opens (EuclideanSpace ℝ ι)} {S : Set (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {ρ lam Lam β γ : ℝ} (hρ : 0 ≤ ρ) (hU : U ≤ Omega)
    (hUρ : (U : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall x₀ ρ)
    (hρS : Metric.closedBall x₀ ρ ⊆ S) (ha : UniformlyEllipticOn S a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) (hβ0 : 0 ≤ β)
    (hβ : ∀ᵐ x ∂mu.restrict U, ‖b x‖ ≤ β) (hγ0 : 0 ≤ γ) (hγ : ∀ᵐ x ∂mu.restrict U, |c x| ≤ γ)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, UniformlyEllipticOn univ a' lam Lam ∧
      LipschitzWith (K * 2) (fun x => matrixBilinearForm (a' x)) ∧
      ∃ g : Lp ℝ 2 (mu.restrict U), (∀ v : W1p0 mu U 2,
        energyFormH1 a' 0 0 (W1p.restrictL hU u) (v : W1p mu U 2) =
          ∫ x in U, g x * W1p.value (v : W1p mu U 2) x ∂mu) ∧
        ‖g‖ ≤ (eLpNorm f 2 (mu.restrict U)).toReal + β * ‖W1p.gradient (W1p.restrictL hU u)‖ +
          γ * ‖W1p.value (W1p.restrictL hU u)‖ := by
  have ha' : UniformlyEllipticOn univ (a ∘ centeredRadialRetraction x₀ ρ) lam Lam :=
    ha.comp fun x _ => hρS (centeredRadialRetraction_mem_closedBall hρ x)
  have hK' : LipschitzWith (K * 2) fun x =>
      matrixBilinearForm ((a ∘ centeredRadialRetraction x₀ ρ) x) :=
    (hK.mono hρS).comp_centeredRadialRetraction hρ
  obtain ⟨g, hg, hgle⟩ := exists_forcing_restrictL_of_eqOn hU (fun x hx => by
      simp only [Function.comp_apply, centeredRadialRetraction_of_mem_closedBall (hUρ hx)])
    (memLp_energyIntegrand_of_continuous
      (fun x => ha'.opNorm_matrixBilinearForm_le (mem_univ x)) hK'.continuous U) hb hc hu
  have hle : mu.restrict U ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hU) le_rfl
  refine ⟨_, ha', hK', g, hg, hgle.trans ?_⟩
  gcongr
  · refine ENNReal.toReal_le_of_le_ofReal hβ0 ?_
    rw [eLpNorm_exponent_top (hb.mono_measure hle).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hβ
  · refine ENNReal.toReal_le_of_le_ofReal hγ0 ?_
    rw [eLpNorm_exponent_top (hc.mono_measure hle).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (hγ.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)

/-- **The interior `H²` estimate on balls** (Gilbarg–Trudinger, Theorem 8.8; Evans, §6.3.1,
Theorem 1). There is a constant `C`, depending only on the dimension `n`, with the following
property. Let `a` be uniformly elliptic on `B(x₀, 2 r) ⊆ Ω` with constants `λ ≤ Λ`, with
`x ↦ a(x)` `K`-Lipschitz there in the operator norm of its bilinear forms, let `b, c ∈ L∞(Ω)` with
`‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on `B(x₀, 2 r)`, and let `u ∈ H¹(Ω)` be a weak
solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)`

and no boundary condition. Then on `B(x₀, r)` every derivative `∂_y u` has a weak derivative in
every direction `w`, with

`λ ‖∂_w ∂_y u‖_{L²(B(x₀, r))} ≤`
`  ‖y‖ ‖w‖ (‖f‖ + (β + 2 K + C Λ / r) ‖∇u‖ + (γ + C K / r + C Λ / r²) ‖u‖)`,

the norms on the right being those of `L²(B(x₀, 2 r))`. The estimate is invariant under dilation:
multiplied by `r²`, its coefficients are the dimensionless `r β`, `r K`, `Λ` and `r² γ`, divided by
`λ`. No sign of `c`, smallness of `b` or regularity of `∂Ω` is assumed. -/
theorem UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball [DecidableEq ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃r lam Lam β γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄,
      0 < r → Metric.ball x₀ (2 * r) ⊆ Omega →
      UniformlyEllipticOn (Metric.ball x₀ (2 * r)) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Metric.ball x₀ (2 * r)) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (2 * r)), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (2 * r)), |c x| ≤ γ) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ y w : EuclideanSpace ℝ ι, ∃ G : Lp ℝ 2 (mu.restrict (Metric.ball x₀ r)),
        ‖G‖ ≤ ‖y‖ * ‖w‖ * ((eLpNorm f 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal +
          (β + 2 * K + C * Lam / r) *
            (eLpNorm (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal +
          (γ + C * K / r + C * Lam / r ^ 2) *
            (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal) / lam ∧
        HasWeakLineDerivOn mu ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
          (fun x => ⟪W1p.gradient u x, y⟫_ℝ) G w := by
  obtain ⟨c₀, hc₀, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ ι)
  refine ⟨4 * c₀ * (Fintype.card ι + 1), by positivity, ?_⟩
  intro mu _ Omega a b c x₀ r lam Lam β γ K f u hr hΩ ha hK hb hc hβ hγ hu y w
  -- The ball has positive measure, so the almost everywhere bounds force `0 ≤ β` and `0 ≤ γ`.
  have : (ae (mu.restrict (Metric.ball x₀ (2 * r)))).NeBot :=
    ae_restrict_neBot.2 (Metric.measure_ball_pos mu x₀ (by positivity)).ne'
  have hβ0 : 0 ≤ β := let ⟨_, hx⟩ := hβ.exists; (norm_nonneg _).trans hx
  have hγ0 : 0 ≤ γ := let ⟨_, hx⟩ := hγ.exists; (abs_nonneg _).trans hx
  -- Work on `U = B(x₀, 7 r / 4)`, with the field extended to the whole space.
  let U : Opens (EuclideanSpace ℝ ι) := ⟨Metric.ball x₀ (7 * r / 4), Metric.isOpen_ball⟩
  have hUB : (U : Set (EuclideanSpace ℝ ι)) ⊆ Metric.ball x₀ (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hUΩ : U ≤ Omega := SetLike.coe_subset_coe.mp (hUB.trans hΩ)
  obtain ⟨a', ha', hK', g, hu₂, hg⟩ := exists_forcing_restrictL_of_subset_closedBall
    (by positivity) hUΩ Metric.ball_subset_closedBall (Metric.closedBall_subset_ball (by linarith))
    ha hK hb hc hβ0 (ae_restrict_of_ae_restrict_of_subset hUB hβ) hγ0
    (ae_restrict_of_ae_restrict_of_subset hUB hγ) hu
  -- A cutoff equal to one on `closedBall x₀ r` and supported in `closedBall x₀ (3 r / 2) ⊆ U`.
  obtain ⟨ψ, hψ, hψI, hψ1, hψs, hψN, hψL⟩ := hcut x₀ hr.le (by linarith : r < 3 * r / 2)
  rw [show 3 * r / 2 - r = r / 2 by ring] at hψN hψL
  obtain ⟨G, hGle, hG⟩ := ha'.exists_norm_le_hasWeakLineDerivOn_gradient_of_eqOn_one hK' hu₂ hψ
    ((isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport ψ) hψs)
    (hψs.trans (Metric.closedBall_subset_ball (by linarith)))
    (fun x => abs_le.2 ⟨by linarith [(hψI (mem_range_self x)).1], (hψI (mem_range_self x)).2⟩)
    hψN (fun x z => convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => ((hψ.gradient_right (m := 1) (by simp)).differentiable (by simp)) p)
      (fun p _ => hψL p) (mem_univ z) (mem_univ x))
    (V := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩)
    (fun x hx => hψ1 (Metric.ball_subset_closedBall hx)) y w
  refine ⟨G, ?_, hG.congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Metric.ball_subset_ball (by linarith))
    ((W1p.gradient_restrictL_ae hUΩ u).mono fun x hx => by simp only [hx]))⟩
  -- Compare the norms on `U` with those on `B(x₀, 2 r)`.
  have hGU : ‖W1p.gradient (W1p.restrictL hUΩ u)‖ ≤
      (eLpNorm (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (W1p.gradient_restrictL_ae hUΩ u)]
    exact Lp.toReal_eLpNorm_restrict_mono _ hUB hΩ
  have hVU : ‖W1p.value (W1p.restrictL hUΩ u)‖ ≤
      (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (W1p.value_restrictL_ae hUΩ u)]
    exact Lp.toReal_eLpNorm_restrict_mono _ hUB hΩ
  have hF := Lp.toReal_eLpNorm_restrict_mono f hUB hΩ
  exact le_of_le_ball_bound hGle (hg.trans (by linarith)) hGU hVU (norm_nonneg _) (norm_nonneg _)
    hβ0 hγ0 hc₀ hr ha.pos ha.upper_nonneg (by positivity)

/-- Second weak derivatives of `u` on `V ⊆ Ω` in every pair of directions `y`, `w`, with norms at
most `‖y‖ ‖w‖ X`, make the restriction of `u` to `V` the first-order part of some
`U ∈ W^{2,2}(V)` whose second derivative has norm at most `n² X`. This sums the bounds over the
directions of the standard basis by `TauCeti.Wkp.norm_iteratedGradient_one_le_sum`. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_iteratedGradient_one_le
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega V : Opens (EuclideanSpace ℝ ι)}
    (hVΩ : V ≤ Omega) (u : W1p mu Omega 2) {X : ℝ}
    (h : ∀ y w : EuclideanSpace ℝ ι, ∃ G : Lp ℝ 2 (mu.restrict V), ‖G‖ ≤ ‖y‖ * ‖w‖ * X ∧
      HasWeakLineDerivOn mu V (fun x => ⟪W1p.gradient u x, y⟫_ℝ) G w) :
    ∃ U : Wkp mu V 2 2, Wkp.lowerOrder 1 U = W1p.restrictL hVΩ u ∧
      ‖Wkp.iteratedGradient 1 U‖ ≤ Fintype.card ι ^ 2 * X := by
  classical
  set e := EuclideanSpace.basisFun ι ℝ
  choose G hGle hG using fun i j => h (e j) (e i)
  have hG' : ∀ i j, HasWeakLineDerivOn mu V
      (fun x => ⟪W1p.gradient (W1p.restrictL hVΩ u) x, e j⟫_ℝ) (G i j) (e i) := fun i j =>
    (hG i j).congr_ae ((W1p.gradient_restrictL_ae hVΩ u).mono fun x hx => by simp only [hx])
  obtain ⟨U, hU⟩ :=
    W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn (W1p.restrictL hVΩ u) e
      fun i j => ⟨G i j, hG' i j⟩
  refine ⟨U, hU, (Wkp.norm_iteratedGradient_one_le_sum U e (g := G) (by rw [hU]; exact hG')).trans
    ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hGle i j).trans_eq ?_)⟩
  simp only [e.orthonormal.1 _, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The interior `H²` estimate on balls, in the norm of `W^{2,2}`.** There is a constant `C`,
depending only on the dimension `n`, with the following property. Let `a` be uniformly elliptic on
`B(x₀, 2 r) ⊆ Ω` with constants `λ ≤ Λ`, with `x ↦ a(x)` `K`-Lipschitz there in the operator norm
of its bilinear forms, let `b, c ∈ L∞(Ω)` with `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere on
`B(x₀, 2 r)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)`

and no boundary condition. Then the restriction of `u` to `B(x₀, r)` is the first-order part of
some `U ∈ W^{2,2}(B(x₀, r))` with

`‖U‖ ≤ ‖u‖ + n² (‖f‖ + (β + 2 K + C Λ / r) ‖u‖ + (γ + C K / r + C Λ / r²) ‖u‖) / λ`,

the norms on the right being those of `W^{1,2}(Ω)` and `L²(Ω)`. This is
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball` for the
directions of the standard basis, summed by `TauCeti.Wkp.norm_iteratedGradient_one_le_sum`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_ball_and_norm_le [DecidableEq ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
      ⦃Omega : Opens (EuclideanSpace ℝ ι)⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
      ⦃b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι⦄ ⦃c : EuclideanSpace ℝ ι → ℝ⦄
      ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃r lam Lam β γ : ℝ⦄ ⦃K : ℝ≥0⦄
      ⦃f : Lp ℝ 2 (mu.restrict Omega)⦄ ⦃u : W1p mu Omega 2⦄ (hr : 0 < r)
      (hΩ : Metric.ball x₀ (2 * r) ⊆ Omega),
      UniformlyEllipticOn (Metric.ball x₀ (2 * r)) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) (Metric.ball x₀ (2 * r)) →
      MemLp b ⊤ (mu.restrict Omega) → MemLp c ⊤ (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (2 * r)), ‖b x‖ ≤ β) →
      (∀ᵐ x ∂mu.restrict (Metric.ball x₀ (2 * r)), |c x| ≤ γ) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ U : Wkp mu ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ 2 2,
        Wkp.lowerOrder 1 U = W1p.restrictL (SetLike.coe_subset_coe.mp
          ((Metric.ball_subset_ball (by linarith : r ≤ 2 * r)).trans hΩ)) u ∧
        ‖U‖ ≤ ‖u‖ + Fintype.card ι ^ 2 * ((‖f‖ + (β + 2 * K + C * Lam / r) * ‖u‖ +
          (γ + C * K / r + C * Lam / r ^ 2) * ‖u‖) / lam) := by
  obtain ⟨C, hC0, hball⟩ :=
    UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_ball (ι := ι)
  refine ⟨C, hC0, fun mu _ Omega a b c x₀ r lam Lam β γ K f u hr hΩ ha hK hb hc hβ hγ hu => ?_⟩
  set hBΩ : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega :=
    SetLike.coe_subset_coe.mp ((Metric.ball_subset_ball (by linarith : r ≤ 2 * r)).trans hΩ)
  -- The ball has positive measure, so the almost everywhere bounds force `0 ≤ β` and `0 ≤ γ`.
  have : (ae (mu.restrict (Metric.ball x₀ (2 * r)))).NeBot :=
    ae_restrict_neBot.2 (Metric.measure_ball_pos mu x₀ (by positivity)).ne'
  have hβ0 : 0 ≤ β := let ⟨_, hx⟩ := hβ.exists; (norm_nonneg _).trans hx
  have hγ0 : 0 ≤ γ := let ⟨_, hx⟩ := hγ.exists; (abs_nonneg _).trans hx
  -- The second derivatives `∂ᵢ ⟪∇u, eⱼ⟫` on `B(x₀, r)` give `U ∈ W^{2,2}(B(x₀, r))`.
  obtain ⟨U, hU, hHess⟩ := exists_lowerOrder_eq_restrictL_and_norm_iteratedGradient_one_le hBΩ u
    fun y w => let ⟨G, hG, hGd⟩ := hball mu hr hΩ ha hK hb hc hβ hγ hu y w
      ⟨G, hG.trans_eq (mul_div_assoc _ _ _), hGd⟩
  refine ⟨U, hU, ?_⟩
  -- The bound on each second derivative is at most that by the norms of the data on `Ω`.
  have hX : ((eLpNorm f 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal +
      (β + 2 * K + C * Lam / r) *
        (eLpNorm (W1p.gradient u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal +
      (γ + C * K / r + C * Lam / r ^ 2) *
        (eLpNorm (W1p.value u) 2 (mu.restrict (Metric.ball x₀ (2 * r)))).toReal) / lam ≤
      (‖f‖ + (β + 2 * K + C * Lam / r) * ‖u‖ + (γ + C * K / r + C * Lam / r ^ 2) * ‖u‖) / lam := by
    have hf := Lp.toReal_eLpNorm_restrict_le_norm f hΩ
    have hg := (Lp.toReal_eLpNorm_restrict_le_norm (W1p.gradient u) hΩ).trans
      (W1p.norm_gradient_le u)
    have hv := (Lp.toReal_eLpNorm_restrict_le_norm (W1p.value u) hΩ).trans (W1p.norm_value_le u)
    have hlam := ha.pos.le
    have hLam := ha.upper_nonneg
    gcongr
  calc ‖U‖ ≤ ‖Wkp.lowerOrder 1 U‖ + ‖Wkp.iteratedGradient 1 U‖ :=
        Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 U
    _ ≤ _ := by
        gcongr ?_ + ?_
        · rw [hU]
          exact W1p.norm_restrictL_le hBΩ u
        · exact hHess.trans (by gcongr)

end PDE

end TauCeti
