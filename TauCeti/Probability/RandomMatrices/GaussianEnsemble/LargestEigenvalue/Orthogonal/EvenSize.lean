/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.HastingsMcLeod.Basic
public import TauCeti.Probability.Determinantal.TracyWidom
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Resolvent
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Edge
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Integral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Determinantal.Kernel.FiniteRank
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.HalfLine
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.TracyWidom

/-!
# The largest particle of the Hermite ensemble at `β = 1` at the soft edge, even size

Let `F_N(s)` be the probability that all particles of the Hermite ensemble at `β = 1` with `N`
particles satisfy `N^{2/3} (xᵢ - 2) ≤ s`. This file proves that along the even `N`

`F_N(s)² → F₂(s) exp(-∫ₛ^∞ q(x) dx)`,

where `F₂ = TauCeti.tracyWidomTwo` is the GUE Tracy–Widom distribution function and
`q = TauCeti.hastingsMcLeod` is the Hastings–McLeod solution of the Painlevé II equation.

At finite `N = 2m` the square of the distribution function is `det (1 - G + L Rᵀ)`, where `G` is the
Gram matrix of the first `N` Hermite functions on a half-line and `L Rᵀ` has rank two
(`TauCeti.Probability.sq_measureReal_hermiteBetaEnsemble_one_forall_le`). The factor `det (1 - G)`
is the distribution function at `β = 2`, which tends to `F₂(s)`. The other factor is a determinant
of order two (`TauCeti.det_one_sub_gram_add_mul_conjTranspose`). Its entries are built from sums
over `k < N` of products of the Hermite functions, their translates and their primitives, and the
ladder relation telescopes these sums to integrals of the last two Hermite functions
(`TauCeti.sum_apply_eq_smul_integral_Ioi_of_ladder`). In the edge scaling both functions converge to
the Airy function with a common exponential majorant, so the determinant of order two converges to
the one built from the Airy function, which is `exp(-∫ₛ^∞ q)`
(`TauCeti.exp_neg_integral_hastingsMcLeod_eq_add_inner`,
`TauCeti.exp_neg_integral_hastingsMcLeod_eq_sub_inner`).

## Main results

* `tendsto_sq_measureReal_hermiteBetaEnsemble_one_even_forall_mul_sub_le` (in
  `TauCeti.Probability`): the limit of `F_N(s)²` along the even `N`.

## References

* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*, Comm. Math. Phys. 177
  (1996), 727–754.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 3.1.7 and §3.9.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace Matrix MeasureTheory Set
open scoped RealInnerProductSpace Ring Topology

namespace TauCeti.Probability

/-- The Hilbert space `L²(0, ∞)`. -/
local notation "L2₊" => Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))

/-! ### Convergence at the edge -/

section EdgeLimit

variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ}

/-- The curves `f n` converge to `f₀` pointwise on `[s, ∞)`, with a common bound. -/
private structure EdgeBounded (f : ℕ → ℝ → V) (f₀ : ℝ → V) (s : ℝ) : Prop where
  continuous (n : ℕ) : Continuous (f n)
  tendsto (t : ℝ) : s ≤ t → Tendsto (f · t) atTop (𝓝 (f₀ t))
  bound : ∃ C, ∀ᶠ n in atTop, ∀ t, s ≤ t → ‖f n t‖ ≤ C

/-- The curves `f n` converge to `f₀` pointwise on `[s, ∞)`, with the common majorant
`C e^{-t/2}`. -/
private structure EdgeLimit (f : ℕ → ℝ → V) (f₀ : ℝ → V) (s : ℝ) : Prop where
  continuous (n : ℕ) : Continuous (f n)
  tendsto (t : ℝ) : s ≤ t → Tendsto (f · t) atTop (𝓝 (f₀ t))
  bound : ∃ C, ∀ᶠ n in atTop, ∀ t, s ≤ t → ‖f n t‖ ≤ C * Real.exp (-(t / 2))

private theorem integrableOn_edgeMajorant (C s : ℝ) :
    IntegrableOn (fun t ↦ C * Real.exp (-(t / 2))) (Ioi s) := by
  have h := (exp_neg_integrableOn_Ioi s (b := 1 / 2) (by norm_num)).const_mul C
  exact h.congr (.of_forall fun t ↦ by ring_nf)

omit [NormedSpace ℝ V] in
private theorem EdgeLimit.edgeBounded {f : ℕ → ℝ → V} {f₀ : ℝ → V} (h : EdgeLimit f f₀ s) :
    EdgeBounded f f₀ s where
  continuous := h.continuous
  tendsto := h.tendsto
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    refine ⟨|C| * Real.exp (-(s / 2)), hC.mono fun n hn t ht ↦ (hn t ht).trans ?_⟩
    exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (abs_nonneg C)

private theorem norm_apply_le (B : V →L[ℝ] W →L[ℝ] F) {v : V} {w : W} {C D t : ℝ} (hv : ‖v‖ ≤ C)
    (hw : ‖w‖ ≤ D * Real.exp (-(t / 2))) : ‖B v w‖ ≤ ‖B‖ * C * D * Real.exp (-(t / 2)) :=
  have hC : 0 ≤ C := (norm_nonneg v).trans hv
  calc ‖B v w‖ ≤ ‖B‖ * ‖v‖ * ‖w‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * C * (D * Real.exp (-(t / 2))) := by gcongr
    _ = _ := by ring

/-- The integral `½ ∫ₛ^∞ (B(v₁, w₂) + B(v₂, w₁))` of a bilinear map along two pairs of curves.
Ladder sums of Hermite functions take this form. -/
private def edgePair (B : V →L[ℝ] W →L[ℝ] F) (v₁ v₂ : ℝ → V) (w₁ w₂ : ℝ → W) (s : ℝ) : F :=
  (2 : ℝ)⁻¹ • ∫ t in Ioi s, (B (v₁ t) (w₂ t) + B (v₂ t) (w₁ t))

private theorem tendsto_clm_apply {f : ℕ → V →L[ℝ] W} {f₀ : V →L[ℝ] W} {v : ℕ → V} {v₀ : V}
    (hf : Tendsto f atTop (𝓝 f₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ f n (v n)) atTop (𝓝 (f₀ v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f₀, v₀)).comp (hf.prodMk_nhds hv)

/-- Dominated convergence for `edgePair`. -/
private theorem tendsto_edgePair (B : V →L[ℝ] W →L[ℝ] F) {f₁ f₂ : ℕ → ℝ → V} {v₁ v₂ : ℝ → V}
    {g₁ g₂ : ℕ → ℝ → W} {w₁ w₂ : ℝ → W} (hf₁ : EdgeBounded f₁ v₁ s) (hf₂ : EdgeBounded f₂ v₂ s)
    (hg₁ : EdgeLimit g₁ w₁ s) (hg₂ : EdgeLimit g₂ w₂ s) :
    Tendsto (fun n ↦ edgePair B (f₁ n) (f₂ n) (g₁ n) (g₂ n) s) atTop
      (𝓝 (edgePair B v₁ v₂ w₁ w₂ s)) := by
  obtain ⟨C₁, hC₁⟩ := hf₁.bound
  obtain ⟨C₂, hC₂⟩ := hf₂.bound
  obtain ⟨D₁, hD₁⟩ := hg₁.bound
  obtain ⟨D₂, hD₂⟩ := hg₂.bound
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖B‖ * C₁ * D₂ * Real.exp (-(t / 2)) + ‖B‖ * C₂ * D₁ * Real.exp (-(t / 2)))
    (.of_forall fun n ↦ (((B.continuous.comp (hf₁.continuous n)).clm_apply
      (hg₂.continuous n)).add ((B.continuous.comp (hf₂.continuous n)).clm_apply
      (hg₁.continuous n))).aestronglyMeasurable) ?_
    ((integrableOn_edgeMajorant _ s).add (integrableOn_edgeMajorant _ s)) ?_).const_smul _
  · filter_upwards [hC₁, hC₂, hD₁, hD₂] with n h1 h2 h3 h4
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (norm_add_le _ _).trans
      (add_le_add (norm_apply_le B (h1 t (le_of_lt ht)) (h4 t (le_of_lt ht)))
        (norm_apply_le B (h2 t (le_of_lt ht)) (h3 t (le_of_lt ht))))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have h (f : ℕ → V) (v : V) (g : ℕ → W) (w : W) (hf : Tendsto f atTop (𝓝 v))
        (hg : Tendsto g atTop (𝓝 w)) : Tendsto (fun n ↦ B (f n) (g n)) atTop (𝓝 (B v w)) :=
      tendsto_clm_apply ((B.continuous.tendsto v).comp hf) hg
    exact (h _ _ _ _ (hf₁.tendsto t (le_of_lt ht)) (hg₂.tendsto t (le_of_lt ht))).add
      (h _ _ _ _ (hf₂.tendsto t (le_of_lt ht)) (hg₁.tendsto t (le_of_lt ht)))

/-- The tail integrals of convergent curves converge. -/
private theorem EdgeLimit.integral_Ioi {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} (hf : EdgeLimit f f₀ s)
    (hs : ∀ n, SuperexponentialDecay (f n)) :
    EdgeLimit (fun n t ↦ ∫ x in Ioi t, f n x) (fun t ↦ ∫ x in Ioi t, f₀ x) s where
  continuous n := (hs n).integral_Ioi.continuous
  tendsto t ht := by
    obtain ⟨C, hC⟩ := hf.bound
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * Real.exp (-(x / 2)))
      (.of_forall fun n ↦ (hf.continuous n).aestronglyMeasurable) ?_
      (integrableOn_edgeMajorant C t) (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        hf.tendsto x (ht.trans (le_of_lt hx)))
    exact hC.mono fun n hn ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      hn x (ht.trans (le_of_lt hx))
  bound := by
    obtain ⟨C, hC⟩ := hf.bound
    refine ⟨C * 2, hC.mono fun n hn t ht ↦ ?_⟩
    refine (norm_integral_le_of_norm_le (integrableOn_edgeMajorant C t)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        hn x (ht.trans (le_of_lt hx)))).trans_eq ?_
    have h := integral_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) t
    rw [integral_const_mul, mul_assoc]
    congr 1
    calc ∫ x in Ioi t, Real.exp (-(x / 2)) = ∫ x in Ioi t, Real.exp (-(1 / 2) * x) :=
          integral_congr_ae (.of_forall fun x ↦ by ring_nf)
      _ = 2 * Real.exp (-(t / 2)) := by
          rw [h]
          ring_nf

/-- The translates in `L²(0, ∞)` of convergent curves converge. -/
private theorem EdgeLimit.tailTranslate {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} (hf : EdgeLimit f f₀ s)
    (hs : ∀ n, SuperexponentialDecay (f n)) (hs₀ : SuperexponentialDecay f₀) :
    EdgeLimit (fun n ↦ tailTranslate (f n)) (tailTranslate f₀) s where
  continuous n := (hs n).continuous_tailTranslate
  tendsto t ht := by
    obtain ⟨C, hC⟩ := hf.bound
    simp only [(hs _).tailTranslate_eq_toLp]
    rw [hs₀.tailTranslate_eq_toLp, Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hb : MemLp (fun x ↦ C * Real.exp (-((x + t) / 2))) 2 (volume.restrict (Ioi 0)) := by
      convert (memLp_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) 0 2 two_ne_zero).const_mul
        (C * Real.exp (-(t / 2))) using 2 with x
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le ENNReal.ofNat_ne_top
      (.of_forall fun n ↦ ((hs n).comp_add_const t).continuous.aestronglyMeasurable) hb.eNorm ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        hf.tendsto _ (by linarith [mem_Ioi.1 hx]))
    filter_upwards [hC] with n hn
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    exact eNorm_le_iff_norm_le.2 ((hn _ (by linarith [mem_Ioi.1 hx])).trans (le_abs_self _))
  bound := by
    obtain ⟨C, hC⟩ := hf.bound
    have hb : MemLp (fun x ↦ Real.exp (-(1 / 2) * x)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      memLp_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) 0 2 two_ne_zero
    refine ⟨|C| * ‖hb.toLp _‖, hC.mono fun n hn t ht ↦ ?_⟩
    rw [mul_right_comm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(hs n).coeFn_tailTranslate t, hb.coeFn_toLp, ae_restrict_mem measurableSet_Ioi]
      with x h1 h2 hx
    rw [h1, h2, Real.norm_eq_abs (Real.exp _), Real.abs_exp, mul_assoc, ← Real.exp_add]
    refine (hn _ (by linarith [mem_Ioi.1 hx])).trans ?_
    rw [show -((x + t) / 2) = -(t / 2) + -(1 / 2) * x by ring]
    gcongr
    exact le_abs_self C

end EdgeLimit

/-! ### The determinant of order two -/

section EdgeDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The determinant of order two by which the distribution functions of the largest particle at
`β = 1` and `β = 2` differ, in terms of an operator `K`, vectors and numbers. -/
private def edgeDet (K : E →L[ℝ] E) (X W Z J a : E) (p q γ l l' : ℝ) : ℝ :=
  (1 + (-p / 2 - l * l' / 4 - ⟪X - (l / 2) • a, (1 - K)⁻¹ʳ W⟫ / 2)) *
      (1 + ((⟪a, J⟫ - γ * l') / 2 + ⟪a, (1 - K)⁻¹ʳ (K J - γ • Z)⟫ / 2)) -
    ((⟪X, J⟫ - γ * q) / 2 - l * (⟪a, J⟫ - γ * l') / 4 +
        ⟪X - (l / 2) • a, (1 - K)⁻¹ʳ (K J - γ • Z)⟫ / 2) *
      (l' / 2 - ⟪a, (1 - K)⁻¹ʳ W⟫ / 2)

/-- The determinant is continuous in its data where `1 - K` is invertible. -/
private theorem tendsto_edgeDet [CompleteSpace E] {K : ℕ → E →L[ℝ] E} {X W Z J a : ℕ → E}
    {p q γ l l' : ℕ → ℝ} {K₀ : E →L[ℝ] E} {X₀ W₀ Z₀ J₀ a₀ : E} {p₀ q₀ γ₀ l₀ l₀' : ℝ}
    (hu : IsUnit (1 - K₀)) (hK : Tendsto K atTop (𝓝 K₀)) (hX : Tendsto X atTop (𝓝 X₀))
    (hW : Tendsto W atTop (𝓝 W₀)) (hZ : Tendsto Z atTop (𝓝 Z₀)) (hJ : Tendsto J atTop (𝓝 J₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hp : Tendsto p atTop (𝓝 p₀)) (hq : Tendsto q atTop (𝓝 q₀))
    (hγ : Tendsto γ atTop (𝓝 γ₀)) (hl : Tendsto l atTop (𝓝 l₀)) (hl' : Tendsto l' atTop (𝓝 l₀')) :
    Tendsto (fun n ↦ edgeDet (K n) (X n) (W n) (Z n) (J n) (a n) (p n) (q n) (γ n) (l n) (l' n))
      atTop (𝓝 (edgeDet K₀ X₀ W₀ Z₀ J₀ a₀ p₀ q₀ γ₀ l₀ l₀')) := by
  have hρ : Tendsto (fun n ↦ (1 - K n)⁻¹ʳ) atTop (𝓝 (1 - K₀)⁻¹ʳ) := by
    obtain ⟨u, hu⟩ := hu
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.tendsto.comp (hK.const_sub 1)
  have hY := hX.sub ((hl.div_const 2).smul ha)
  have h1 := tendsto_clm_apply hρ hW
  have h2 := tendsto_clm_apply hρ ((tendsto_clm_apply hK hJ).sub (hγ.smul hZ))
  have h3 := (ha.inner hJ (𝕜 := ℝ)).sub (hγ.mul hl')
  exact ((((hp.neg.div_const 2).sub ((hl.mul hl').div_const 4)).sub
    ((hY.inner h1 (𝕜 := ℝ)).div_const 2)).const_add 1 |>.mul
      (((h3.div_const 2).add ((ha.inner h2 (𝕜 := ℝ)).div_const 2)).const_add 1)).sub
    (((((hX.inner hJ (𝕜 := ℝ)).sub (hγ.mul hq)).div_const 2).sub ((hl.mul h3).div_const 4) |>.add
      ((hY.inner h2 (𝕜 := ℝ)).div_const 2)).mul
        ((hl'.div_const 2).sub ((ha.inner h1 (𝕜 := ℝ)).div_const 2)))

/-- The value of the determinant when `W + Z = J` and the two resolvent expressions for `e`
hold. -/
private theorem edgeDet_eq {K : E →L[ℝ] E} (hu : IsUnit (1 - K)) {X W Z J a : E} {p q l e : ℝ}
    (hJ : W + Z = J) (hl : p + q = l) (h1 : e = 1 - l + ⟪a, (1 - K)⁻¹ʳ W⟫)
    (h2 : e = 1 - p - ⟪X, (1 - K)⁻¹ʳ W⟫) : edgeDet K X W Z J a p q 1 l l = e := by
  have h : (1 - K)⁻¹ʳ (K J - (1 : ℝ) • Z) = (1 - K)⁻¹ʳ W - J := by
    have h3 := congr($(Ring.inverse_mul_cancel _ hu) J)
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h3
    rw [show K J - (1 : ℝ) • Z = W - (J - K J) by rw [one_smul, ← hJ]; abel, map_sub, h3]
  have h1' : ⟪a, (1 - K)⁻¹ʳ W⟫ = e - 1 + l := by linarith
  have h2' : ⟪X, (1 - K)⁻¹ʳ W⟫ = 1 - p - e := by linarith
  obtain rfl : q = l - p := by linarith
  simp only [edgeDet, h, inner_sub_left, inner_sub_right, real_inner_smul_left, h1', h2']
  ring

/-- A rank-two perturbation of `1 - G`, for the Gram matrix `G` of vectors `eᵢ`, multiplies the
determinant by `edgeDet`. The perturbation is the one of the formula for the distribution function
at `β = 1`, with a distinguished index `i₀`. -/
private theorem det_one_sub_gram_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → E)
    (hu : IsUnit (1 - ∑ i, rankOne ℝ (e i) (e i))) (J : E) (v A L : ι → ℝ) (i₀ : ι)
    (hA : A i₀ = -L i₀) (κ d l : ℝ) :
    (1 - gram ℝ e + (of fun i ↦ ![-A i / 2, κ ^ 2 / 2 * (⟪e i, J⟫ - d / 2 * L i)]) *
        (of fun i ↦ ![v i - if i = i₀ then κ ^ 2 / 2 * l else 0, if i = i₀ then 1 else 0])ᵀ).det =
      (1 - gram ℝ e).det * edgeDet (∑ i, rankOne ℝ (e i) (e i)) (∑ i, v i • e i) (∑ i, A i • e i)
        (∑ i, L i • e i) (κ • J) (κ • e i₀) (∑ i, A i * v i) (∑ i, L i * v i) (κ * d / 2) (κ * l)
        (κ * L i₀) := by
  set K := ∑ i, rankOne ℝ (e i) (e i) with hK
  have hW : ∑ i, (-A i / 2) • e i = (-1 / 2 : ℝ) • ∑ i, A i • e i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; ring_nf
  have hY : ∑ i, (κ ^ 2 / 2 * (⟪e i, J⟫ - d / 2 * L i)) • e i =
      (κ / 2) • (K (κ • J) - (κ * d / 2) • ∑ i, L i • e i) := by
    rw [hK, sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rankOne_apply, smul_smul, ← sub_smul, smul_smul, real_inner_smul_right]
    ring_nf
  have h2 : ∑ i, v i * (κ ^ 2 / 2 * (⟪e i, J⟫ - d / 2 * L i)) =
      κ ^ 2 / 2 * (⟪∑ i, v i • e i, J⟫ - d / 2 * ∑ i, L i * v i) := by
    rw [sum_inner, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  have h3 : ∑ i, v i * (-A i / 2) = -(∑ i, A i * v i) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← conjTranspose_eq_transpose_of_trivial, det_one_sub_gram_add_mul_conjTranspose e hu,
    det_fin_two, ← hK]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, conjTranspose_apply,
    star_trivial, of_apply, cons_val_zero, cons_val_one,
    sub_mul, sub_smul, ite_mul, ite_smul, one_mul, zero_mul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hW, hY, h2, h3, hA,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, edgeDet, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, map_smul]
  ring

end EdgeDet

/-! ### Ladder sums as paired integrals -/

section LadderSum

variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The ladder sum of two sequences of curves at the point `s + b`, as a paired integral of the
last curves, translated by `b` and scaled by `κ` with `κ² = 2 c √(n / 2)`. -/
private theorem sum_eq_edgePair [CompleteSpace F] (B : V →L[ℝ] W →L[ℝ] F) {c b κ s : ℝ} {n : ℕ}
    {a : ℕ → ℝ → V} {a' : ℕ → ℝ → W}
    (ha : ∀ k t, HasDerivAt (a k) ((c * √((k : ℝ) / 2)) • a (k - 1) t -
      (c * √(((k + 1 : ℕ) : ℝ) / 2)) • a (k + 1) t) t)
    (ha' : ∀ k t, HasDerivAt (a' k) ((c * √((k : ℝ) / 2)) • a' (k - 1) t -
      (c * √(((k + 1 : ℕ) : ℝ) / 2)) • a' (k + 1) t) t)
    (hO : ∀ k, a k =O[atTop] fun _ ↦ (1 : ℝ)) (hs : ∀ k, SuperexponentialDecay (a' k))
    (hκ : κ ^ 2 = 2 * (c * √((n : ℝ) / 2))) {v₁ v₂ : ℝ → V} {w₁ w₂ : ℝ → W}
    (hv₁ : ∀ t, v₁ t = κ • a (n - 1) (t + b)) (hv₂ : ∀ t, v₂ t = κ • a n (t + b))
    (hw₁ : ∀ t, w₁ t = κ • a' (n - 1) (t + b)) (hw₂ : ∀ t, w₂ t = κ • a' n (t + b)) :
    ∑ k : Fin n, B (a k (s + b)) (a' k (s + b)) = edgePair B v₁ v₂ w₁ w₂ s := by
  have hd (j k : ℕ) := (hs k).clm_apply₂ B (continuous_iff_continuousAt.2 fun t ↦
    (ha j t).continuousAt) (hO j)
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ B (a k (s + b)) (a' k (s + b))),
    sum_apply_eq_smul_integral_Ioi_of_ladder B (r := fun k ↦ c * √((k : ℝ) / 2)) (by simp) ha ha'
      (((hd _ _).integrableOn_Ioi _).add ((hd _ _).integrableOn_Ioi _))
      fun k ↦ (hd k k).tendsto_zero, ← integral_comp_add_right_Ioi]
  simp only [edgePair, hv₁, hv₂, hw₁, hw₂, map_smul, smul_apply, smul_smul, ← smul_add]
  rw [integral_smul, smul_smul, ← sq, hκ, inv_mul_cancel_left₀ two_ne_zero]

end LadderSum

/-- The rank-one operators on `L²(0, ∞)` as a bilinear map. -/
private def rankOneBilin : L2₊ →L[ℝ] L2₊ →L[ℝ] L2₊ →L[ℝ] L2₊ :=
  (LinearMap.mk₂ ℝ (fun x y : L2₊ ↦ rankOne ℝ x y) (fun x y z ↦ by simp)
    (fun c x y ↦ by simp) (fun x y z ↦ by simp) (fun c x y ↦ by simp)).mkContinuous₂ 1
      fun x y ↦ by simp

private theorem rankOneBilin_apply (x y : L2₊) : rankOneBilin x y = rankOne ℝ x y := (rfl)

/-! ### The formula at finite size -/

/-- The determinant `edgeDet` for the paired integrals of two functions `f` and `g` on the half-line
`(s, ∞)`. In the edge scaling, `f` and `g` are the Hermite functions of index `n` and `n - 1`. -/
private def edgeDetOf (f g : ℝ → ℝ) (γ s : ℝ) : ℝ :=
  edgeDet
    (edgePair rankOneBilin (tailTranslate g) (tailTranslate f) (tailTranslate g)
      (tailTranslate f) s)
    (edgePair (.lsmul ℝ ℝ) g f (tailTranslate g) (tailTranslate f) s)
    (edgePair (.lsmul ℝ ℝ) (fun t ↦ -∫ x in Ioi t, g x) (fun t ↦ 2 * γ - ∫ x in Ioi t, f x)
      (tailTranslate g) (tailTranslate f) s)
    (edgePair (.lsmul ℝ ℝ) (fun t ↦ ∫ x in Ioi t, g x) (fun t ↦ ∫ x in Ioi t, f x)
      (tailTranslate g) (tailTranslate f) s)
    (tailTranslate (fun t ↦ ∫ x in Ioi t, f x) s) (tailTranslate g s)
    (edgePair (.mul ℝ ℝ) (fun t ↦ -∫ x in Ioi t, g x) (fun t ↦ 2 * γ - ∫ x in Ioi t, f x) g f s)
    (edgePair (.mul ℝ ℝ) (fun t ↦ ∫ x in Ioi t, g x) (fun t ↦ ∫ x in Ioi t, f x) g f s)
    γ (∫ x in Ioi s, f x) (∫ x in Ioi s, g x)

section FiniteSize

variable {c b κ s t : ℝ} {m : ℕ}

private theorem setIntegral_Iic_dilatedHermiteFunction (c t : ℝ) (k : ℕ) :
    ∫ x in Iic t, dilatedHermiteFunction c k x =
      (∫ x, dilatedHermiteFunction c k x) - ∫ x in Ioi t, dilatedHermiteFunction c k x := by
  rw [← compl_Ioi, setIntegral_compl measurableSet_Ioi (integrable_dilatedHermiteFunction c k)]

/-- The ladder relation of the cumulative integrals `t ↦ ∫_{-∞}^t φₖ`. -/
private theorem hasDerivAt_setIntegral_Iic_dilatedHermiteFunction (hc : 0 < c) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in Iic t, dilatedHermiteFunction c k x)
      ((c * √((k : ℝ) / 2)) • (∫ x in Iic t, dilatedHermiteFunction c (k - 1) x) -
        (c * √(((k + 1 : ℕ) : ℝ) / 2)) • ∫ x in Iic t, dilatedHermiteFunction c (k + 1) x) t := by
  simp only [setIntegral_Iic_dilatedHermiteFunction]
  refine ((hasDerivAt_integral_Ioi_dilatedHermiteFunction hc k t).const_sub _).congr_deriv ?_
  simp only [smul_eq_mul]
  linear_combination -mul_integral_dilatedHermiteFunction_pred c k

private theorem isBigO_one_setIntegral_Iic (hc : 0 < c) (k : ℕ) :
    (fun t ↦ ∫ x in Iic t, dilatedHermiteFunction c k x) =O[atTop] fun _ ↦ (1 : ℝ) := by
  simp only [setIntegral_Iic_dilatedHermiteFunction]
  exact ((superexponentialDecay_dilatedHermiteFunction hc k).integral_Ioi.tendsto_zero.const_sub
    _).isBigO_one ℝ

/-- The tail integrals and the curve in `L²(0, ∞)` of a scaled and translated Hermite function. -/
private theorem integral_Ioi_eq_and_tailTranslate_eq (hc : 0 < c) {k : ℕ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = κ * dilatedHermiteFunction c k (x + b)) (t : ℝ) :
    ∫ x in Ioi t, f x = κ * ∫ x in Ioi (t + b), dilatedHermiteFunction c k x ∧
      tailTranslate f t = κ • tailTranslate (dilatedHermiteFunction c k) (t + b) := by
  have hs := superexponentialDecay_dilatedHermiteFunction hc k
  constructor
  · simp only [hf]
    rw [integral_const_mul, integral_comp_add_right_Ioi]
  · rw [funext hf, (hs.comp_add_const b).tailTranslate_const_mul, tailTranslate_comp_add_const]

/-- The formula for the distribution function in terms of `edgeDet`, for sums over the Hermite
functions. -/
private theorem sq_measureReal_eq_mul_edgeDet (hm : m ≠ 0) (hc : 0 < c)
    (hκ : κ ^ 2 = 2 * (c * √m)) {τ : ℝ} (ht : √m * t = c * τ)
    (hu : IsUnit (1 - ∑ i : Fin (2 * m), rankOne ℝ (tailTranslate (dilatedHermiteFunction c i) τ)
      (tailTranslate (dilatedHermiteFunction c i) τ))) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, x i ≤ t} ^ 2 =
      (1 - gram ℝ fun i : Fin (2 * m) ↦ tailTranslate (dilatedHermiteFunction c i) τ).det *
        edgeDet (∑ i : Fin (2 * m), rankOne ℝ (tailTranslate (dilatedHermiteFunction c i) τ)
            (tailTranslate (dilatedHermiteFunction c i) τ))
          (∑ i : Fin (2 * m), dilatedHermiteFunction c i τ •
            tailTranslate (dilatedHermiteFunction c i) τ)
          (∑ i : Fin (2 * m), (∫ x in Iic τ, dilatedHermiteFunction c i x) •
            tailTranslate (dilatedHermiteFunction c i) τ)
          (∑ i : Fin (2 * m), (∫ x in Ioi τ, dilatedHermiteFunction c i x) •
            tailTranslate (dilatedHermiteFunction c i) τ)
          (κ • tailTranslate (fun x ↦ ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y) τ)
          (κ • tailTranslate (dilatedHermiteFunction c (2 * m - 1)) τ)
          (∑ i : Fin (2 * m), (∫ x in Iic τ, dilatedHermiteFunction c i x) *
            dilatedHermiteFunction c i τ)
          (∑ i : Fin (2 * m), (∫ x in Ioi τ, dilatedHermiteFunction c i x) *
            dilatedHermiteFunction c i τ)
          (κ * (∫ x, dilatedHermiteFunction c (2 * m) x) / 2)
          (κ * ∫ x in Ioi τ, dilatedHermiteFunction c (2 * m) x)
          (κ * ∫ x in Ioi τ, dilatedHermiteFunction c (2 * m - 1) x) := by
  have hr : c * √m = κ ^ 2 / 2 := by linarith
  have hlast : ∫ x in Iic τ, dilatedHermiteFunction c (2 * m - 1) x =
      -∫ x in Ioi τ, dilatedHermiteFunction c (2 * m - 1) x := by
    rw [setIntegral_Iic_dilatedHermiteFunction, sub_eq_neg_self]
    exact integral_dilatedHermiteFunction_of_odd c ⟨m - 1, by omega⟩
  let i₀ : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hi (i : Fin (2 * m)) : (i : ℕ) + 1 = 2 * m ↔ i = i₀ := by
    simp only [Fin.ext_iff, i₀]
    omega
  rw [sq_measureReal_hermiteBetaEnsemble_one_forall_le hm hc ht, ← det_one_sub_gram_add_eq
    (fun i : Fin (2 * m) ↦ tailTranslate (dilatedHermiteFunction c i) τ) hu _
    (fun i ↦ dilatedHermiteFunction c i τ) (fun i ↦ ∫ x in Iic τ, dilatedHermiteFunction c i x)
    (fun i ↦ ∫ x in Ioi τ, dilatedHermiteFunction c i x) i₀ hlast]
  congr 4
  · ext i j
    fin_cases j <;> simp [halfLineLeft, hr]
  · ext i j
    fin_cases j <;> simp [halfLineRight, hr, hi]

/-- The square of the probability that all particles are at most `t`, in terms of the Hermite
functions of index `2m` and `2m - 1` only, translated by `b` and scaled by `κ`. -/
private theorem sq_measureReal_eq_mul_edgeDetOf (hm : m ≠ 0) (hc : 0 < c)
    (hκ : κ ^ 2 = 2 * (c * √m)) (ht : √m * t = c * (s + b)) {f g : ℝ → ℝ}
    (hf : ∀ x, f x = κ * dilatedHermiteFunction c (2 * m) (x + b))
    (hg : ∀ x, g x = κ * dilatedHermiteFunction c (2 * m - 1) (x + b))
    (hu : IsUnit (1 - edgePair rankOneBilin (tailTranslate g) (tailTranslate f) (tailTranslate g)
      (tailTranslate f) s)) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, x i ≤ t} ^ 2 =
      (1 - gram ℝ fun i : Fin (2 * m) ↦ tailTranslate (dilatedHermiteFunction c i) (s + b)).det *
        edgeDetOf f g ((∫ x, f x) / 2) s := by
  have hs := superexponentialDecay_dilatedHermiteFunction hc
  have hO {V : Type} [NormedAddCommGroup V] {u : ℝ → V} (hu : SuperexponentialDecay u) :
      u =O[atTop] fun _ ↦ (1 : ℝ) := hu.tendsto_zero.isBigO_one ℝ
  have hκ' : κ ^ 2 = 2 * (c * √(((2 * m : ℕ) : ℝ) / 2)) := by
    rw [hκ, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  have hodd : ∫ x, dilatedHermiteFunction c (2 * m - 1) x = 0 :=
    integral_dilatedHermiteFunction_of_odd c ⟨m - 1, by omega⟩
  have hd : ∫ x, f x = κ * ∫ x, dilatedHermiteFunction c (2 * m) x := by
    simp only [hf]
    rw [integral_const_mul, integral_add_right_eq_self]
  obtain ⟨hfL, hfT⟩ := forall_and.1 (integral_Ioi_eq_and_tailTranslate_eq hc hf)
  obtain ⟨hgL, hgT⟩ := forall_and.1 (integral_Ioi_eq_and_tailTranslate_eq hc hg)
  have hφ (k : ℕ) (t : ℝ) : HasDerivAt (dilatedHermiteFunction c k)
      ((c * √((k : ℝ) / 2)) • dilatedHermiteFunction c (k - 1) t -
        (c * √(((k + 1 : ℕ) : ℝ) / 2)) • dilatedHermiteFunction c (k + 1) t) t := by
    simpa using hasDerivAt_dilatedHermiteFunction c k t
  have hT := hasDerivAt_tailTranslate_dilatedHermiteFunction hc
  have hL := hasDerivAt_integral_Ioi_dilatedHermiteFunction hc
  have hA := hasDerivAt_setIntegral_Iic_dilatedHermiteFunction hc
  have hsT := fun k ↦ (hs k).tailTranslate
  have hAg (t : ℝ) : -∫ x in Ioi t, g x =
      κ • ∫ x in Iic (t + b), dilatedHermiteFunction c (2 * m - 1) x := by
    rw [hgL, setIntegral_Iic_dilatedHermiteFunction, hodd, smul_eq_mul]
    ring
  have hAf (t : ℝ) : 2 * ((∫ x, f x) / 2) - ∫ x in Ioi t, f x =
      κ • ∫ x in Iic (t + b), dilatedHermiteFunction c (2 * m) x := by
    rw [hfL, hd, setIntegral_Iic_dilatedHermiteFunction, smul_eq_mul]
    ring
  have hOT := fun k ↦ hO (hsT k)
  have hK := sum_eq_edgePair rankOneBilin (s := s) hT hT hOT hsT hκ' hgT hfT hgT hfT
  have hX := sum_eq_edgePair (.lsmul ℝ ℝ) (s := s) hφ hT (fun k ↦ hO (hs k)) hsT hκ' hg hf hgT hfT
  have hW := sum_eq_edgePair (.lsmul ℝ ℝ) (s := s) hA hT (isBigO_one_setIntegral_Iic hc) hsT hκ'
    hAg hAf hgT hfT
  have hZ := sum_eq_edgePair (.lsmul ℝ ℝ) (s := s) hL hT (fun k ↦ hO (hs k).integral_Ioi) hsT hκ'
    hgL hfL hgT hfT
  have hp := sum_eq_edgePair (.mul ℝ ℝ) (s := s) hA hφ (isBigO_one_setIntegral_Iic hc) hs hκ'
    hAg hAf hg hf
  have hq := sum_eq_edgePair (.mul ℝ ℝ) (s := s) hL hφ (fun k ↦ hO (hs k).integral_Ioi) hs hκ'
    hgL hfL hg hf
  have hJ : tailTranslate (fun t ↦ ∫ x in Ioi t, f x) s = κ • tailTranslate
      (fun x ↦ ∫ y in Ioi x, dilatedHermiteFunction c (2 * m) y) (s + b) := by
    rw [funext hfL, ((hs _).integral_Ioi.comp_add_const b).tailTranslate_const_mul,
      tailTranslate_comp_add_const (fun t ↦ ∫ x in Ioi t, dilatedHermiteFunction c (2 * m) x)]
  simp only [rankOneBilin_apply] at hK
  simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply'] at hX hW hZ hp hq
  rw [← hK] at hu
  rw [edgeDetOf, ← hK, ← hX, ← hW, ← hZ, ← hp, ← hq, hJ, hgT, hd, hfL, hgL,
    sq_measureReal_eq_mul_edgeDet hm hc hκ ht hu]

end FiniteSize

/-! ### The value of the determinant for the Airy function -/

private theorem edgePair_rankOneBilin_airyAi (s : ℝ) :
    edgePair rankOneBilin (tailTranslate Real.airyAi) (tailTranslate Real.airyAi)
      (tailTranslate Real.airyAi) (tailTranslate Real.airyAi) s = airyGram s := by
  simp only [edgePair, ← two_smul ℝ (rankOneBilin _ _)]
  rw [integral_smul, inv_smul_smul₀ two_ne_zero, airyGram_def]
  rfl

private theorem edgeDetOf_airyAi (s : ℝ) :
    edgeDetOf Real.airyAi Real.airyAi 1 s = Real.exp (-∫ x in Ioi s, hastingsMcLeod x) := by
  have hAi := superexponentialDecay_airyAi
  have hΛ := hAi.integral_Ioi
  have hT := hAi.tailTranslate
  have half {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : ℝ → V}
      (h : ∀ t, u t = (2 : ℝ) • v t) : (2 : ℝ)⁻¹ • ∫ t in Ioi s, u t = ∫ t in Ioi s, v t := by
    rw [funext h, integral_smul, inv_smul_smul₀ two_ne_zero]
  have hX : edgePair (.lsmul ℝ ℝ) Real.airyAi Real.airyAi (tailTranslate Real.airyAi)
      (tailTranslate Real.airyAi) s = airySource s := by
    rw [airySource_def]
    exact half fun t ↦ (two_smul ℝ _).symm
  have hW : edgePair (.lsmul ℝ ℝ) (fun t ↦ -∫ x in Ioi t, Real.airyAi x)
      (fun t ↦ 2 * 1 - ∫ x in Ioi t, Real.airyAi x) (tailTranslate Real.airyAi)
      (tailTranslate Real.airyAi) s = airyPrimitiveSource s := by
    rw [airyPrimitiveSource_def]
    refine half fun t ↦ ?_
    rw [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply, ← add_smul, smul_smul]
    ring_nf
  have hZ : edgePair (.lsmul ℝ ℝ) (fun t ↦ ∫ x in Ioi t, Real.airyAi x)
      (fun t ↦ ∫ x in Ioi t, Real.airyAi x) (tailTranslate Real.airyAi)
      (tailTranslate Real.airyAi) s =
      ∫ t in Ioi s, (∫ x in Ioi t, Real.airyAi x) • tailTranslate Real.airyAi t :=
    half fun t ↦ (two_smul ℝ _).symm
  have hp : edgePair (.mul ℝ ℝ) (fun t ↦ -∫ x in Ioi t, Real.airyAi x)
      (fun t ↦ 2 * 1 - ∫ x in Ioi t, Real.airyAi x) Real.airyAi Real.airyAi s =
      ∫ t in Ioi s, (1 - ∫ x in Ioi t, Real.airyAi x) * Real.airyAi t := by
    refine half fun t ↦ ?_
    rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', smul_eq_mul]
    ring
  have hq : edgePair (.mul ℝ ℝ) (fun t ↦ ∫ x in Ioi t, Real.airyAi x)
      (fun t ↦ ∫ x in Ioi t, Real.airyAi x) Real.airyAi Real.airyAi s =
      ∫ t in Ioi s, (∫ x in Ioi t, Real.airyAi x) * Real.airyAi t :=
    half fun t ↦ (two_smul ℝ _).symm
  rw [edgeDetOf, edgePair_rankOneBilin_airyAi, hX, hW, hZ, hp, hq]
  refine edgeDet_eq (isUnit_one_sub_airyGram s) ?_ ?_
    (exp_neg_integral_hastingsMcLeod_eq_add_inner s)
    (exp_neg_integral_hastingsMcLeod_eq_sub_inner s)
  · rw [airyPrimitiveSource_def, ← hAi.integral_Ioi_tailTranslate]
    simp only [sub_smul, one_smul]
    rw [integral_sub (hT.integrableOn_Ioi s) ((hΛ.smul hT).integrableOn_Ioi s), sub_add_cancel]
  · simp only [sub_mul, one_mul]
    rw [integral_sub (hAi.integrableOn_Ioi s) ((hΛ.mul hAi).integrableOn_Ioi s), sub_add_cancel]

/-! ### The edge scaling -/

section Scaling

variable {ρ : ℝ} {m : ℕ}

/-- The number `ρ = (2m)^{1/6}` satisfies `ρ⁶ = 2m`. -/
private theorem rpow_one_div_six_pow_six (m : ℕ) :
    (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = (2 * m : ℕ) := by
  simpa [one_div] using
    Real.rpow_inv_natCast_pow (2 * m : ℕ).cast_nonneg (by norm_num : (6 : ℕ) ≠ 0)

private theorem sqrt_eq_of_pow_six (hρ : 0 < ρ) (h6 : ρ ^ 6 = (2 * m : ℕ)) :
    √(m : ℝ) = ρ ^ 3 / √2 := by
  have h : (m : ℝ) = (ρ ^ 3 / √2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two, ← pow_mul, h6]
    push_cast
    ring
  rw [h, Real.sqrt_sq (by positivity)]

/-- In the edge scaling, the rescaled Hermite functions are scaled translates of the dilated Hermite
functions with dilation `(√2 ρ)⁻¹`, translated by `2 ρ⁴`, where `ρ = (2m)^{1/6}`. -/
private theorem edgeHermiteFunction_eq (hρ : 0 < ρ) (h6 : ρ ^ 6 = (2 * m : ℕ)) (k : ℕ) (x : ℝ) :
    edgeHermiteFunction k (2 * m) x =
      ρ * dilatedHermiteFunction (√2 * ρ)⁻¹ k (x + 2 * ρ ^ 4) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr : ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 6) = ρ := by
    rw [← h6, one_div, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      Real.pow_rpow_inv_natCast hρ.le (by norm_num)]
  have hr' : ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 12) = √ρ := by
    rw [Real.sqrt_eq_rpow, ← hr, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have harg : √(2 * ((2 * m : ℕ) : ℝ)) + x / (√2 * ρ) = (√2 * ρ)⁻¹ * (x + 2 * ρ ^ 4) := by
    have h : 2 * ((2 * m : ℕ) : ℝ) = (√2 * ρ ^ 3) ^ 2 := by rw [← h6, mul_pow, h2]; ring
    rw [h, Real.sqrt_sq (by positivity)]
    field_simp
    linear_combination ρ ^ 4 * h2
  have hcoef : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √ρ = ρ * √(√2 * ρ)⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, show -(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
    field_simp
  rw [edgeHermiteFunction_def, hr, hr', harg, hcoef, dilatedHermiteFunction_def]
  ring

/-- The determinant of `1 - G` is the distribution function of the largest eigenvalue of the GUE at
the edge. -/
private theorem det_one_sub_gram_eq (hρ : 0 < ρ) (h6 : ρ ^ 6 = (2 * m : ℕ)) (s : ℝ) :
    (1 - gram ℝ fun i : Fin (2 * m) ↦
      tailTranslate (dilatedHermiteFunction (√2 * ρ)⁻¹ i) (s + 2 * ρ ^ 4)).det =
      (gueMeasure (2 * m)).real
        {H | ∀ i, ρ ^ 4 * (selfAdjoint.orderedEigenvalues H i - 2) ≤ s} := by
  set c := (√2 * ρ)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hs := superexponentialDecay_dilatedHermiteFunction hc0
  have hm : √(((2 * m : ℕ) : ℝ) / 2) = ρ ^ 3 / √2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
      sqrt_eq_of_pow_six hρ h6]
  have harg (y : ℝ) : ρ ^ 3 / √2 * (2 + (ρ ^ 4)⁻¹ * y) = c * (y + 2 * ρ ^ 4) := by
    rw [hc]
    field_simp
    ring
  have hker : (fun y z ↦ (ρ ^ 4)⁻¹ * hermiteKernel (2 * m) (2 + (ρ ^ 4)⁻¹ * y)
      (2 + (ρ ^ 4)⁻¹ * z)) = fun y z ↦ ∑ k : Fin (2 * m), dilatedHermiteFunction c k
        (y + 2 * ρ ^ 4) * dilatedHermiteFunction c k (z + 2 * ρ ^ 4) := by
    funext y z
    rw [hermiteKernel_eq_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ (ρ ^ 4)⁻¹ *
      (hermiteEnsembleFunction (2 * m) k _ * hermiteEnsembleFunction (2 * m) k _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hermiteEnsembleFunction_eq_dilatedHermiteFunction, hm]
    simp only [dilatedHermiteFunction_def, harg]
    rw [mul_mul_mul_comm √(ρ ^ 3 / √2), mul_mul_mul_comm √c, Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt hc0.le, ← mul_assoc]
    congr 1
    rw [hc]
    field_simp
  rw [measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_eq_fredholmDet (by positivity),
    hker, fredholmDet_sum_mul fun i j : Fin (2 * m) ↦
      (((hs i).mul (hs j)).comp_add_const (2 * ρ ^ 4)).integrableOn_Ioi s]
  congr 2
  ext i j
  rw [gram_apply, of_apply, (hs i).inner_tailTranslate_tailTranslate (hs j)]
  simp only [← add_assoc]
  rw [integral_comp_add_right_Ioi (fun x ↦ dilatedHermiteFunction c i (x + 2 * ρ ^ 4) *
    dilatedHermiteFunction c j (x + 2 * ρ ^ 4)) 0 s, zero_add]

/-- **The distribution function at `β = 1` in terms of the one at `β = 2`**, at the edge scale for
the even size `2m`, with `ρ = (2m)^{1/6}`. -/
private theorem sq_measureReal_eq_mul_edgeDetOf_edgeHermiteFunction (hm : m ≠ 0) (hρ : 0 < ρ)
    (h6 : ρ ^ 6 = (2 * m : ℕ)) {s : ℝ}
    (hu : IsUnit (1 - edgePair rankOneBilin
      (tailTranslate (edgeHermiteFunction (2 * m - 1) (2 * m)))
      (tailTranslate (edgeHermiteFunction (2 * m) (2 * m)))
      (tailTranslate (edgeHermiteFunction (2 * m - 1) (2 * m)))
      (tailTranslate (edgeHermiteFunction (2 * m) (2 * m))) s)) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, ρ ^ 4 * (x i - 2) ≤ s} ^ 2 =
      (gueMeasure (2 * m)).real {H | ∀ i, ρ ^ 4 * (selfAdjoint.orderedEigenvalues H i - 2) ≤ s} *
        edgeDetOf (edgeHermiteFunction (2 * m) (2 * m)) (edgeHermiteFunction (2 * m - 1) (2 * m))
          ((∫ x, edgeHermiteFunction (2 * m) (2 * m) x) / 2) s := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hset : {x : Fin (2 * m) → ℝ | ∀ i, ρ ^ 4 * (x i - 2) ≤ s} =
      {x | ∀ i, x i ≤ 2 + s / ρ ^ 4} := by
    ext x
    refine forall_congr' fun i ↦ ?_
    rw [← le_div_iff₀' (by positivity), sub_le_iff_le_add']
  rw [hset, ← det_one_sub_gram_eq hρ h6]
  refine sq_measureReal_eq_mul_edgeDetOf hm (by positivity) (κ := ρ) (b := 2 * ρ ^ 4) ?_ ?_
    (edgeHermiteFunction_eq hρ h6 _) (edgeHermiteFunction_eq hρ h6 _) hu
  · rw [sqrt_eq_of_pow_six hρ h6]
    field_simp
    linear_combination h2
  · rw [sqrt_eq_of_pow_six hρ h6]
    field_simp
    ring

private theorem superexponentialDecay_edgeHermiteFunction (hm : m ≠ 0) (k : ℕ) :
    SuperexponentialDecay (edgeHermiteFunction k (2 * m)) := by
  have h0 : (0 : ℝ) < (2 * m : ℕ) := by positivity
  have hρ : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos h0 _
  rw [funext (edgeHermiteFunction_eq hρ (rpow_one_div_six_pow_six m) k)]
  exact ((superexponentialDecay_dilatedHermiteFunction (by positivity) k).comp_add_const
    _).const_smul (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 6))

end Scaling

/-! ### The limit -/

private theorem edgeLimit_edgeHermiteFunction (s : ℝ) :
    EdgeLimit (fun k ↦ edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1))) Real.airyAi s ∧
      EdgeLimit (fun k ↦ edgeHermiteFunction (2 * (k + 1) - 1) (2 * (k + 1))) Real.airyAi s := by
  have hN : Tendsto (fun k : ℕ ↦ 2 * (k + 1)) atTop atTop :=
    (tendsto_id.const_mul_atTop' two_pos).comp (tendsto_add_atTop_nat 1)
  have hp (t : ℝ) : Tendsto (fun k : ℕ ↦ (2 * (k + 1), t)) atTop (atTop ×ˢ 𝓝 t) :=
    hN.prodMk tendsto_const_nhds
  obtain ⟨C, N, hC⟩ := exists_abs_edgeHermiteFunction_le s
  have hC' := hN.eventually (eventually_ge_atTop N)
  exact ⟨⟨fun _ ↦ continuous_edgeHermiteFunction _ _,
      fun t _ ↦ (tendsto_edgeHermiteFunction_self t).comp (hp t),
      C, hC'.mono fun k hk t ht ↦ (hC _ hk t ht).1⟩,
    ⟨fun _ ↦ continuous_edgeHermiteFunction _ _,
      fun t _ ↦ (tendsto_edgeHermiteFunction_pred t).comp (hp t),
      C, hC'.mono fun k hk t ht ↦ (hC _ hk t ht).2⟩⟩

private theorem tendsto_edgeDetOf_edgeHermiteFunction (s : ℝ) :
    (∀ᶠ k : ℕ in atTop, IsUnit (1 - edgePair rankOneBilin
      (tailTranslate (edgeHermiteFunction (2 * (k + 1) - 1) (2 * (k + 1))))
      (tailTranslate (edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1))))
      (tailTranslate (edgeHermiteFunction (2 * (k + 1) - 1) (2 * (k + 1))))
      (tailTranslate (edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1)))) s)) ∧
    Tendsto (fun k : ℕ ↦ edgeDetOf (edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1)))
      (edgeHermiteFunction (2 * (k + 1) - 1) (2 * (k + 1)))
      ((∫ x, edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1)) x) / 2) s) atTop
      (𝓝 (edgeDetOf Real.airyAi Real.airyAi 1 s)) := by
  obtain ⟨hf, hg⟩ := edgeLimit_edgeHermiteFunction s
  have hAi := superexponentialDecay_airyAi
  have hsf (k : ℕ) := superexponentialDecay_edgeHermiteFunction k.succ_ne_zero (2 * (k + 1))
  have hsg (k : ℕ) := superexponentialDecay_edgeHermiteFunction k.succ_ne_zero (2 * (k + 1) - 1)
  have hfT := hf.tailTranslate hsf hAi
  have hgT := hg.tailTranslate hsg hAi
  have hfL := hf.integral_Ioi hsf
  have hgL := hg.integral_Ioi hsg
  have hfJ := hfL.tailTranslate (fun k ↦ (hsf k).integral_Ioi) hAi.integral_Ioi
  have hγ : Tendsto (fun k : ℕ ↦ (∫ x, edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1)) x) / 2)
      atTop (𝓝 1) := by
    have h := (tendsto_rpow_mul_integral_hermiteFunction.comp (tendsto_add_atTop_nat 1)).div_const 2
    rw [div_self two_ne_zero] at h
    refine h.congr fun k ↦ ?_
    rw [Function.comp_apply, integral_edgeHermiteFunction]
    congr 3
    push_cast
    ring
  have hgA : EdgeBounded (fun k t ↦ -∫ x in Ioi t, edgeHermiteFunction (2 * (k + 1) - 1)
      (2 * (k + 1)) x) (fun t ↦ -∫ x in Ioi t, Real.airyAi x) s := by
    obtain ⟨h1, h2, C, hC⟩ := hgL.edgeBounded
    exact ⟨fun k ↦ (h1 k).neg, fun t ht ↦ (h2 t ht).neg, C, hC.mono fun k hk t ht ↦ by
      rw [norm_neg]
      exact hk t ht⟩
  have hfA : EdgeBounded (fun k t ↦ 2 * ((∫ x, edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1)) x) /
      2) - ∫ x in Ioi t, edgeHermiteFunction (2 * (k + 1)) (2 * (k + 1)) x)
      (fun t ↦ 2 * 1 - ∫ x in Ioi t, Real.airyAi x) s := by
    obtain ⟨h1, h2, C, hC⟩ := hfL.edgeBounded
    refine ⟨fun k ↦ continuous_const.sub (h1 k), fun t ht ↦ (hγ.const_mul 2).sub (h2 t ht),
      4 + C, ?_⟩
    filter_upwards [hC, Metric.tendsto_nhds.1 hγ 1 one_pos] with k hk hk' t ht
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hk t ht))
    rw [Real.dist_eq, abs_lt] at hk'
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
  have hK := tendsto_edgePair rankOneBilin hgT.edgeBounded hfT.edgeBounded hgT hfT
  have hu : IsUnit (1 - edgePair rankOneBilin (tailTranslate Real.airyAi)
      (tailTranslate Real.airyAi) (tailTranslate Real.airyAi) (tailTranslate Real.airyAi) s) := by
    rw [edgePair_rankOneBilin_airyAi]
    exact isUnit_one_sub_airyGram s
  refine ⟨(hK.const_sub 1).eventually (Units.isOpen.mem_nhds hu), ?_⟩
  exact tendsto_edgeDet hu hK (tendsto_edgePair _ hg.edgeBounded hf.edgeBounded hgT hfT)
    (tendsto_edgePair _ hgA hfA hgT hfT)
    (tendsto_edgePair _ hgL.edgeBounded hfL.edgeBounded hgT hfT) (hfJ.tendsto s le_rfl)
    (hgT.tendsto s le_rfl) (tendsto_edgePair _ hgA hfA hg hf)
    (tendsto_edgePair _ hgL.edgeBounded hfL.edgeBounded hg hf) hγ (hfL.tendsto s le_rfl)
    (hgL.tendsto s le_rfl)

/-- **The largest particle of the Hermite ensemble at `β = 1` at the soft edge, even size**
(Tracy–Widom). For `N = 2k + 2` particles, the square of the probability that
`N^{2/3} (xᵢ - 2) ≤ s` for all `i` tends to `F₂(s) exp(-∫ₛ^∞ q)`, where `F₂` is the Tracy–Widom
distribution function at `β = 2` and `q` is the Hastings–McLeod function. -/
theorem tendsto_sq_measureReal_hermiteBetaEnsemble_one_even_forall_mul_sub_le (s : ℝ) :
    Tendsto (fun k : ℕ ↦ (hermiteBetaEnsemble 1 (2 * (k + 1))).real
      {x | ∀ i, ((2 * (k + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (x i - 2) ≤ s} ^ 2) atTop
      (𝓝 (tracyWidomTwo s * Real.exp (-∫ x in Ioi s, hastingsMcLeod x))) := by
  obtain ⟨hu, hdet⟩ := tendsto_edgeDetOf_edgeHermiteFunction s
  rw [edgeDetOf_airyAi] at hdet
  have hn : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (by omega : k ≤ 2 * k + 1)) tendsto_id
  have hgue :=
    (tendsto_measureReal_gueMeasure_forall_mul_sub_orderedEigenvalues_le_tracyWidomTwo s).comp hn
  refine (hgue.mul hdet).congr' (hu.mono fun k hk ↦ ?_)
  have h0 : (0 : ℝ) < (2 * (k + 1) : ℕ) := by positivity
  have h4 : ((2 * (k + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) =
      (((2 * (k + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have h1 : ((2 * k + 1 : ℕ) : ℝ) + 1 = (2 * (k + 1) : ℕ) := by
    push_cast
    ring
  simp only [Function.comp_apply, h1, h4]
  rw [sq_measureReal_eq_mul_edgeDetOf_edgeHermiteFunction k.succ_ne_zero
    (Real.rpow_pos_of_pos h0 _) (rpow_one_div_six_pow_six _) hk]
  rfl

end TauCeti.Probability
