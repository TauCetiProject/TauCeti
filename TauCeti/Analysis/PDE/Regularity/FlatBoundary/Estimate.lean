/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.Sobolev.W1p.Localization

/-!
# Quantitative second-order regularity at a flat boundary

The global estimate sums the componentwise Hessian bounds on a half-space. For the local
estimate, first extend the coefficients with a fixed cutoff. Each extended entry is clamped to
the original ellipticity bound before blending with a scalar identity. A second fixed cutoff
takes the solution to the half-space, with its forcing bounded by the norms of the original
forcing and solution. This gives one constant for the selected patch and coefficient bounds,
uniform over the coefficients, forcing and solution.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega H V : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam c₀ : ℝ} {K : ℝ≥0}
  {ν : EuclideanSpace ℝ ι}

/-- The second-order Sobolev norm on a half-space is controlled by the first-order norm and
the scalar forcing. The constant comes from summing the bounds for the Hessian entries. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_halfSpace (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (ha : UniformlyEllipticOn H a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) H)
    {f : Lp ℝ 2 (mu.restrict H)} {u : W1p0 mu H 2}
    (hu : IsWeakSolutionDirichlet a 0 0 f u) :
    ∃ U : Wkp mu H 2 2, Wkp.lowerOrder 1 U = (u : W1p mu H 2) ∧
      ‖U‖ ≤ ‖u‖ + (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 2) ^ 2 *
        (1 + Lam / lam) * ((‖f‖ + K * ‖u‖) / lam) := by
  let b := EuclideanSpace.basisFun ι ℝ
  choose G hGnorm hG using fun i j =>
    ha.exists_norm_le_hasWeakLineDerivOn_gradient_of_halfSpace hν hH hK hu (b j) (b i)
  obtain ⟨U, hU⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn
    (u : W1p mu H 2) b fun i j => ⟨G i j, hG i j⟩
  have hHess := Wkp.norm_iteratedGradient_one_le_sum U b (g := G) (by simpa only [hU] using hG)
  have hlam := ha.pos
  have hLam : 0 ≤ Lam := hlam.le.trans ha.le
  have hentry (i j : ι) : ‖G i j‖ ≤ (Fintype.card ι + 2) ^ 2 * (1 + Lam / lam) *
      ((‖f‖ + K * ‖u‖) / lam) := by
    refine (hGnorm i j).trans ?_
    have hb (k : ι) : ‖b k‖ = 1 := by simp [b]
    rw [hb, hb, one_mul, one_mul]
    have hfactor : 0 ≤ (Fintype.card ι + 2 : ℝ) ^ 2 * (1 + Lam / lam) := by positivity
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left
        (W1p.norm_gradient_le (u : W1p mu H 2)) K.coe_nonneg) _) ha.pos.le) hfactor
  refine ⟨U, hU, ?_⟩
  calc
    ‖U‖ ≤ ‖Wkp.lowerOrder 1 U‖ + ‖Wkp.iteratedGradient 1 U‖ :=
      Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 U
    _ ≤ ‖u‖ + ∑ i, ∑ j, ‖G i j‖ := by
      rw [hU]
      exact add_le_add_right hHess _
    _ ≤ _ := by
      refine add_le_add_right ((Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hentry i j).trans_eq ?_) _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

omit [DecidableEq ι] in
private theorem norm_le_localizedForcing_of_ae_eq_indicator {M N : ℝ} {L : ℝ≥0}
    (hΩH : Omega ≤ H) (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K (fun x => matrixBilinearForm (a x)))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψN : ∀ x, |ψ x| ≤ N)
    (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N) (hL : LipschitzWith L (∇ ψ))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2} {g : Lp ℝ 2 (mu.restrict H)}
    (hg : ∀ᵐ x ∂mu.restrict H, g x = (Omega : Set (EuclideanSpace ℝ ι)).indicator
      (localizedForcing a ψ f u) x) :
    ‖g‖ ≤ N * ‖f‖ + (2 * (M * N) + Fintype.card ι * (K * N + M * L)) * ‖u‖ := by
  have hD := norm_divMatrixGradient_le hM hK hgradN fun x y => by
    simpa only [dist_eq_norm] using hL.dist_le_mul x y
  have hN₀ := (abs_nonneg _).trans (hψN 0)
  classical
  have hM₀ := (norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)
  have hD₀ := (norm_nonneg _).trans (hD 0)
  rw [Lp.norm_def, eLpNorm_congr_ae hg, eLpNorm_indicator_eq_eLpNorm_restrict
    Omega.isOpen.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict Omega.isOpen.measurableSet,
    inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hΩH)]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNorm_localizedForcing_le hM hK.continuous hψ hψN hgradN hD f u)).trans ?_
  rw [add_mul, ← add_assoc]
  exact add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (W1p.norm_value_le u) hD₀)

private theorem exists_norm_le_cutoff_restrictL_of_halfSpace (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hΩH : Omega ≤ H) (hVΩ : V ≤ Omega)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψV : EqOn ψ 1 V) (hψs : tsupport ψ ∩ H ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {N : ℝ} (hN : 0 ≤ N) (hψN : ∀ x, |ψ x| ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (lam Lam M : ℝ) (K : ℝ≥0) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₀ : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn H a lam Lam →
      (∀ x, ‖matrixBilinearForm (a x)‖ ≤ M) →
      LipschitzWith K (fun x => matrixBilinearForm (a x)) →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        W1p.contDiffSMul ψ hψ hN (fun x _ => hψN x) (fun x _ => hgradN x) u ∈
          w1p0Submodule mu Omega 2 →
        ∃ W : Wkp mu V 2 2, Wkp.lowerOrder 1 W = W1p.restrictL hVΩ u ∧
          ‖W‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨L, hL⟩ := (hψ.gradient_right (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport
    hψc.gradient (by simp)
  let A : ℝ := (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 2) ^ 2 * (1 + Lam / lam) / lam
  let B : ℝ := 2 * (M * N) + Fintype.card ι * (K * N + M * L)
  have hLam₀ : 0 ≤ Lam := hlam.le.trans hLam
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2 * N + A * (N + B + K * (2 * N)), by positivity, ?_⟩
  intro a ha hM hK f u hu hmem
  obtain ⟨w, g, hw, hg, hwv, -⟩ :=
    exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem hM hK hΩH hu hψ hψc
      hψs hN _ _ hmem
  have hweq : w = W1p0.extendByZeroL hΩH ⟨_, hmem⟩ := by
    refine Subtype.ext (W1p.ext_value (Lp.ext ?_))
    filter_upwards [hwv, W1p.value_extendByZeroL_contDiffSMul_ae hΩH hψ hN _ _ u hmem]
      with x h₁ h₂
    exact h₁.trans h₂.symm
  have hwle : ‖w‖ ≤ 2 * N * ‖u‖ := by
    rw [hweq, W1p0.norm_extendByZeroL]
    exact W1p.norm_contDiffSMul_le hψ hN _ _ u
  have hgle := norm_le_localizedForcing_of_ae_eq_indicator hΩH hM hK hψ hψN hgradN hL hg
  obtain ⟨U, hU, hUle⟩ := ha.exists_lowerOrder_eq_and_norm_le_of_halfSpace hν hH
    hK.lipschitzOnWith hw
  have hVH := hVΩ.trans hΩH
  refine ⟨Wkp.restrictL hVH 2 U, ?_, (Wkp.norm_restrictL_le hVH 2 U).trans ?_⟩
  · rw [Wkp.lowerOrder_restrictL hVH 1 U, hU]
    rw [Wkp.restrictL_one]
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_restrictL_ae hVH (w : W1p mu H 2),
      W1p.value_restrictL_ae hVΩ u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVH) hwv,
      ae_restrict_mem V.isOpen.measurableSet] with x h₁ h₂ h₃ hx
    refine h₁.trans (h₃.trans ?_)
    rw [indicator_of_mem (hVΩ hx), hψV hx, Pi.one_apply, one_mul]
    exact h₂.symm
  · have h := mul_le_mul_of_nonneg_left
      (add_le_add hgle (mul_le_mul_of_nonneg_left hwle K.coe_nonneg)) hA
    have hterms := add_le_add hwle h
    have hUle' : ‖U‖ ≤ ‖w‖ + A * (‖g‖ + K * ‖w‖) := by
      convert hUle using 1
      simp only [A]
      ring
    refine hUle'.trans (hterms.trans ?_)
    nlinarith [mul_nonneg hA (mul_nonneg hB (norm_nonneg f)),
      mul_nonneg hA (mul_nonneg hN (norm_nonneg u)),
      mul_nonneg hA (mul_nonneg K.coe_nonneg (mul_nonneg hN (norm_nonneg f))),
      mul_nonneg hN (norm_nonneg f)]

omit [DecidableEq ι] in
private theorem exists_bounded_lipschitzWith_matrixBilinearForm_eqOn
    {S : Set (EuclideanSpace ℝ ι)} (hM₀ : 0 ≤ Lam)
    (hM : ∀ x ∈ S, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S) :
    ∃ abar : EuclideanSpace ℝ ι → Matrix ι ι ℝ, EqOn abar a S ∧
      (∀ x, ‖matrixBilinearForm (abar x)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * Lam) ∧
      LipschitzWith (∑ _i : ι, ∑ _j : ι, K) (fun x => matrixBilinearForm (abar x)) := by
  classical
  choose g hgL hgS using fun i j =>
    (lipschitzOnWith_apply_apply_of_matrixBilinearForm hK i j).extend_real
  let g' (i j : ι) (x : EuclideanSpace ℝ ι) := min (max (g i j x) (-Lam)) Lam
  have hentry (x : EuclideanSpace ℝ ι) (hx : x ∈ S) (i j : ι) : |a x i j| ≤ Lam := by
    have h := (matrixBilinearForm (a x)).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [matrixBilinearForm_apply, PiLp.ofLp_single, Matrix.mulVec_single_one,
      single_one_dotProduct, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
    exact h.trans (hM x hx)
  refine ⟨fun x => Matrix.of fun i j => g' i j x, ?_, ?_, ?_⟩
  · intro x hx
    ext i j
    obtain ⟨hl, hu⟩ := abs_le.mp (hentry x hx i j)
    change min (max (g i j x) (-Lam)) Lam = a x i j
    rw [← hgS i j hx, max_eq_left hl, min_eq_left hu]
  · intro x
    refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, Lam := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ =>
          abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · exact lipschitzWith_matrixBilinearForm_of_forall
      (a := fun x => Matrix.of fun i j => g' i j x)
      fun i j => ((hgL i j).max_const (-Lam)).min_const Lam

private theorem exists_bounded_lipschitzWith_extension_of_cutoff
    {S : Set (EuclideanSpace ℝ ι)} {χ : EuclideanSpace ℝ ι → ℝ} {L : ℝ≥0}
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hL : LipschitzWith L χ)
    (hχs : tsupport χ ∩ H ⊆ S) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ K' : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
        UniformlyEllipticOn S a lam Lam →
        LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S →
        ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, UniformlyEllipticOn H a' lam Lam ∧
          (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ M) ∧
          LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          EqOn a' a (S ∩ χ ⁻¹' {1}) := by
  classical
  let B : ℝ := (Fintype.card ι : ℝ) ^ 2 * Lam + lam
  have hLam₀ : 0 ≤ Lam := hlam.le.trans hLam
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(∑ _i : ι, ∑ _j : ι, K) + B.toNNReal * L, lam + B, add_nonneg hlam.le hB, ?_⟩
  intro a ha hK
  obtain ⟨abar, hab, hMbar, hKbar⟩ := exists_bounded_lipschitzWith_matrixBilinearForm_eqOn
    hLam₀ (fun _ hx => ha.opNorm_matrixBilinearForm_le hx) hK
  let C := matrixBilinearForm (lam • (1 : Matrix ι ι ℝ))
  let F := fun x => matrixBilinearForm (abar x) + -C
  let a' := fun x => χ x • abar x + (1 - χ x) • (lam • 1)
  have hC : ‖C‖ ≤ lam :=
    (uniformlyEllipticOn_const_smul_one univ hlam le_rfl le_rfl
      (n := ι) (X := EuclideanSpace ℝ ι)).opNorm_matrixBilinearForm_le (mem_univ 0)
  have hCneg : ‖-C‖ ≤ lam := (ContinuousLinearMap.opNorm_neg C).trans_le hC
  have hF : ∀ x, ‖F x‖ ≤ B := fun x => (norm_add_le (matrixBilinearForm (abar x)) (-C)).trans
    (add_le_add (hMbar x) hCneg)
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hχabs (x) : ‖χ x‖ ≤ 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
    using (hχI x).2
  have hBform : (fun x => matrixBilinearForm (a' x)) = fun x => C + χ x • F x := by
    ext x η ξ
    simp only [a', F, ← show matrixBilinearForm (lam • (1 : Matrix ι ι ℝ)) = C from rfl,
      matrixBilinearForm_add_apply, matrixBilinearForm_smul_apply, add_apply, FunLike.coe_smul,
      FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hT := (ha.congr hab).smul_add_one_sub_smul
    (uniformlyEllipticOn_const_smul_one univ hlam le_rfl hLam)
    (χ := fun x => if x ∈ H then χ x else 0)
    (fun x => by split_ifs <;> simp [hχI x])
    (fun x hx => by
      split_ifs with hxH
      · exact hχ0 x fun hs => hx (hχs ⟨hs, hxH⟩)
      · rfl)
  refine ⟨a', (hT.mono_set (subset_univ H)).congr (fun x hx => ?_), ?_, ?_, ?_⟩
  · have hxH : x ∈ H := hx
    simp only [a', ite_eq_left hxH]
  · intro x
    rw [congrFun hBform x]
    exact (norm_add_le _ _).trans (add_le_add hC
      ((ContinuousLinearMap.opNorm_smul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg (F x)) (hχabs x)).trans (hF x))))
  · have hFL := hKbar.add (LipschitzWith.const (-C))
    have hχF := (holderWith_one.2 hL).smul_of_eq_zero
      (holderOnWith_one.2 hFL.lipschitzOnWith) (Mc := 1)
      (by simpa only [NNReal.coe_one] using hχabs)
      (fun x _ => (hF x).trans (Real.le_coe_toNNReal _)) hχ0
    rw [hBform]
    simpa only [zero_add, add_zero, one_mul] using
      (LipschitzWith.const C).add (holderWith_one.1 hχF)
  · intro x hx
    have hχ1 : χ x = 1 := hx.2
    simp [a', hχ1, hab hx.1]

omit [DecidableEq ι] in
private theorem exists_weakPrincipal_forcing_restrictL {W : Opens (EuclideanSpace ℝ ι)}
    {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hW : W ≤ Omega) (haa' : EqOn a' a W)
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ f' : Lp ℝ 2 (mu.restrict W), ‖f'‖ ≤ ‖f‖ ∧
      ∀ v : W1p0 mu W 2, energyFormH1 a' 0 0 (W1p.restrictL hW u) (v : W1p mu W 2) =
        ∫ x in W, f' x * W1p.value (v : W1p mu W 2) x ∂mu := by
  have hμ : mu.restrict W ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hW) le_rfl
  have hf := (Lp.memLp f).mono_measure hμ
  refine ⟨hf.toLp f, ?_, fun v => ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_def _]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hμ)
  · rw [energyFormH1_restrictL_eq_setIntegral_of_eqOn hW haa' hu v]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => congrArg (· * _) hx.symm)

omit [DecidableEq ι] in
private theorem contDiffSMul_restrictL_mem_w1p0 {U W : Opens (EuclideanSpace ℝ ι)}
    (hWU : (W : Set (EuclideanSpace ℝ ι)) ⊆ U) {u : W1p mu Omega 2}
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ W) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x, |ψ x| ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N) :
    W1p.contDiffSMul ψ hψ hN (fun x _ => hψN x) (fun x _ => hgradN x)
      (W1p.restrictL (inf_le_left : Omega ⊓ W ≤ Omega) u) ∈ w1p0Submodule mu (Omega ⊓ W) 2 := by
  obtain ⟨v, hv⟩ := W1p.exists_w1p0_value_ae_eq_mul_restrictL hWU hu0 hψ hψc hψs
  have heq : W1p.contDiffSMul ψ hψ hN (fun x _ => hψN x) (fun x _ => hgradN x)
      (W1p.restrictL (inf_le_left : Omega ⊓ W ≤ Omega) u) = (v : W1p mu (Omega ⊓ W) 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_contDiffSMul_ae hψ hN (fun x _ => hψN x) (fun x _ => hgradN x)
      (W1p.restrictL (inf_le_left : Omega ⊓ W ≤ Omega) u), hv] with x h₁ h₂
    rw [h₁, h₂, smul_eq_mul]
  exact heq ▸ v.property

/-- **The local `H²` estimate near a flat boundary.** Inside `U`, the open set `Ω` agrees with
the half-space `H`. Fix ellipticity constants `λ, Λ`, a Lipschitz bound `K` for the principal
coefficient in the local patch and a smaller open set `V` compactly contained in `U`. There is one
constant for all coefficients with these bounds and all solutions of
`-div(a ∇u) = f` having zero trace on the flat part, expressed by compactly supported cutoffs
in `U`. The restriction to `Ω ∩ V` has second-order Sobolev norm bounded by
`C (‖f‖_{L²(Ω)} + ‖u‖_{H¹(Ω)})`. In particular `U` and `V` may be two concentric balls
with radii `r < R`, giving an estimate on the smaller half-ball including the flat boundary. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_le_of_halfSpace {U : Opens (EuclideanSpace ℝ ι)}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U)
    (K : ℝ≥0) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ},
      UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x))
        ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
            W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) →
        ∃ W : Wkp mu (Omega ⊓ V) 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u ∧
          ‖W‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨χ, hχ, hχI, hχ1, hχc, hχs⟩ := hV.exists_contDiff_cutoff U.isOpen hVU
  obtain ⟨L, hL⟩ := (hχ.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hχc (by simp)
  let W : Opens (EuclideanSpace ℝ ι) := ⟨interior (χ ⁻¹' {1}), isOpen_interior⟩
  have hWU : (W : Set (EuclideanSpace ℝ ι)) ⊆ U := fun x hx =>
    hχs (subset_tsupport χ (by have h : χ x = 1 := interior_subset hx; simp [h]))
  have hΩWH : Omega ⊓ W ≤ H := fun x hx => (hΩU ▸ ⟨hx.1, hWU hx.2⟩ :
    x ∈ (H : Set (EuclideanSpace ℝ ι)) ∩ U).1
  have hHW : (H : Set (EuclideanSpace ℝ ι)) ∩ W ⊆ (Omega ⊓ W : Opens (EuclideanSpace ℝ ι)) :=
    fun x hx => ⟨(hΩU.symm ▸ ⟨hx.1, hWU hx.2⟩ : x ∈
      (Omega : Set (EuclideanSpace ℝ ι)) ∩ U).1, hx.2⟩
  have hΩV : Omega ⊓ V ≤ Omega ⊓ W := inf_le_inf_left _ (subset_closure.trans hχ1)
  obtain ⟨K', M, hM, hext⟩ := exists_bounded_lipschitzWith_extension_of_cutoff (H := H) (K := K)
    (S := (Omega : Set (EuclideanSpace ℝ ι)) ∩ U)
    (fun x => hχI (mem_range_self x)) hL
    (fun x hx => by
      rw [hΩU]
      exact ⟨hx.2, hχs hx.1⟩) hlam hLam
  obtain ⟨ψ, N, hψ, -, hψ1, hψc, hψs, hN, hψN, hgradN⟩ :=
    hV.exists_contDiff_cutoff_with_bounds W.isOpen hχ1
  obtain ⟨C, hC, hest⟩ := exists_norm_le_cutoff_restrictL_of_halfSpace (mu := mu)
    hν hH hΩWH hΩV hψ hψc (fun _ hx => interior_subset (hψ1 (subset_closure hx.2)))
    (fun x hx => hHW ⟨hx.2, hψs hx.1⟩) hN hψN hgradN lam Lam M K' hlam hLam hM
  refine ⟨C, hC, ?_⟩
  intro a ha hK f u hu hu0
  obtain ⟨a', ha', hM', hK', haa'⟩ := hext ha hK
  have hΩW : Omega ⊓ W ≤ Omega := inf_le_left
  obtain ⟨f', hfle, hf'⟩ := exists_weakPrincipal_forcing_restrictL hΩW
    (fun _ hx => haa' ⟨⟨hx.1, hWU hx.2⟩, interior_subset hx.2⟩) hu
  have hmem := contDiffSMul_restrictL_mem_w1p0 hWU hu0 hψ hψc hψs hN hψN hgradN
  obtain ⟨w, hlow, hle⟩ := hest ha' hM' hK' hf' hmem
  rw [W1p.restrictL_restrictL] at hlow
  exact ⟨w, hlow, hle.trans (mul_le_mul_of_nonneg_left
    (add_le_add hfle (W1p.norm_restrictL_le hΩW u)) hC)⟩

end TauCeti.PDE
