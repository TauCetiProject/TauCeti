/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.PDE.HeatKernel.Generator
import TauCeti.Analysis.PDE.Incompressible.Convective.ProdiSerrin
import TauCeti.Analysis.PDE.Incompressible.Translation
import TauCeti.Analysis.PDE.Incompressible.WeakStrongUniqueness
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Reflexive

/-!
# Regularity of Leray–Hopf solutions in the Prodi–Serrin class

In dimension `d ∈ {2, 3, 4}`, let `u` be a Leray–Hopf solution of the Navier–Stokes equations on
`(a, b)` with viscosity `ν > 0`, no force and initial value `u₀ ∈ H¹_σ`, continuous in `L²` up to
`t = a` and lying in a Prodi–Serrin class `L^q(a, b; Lʳ)`, `2 / q + d / r = 1`, `d < r`. Then `u`
is a strong solution: `∇u ∈ L^∞(a, b; L²)` and `Δu ∈ L²(a, b; L²)`
(`TauCeti.IsLerayHopfSolution.isNavierStokesStrongSolution`).

The proof compares `u` with its translates `u (· + h)`, which are weak solutions with initial value
`u₀ (· + h)` (`TauCeti.IsNavierStokesWeakSolution.translate`). Weak–strong stability with
dissipation (`TauCeti.exists_ae_norm_sub_sq_add_integral_le_mul_exp_of_memLp`) and
`‖u₀ (· + h) - u₀‖₂ ≤ ‖h‖ ‖∇u₀‖₂` give a constant `K` such that for every `h` and almost every `t`

`‖u t (· + h) - u t‖₂² + ν ∫ₐᵗ ‖∇u (· + h) - ∇u‖₂² ≤ K ‖h‖²`.

The first term bounds the difference quotients of `u t`, and bounded difference quotients in `L²`
are weak derivatives
(`TauCeti.HasRNP.exists_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_smul_sub_le`), so
`‖∇u t‖₂` is bounded. The second term and Fatou's lemma bound the difference quotients of
`∇u t` for almost every `t`; they give second weak derivatives of `u t` and with them its Laplacian
(`TauCeti.HasWeakFDerivOn.integral_laplacian_smul_eq_integral_smul_sum`). The Laplacian is
measurable in time because it is the limit of `n (e^{Δ/n} u t - u t)`, the difference quotients of
the heat semigroup (`TauCeti.generator_heatSemigroup_eq_weakLaplacianLp`). The equations are not
regularized.

## Main declarations

* `TauCeti.exists_hasWeakLineDerivOn_of_frequently_norm_translateLp_sub_le`: if the difference
  quotients `(n + 1) (f (· + v / (n + 1)) - f)` of `f ∈ Lᵖ`, `1 < p`, with values in a
  finite-dimensional space, are bounded in `Lᵖ` for infinitely many `n`, then `f` has a weak
  derivative along `v`.
* `TauCeti.IsLerayHopfSolution.isNavierStokesStrongSolution`: Leray–Hopf solutions in the
  Prodi–Serrin class with initial value in `H¹_σ` are strong solutions.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter Topology TopologicalSpace SolenoidalW1p
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Difference quotients -/

/-- **Bounded difference quotients along `1 / (n + 1)` are weak derivatives.** Let `X` be
finite-dimensional, `1 < p`, `f ∈ Lᵖ(E; X)` and `v ∈ E`. If
`(n + 1) ‖f (· + v / (n + 1)) - f‖_p ≤ M` for infinitely many `n`, then `f` has a weak derivative
`g` along `v` on the whole space, with `‖g‖_p ≤ M`. -/
theorem exists_hasWeakLineDerivOn_of_frequently_norm_translateLp_sub_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (f : Lp X p (volume : Measure E)) (v : E) {M : ℝ}
    (hM : ∃ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) * ‖(volume : Measure E).translateLp p ((1 / ((n : ℝ) + 1)) • v) f - f‖ ≤ M) :
    ∃ g : E → X, MemLp g p volume ∧ eLpNorm g p volume ≤ ENNReal.ofReal M ∧
      HasWeakLineDerivOn volume ⊤ f g v := by
  have hX : HasRNP X := hasRNP_of_surjective_inclusionInDoubleDual (𝕜 := ℝ)
    surjective_inclusionInDoubleDual_of_finiteDimensional
  have hs : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n ↦ mem_compl_singleton_iff.2 (by positivity)⟩
  refine hX.exists_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_smul_sub_le hp
    ((Lp.memLp f).locallyIntegrable hp.le) v M.toNNReal (hs.frequently (hM.mono fun n hn ↦ ?_))
  have hfun : (fun x ↦ (1 / ((n : ℝ) + 1))⁻¹ • (f (x + (1 / ((n : ℝ) + 1)) • v) - f x)) =
      ((n : ℝ) + 1) • fun x ↦ f (x + (1 / ((n : ℝ) + 1)) • v) - f x := by
    ext x
    rw [one_div, inv_inv, Pi.smul_apply]
  rw [hfun, eLpNorm_const_smul, ← Measure.enorm_translateLp_sub, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal hn

/-- The `Lᵖ` norm of a field of linear maps is at most the sum of the `Lᵖ` norms of its values on
an orthonormal basis. -/
private theorem eLpNorm_le_sum_eLpNorm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (G : Lp (E →L[ℝ] F) p (volume : Measure E)) :
    eLpNorm G p volume ≤ ∑ i, eLpNorm (fun x ↦ G x (b i)) p volume :=
  calc eLpNorm G p volume ≤ eLpNorm (∑ i, fun x ↦ ‖G x (b i)‖) p volume := by
        refine eLpNorm_mono (Lp.aestronglyMeasurable G) fun x ↦ ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        exact (G x).opNorm_le_sum_norm_apply_orthonormalBasis b
    _ ≤ ∑ i, eLpNorm (fun x ↦ ‖G x (b i)‖) p volume := eLpNorm_sum_le Fact.out
    _ = ∑ i, eLpNorm (fun x ↦ G x (b i)) p volume := Finset.sum_congr rfl fun i _ ↦
        eLpNorm_norm _ ((Lp.aestronglyMeasurable G).apply_continuousLinearMap (b i))

/-! ### Bounds holding at almost every time -/

/-- A bound at almost every time of `(a, b)` for a function continuous on `[a, b]` holds at `b`. -/
private theorem le_of_ae_restrict_Ioo {a b c : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (h : ∀ᵐ t ∂volume.restrict (Ioo a b), F t ≤ c) : F b ≤ c := by
  have hS : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ Icc a b ∩ F ⁻¹' Iic c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h] with t ht htc
    exact ⟨Ioo_subset_Icc_self ht, htc⟩
  exact (closure_minimal subset_rfl (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    (Icc_subset_closure_of_ae_restrict_Ioo hab hS (right_mem_Icc.2 hab.le))).2

/-! ### Comparison with translates -/

variable {ν a b : ℝ} {v₀ : SolenoidalW1p E 2 (volume : Measure E)}
  {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- The distance from `u ∈ H¹_σ` to its translate is the `L²` norm of `u (· + h) - u`. -/
private theorem norm_toLpL_sub_toLpL_translateL (h : E) (u : SolenoidalW1p E 2 volume) :
    ‖toLpL E 2 volume u - toLpL E 2 volume (translateL E 2 h u)‖ =
      ‖(volume : Measure E).translateLp 2 h (toLpL E 2 volume u) -
        (toLpL E 2 volume u : Lp E 2 (volume : Measure E))‖ := by
  rw [← Submodule.norm_coe, Submodule.coe_sub, coe_toLpL_translateL, norm_sub_rev]

/-- The gradient differences `∇u (· + h) - ∇u` of a path in `L²(a, b; H¹_σ)` are square-integrable
in time. -/
private theorem integrableOn_norm_translateLp_weakFDerivL_sub_sq
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) (h : E) :
    IntegrableOn (fun s ↦ ‖(volume : Measure E).translateLp 2 h (weakFDerivL E 2 volume (v s)) -
      weakFDerivL E 2 volume (v s)‖ ^ 2) (Ioo a b) := by
  have hG := (weakFDerivL E 2 volume).lipschitzWith.comp_memLp (map_zero _) hv
  have hτ := ((volume.translateLp 2 h).lipschitzWith.comp_memLp (map_zero _) hG).sub hG
  exact (memLp_two_iff_integrable_sq_norm hτ.aestronglyMeasurable).1 hτ

/-- The gradient form of `u - u (· + h)` for a path `u` in `L²(a, b; H¹_σ)` is integrable in
time. -/
private theorem integrableOn_gradientForm_sub_translateL
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) (h : E) :
    IntegrableOn (fun s ↦ gradientForm volume (v s - translateL E 2 h (v s))
      (v s - translateL E 2 h (v s))) (Ioo a b) := by
  have hz : MemLp (fun s ↦ v s - translateL E 2 h (v s)) 2 (volume.restrict (Ioo a b)) :=
    hv.sub ((translateL E 2 h).lipschitzWith.comp_memLp (map_zero _) hv)
  refine (((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).1 hz).const_mul
    ‖gradientForm (volume : Measure E)‖).mono'
    ((gradientForm volume).aestronglyMeasurable_comp₂ hz.aestronglyMeasurable
      hz.aestronglyMeasurable) (.of_forall fun s ↦ ?_)
  rw [sq, ← mul_assoc]
  exact (gradientForm volume).le_opNorm₂ _ _

/-- **Translates stay close.** Under the hypotheses of
`TauCeti.IsLerayHopfSolution.isNavierStokesStrongSolution` there is `K` such that for every
`h ∈ E` and almost every `t ∈ (a, b)`,
`‖u t - u t (· + h)‖₂² + ν ∫ₐᵗ ‖∇(u - u (· + h))‖² ≤ K ‖h‖²`. -/
private theorem exists_ae_norm_sub_translateL_sq_add_integral_le
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0} (hd : finrank ℝ E ∈ Icc 2 4)
    (hr : (finrank ℝ E : ℝ≥0∞) < r) (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1)
    (hν : 0 < ν) (hab : a < b) (hv : IsLerayHopfSolution ν 0 (toLpL E 2 volume v₀) a b v)
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (hwv : (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (hw₀ : w a = toLpL E 2 volume v₀) {W : ℝ → Lp E r (volume : Measure E)}
    (hW : MemLp W q (volume.restrict (Ioo a b)))
    (hvW : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] W t) :
    ∃ K : ℝ, ∀ h : E, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 volume (v t) - toLpL E 2 volume (translateL E 2 h (v t))‖ ^ 2 +
        ν * ∫ s in a..t, gradientForm volume (v s - translateL E 2 h (v s))
          (v s - translateL E 2 h (v s)) ≤ K * ‖h‖ ^ 2 := by
  obtain ⟨C, hC₀, hC⟩ := exists_ae_norm_sub_sq_add_integral_le_mul_exp_of_memLp hd hr hqr
  have hq : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_zero_of_prodiSerrin hr hqr
  have hIi : IntervalIntegrable (fun s ↦ ‖W s‖ ^ (q : ℝ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    have := hW.integrable_norm_rpow hq ENNReal.coe_ne_top
    rw [ENNReal.coe_toReal] at this
    exact this
  refine ⟨‖weakFDerivL E 2 volume v₀‖ ^ 2 *
    Real.exp (C * ν ^ (1 - (q : ℝ)) * ∫ s in a..b, ‖W s‖ ^ (q : ℝ)), fun h ↦ ?_⟩
  have hvh : IsNavierStokesWeakSolution ν 0 (translateSolenoidalLpL E 2 h (toLpL E 2 volume v₀))
      a b (fun t ↦ translateL E 2 h (v t)) := by
    convert hv.toIsNavierStokesWeakSolution.translate hd hab h integrableOn_zero hw hwv hw₀ using 1
    ext1 t
    simp
  have hWh : MemLp (fun t ↦ volume.translateLp r h (W t)) q (volume.restrict (Ioo a b)) :=
    (volume.translateLp r h).lipschitzWith.comp_memLp (map_zero _) hW
  have hvhW : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (translateL E 2 h (v t)) : Lp E 2 (volume : Measure E)) =ᵐ[volume]
        volume.translateLp r h (W t) := by
    filter_upwards [hvW] with t ht
    rw [coe_toLpL_translateL]
    exact coeFn_translateLp_ae_eq h ht
  -- The initial values are `‖h‖ ‖∇u₀‖` apart.
  have hdat : ‖toLpL E 2 volume v₀ - translateSolenoidalLpL E 2 h (toLpL E 2 volume v₀)‖ ≤
      ‖h‖ * ‖weakFDerivL E 2 volume v₀‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sub, coe_translateSolenoidalLpL_apply, norm_sub_rev]
    exact norm_translateLp_toLpL_sub_le h v₀
  filter_upwards [hC hν hv hvh integrableOn_zero hWh hvhW, ae_restrict_mem measurableSet_Ioo]
    with t ht hmem
  refine ht.trans ?_
  simp_rw [LinearIsometryEquiv.norm_map]
  have hint : ∫ s in a..t, ‖W s‖ ^ (q : ℝ) ≤ ∫ s in a..b, ‖W s‖ ^ (q : ℝ) :=
    intervalIntegral.integral_mono_interval le_rfl hmem.1.le hmem.2.le
      (.of_forall fun s ↦ Real.rpow_nonneg (norm_nonneg _) _) hIi
  calc _ ≤ (‖h‖ * ‖weakFDerivL E 2 volume v₀‖) ^ 2 *
        Real.exp (C * ν ^ (1 - (q : ℝ)) * ∫ s in a..b, ‖W s‖ ^ (q : ℝ)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdat 2) (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left hint (mul_nonneg hC₀ (Real.rpow_nonneg hν.le _))))
          (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-! ### The gradient is bounded -/

/-- **The gradient lies in `L^∞(a, b; L²)`.** -/
private theorem memLp_weakFDerivL_top_of_forall_ae_le (hν : 0 < ν)
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) {K : ℝ}
    (hK : ∀ h : E, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 volume (v t) - toLpL E 2 volume (translateL E 2 h (v t))‖ ^ 2 +
        ν * ∫ s in a..t, gradientForm volume (v s - translateL E 2 h (v s))
          (v s - translateL E 2 h (v s)) ≤ K * ‖h‖ ^ 2) :
    MemLp (fun t ↦ weakFDerivL E 2 volume (v t)) ∞ (volume.restrict (Ioo a b)) := by
  set e := stdOrthonormalBasis ℝ E
  refine memLp_top_of_bound ((weakFDerivL E 2 volume).continuous.comp_aestronglyMeasurable
    hv.aestronglyMeasurable) (finrank ℝ E * √K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_all_iff.2 fun n : ℕ ↦ ae_all_iff.2 fun i ↦ hK ((1 / ((n : ℝ) + 1)) • e i)] with t ht hn
  -- Each derivative `∂ᵢ u t` has `L²` norm at most `√K`.
  have hi (i) : eLpNorm (fun x ↦ weakFDerivL E 2 volume (v t) x (e i)) 2 volume ≤
      ENNReal.ofReal √K := by
    have hfr (n : ℕ) : ((n : ℝ) + 1) * ‖(volume : Measure E).translateLp 2
        ((1 / ((n : ℝ) + 1)) • e i) (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) -
        (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))‖ ≤ √K := by
      have h1 := hn n i
      have h2 : 0 ≤ ν * ∫ s in a..t, gradientForm volume
          (v s - translateL E 2 ((1 / ((n : ℝ) + 1)) • e i) (v s))
          (v s - translateL E 2 ((1 / ((n : ℝ) + 1)) • e i) (v s)) :=
        mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦
          gradientForm_self_nonneg _)
      rw [norm_toLpL_sub_toLpL_translateL, norm_smul, e.orthonormal.1 i, mul_one,
        Real.norm_of_nonneg (by positivity)] at h1
      set D := ‖volume.translateLp 2 ((1 / ((n : ℝ) + 1)) • e i)
        (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) -
        (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E))‖
      have h3 : (((n : ℝ) + 1) * D) ^ 2 ≤ K := by
        have : D ^ 2 ≤ K * (1 / ((n : ℝ) + 1)) ^ 2 := by linarith
        calc (((n : ℝ) + 1) * D) ^ 2 = ((n : ℝ) + 1) ^ 2 * D ^ 2 := by ring
          _ ≤ ((n : ℝ) + 1) ^ 2 * (K * (1 / ((n : ℝ) + 1)) ^ 2) := by gcongr
          _ = K := by field_simp
      calc ((n : ℝ) + 1) * D = √((((n : ℝ) + 1) * D) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √K := Real.sqrt_le_sqrt h3
    obtain ⟨g, -, hgK, hg⟩ := exists_hasWeakLineDerivOn_of_frequently_norm_translateLp_sub_le
      ENNReal.one_lt_two _ (e i) (.of_forall hfr)
    have hae := ((hasWeakFDerivOn (v t)).hasWeakLineDerivOn (e i)).ae_eq hg
    rw [Measure.restrict_coe_opens_top] at hae
    rwa [eLpNorm_congr_ae hae]
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((eLpNorm_le_sum_eLpNorm_apply e _).trans ?_)
  calc ∑ i, eLpNorm (fun x ↦ weakFDerivL E 2 volume (v t) x (e i)) 2 volume
      ≤ ∑ _i : Fin (finrank ℝ E), ENNReal.ofReal √K := Finset.sum_le_sum fun i _ ↦ hi i
    _ = ENNReal.ofReal (finrank ℝ E * √K) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-! ### The Laplacian is square-integrable -/

/-- The time integral of the squared gradient differences is at most `K ‖h‖² / ν`. -/
private theorem integral_norm_translateLp_weakFDerivL_sub_sq_le (hν : 0 < ν) (hab : a < b)
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) {K : ℝ} {h : E}
    (hK : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 volume (v t) - toLpL E 2 volume (translateL E 2 h (v t))‖ ^ 2 +
        ν * ∫ s in a..t, gradientForm volume (v s - translateL E 2 h (v s))
          (v s - translateL E 2 h (v s)) ≤ K * ‖h‖ ^ 2) :
    ∫ s in a..b, ‖(volume : Measure E).translateLp 2 h (weakFDerivL E 2 volume (v s)) -
      weakFDerivL E 2 volume (v s)‖ ^ 2 ≤ K * ‖h‖ ^ 2 / ν := by
  set φ : ℝ → ℝ := fun s ↦ ‖(volume : Measure E).translateLp 2 h (weakFDerivL E 2 volume (v s)) -
    weakFDerivL E 2 volume (v s)‖ ^ 2
  have hφ : IntegrableOn φ (Ioo a b) := integrableOn_norm_translateLp_weakFDerivL_sub_sq hv h
  have hψ := integrableOn_gradientForm_sub_translateL hv h
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
    (f := φ) (by rw [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hφ)
  rw [uIcc_of_le hab.le] at hc
  refine le_of_ae_restrict_Ioo hab hc ?_
  filter_upwards [hK, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hle : ν * ∫ s in a..t, φ s ≤ ν * ∫ s in a..t, gradientForm volume
      (v s - translateL E 2 h (v s)) (v s - translateL E 2 h (v s)) := by
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hmem.1.le
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmem.1.le).2
        (hφ.mono_set (Ioo_subset_Ioo_right hmem.2.le)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmem.1.le).2
        (hψ.mono_set (Ioo_subset_Ioo_right hmem.2.le))) fun s _ ↦ ?_) hν.le
    have := norm_weakFDerivL_sq_le_gradientForm (μ := volume) (v s - translateL E 2 h (v s))
    rwa [map_sub, weakFDerivL_translateL, norm_sub_rev] at this
  rw [le_div_iff₀' hν]
  nlinarith [sq_nonneg ‖toLpL E 2 volume (v t) - toLpL E 2 volume (translateL E 2 h (v t))‖]

/-- **The Laplacian from difference quotients of the gradient.** Let `u ∈ H¹_σ`, let `e` be an
orthonormal basis and `0 ≤ M`. If `∑ᵢ (n + 1)² ‖∇u (· + eᵢ / (n + 1)) - ∇u‖₂² ≤ M` for
infinitely many `n`, then `Δu ∈ L²` with `‖Δu‖₂ ≤ d √M`. -/
private theorem exists_mem_graph_weakLaplacianLp_of_frequently
    (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (u : SolenoidalW1p E 2 volume) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∃ᶠ n : ℕ in atTop, ∑ i, ENNReal.ofReal (((n : ℝ) + 1) ^ 2 *
      ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i)
        (weakFDerivL E 2 volume u) - weakFDerivL E 2 volume u‖ ^ 2) ≤ ENNReal.ofReal M) :
    ∃ y : Lp E 2 (volume : Measure E),
      ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), y) ∈ (weakLaplacianLp E E 2).graph ∧
        ‖y‖ ≤ finrank ℝ E * √M := by
  set G := weakFDerivL E 2 volume u
  -- Second derivatives `∂ᵢ∇u` with `L²` norm at most `√M`.
  have hfreq (i) : ∃ᶠ n : ℕ in atTop, ((n : ℝ) + 1) *
      ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i) G - G‖ ≤ √M := by
    refine hM.mono fun n hn ↦ ?_
    have h1 := (Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 2 *
      ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i) G - G‖ ^ 2))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans hn
    rw [ENNReal.ofReal_le_ofReal_iff hM₀, ← mul_pow] at h1
    exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt h1)
  choose H hHm hHM hH using fun i ↦
    exists_hasWeakLineDerivOn_of_frequently_norm_translateLp_sub_le ENNReal.one_lt_two G (e i)
      (hfreq i)
  have hg (i) : HasWeakLineDerivOn volume ⊤ (fun x ↦ G x (e i)) (fun x ↦ H i x (e i)) (e i) :=
    (hH i).clm_comp (ContinuousLinearMap.apply ℝ E (e i))
  have hgm (i) : MemLp (fun x ↦ H i x (e i)) 2 volume :=
    (ContinuousLinearMap.apply ℝ E (e i)).lipschitzWith.comp_memLp (map_zero _) (hHm i)
  have hym : MemLp (fun x ↦ ∑ i, H i x (e i)) 2 volume := memLp_finsetSum _ fun i _ ↦ hgm i
  refine ⟨hym.toLp _, mem_graph_weakLaplacianLp_iff.2 fun φ ↦ ?_, ?_⟩
  · rw [(hasWeakFDerivOn u).integral_laplacian_smul_eq_integral_smul_sum e
      (g := fun i x ↦ H i x (e i)) hg φ]
    exact integral_congr_ae (hym.coeFn_toLp.mono fun x hx ↦ by simp only [hx])
  rw [Lp.norm_def, eLpNorm_congr_ae hym.coeFn_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hsum : (fun x ↦ ∑ i, H i x (e i)) = ∑ i, fun x ↦ H i x (e i) := by
    ext x
    simp only [Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  calc ∑ i, eLpNorm (fun x ↦ H i x (e i)) 2 volume
      ≤ ∑ _i : Fin (finrank ℝ E), ENNReal.ofReal √M := Finset.sum_le_sum fun i _ ↦
        (eLpNorm_mono ((hHm i).aestronglyMeasurable.apply_continuousLinearMap (e i)) fun x ↦ by
          simpa [e.orthonormal.1 i] using (H i x).le_opNorm (e i)).trans (hHM i)
    _ = ENNReal.ofReal (finrank ℝ E * √M) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Fatou's lemma for the difference quotients of the gradient.** The `liminf` `Λ` of the
squared difference quotients of `∇v` along `eᵢ / (n + 1)` has finite integral over `(a, b)`, and
at almost every time they are at most `Λ + 1` for infinitely many `n`. -/
private theorem exists_lintegral_lt_top_and_frequently_le (hν : 0 < ν) (hab : a < b)
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) {K : ℝ}
    (hK : ∀ h : E, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 volume (v t) - toLpL E 2 volume (translateL E 2 h (v t))‖ ^ 2 +
        ν * ∫ s in a..t, gradientForm volume (v s - translateL E 2 h (v s))
          (v s - translateL E 2 h (v s)) ≤ K * ‖h‖ ^ 2)
    (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) :
    ∃ Λ : ℝ → ℝ≥0∞, ∫⁻ t in Ioo a b, Λ t < ∞ ∧ ∀ᵐ t ∂volume.restrict (Ioo a b), Λ t < ∞ ∧
      ∃ᶠ n : ℕ in atTop, ∑ i, ENNReal.ofReal (((n : ℝ) + 1) ^ 2 *
        ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i)
          (weakFDerivL E 2 volume (v t)) - weakFDerivL E 2 volume (v t)‖ ^ 2) ≤
        ENNReal.ofReal ((Λ t).toReal + 1) := by
  have hG : AEStronglyMeasurable (fun t ↦ weakFDerivL E 2 volume (v t))
      (volume.restrict (Ioo a b)) :=
    (weakFDerivL E 2 volume).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable
  set Ψ : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ∑ i, ENNReal.ofReal (((n : ℝ) + 1) ^ 2 *
    ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i)
      (weakFDerivL E 2 volume (v t)) - weakFDerivL E 2 volume (v t)‖ ^ 2) with hΨdef
  have hterm (n : ℕ) (i : Fin (finrank ℝ E)) : AEMeasurable (fun t ↦ ENNReal.ofReal
      (((n : ℝ) + 1) ^ 2 * ‖(volume : Measure E).translateLp 2 ((1 / ((n : ℝ) + 1)) • e i)
        (weakFDerivL E 2 volume (v t)) - weakFDerivL E 2 volume (v t)‖ ^ 2))
      (volume.restrict (Ioo a b)) :=
    ((((volume.translateLp 2 ((1 / ((n : ℝ) + 1)) • e i)).continuous.comp_aestronglyMeasurable
      hG).sub hG).norm.pow 2 |>.const_mul _).aemeasurable.ennreal_ofReal
  have hΨm (n) : AEMeasurable (Ψ n) (volume.restrict (Ioo a b)) :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hterm n i
  have hΨ (n) : ∫⁻ t in Ioo a b, Ψ n t ≤ finrank ℝ E * ENNReal.ofReal (K / ν) := by
    simp only [hΨdef]
    rw [lintegral_finsetSum' _ fun i _ ↦ hterm n i]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hφ := integrableOn_norm_translateLp_weakFDerivL_sub_sq hv ((1 / ((n : ℝ) + 1)) • e i)
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.const_mul hφ _)
      (.of_forall fun _ ↦ by positivity), integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (integral_norm_translateLp_weakFDerivL_sub_sq_le hν hab hv (hK _))
      (by positivity)).trans_eq ?_)
    rw [norm_smul, e.orthonormal.1 i, mul_one, Real.norm_of_nonneg (by positivity)]
    field_simp
  set Λ : ℝ → ℝ≥0∞ := fun t ↦ liminf (fun n ↦ Ψ n t) atTop
  have hΛ : ∫⁻ t in Ioo a b, Λ t ≤ finrank ℝ E * ENNReal.ofReal (K / ν) :=
    (lintegral_liminf_le' hΨm).trans (liminf_le_of_frequently_le' (.of_forall hΨ))
  refine ⟨Λ, hΛ.trans_lt (by finiteness), ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.liminf hΨm)
    (ne_top_of_le_ne_top (by finiteness) hΛ)] with t ht
  have hlt : Λ t < ENNReal.ofReal ((Λ t).toReal + 1) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt ht.ne]
    linarith
  exact ⟨ht, (frequently_lt_of_liminf_lt (h := hlt)).mono fun n hn ↦ hn.le⟩

/-- A function with `‖L t‖ ≤ c √(Λ t + 1)` almost everywhere on `(a, b)`, for some `Λ` with
finite integral, lies in `L²(a, b)`. -/
private theorem memLp_two_of_norm_le_mul_sqrt {F : Type*} [NormedAddCommGroup F] {L : ℝ → F}
    {Λ : ℝ → ℝ≥0∞} {c : ℝ} (hLm : AEStronglyMeasurable L (volume.restrict (Ioo a b)))
    (hΛ : ∫⁻ t in Ioo a b, Λ t < ∞)
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b), Λ t < ∞ ∧ ‖L t‖ ≤ c * √((Λ t).toReal + 1)) :
    MemLp L 2 (volume.restrict (Ioo a b)) := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hLm, ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  calc ∫⁻ t in Ioo a b, ‖L t‖ₑ ^ 2
      ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (c ^ 2) * (Λ t + 1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hle] with t ht
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_toReal ht.1.ne, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖L t‖ ^ 2 ≤ (c * √((Λ t).toReal + 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ht.2 2
          _ = c ^ 2 * ((Λ t).toReal + 1) := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
          setLIntegral_const, one_mul, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.2 ⟨hΛ, ENNReal.ofReal_lt_top⟩)

/-- **The Laplacian lies in `L²(a, b; L²)`.** -/
private theorem exists_memLp_laplacian_of_forall_ae_le (hν : 0 < ν) (hab : a < b)
    (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hvm : AEStronglyMeasurable (fun t ↦ (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)))
      (volume.restrict (Ioo a b))) {K : ℝ}
    (hK : ∀ h : E, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖toLpL E 2 volume (v t) - toLpL E 2 volume (translateL E 2 h (v t))‖ ^ 2 +
        ν * ∫ s in a..t, gradientForm volume (v s - translateL E 2 h (v s))
          (v s - translateL E 2 h (v s)) ≤ K * ‖h‖ ^ 2) :
    ∃ L : ℝ → Lp E 2 (volume : Measure E), MemLp L 2 (volume.restrict (Ioo a b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), ((toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)),
        L t) ∈ (weakLaplacianLp E E 2).graph := by
  set e := stdOrthonormalBasis ℝ E
  obtain ⟨Λ, hΛ, hΛfr⟩ := exists_lintegral_lt_top_and_frequently_le hν hab hv hK e
  -- The Laplacian is the limit of the difference quotients of the heat semigroup.
  have hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  set g : ℕ → ℝ → Lp E 2 (volume : Measure E) := fun n t ↦ (1 / (1 / ((n : ℝ) + 1))) •
    ((heatSemigroup (E := E) (F := E) hp).realOperator (1 / ((n : ℝ) + 1))
      (toLpL E 2 volume (v t)) - (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)))
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) (volume.restrict (Ioo a b)) :=
    ((((heatSemigroup (E := E) (F := E) hp).realOperator
      (1 / ((n : ℝ) + 1))).continuous.comp_aestronglyMeasurable hvm).sub hvm).const_smul
      (1 / (1 / ((n : ℝ) + 1)))
  have hτ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
  set L : ℝ → Lp E 2 (volume : Measure E) := fun t ↦ limUnder atTop fun n ↦ g n t
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ g n t) atTop (𝓝 (L t)) ∧
      ((toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph ∧
      (Λ t < ∞ ∧ ‖L t‖ ≤ finrank ℝ E * √((Λ t).toReal + 1)) := by
    filter_upwards [hΛfr] with t ht
    obtain ⟨y, hy, hyM⟩ :=
      exists_mem_graph_weakLaplacianLp_of_frequently e (v t) (by positivity) ht.2
    have hT : Tendsto (fun n ↦ g n t) atTop (𝓝 y) :=
      ((heatSemigroup (E := E) (F := E) hp).mem_graph_generator_iff_tendsto.1
        (by rwa [generator_heatSemigroup_eq_weakLaplacianLp])).comp hτ
    rw [show L t = y from hT.limUnder_eq]
    exact ⟨hT, hy, ht.1, hyM⟩
  exact ⟨L, memLp_two_of_norm_le_mul_sqrt
    (aestronglyMeasurable_of_tendsto_ae atTop hgm (hgood.mono fun t ht ↦ ht.1)) hΛ
    (hgood.mono fun t ht ↦ ht.2.2), hgood.mono fun t ht ↦ ht.2.1⟩

/-! ### The regularity theorem -/

/-- **Leray–Hopf solutions in the Prodi–Serrin class with `H¹` initial values are strong.** In
dimension `d ∈ {2, 3, 4}`, let `d < r ≤ ∞` and `2 / q + d / r = 1`. Let `u` be a Leray–Hopf
solution on `(a, b)` with viscosity `ν > 0`, no force and initial value `u₀ ∈ H¹_σ`, let `u` agree
almost everywhere on `(a, b)` with a path `w` in `L²` continuous on `[a, b]` with `w a = u₀`, and
with a path `W ∈ L^q(a, b; Lʳ)`. Then `u` is a strong solution:
`∇u ∈ L^∞(a, b; L²)` and `Δu ∈ L²(a, b; L²)`. -/
theorem IsLerayHopfSolution.isNavierStokesStrongSolution {r : ℝ≥0∞} [Fact (1 ≤ r)] {q : ℝ≥0}
    (hd : finrank ℝ E ∈ Icc 2 4) (hr : (finrank ℝ E : ℝ≥0∞) < r)
    (hqr : 2 / (q : ℝ) + finrank ℝ E / r.toReal = 1) (hν : 0 < ν) (hab : a < b)
    (hv : IsLerayHopfSolution ν 0 (toLpL E 2 volume v₀) a b v)
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (hwv : (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (hw₀ : w a = toLpL E 2 volume v₀) {W : ℝ → Lp E r (volume : Measure E)}
    (hW : MemLp W q (volume.restrict (Ioo a b)))
    (hvW : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] W t) :
    IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b v := by
  obtain ⟨K, hK⟩ :=
    exists_ae_norm_sub_translateL_sq_add_integral_le hd hr hqr hν hab hv hw hwv hw₀ hW hvW
  exact ⟨hv.toIsNavierStokesWeakSolution, memLp_weakFDerivL_top_of_forall_ae_le hν hv.memLp hK,
    exists_memLp_laplacian_of_forall_ae_le hν hab hv.memLp hv.memLp_top.aestronglyMeasurable hK⟩

end TauCeti
