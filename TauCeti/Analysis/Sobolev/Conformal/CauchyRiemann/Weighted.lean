/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Regularity
public import TauCeti.Analysis.Sobolev.Conformal.Height
import TauCeti.MeasureTheory.Function.Holder

/-!
# From `L²` to `Lᵖ` estimates by exponential weights

Let `τ` be a height function (`TauCeti.ConformalSobolev.IsHeight`) for a conformal metric on an open
set `U` of the plane, and let `M` be a bounded coefficient field on jets such that, for a subset `K`
of `U`, weak jets `h = (ξ, ξ_s, ξ_t)` in `L²` satisfy

`‖h‖₂ ≤ C₂ (‖M h‖₂ + ‖ξ‖_{L²(K)})`.

This file draws two consequences for weak jets in `Lᵖ`, `2 ≤ p < ∞`.

* **The estimate in `Lᵖ`.** The `L²` estimate holds for the products of all the norms with the
  exponential weights `w_{δ,x}` (`TauCeti.ConformalSobolev.heightWeight`) of small rate `δ`, with
  twice the constant, since the jet of `w ξ` differs from `w h` by at most `C δ w |h|`. A jet `f` in
  `Lᵖ` becomes `L²` after multiplication by such a weight. If `M` is a Cauchy–Riemann field over a
  weight of bounded geometry, the interior estimates bound `‖f‖_p` by `‖M f‖_p` and the `Lᵖ` norm of
  the function `z ↦ ‖ξ‖_{L²(B(z))}`. This is at most a constant times `z ↦ ‖w_{δ,τ(z)} f‖₂`, which
  the weighted estimate and Schur's test for the weights bound by `‖M f‖_p + ‖ξ‖_{Lᵖ(K)}`.
* **Decay.** If `f` is in `Lᵖ`, `M f` is in `L²` and `ξ` is in `L²(K)`, then `f` is in `L²`: the
  weighted norms of `f` are bounded as the rate tends to `0`, and Fatou's lemma applies.

## Main results

* `TauCeti.ConformalSobolev.IsHeight.exists_eLpNorm_heightWeight_smul_le`: the weighted `L²`
  estimate.
* `TauCeti.ConformalSobolev.IsWeakJet.memLp_two_of_memLp`: a jet in `Lᵖ` whose image lies in `L²`
  lies in `L²`.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.exists_eLpNorm_le`: the estimate in `Lᵖ`.

## References

* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the passage from `p = 2` to `p > 2` on the cylinder.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] {U K : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ} {p C₂ : ℝ≥0∞}

section Weighted

variable [NormedSpace ℝ V] {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- The coefficient field of an exponential weight, applied to a jet, differs from the product of
the weight with the jet by at most the rate, times the bound of the gradient of the height, times
the norm of the product. -/
private theorem norm_cutoffCoeff_heightWeight_sub_le (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    {B : ℝ} (hB : ∀ z ∈ U, ‖fderiv ℝ τ z‖ ≤ B * √(ρ z)) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ U) (v : V × V × V) :
    ‖cutoffCoeff V ρ (heightWeight τ δ x) z v - heightWeight τ δ x z • v‖ ≤
      δ * B * ‖heightWeight τ δ x z • v‖ := by
  have hs := Real.sqrt_pos.2 (hρ.pos z hz)
  have hw := heightWeight_pos τ δ x z
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB z hz)) hs
  have hd (e : ℝ × ℝ) (he : ‖e‖ ≤ 1) :
      ‖(fderiv ℝ (heightWeight τ δ x) z e / √(ρ z)) • v.1‖ ≤
        δ * B * ‖heightWeight τ δ x z • v‖ := by
    rw [norm_smul, norm_smul, norm_div, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hw.le,
      ← mul_assoc]
    gcongr
    · rw [div_le_iff₀ hs]
      calc ‖fderiv ℝ (heightWeight τ δ x) z e‖ ≤ ‖fderiv ℝ (heightWeight τ δ x) z‖ * 1 :=
            (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        _ ≤ δ * (B * √(ρ z)) * heightWeight τ δ x z := by
            rw [mul_one]
            refine (hτ.norm_fderiv_heightWeight_le hρ.isOpen hδ x hz).trans ?_
            gcongr
            exact hB z hz
        _ = _ := by ring
    · exact norm_fst_le v
  have h : cutoffCoeff V ρ (heightWeight τ δ x) z v - heightWeight τ δ x z • v =
      (0, (fderiv ℝ (heightWeight τ δ x) z (1, 0) / √(ρ z)) • v.1,
        (fderiv ℝ (heightWeight τ δ x) z (0, 1) / √(ρ z)) • v.1) := by
    rw [cutoffCoeff_apply]
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [h]
  exact norm_prod_le_iff.2 ⟨by simp only [norm_zero]; positivity,
    norm_prod_le_iff.2 ⟨hd _ (by simp), hd _ (by simp)⟩⟩

/-- For a jet `f`, the jet `h = (w ξ, w ξ_s + …, w ξ_t + …)` of the product of `ξ` with an
exponential weight `w` is in `L²` if `w f` is, and the `L²` norm of `h - w f` is at most the rate,
times the bound of the gradient of the height, times the norm of `w f`. -/
private theorem memLp_cutoffCoeff_heightWeight (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ U, ‖fderiv ℝ τ z‖ ≤ B * √(ρ z)) {δ : ℝ} (hδ0 : 0 ≤ δ) (x : ℝ)
    {f : ℝ × ℝ → V × V × V} (hfm : AEStronglyMeasurable f (areaMeasure U ρ))
    (hwf : MemLp (heightWeight τ δ x • f) 2 (areaMeasure U ρ)) :
    MemLp (fun z ↦ cutoffCoeff V ρ (heightWeight τ δ x) z (f z)) 2 (areaMeasure U ρ) ∧
      eLpNorm ((fun z ↦ cutoffCoeff V ρ (heightWeight τ δ x) z (f z)) - heightWeight τ δ x • f) 2
          (areaMeasure U ρ) ≤
        ENNReal.ofReal (δ * B) * eLpNorm (heightWeight τ δ x • f) 2 (areaMeasure U ρ) := by
  set μ := areaMeasure U ρ
  set w := heightWeight τ δ x
  set D : ℝ≥0∞ := ENNReal.ofReal (δ * B)
  set h : ℝ × ℝ → V × V × V := fun z ↦ cutoffCoeff V ρ w z (f z)
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  have hcw := hτ.contDiffOn_heightWeight δ x
  have hcm : AEStronglyMeasurable (cutoffCoeff V ρ w) μ :=
    ((continuousOn_cutoffCoeff hρ.continuousOn hρ.pos hcw.continuousOn
      (hcw.continuousOn_fderiv_of_isOpen hρ.isOpen (by simp))).aestronglyMeasurable
        hρ.isOpen.measurableSet).mono_ac areaMeasure_absolutelyContinuous
  have hhm : AEStronglyMeasurable h μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hcm hfm
  have hsub : eLpNorm (h - w • f) 2 μ ≤ D * eLpNorm (w • f) 2 μ := by
    refine (eLpNorm_mono_ae (g := (δ * B) • (w • f)) (hhm.sub hwf.aestronglyMeasurable)
      (hU.mono fun z hz ↦ ?_)).trans (eLpNorm_const_smul_le.trans_eq ?_)
    · have := norm_cutoffCoeff_heightWeight_sub_le hρ hτ hB hδ0 x hz (f z)
      rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    · rw [Real.eNorm_of_nonneg (by positivity)]
  have : MemLp (h - w • f) 2 μ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (hsub.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwf.eLpNorm_lt_top))
  exact ⟨by simpa using this.add hwf, hsub⟩

/-- The choice of the rate in the weighted estimate. -/
private theorem ofReal_mul_mul_le_inv_two {B δ : ℝ} (hB : 0 ≤ B) {T : ℝ≥0∞} (hT : T ≠ ∞)
    (hδ : δ ≤ (2 * (B * T.toReal + 1))⁻¹) : ENNReal.ofReal (δ * B) * T ≤ 2⁻¹ := by
  have _ : 0 ≤ B * T.toReal := by positivity
  rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  calc δ * B * T.toReal ≤ (2 * (B * T.toReal + 1))⁻¹ * (B * T.toReal) := by
        rw [mul_assoc]
        gcongr
    _ ≤ 2⁻¹ := by
        rw [mul_inv, mul_assoc]
        exact mul_le_of_le_one_right (by norm_num)
          ((inv_mul_le_iff₀ (by positivity)).2 (by linarith))

/-- **Weighted `L²` estimate.** Suppose that weak jets `h = (ξ, ξ_s, ξ_t)` in `L²` satisfy the
estimate `‖h‖₂ ≤ C₂ (‖M h‖₂ + ‖ξ‖_{L²(K)})`, for a bounded coefficient field `M` on a domain with a
height function. Then for all small rates the same estimate holds, with a constant independent of
the rate and of the centre, for the products of all the norms with an exponential weight. -/
theorem IsHeight.exists_eLpNorm_heightWeight_smul_le (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hC₂ : C₂ ≠ ∞)
    (hE : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isOpen ρ h → MemLp h 2 (areaMeasure U ρ) →
      eLpNorm h 2 (areaMeasure U ρ) ≤ C₂ * (eLpNorm (fun z ↦ M z (h z)) 2 (areaMeasure U ρ) +
        eLpNorm (fun z ↦ (h z).1) 2 ((areaMeasure U ρ).restrict K))) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ (x : ℝ) (f : ℝ × ℝ → V × V × V), IsWeakJet hρ.isOpen ρ f →
      AEStronglyMeasurable f (areaMeasure U ρ) →
        MemLp (heightWeight τ δ x • f) 2 (areaMeasure U ρ) →
          eLpNorm (heightWeight τ δ x • f) 2 (areaMeasure U ρ) ≤
            2 * C₂ * (eLpNorm (heightWeight τ δ x • fun z ↦ M z (f z)) 2 (areaMeasure U ρ) +
              eLpNorm (heightWeight τ δ x • fun z ↦ (f z).1) 2 ((areaMeasure U ρ).restrict K)) := by
  obtain ⟨B₀, hB₀⟩ := hτ.exists_norm_fderiv_le
  set μ := areaMeasure U ρ
  set B := |B₀|
  have hB : ∀ z ∈ U, ‖fderiv ℝ τ z‖ ≤ B * √(ρ z) := fun z hz ↦
    (hB₀ z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  set S := eLpNorm M ∞ μ
  have hS : S ≠ ∞ := hM.eLpNorm_ne_top
  refine ⟨(2 * (B * (C₂ * S + 1).toReal + 1))⁻¹, by positivity, fun δ hδ0 hδ x f hf hfm hwf ↦ ?_⟩
  set w := heightWeight τ δ x
  set D : ℝ≥0∞ := ENNReal.ofReal (δ * B)
  have hD : D * (C₂ * S + 1) ≤ 2⁻¹ :=
    ofReal_mul_mul_le_inv_two (abs_nonneg B₀) (by finiteness) hδ
  -- the cut-off jet `h`, and its difference from the product `w f`
  have hcw := hτ.contDiffOn_heightWeight δ x
  obtain ⟨hh2, hsub⟩ := memLp_cutoffCoeff_heightWeight hρ hτ (abs_nonneg B₀) hB hδ0 x hfm hwf
  set h : ℝ × ℝ → V × V × V := fun z ↦ cutoffCoeff V ρ w z (f z) with hh
  have key := hE h (hf.cutoffCoeff hρ hcw (by simp)) hh2
  set N := eLpNorm (w • f) 2 μ
  have hMh : eLpNorm (fun z ↦ M z (h z)) 2 μ ≤
      eLpNorm (w • fun z ↦ M z (f z)) 2 μ + S * (D * N) := by
    have h₁ : (fun z ↦ M z (h z)) =
        (w • fun z ↦ M z (f z)) + fun z ↦ M z ((h - w • f) z) := by
      ext z
      simp [map_sub, map_smul]
    rw [h₁]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
    refine (eLpNorm_clm_apply_le (a := ∞) (b := 2) hM.aestronglyMeasurable
      (hh2.sub hwf).aestronglyMeasurable).trans (by gcongr)
  have hh1 : (fun z ↦ (h z).1) = w • fun z ↦ (f z).1 := by
    ext z
    simp [hh]
  rw [hh1] at key
  set X := eLpNorm (w • fun z ↦ M z (f z)) 2 μ
  set Y := eLpNorm (w • fun z ↦ (f z).1) 2 (μ.restrict K)
  have hN : N ≤ C₂ * (X + Y) + 2⁻¹ * N := by
    calc N = eLpNorm (h - (h - w • f)) 2 μ := by rw [sub_sub_cancel]
      _ ≤ eLpNorm h 2 μ + eLpNorm (h - w • f) 2 μ := eLpNorm_sub_le one_le_two
      _ ≤ C₂ * (X + S * (D * N) + Y) + D * N :=
          add_le_add (key.trans (by gcongr)) hsub
      _ = C₂ * (X + Y) + D * (C₂ * S + 1) * N := by ring
      _ ≤ _ := by gcongr
  have hNt : N ≠ ∞ := hwf.eLpNorm_ne_top
  have hhalf : 2⁻¹ * N + 2⁻¹ * N ≤ C₂ * (X + Y) + 2⁻¹ * N := by
    rwa [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h₂ := (ENNReal.add_le_add_iff_right (by finiteness)).1 hhalf
  calc N = 2 * (2⁻¹ * N) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (C₂ * (X + Y)) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

/-- **Integrability of weak jets, from `Lᵖ` to `L²`.** Suppose that weak jets `h = (ξ, ξ_s, ξ_t)` in
`L²` satisfy the estimate `‖h‖₂ ≤ C₂ (‖M h‖₂ + ‖ξ‖_{L²(K)})`, for a bounded coefficient field `M` on
a domain `U` with a height function and a compact subset `K` of `U`. Then for `2 ≤ p` a weak jet `f`
in `Lᵖ` with `M f` in `L²` lies in `L²`. -/
theorem IsWeakJet.memLp_two_of_memLp (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hC₂ : C₂ ≠ ∞) (hK : IsCompact K) (hKU : K ⊆ U)
    (hE : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isOpen ρ h → MemLp h 2 (areaMeasure U ρ) →
      eLpNorm h 2 (areaMeasure U ρ) ≤ C₂ * (eLpNorm (fun z ↦ M z (h z)) 2 (areaMeasure U ρ) +
        eLpNorm (fun z ↦ (h z).1) 2 ((areaMeasure U ρ).restrict K)))
    (hp : 2 ≤ p) {f : ℝ × ℝ → V × V × V} (hf : IsWeakJet hρ.isOpen ρ f)
    (hfp : MemLp f p (areaMeasure U ρ)) (hg : MemLp (fun z ↦ M z (f z)) 2 (areaMeasure U ρ)) :
    MemLp f 2 (areaMeasure U ρ) := by
  have hU := hρ.isOpen
  set μ := areaMeasure U ρ
  obtain ⟨δ₀, hδ₀, hδb⟩ := hτ.exists_eLpNorm_heightWeight_smul_le hρ hM hC₂ hE
  have hfm := hfp.aestronglyMeasurable
  have hfK : MemLp (fun z ↦ (f z).1) 2 (μ.restrict K) := by
    have : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hρ.areaMeasure_lt_top hK hKU⟩
    exact (((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' hfp).restrict K).mono_exponent hp
  set T : ℝ≥0∞ := 2 * C₂ * (eLpNorm (fun z ↦ M z (f z)) 2 μ +
    eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict K))
  have hT : T < ∞ := ENNReal.mul_lt_top (by finiteness)
    (ENNReal.add_lt_top.2 ⟨hg.eLpNorm_lt_top, hfK.eLpNorm_lt_top⟩)
  -- the weighted norms with rates tending to `0` are bounded
  let δ : ℕ → ℝ := fun n ↦ δ₀ / (n + 1)
  have hδpos (n : ℕ) : 0 < δ n := by positivity
  have hδle (n : ℕ) : δ n ≤ δ₀ := div_le_self hδ₀.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hmono {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure (ℝ × ℝ)} (n : ℕ)
      (g : ℝ × ℝ → E) (hν : ν ≤ μ) (hgm : AEStronglyMeasurable g ν) :
      eLpNorm (heightWeight τ (δ n) 0 • g) 2 ν ≤ eLpNorm g 2 ν :=
    eLpNorm_mono_ae (((hτ.aestronglyMeasurable_heightWeight hU _ _).mono_measure hν).smul hgm)
      (.of_forall fun z ↦ by
        rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (heightWeight_pos _ _ _ _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (heightWeight_le_one (hδpos n).le _ _))
  have hbound (n : ℕ) : eLpNorm (heightWeight τ (δ n) 0 • f) 2 μ ≤ T :=
    (hδb (δ n) (hδpos n).le (hδle n) 0 f hf hfm
      (hτ.memLp_two_heightWeight_smul hU (hδpos n) 0 hp hfp)).trans
        (mul_le_mul_right (add_le_add (hmono n _ le_rfl hg.aestronglyMeasurable)
          (hmono n _ Measure.restrict_le_self hfK.aestronglyMeasurable)) _)
  have hlim : ∀ z, Tendsto (fun n ↦ (heightWeight τ (δ n) 0 • f) z) atTop (𝓝 (f z)) := fun z ↦ by
    have h₁ : Tendsto δ atTop (𝓝 0) := by
      simpa [δ, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ₀
    have h₂ := tendsto_heightWeight h₁ τ 0 z
    simpa using h₂.smul_const (f z)
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt ?_ hT)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦
    (hτ.aestronglyMeasurable_heightWeight hU _ _).smul hfm) f hfm (.of_forall hlim)).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall hbound)

/-- Where a weight `w` is at least `κ > 0`, the `L²` norm of the value of a jet is at most `κ⁻¹`
times the `L²` norm of the product of the weight with the jet. -/
private theorem eLpNorm_fst_restrict_le_of_le {μ : Measure (ℝ × ℝ)} {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) {κ : ℝ} (hκ : 0 < κ) {w : ℝ × ℝ → ℝ} (hw : ∀ y ∈ s, κ ≤ w y)
    {f : ℝ × ℝ → V × V × V} (hf₁ : AEStronglyMeasurable (fun z ↦ (f z).1) μ) :
    eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict s) ≤ ENNReal.ofReal κ⁻¹ * eLpNorm (w • f) 2 μ := by
  refine ((eLpNorm_mono_ae (g := κ⁻¹ • (w • f)) hf₁.restrict
    ((ae_restrict_mem hs).mono fun y hy ↦ ?_)).trans
      (eLpNorm_const_smul_le.trans_eq (by rw [Real.eNorm_of_nonneg (by positivity)]))).trans
    (by gcongr; exact Measure.restrict_le_self)
  have hy' := hw y hy
  rw [Pi.smul_apply, Pi.smul_apply', norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hκ.le.trans hy'),
    ← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
  exact mul_le_mul hy' (norm_fst_le _) (norm_nonneg _) (hκ.le.trans hy')

/-- The last step of the a priori estimate: the powers in the bound are collected. -/
private theorem le_rpow_inv_mul_add_of_rpow_le {N X Y K₁ a A : ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    (h : N ^ r ≤ K₁ * (X ^ r + a * (A * X ^ r + A * Y ^ r))) :
    N ≤ (K₁ * (1 + a * A)) ^ r⁻¹ * (X + Y) := by
  have hr0 : 0 < r := by linarith
  have hXY : X ^ r + Y ^ r ≤ (X + Y) ^ r := ENNReal.add_rpow_le_rpow_add _ _ hr
  rw [← ENNReal.rpow_le_rpow_iff hr0, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]
  calc N ^ r ≤ K₁ * (X ^ r + a * (A * X ^ r + A * Y ^ r)) := h
    _ ≤ K₁ * ((X ^ r + Y ^ r) + a * (A * X ^ r + A * Y ^ r)) := by
        gcongr
        exact le_self_add
    _ = K₁ * (1 + a * A) * (X ^ r + Y ^ r) := by ring
    _ ≤ _ := by gcongr

end Weighted

section CauchyRiemann

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V}
  {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- **The a priori estimate, from `L²` to `Lᵖ`.** Let `M` be a Cauchy–Riemann field over a weight of
bounded geometry with a height function. If weak jets `h = (ξ, ξ_s, ξ_t)` in `L²` satisfy the
estimate `‖h‖₂ ≤ C₂ (‖M h‖₂ + ‖ξ‖_{L²(K)})`, then for `2 ≤ p < ∞` weak jets in `Lᵖ` satisfy the same
estimate in the `Lᵖ` norms, with another constant and the same set `K`. -/
theorem IsCauchyRiemannField.exists_eLpNorm_le (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hC₂ : C₂ ≠ ∞)
    (hE : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isWeight.isOpen ρ h →
      MemLp h 2 (areaMeasure U ρ) → eLpNorm h 2 (areaMeasure U ρ) ≤
        C₂ * (eLpNorm (fun z ↦ M z (h z)) 2 (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) 2 ((areaMeasure U ρ).restrict K)))
    (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × ℝ → V × V × V, IsWeakJet hρ.isWeight.isOpen ρ f →
      MemLp f p (areaMeasure U ρ) → eLpNorm f p (areaMeasure U ρ) ≤
        C * (eLpNorm (fun z ↦ M z (f z)) p (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (f z).1) p ((areaMeasure U ρ).restrict K)) := by
  obtain ⟨c, hc, C, hC⟩ := hρ.exists_ball
  have hw := hρ.isWeight
  have hU := hw.isOpen
  set μ := areaMeasure U ρ
  have hp0 : p ≠ 0 := (two_pos.trans_le hp).ne'
  have hP : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  obtain ⟨K₁, hK₁, hK₁b⟩ := hM.exists_eLpNorm_rpow_le hw hc hC (ENNReal.one_lt_two.trans_le hp) hpt
  obtain ⟨δ, hδ, hδb⟩ := hτ.exists_eLpNorm_heightWeight_smul_le hw hM.memLp hC₂ hE
  obtain ⟨κ, hκ, hκb⟩ := hτ.exists_le_heightWeight hw hc hC hδ.le
  obtain ⟨A, hA, hAb⟩ := hτ.exists_lintegral_eLpNorm_heightWeight_smul_le hU hδ hp hpt
  set a : ℝ≥0∞ := (ENNReal.ofReal κ⁻¹ * (2 * C₂)) ^ p.toReal * 2 ^ (p.toReal - 1)
  have ha : a ≠ ∞ := ENNReal.mul_ne_top (by finiteness)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness))
  refine ⟨(K₁ * (1 + a * A)) ^ p.toReal⁻¹ , by finiteness, fun f hf hfp ↦ ?_⟩
  have hfm := hfp.aestronglyMeasurable
  have hg : MemLp (fun z ↦ M z (f z)) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((eLpNorm_clm_apply_le (a := ∞) (b := p)
      hM.memLp.aestronglyMeasurable hfm).trans_lt
        (ENNReal.mul_lt_top hM.memLp.eLpNorm_lt_top hfp.eLpNorm_lt_top))
  have hgm := hg.aestronglyMeasurable
  have hf₁ : AEStronglyMeasurable (fun z ↦ (f z).1) μ := hfm.fst
  have hf₁K : AEStronglyMeasurable (fun z ↦ (f z).1) (μ.restrict K) := hf₁.restrict
  set w : ℝ × ℝ → ℝ × ℝ → ℝ := fun z ↦ heightWeight τ δ (τ z)
  -- the `L²` norms on the balls, in terms of the weighted norms
  have hball : ∀ z ∈ U, eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict (ball z (c / √(ρ z)))) ^ p.toReal ≤
      a * (eLpNorm (w z • fun z ↦ M z (f z)) 2 μ ^ p.toReal +
        eLpNorm (w z • fun z ↦ (f z).1) 2 (μ.restrict K) ^ p.toReal) := fun z hz ↦ by
    have hwf : MemLp (w z • f) 2 μ := hτ.memLp_two_heightWeight_smul hU hδ _ hp hfp
    have h₁ : eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict (ball z (c / √(ρ z)))) ≤
        ENNReal.ofReal κ⁻¹ * eLpNorm (w z • f) 2 μ :=
      eLpNorm_fst_restrict_le_of_le measurableSet_ball hκ (hκb z hz) hf₁
    refine (ENNReal.rpow_le_rpow (h₁.trans (mul_le_mul_right (hδb δ hδ.le le_rfl _ f hf hfm hwf) _))
      (by positivity)).trans ?_
    rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
    gcongr
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)
  set X := eLpNorm (fun z ↦ M z (f z)) p μ
  set Y := eLpNorm (fun z ↦ (f z).1) p (μ.restrict K)
  have hint : ∫⁻ z, eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict (ball z (c / √(ρ z)))) ^ p.toReal ∂μ ≤
      a * (A * X ^ p.toReal + A * Y ^ p.toReal) := by
    refine (lintegral_mono_ae ((ae_areaMeasure_mem hU.measurableSet).mono hball)).trans ?_
    rw [lintegral_const_mul' _ _ ha, lintegral_add_left'
      ((hτ.aemeasurable_eLpNorm_heightWeight_smul hU δ le_rfl hgm).pow_const _)]
    gcongr
    · exact hAb μ le_rfl _ hgm
    · exact hAb _ Measure.restrict_le_self _ hf₁K
  exact le_rpow_inv_mul_add_of_rpow_le (by linarith)
    ((hK₁b p f hp hf hfp hg).trans (by gcongr))

end CauchyRiemann

end TauCeti.ConformalSobolev
