/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding.Convex
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# First-order Sobolev norms with two exponents

For a map `u` on an open set `Ω` with weak derivative `Du` there, `TauCeti.eLpNormW1 q p Ω u μ` is
`‖u‖_{L^q(Ω)} + ‖Du‖_{L^p(Ω)}`, an extended nonnegative real. It is `∞` if `u` has no weak
derivative. For `q = p` it is the `W^{1,p}(Ω)` norm.

The point of a second exponent is that estimates whose constant must not depend on the domain can be
made for the critical exponent `1/q = 1/p - 1/d`. On that scale the Sobolev inequality is part of
the norm, and the norm is monotone in `Ω`. So the Sobolev inequality, whose constant depends on the
shape of the domain, is used once, on a convex domain
(`TauCeti.exists_eLpNormW1_le_mul_eLpNormW1_of_convex`).

## Main declarations

* `TauCeti.eLpNormW1`: the norm.
* `TauCeti.HasWeakFDerivOn.eLpNormW1_eq`: its value for a given weak derivative.
* `TauCeti.memW1pLoc_of_eLpNormW1_ne_top`: maps of finite norm are in `W^{1,p}_loc`.
* `TauCeti.eLpNormW1_mono`, `TauCeti.eLpNormW1_sup_le`: dependence on the domain.
* `TauCeti.eLpNormW1_le_mul_of_exponent_le`: dependence on the first exponent.
* `TauCeti.exists_eLpNormW1_comp_le`, `TauCeti.exists_eLpNormW1_bilin_le`: composition with `C¹`
  maps and multiplication by `C¹` coefficients.
* `TauCeti.exists_eLpNormW1_comp_fderiv_le`: pullback of one-forms along a `C²` map.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {p q r : ℝ≥0∞} {Ω Ω' : Opens E}
  {u v : E → F} {D : E → E →L[ℝ] F}

/-- The first-order Sobolev norm `‖u‖_{L^q(Ω)} + ‖Du‖_{L^p(Ω)}` of a map `u` with weak derivative
`Du` on `Ω`. It is `∞` if there is no weak derivative. -/
def eLpNormW1 (q p : ℝ≥0∞) (Ω : Opens E) (u : E → F) (μ : Measure E := by volume_tac) : ℝ≥0∞ :=
  eLpNorm u q (μ.restrict Ω) +
    ⨅ (D : E → E →L[ℝ] F) (_ : HasWeakFDerivOn μ Ω u D), eLpNorm D p (μ.restrict Ω)

theorem eLpNormW1_def : eLpNormW1 q p Ω u μ = eLpNorm u q (μ.restrict Ω) +
    ⨅ (D : E → E →L[ℝ] F) (_ : HasWeakFDerivOn μ Ω u D), eLpNorm D p (μ.restrict Ω) := by
  rw [eLpNormW1]

/-- A map of finite Sobolev norm has a weak derivative. -/
theorem exists_hasWeakFDerivOn_of_eLpNormW1_ne_top (h : eLpNormW1 q p Ω u μ ≠ ∞) :
    ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u D := by
  by_contra! hD
  simp [eLpNormW1, hD] at h

theorem eLpNorm_le_eLpNormW1 : eLpNorm u q (μ.restrict Ω) ≤ eLpNormW1 q p Ω u μ :=
  le_self_add

/-- To bound a map by its Sobolev norm, one may assume that it has a weak derivative. -/
private theorem le_mul_eLpNormW1_of_forall {a c : ℝ≥0∞} (hc : c ≠ 0)
    (h : ∀ D : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u D → a ≤ c * eLpNormW1 q p Ω u μ) :
    a ≤ c * eLpNormW1 q p Ω u μ := by
  by_cases hu : eLpNormW1 q p Ω u μ = ∞
  · simp [hu, hc]
  · obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hu
    exact h D hD

section

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The Sobolev norm is computed by every weak derivative. -/
theorem HasWeakFDerivOn.eLpNormW1_eq (h : HasWeakFDerivOn μ Ω u D) :
    eLpNormW1 q p Ω u μ = eLpNorm u q (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω) := by
  rw [eLpNormW1]
  congr 1
  exact le_antisymm (iInf₂_le D h) (le_iInf₂ fun D' h' => (eLpNorm_congr_ae (h.ae_eq h')).le)

/-- The `Lᵖ` norm of a weak derivative is at most the Sobolev norm. -/
theorem HasWeakFDerivOn.eLpNorm_le_eLpNormW1 (h : HasWeakFDerivOn μ Ω u D) :
    eLpNorm D p (μ.restrict Ω) ≤ eLpNormW1 q p Ω u μ :=
  h.eLpNormW1_eq (q := q) (p := p) ▸ le_add_self

/-- For `0 < p ≤ q`, a map of finite Sobolev norm is in `W^{1,p}_loc`. -/
theorem memW1pLoc_of_eLpNormW1_ne_top [IsFiniteMeasureOnCompacts μ] (hp : p ≠ 0) (hpq : p ≤ q)
    (h : eLpNormW1 q p Ω u μ ≠ ∞) : MemW1pLoc p Ω u μ := by
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top h
  have hu : MemLp u q (μ.restrict Ω) := (memLp_iff_eLpNorm_of_ne_zero
    (hp.bot_lt.trans_le hpq).ne').2 (eLpNorm_le_eLpNormW1.trans_lt h.lt_top)
  have hDu : MemLp D p (μ.restrict Ω) := (memLp_iff_eLpNorm_of_ne_zero hp).2
    (hD.eLpNorm_le_eLpNormW1.trans_lt h.lt_top)
  exact memW1pLoc_iff.2 ⟨hu.memLpLoc.mono_exponent hpq, D, hD, hDu.memLpLoc⟩

/-- The Sobolev norm is monotone in the domain. -/
theorem eLpNormW1_mono (hΩ : Ω' ≤ Ω) : eLpNormW1 q p Ω' u μ ≤ eLpNormW1 q p Ω u μ := by
  rw [← one_mul (eLpNormW1 q p Ω u μ)]
  refine le_mul_eLpNormW1_of_forall one_ne_zero fun D hD => ?_
  rw [one_mul, hD.eLpNormW1_eq, (hD.mono hΩ).eLpNormW1_eq]
  exact add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl))
    (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The Sobolev norm depends on the map only up to null sets. -/
theorem eLpNormW1_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    eLpNormW1 q p Ω u μ = eLpNormW1 q p Ω v μ := by
  rw [eLpNormW1, eLpNormW1, eLpNorm_congr_ae h]
  congr 1
  exact iInf_congr fun D => iInf_congr_Prop
    ⟨fun hD => hD.congr_ae h, fun hD => hD.congr_ae h.symm⟩ fun _ => rfl

/-- The triangle inequality for the Sobolev norm. -/
theorem eLpNormW1_add_le (hq : 1 ≤ q) (hp : 1 ≤ p) :
    eLpNormW1 q p Ω (u + v) μ ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω v μ := by
  by_cases hu : eLpNormW1 q p Ω u μ = ∞
  · simp [hu]
  by_cases hv : eLpNormW1 q p Ω v μ = ∞
  · simp [hv]
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hu
  obtain ⟨D', hD'⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hv
  have h := (hD.add hD').eLpNormW1_eq (q := q) (p := p)
  rw [h, hD.eLpNormW1_eq, hD'.eLpNormW1_eq, add_add_add_comm]
  have h₁ : eLpNorm (u + v) q (μ.restrict Ω) ≤ _ := eLpNorm_add_le hq
  -- The type argument is explicit because unifying it through the norm of `E →L[ℝ] F` is slow.
  have h₂ : eLpNorm (D + D') p (μ.restrict Ω) ≤ eLpNorm D p (μ.restrict Ω) +
      eLpNorm D' p (μ.restrict Ω) := eLpNorm_add_le (ε := E →L[ℝ] F) (f := D) (g := D') hp
  exact add_le_add h₁ h₂

/-- The triangle inequality for a difference, in the Sobolev norm. -/
theorem eLpNormW1_sub_le (hq : 1 ≤ q) (hp : 1 ≤ p) :
    eLpNormW1 q p Ω (u - v) μ ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω v μ := by
  by_cases hu : eLpNormW1 q p Ω u μ = ∞
  · simp [hu]
  by_cases hv : eLpNormW1 q p Ω v μ = ∞
  · simp [hv]
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hu
  obtain ⟨D', hD'⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hv
  rw [hD.eLpNormW1_eq, hD'.eLpNormW1_eq, (hD.sub hD').eLpNormW1_eq, add_add_add_comm]
  exact add_le_add (eLpNorm_sub_le hq) (eLpNorm_sub_le hp)

/-- The Sobolev norm on the union of two open sets is at most the sum of the norms on them. -/
theorem eLpNormW1_sup_le (hq : 1 ≤ q) (hp : 1 ≤ p) :
    eLpNormW1 q p (Ω ⊔ Ω') u μ ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω' u μ := by
  by_cases hu : eLpNormW1 q p Ω u μ = ∞
  · simp [hu]
  by_cases hu' : eLpNormW1 q p Ω' u μ = ∞
  · simp [hu']
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hu
  obtain ⟨D', hD'⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hu'
  have := hD.completeSpace
  obtain ⟨D₀, hD₀, -⟩ := exists_hasWeakFDerivOn_iSup (u := u) (μ := μ) (fun b => cond b Ω Ω')
    (fun b => cond b D D') (by rintro (_ | _) <;> assumption)
  rw [← sup_eq_iSup] at hD₀
  rw [hD₀.eLpNormW1_eq, (hD₀.mono le_sup_left).eLpNormW1_eq,
    (hD₀.mono le_sup_right).eLpNormW1_eq, add_add_add_comm, Opens.coe_sup]
  refine add_le_add ?_ ?_
  · exact (eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)).trans
      (eLpNorm_add_measure_le _ hq)
  · exact (eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)).trans
      (eLpNorm_add_measure_le _ hp)

/-- On a set of finite measure, the Sobolev norm for a smaller first exponent is at most a multiple
of the norm for a larger one. -/
theorem eLpNormW1_le_mul_of_exponent_le (hqr : q ≤ r) :
    eLpNormW1 q p Ω u μ ≤
      (μ Ω ^ (1 / q.toReal - 1 / r.toReal) + 1) * eLpNormW1 r p Ω u μ := by
  refine le_mul_eLpNormW1_of_forall (by simp) fun D hD => ?_
  rw [hD.eLpNormW1_eq, hD.eLpNormW1_eq, mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left' le_add_self)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr
    hD.locallyIntegrableOn.aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ, mul_comm]
  gcongr
  exact le_self_add

/-- **Composition is bounded for the Sobolev norm.** Let `Φ` be `C¹` on an open set `U`, and
injective with invertible derivative on a compact set `K ⊆ U`. There is a constant `C` such that,
for all open sets `Ω' ⊆ K` and `Ω` with `Φ(Ω') ⊆ Ω` and all maps `u`, the Sobolev norm of `u ∘ Φ` on
`Ω'` is at most `C` times that of `u` on `Ω`. -/
theorem exists_eLpNormW1_comp_le [μ.IsAddHaarMeasure] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (q p : ℝ≥0∞) {U K : Set E} {Φ : E → E} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hdet : ∀ x ∈ K, (fderiv ℝ Φ x).det ≠ 0) (hinj : InjOn Φ K) :
    ∃ C : ℝ≥0, ∀ {Ω Ω' : Opens E}, (Ω' : Set E) ⊆ K → MapsTo Φ Ω' Ω → ∀ u : E → F,
      eLpNormW1 q p Ω' (fun x => u (Φ x)) μ ≤ C * eLpNormW1 q p Ω u μ := by
  obtain ⟨c, L, hc, hcK, hLK⟩ := exists_det_bounds_of_isCompact hU hΦ hK hKU hdet
  let a (s : ℝ≥0∞) : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ ^ (1 / s).toReal
  have ha (s : ℝ≥0∞) : a s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simpa using hc)
  let C : ℝ≥0∞ := a q + ENNReal.ofReal L * a p + 1
  have hC : C ≠ ∞ := by
    have := ha p; have := ha q
    simp only [C]
    finiteness
  refine ⟨C.toNNReal, fun {Ω Ω'} hΩK hmaps u => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  refine le_mul_eLpNormW1_of_forall (by simp [C]) fun D hD => ?_
  have hm : MeasurableSet (Ω' : Set E) := Ω'.isOpen.measurableSet
  have hΩU := hΩK.trans hKU
  have hac : μ.restrict (Φ '' Ω') ≤ μ.restrict Ω := Measure.restrict_mono hmaps.image_subset le_rfl
  have hdiff := hΦ.differentiableOn one_ne_zero
  rw [(hD.comp_contDiffOn_diffeo (hΦ.mono hΩU) (fun x hx => hdet x (hΩK hx)) hmaps).eLpNormW1_eq,
    hD.eLpNormW1_eq, mul_add]
  refine add_le_add ?_ ?_
  · refine (eLpNorm_comp_restrict_le hU hdiff (hinj.mono hΩK) hΩU hm hc
      (fun x hx => hcK x (hΩK hx)) u).trans ?_
    gcongr
    exact le_self_add.trans le_self_add
  · refine (eLpNorm_comp_fderiv_restrict_le hU hdiff (hinj.mono hΩK) hΩU hm hc
      (fun x hx => hcK x (hΩK hx)) (fun x hx => hLK x (hΩK hx))
      (hD.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure hac)).trans ?_
    rw [← mul_assoc]
    gcongr
    exact le_add_self.trans le_self_add

/-- If `‖Dg‖ ≤ M` almost everywhere, then `v ↦ Dg(x) v (u x)` has `Lᵖ` norm at most `M ‖u‖_p`. -/
private theorem eLpNorm_fderiv_flip_apply_le [FiniteDimensional ℝ F] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] {ν : Measure E}
    {g : E → F →L[ℝ] H} {u : E → F} {M : ℝ} (hu : AEStronglyMeasurable u ν)
    (hM : ∀ᵐ x ∂ν, ‖fderiv ℝ g x‖ ≤ M) (p : ℝ≥0∞) :
    eLpNorm (fun x => (fderiv ℝ g x).flip (u x)) p ν ≤ ENNReal.ofReal M * eLpNorm u p ν := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := u) (c := M) ?_ (hM.mono fun x hx => ?_) p
  · exact (ContinuousLinearMap.flipₗᵢ ℝ E F H).toContinuousLinearEquiv.toContinuousLinearMap
      |>.aestronglyMeasurable_comp₂ (measurable_fderiv ℝ _).aestronglyMeasurable hu
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg ((norm_nonneg (fderiv ℝ g x)).trans hx) (norm_nonneg _)) fun v => ?_
    rw [ContinuousLinearMap.flip_apply, mul_right_comm]
    exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (ContinuousLinearMap.le_of_opNorm_le _ hx v)
      le_rfl

/-- **Multiplication by a `C¹` coefficient is bounded for the Sobolev norm.** Let `f` be `C¹` on an
open set `U`, let `K ⊆ U` be compact and let `1 ≤ p ≤ q`. For every bilinear map `B` there is a
constant `C` such that, for all open sets `Ω ⊆ K` and all maps `u`, the Sobolev norm of `B(f, u)` on
`Ω` is at most `C` times that of `u`. -/
theorem exists_eLpNormW1_bilin_le [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (B : G →L[ℝ] F →L[ℝ] H) (hp : 1 ≤ p) (hpq : p ≤ q) {U K : Set E}
    {f : E → G} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, ∀ {Ω : Opens E}, (Ω : Set E) ⊆ K → ∀ u : E → F,
      eLpNormW1 q p Ω (fun x => B (f x) (u x)) μ ≤ C * eLpNormW1 q p Ω u μ := by
  have hBf : ContDiffOn ℝ 1 (fun x => B (f x)) U := B.contDiff.comp_contDiffOn hf
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hBf.continuousOn.mono hKU)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn
    ((hBf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  have hexp : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (one_pos.trans_le hp).ne')
      (ENNReal.inv_le_inv.2 hpq)
    simpa [ENNReal.toReal_inv] using this
  -- On `K` the `Lᵖ` norm is at most `b` times the `L^q` norm.
  let b : ℝ≥0∞ := μ K ^ (1 / p.toReal - 1 / q.toReal)
  have hb : b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp hK.measure_lt_top.ne
  let C : ℝ≥0∞ := ENNReal.ofReal M + ENNReal.ofReal M' * b + 1
  have hC : C ≠ ∞ := by
    simp only [C]
    finiteness
  refine ⟨C.toNNReal, fun {Ω} hΩK u => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  refine le_mul_eLpNormW1_of_forall (by simp [C]) fun D hD => ?_
  have hm : ∀ᵐ x ∂μ.restrict Ω, x ∈ K := (ae_restrict_mem Ω.isOpen.measurableSet).mono hΩK
  have hum := hD.locallyIntegrableOn.aestronglyMeasurable
  have hDm := hD.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hBm : AEStronglyMeasurable (fun x => B (f x)) (μ.restrict Ω) :=
    (hBf.continuousOn.mono (hΩK.trans hKU)).aestronglyMeasurable Ω.isOpen.measurableSet
  have h := hD.contDiffOn_clm_apply_of_ne_zero (hBf.mono (hΩK.trans hKU)) one_ne_zero
  rw [h.eLpNormW1_eq, hD.eLpNormW1_eq, mul_add]
  have e₁ : eLpNorm (fun x => B (f x) (u x)) q (μ.restrict Ω) ≤
      ENNReal.ofReal M * eLpNorm u q (μ.restrict Ω) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul h.locallyIntegrableOn.aestronglyMeasurable
      (hm.mono fun x hx => (B (f x)).le_of_opNorm_le (hM x hx) _) q
  have e₂ : eLpNorm (fun x => (B (f x)).comp (D x)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M * eLpNorm D p (μ.restrict Ω) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ContinuousLinearMap.compL ℝ E F H).aestronglyMeasurable_comp₂ hBm hDm)
      (hm.mono fun x hx => ((B (f x)).opNorm_comp_le _).trans (by gcongr; exact hM x hx)) p
  have e₃ : eLpNorm (fun x => (fderiv ℝ (fun x => B (f x)) x).flip (u x)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M' * (b * eLpNorm u q (μ.restrict Ω)) := by
    refine (eLpNorm_fderiv_flip_apply_le hum (hm.mono hM') p).trans ?_
    gcongr
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hum).trans ?_
    rw [Measure.restrict_apply_univ, mul_comm]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hΩK) hexp) le_rfl
  calc _ ≤ ENNReal.ofReal M * eLpNorm u q (μ.restrict Ω) +
        (ENNReal.ofReal M * eLpNorm D p (μ.restrict Ω) +
          ENNReal.ofReal M' * (b * eLpNorm u q (μ.restrict Ω))) :=
        add_le_add e₁ ((eLpNorm_add_le hp).trans (add_le_add e₂ e₃))
    _ = (ENNReal.ofReal M + ENNReal.ofReal M' * b) * eLpNorm u q (μ.restrict Ω) +
        ENNReal.ofReal M * eLpNorm D p (μ.restrict Ω) := by ring
    _ ≤ C * eLpNorm u q (μ.restrict Ω) + C * eLpNorm D p (μ.restrict Ω) := by
        gcongr
        exacts [le_self_add, le_self_add.trans le_self_add]

/-- **Pullback of one-forms is bounded for the Sobolev norm.** Let `Φ` be `C²` on an open set `U`,
and injective with invertible derivative on a compact set `K ⊆ U`. For `1 ≤ p ≤ q` there is a
constant `C` such that, for all open sets `Ω' ⊆ K` and `Ω` with `Φ(Ω') ⊆ Ω` and all one-forms `A`,
the pullback `x ↦ A(Φ x) ∘ DΦ(x)` has Sobolev norm on `Ω'` at most `C` times that of `A` on `Ω`. -/
theorem exists_eLpNormW1_comp_fderiv_le [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
    (hp : 1 ≤ p) (hpq : p ≤ q) {U K : Set E} {Φ : E → E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hdet : ∀ x ∈ K, (fderiv ℝ Φ x).det ≠ 0)
    (hinj : InjOn Φ K) :
    ∃ C : ℝ≥0, ∀ {Ω Ω' : Opens E}, (Ω' : Set E) ⊆ K → MapsTo Φ Ω' Ω → ∀ A : E → E →L[ℝ] F,
      eLpNormW1 q p Ω' (fun x => (A (Φ x)).comp (fderiv ℝ Φ x)) μ ≤ C * eLpNormW1 q p Ω A μ := by
  obtain ⟨C₁, h₁⟩ := exists_eLpNormW1_comp_le (μ := μ) (E →L[ℝ] F) q p hU
    (hΦ.of_le one_le_two) hK hKU hdet hinj
  obtain ⟨C₂, h₂⟩ := exists_eLpNormW1_bilin_le (μ := μ) (F := E →L[ℝ] F) (G := E →L[ℝ] E)
    (H := E →L[ℝ] F) (ContinuousLinearMap.compL ℝ E E F).flip hp hpq hU
    (hΦ.fderiv_of_isOpen hU (by norm_num)) hK hKU
  refine ⟨C₂ * C₁, fun {Ω Ω'} hΩK hmaps A => ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact (h₂ hΩK fun x => A (Φ x)).trans (by gcongr; exact h₁ hΩK hmaps A)

end

/-- **The critical Sobolev inequality, uniformly over convex domains**, for the norms
`TauCeti.eLpNormW1`. In dimension `d`, let `1 ≤ p < d` with Sobolev conjugate `1/q + 1/d = 1/p`, and
let `m > 0` and `R` be given. Then `‖u‖_{L^q(Ω)} + ‖Du‖_{L^p(Ω)}` is at most a constant times the
`W^{1,p}(Ω)` norm of `u`, for all bounded convex open sets `Ω` of diameter at most `R` and measure
at least `m`. -/
theorem exists_eLpNormW1_le_mul_eLpNormW1_of_convex {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {μ : Measure E}
    [μ.IsAddHaarMeasure] (hp : 1 ≤ p) (hq : q ≠ ∞) (hpq : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {m : ℝ} (hm : 0 < m) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ {Ω : Opens E}, Convex ℝ (Ω : Set E) → IsBounded (Ω : Set E) →
      diam (Ω : Set E) ≤ R → m ≤ μ.real Ω → ∀ u : E → F,
        eLpNormW1 q p Ω u μ ≤ C * eLpNormW1 p p Ω u μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_add_eLpNorm_of_convex F μ hp hq hpq hm R
  refine ⟨C + 1, fun {Ω} hc hb hR hmΩ u => le_mul_eLpNormW1_of_forall (by simp) fun D hD => ?_⟩
  have h := hC hc hb hR hmΩ hD
  rw [hD.eLpNormW1_eq, hD.eLpNormW1_eq, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  exact add_le_add h le_add_self

end TauCeti
