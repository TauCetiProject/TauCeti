/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.Local.Norm
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership
public import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Flip

/-!
# First-order Sobolev norms with two exponents

For a map `u` on an open set `Ω` with weak derivative `Du` there, `TauCeti.eLpNormW1 q p Ω u μ` is
`‖u‖_{L^q(Ω)} + ‖Du‖_{L^p(Ω)}`, an extended nonnegative real. It is `∞` if `u` has no weak
derivative. For `q = p` it is the `W^{1,p}(Ω)` norm. On open subsets of `ℂ` this is the norm
`TauCeti.eLpNormWkp` of order `1` (`TauCeti.eLpNormW1_self_eq_eLpNormWkp_one`).

The point of a second exponent is that estimates whose constant must not depend on the domain can be
made for the critical exponent `1/q = 1/p - 1/d`. On that scale the Sobolev inequality is part of
the norm, and the norm is monotone in `Ω`. So the Sobolev inequality, whose constant depends on the
shape of the domain, is used once, on a convex domain: this is
`TauCeti.exists_eLpNormW1_le_mul_eLpNormW1_of_convex`, in
`TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding.Convex`.

## Main declarations

* `TauCeti.eLpNormW1`: the norm.
* `TauCeti.HasWeakFDerivOn.eLpNormW1_eq`: its value for a given weak derivative, which without
  finite dimension is an upper bound, `TauCeti.HasWeakFDerivOn.eLpNormW1_le`.
* `TauCeti.eLpNormW1_eq_zero_iff`: the maps of norm zero.
* `TauCeti.eLpNormW1_ne_top_iff_memD1p`: the norm is finite exactly on the class `D^{1,p}`
  (`TauCeti.MemD1p`).
* `TauCeti.memW1pLoc_of_eLpNormW1_ne_top`: maps of finite norm are in `W^{1,p}_loc`.
* `TauCeti.eLpNormW1_const_smul`, `TauCeti.eLpNormW1_add_le`: homogeneity and the triangle
  inequality.
* `TauCeti.eLpNormW1_mono`, `TauCeti.eLpNormW1_sup_le`: dependence on the domain.
* `TauCeti.eLpNormW1_le_mul_of_exponent_le`: dependence on the first exponent.
* `TauCeti.exists_eLpNormW1_comp_le`, `TauCeti.exists_eLpNormW1_bilin_le`: composition with `C¹`
  maps and multiplication by `C¹` coefficients.
* `TauCeti.exists_eLpNormW1_comp_fderiv_le`: pullback of one-forms along a `C²` map.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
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

/-- Every weak derivative gives an upper bound for the Sobolev norm. In finite dimension this is an
equality, `TauCeti.HasWeakFDerivOn.eLpNormW1_eq`. -/
theorem HasWeakFDerivOn.eLpNormW1_le (h : HasWeakFDerivOn μ Ω u D) :
    eLpNormW1 q p Ω u μ ≤ eLpNorm u q (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω) :=
  add_le_add le_rfl (iInf₂_le D h)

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

/-- To bound a quantity by the sum of two Sobolev norms, one may assume that both maps have weak
derivatives. -/
private theorem le_eLpNormW1_add_of_forall {a : ℝ≥0∞}
    (h : ∀ D D' : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u D → HasWeakFDerivOn μ Ω' v D' →
      a ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω' v μ) :
    a ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω' v μ := by
  by_cases hu : eLpNormW1 q p Ω u μ = ∞
  · simp [hu]
  by_cases hv : eLpNormW1 q p Ω' v μ = ∞
  · simp [hv]
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hu
  obtain ⟨D', hD'⟩ := exists_hasWeakFDerivOn_of_eLpNormW1_ne_top hv
  exact h D D' hD hD'

/-- **Finiteness of the Sobolev norm**: for nonzero exponents, `‖u‖_{L^q(Ω)} + ‖Du‖_{L^p(Ω)}` is
finite exactly when `u ∈ L^q(Ω)` has a weak derivative in `L^p(Ω)`. -/
theorem eLpNormW1_ne_top_iff_memD1p (hq : q ≠ 0) (hp : p ≠ 0) :
    eLpNormW1 q p Ω u μ ≠ ∞ ↔ MemD1p q p Ω u μ := by
  rw [← lt_top_iff_ne_top, eLpNormW1, ENNReal.add_lt_top, memD1p_iff,
    memLp_iff_eLpNorm_of_ne_zero hq]
  simp only [iInf_lt_iff, exists_prop, memLp_iff_eLpNorm_of_ne_zero hp]

/-- For `0 < p ≤ q`, a map of finite Sobolev norm is in `W^{1,p}_loc`. -/
theorem memW1pLoc_of_eLpNormW1_ne_top [IsFiniteMeasureOnCompacts μ] (hp : p ≠ 0) (hpq : p ≤ q)
    (h : eLpNormW1 q p Ω u μ ≠ ∞) : MemW1pLoc p Ω u μ :=
  ((eLpNormW1_ne_top_iff_memD1p (hp.bot_lt.trans_le hpq).ne' hp).1 h).memW1pLoc hpq

/-- The Sobolev norm depends on the map only up to null sets. -/
theorem eLpNormW1_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    eLpNormW1 q p Ω u μ = eLpNormW1 q p Ω v μ := by
  rw [eLpNormW1, eLpNormW1, eLpNorm_congr_ae h]
  congr 1
  exact iInf_congr fun D => iInf_congr_Prop
    ⟨fun hD => hD.congr_ae h, fun hD => hD.congr_ae h.symm⟩ fun _ => rfl

@[simp]
theorem eLpNormW1_zero [CompleteSpace F] : eLpNormW1 q p Ω (0 : E → F) μ = 0 := by
  refine nonpos_iff_eq_zero.1 (hasWeakFDerivOn_zero.eLpNormW1_le.trans_eq ?_)
  rw [eLpNorm_zero, zero_add]
  exact eLpNorm_zero (ε := E →L[ℝ] F)

/-- For `q ≠ 0`, the Sobolev norm vanishes exactly on the maps which are zero almost everywhere. -/
theorem eLpNormW1_eq_zero_iff [CompleteSpace F] (hq : q ≠ 0) :
    eLpNormW1 q p Ω u μ = 0 ↔ u =ᵐ[μ.restrict Ω] 0 :=
  ⟨fun h => (eLpNorm_eq_zero_iff hq).1 (nonpos_iff_eq_zero.1 (eLpNorm_le_eLpNormW1.trans_eq h)),
    fun h => (eLpNormW1_congr_ae h).trans eLpNormW1_zero⟩

@[simp]
theorem eLpNormW1_bot [CompleteSpace F] : eLpNormW1 q p ⊥ u μ = 0 :=
  (eLpNormW1_congr_ae (v := 0) (by simp [Filter.EventuallyEq])).trans eLpNormW1_zero

private theorem eLpNormW1_neg_le : eLpNormW1 q p Ω (-u) μ ≤ eLpNormW1 q p Ω u μ := by
  rw [eLpNormW1, eLpNormW1, eLpNorm_neg]
  exact add_le_add le_rfl (le_iInf₂ fun D hD => (iInf₂_le (-D) hD.neg).trans_eq
    (eLpNorm_neg (F := E →L[ℝ] F) D p _))

@[simp]
theorem eLpNormW1_neg : eLpNormW1 q p Ω (-u) μ = eLpNormW1 q p Ω u μ :=
  eLpNormW1_neg_le.antisymm (by simpa using eLpNormW1_neg_le (u := -u) (q := q) (p := p) (Ω := Ω))

private theorem eLpNormW1_const_smul_le {c : ℝ} (hc : c ≠ 0) :
    eLpNormW1 q p Ω (c • u) μ ≤ ‖c‖ₑ * eLpNormW1 q p Ω u μ := by
  have hc' : ‖c‖ₑ ≠ 0 := by simpa using hc
  rw [eLpNormW1, eLpNormW1, eLpNorm_const_smul, mul_add, ENNReal.mul_iInf_of_ne hc' eNorm_ne_top]
  refine add_le_add le_rfl (le_iInf fun D => ?_)
  rw [ENNReal.mul_iInf_of_ne hc' eNorm_ne_top]
  exact le_iInf fun hD => (iInf₂_le (c • D) (hD.const_smul c)).trans_eq
    (eLpNorm_const_smul (F := E →L[ℝ] F) c D p _)

/-- **Homogeneity of the Sobolev norm.** -/
theorem eLpNormW1_const_smul [CompleteSpace F] (c : ℝ) (u : E → F) :
    eLpNormW1 q p Ω (c • u) μ = ‖c‖ₑ * eLpNormW1 q p Ω u μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (eLpNormW1_const_smul_le hc).antisymm ?_
  have h := eLpNormW1_const_smul_le (q := q) (p := p) (Ω := Ω) (μ := μ) (u := c • u)
    (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc] at h
  calc ‖c‖ₑ * eLpNormW1 q p Ω u μ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * eLpNormW1 q p Ω (c • u) μ) := by gcongr
    _ = eLpNormW1 q p Ω (c • u) μ := by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- The Sobolev norm is monotone in the domain. -/
theorem eLpNormW1_mono (hΩ : Ω' ≤ Ω) : eLpNormW1 q p Ω' u μ ≤ eLpNormW1 q p Ω u μ :=
  add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl))
    (le_iInf₂ fun D hD => (iInf₂_le D (hD.mono hΩ)).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ le_rfl)))

/-- The triangle inequality for the Sobolev norm. -/
theorem eLpNormW1_add_le [OpensMeasurableSpace E] (hq : 1 ≤ q) (hp : 1 ≤ p) :
    eLpNormW1 q p Ω (u + v) μ ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω v μ := by
  rw [eLpNormW1, eLpNormW1, eLpNormW1, add_add_add_comm]
  refine add_le_add (eLpNorm_add_le hq) (ENNReal.le_iInf₂_add_iInf₂ fun D hD D' hD' => ?_)
  -- The type argument is explicit because unifying it through the norm of `E →L[ℝ] F` is slow.
  exact (iInf₂_le _ (hD.add hD')).trans (eLpNorm_add_le (ε := E →L[ℝ] F) (f := D) (g := D') hp)

/-- The triangle inequality for a difference, in the Sobolev norm. -/
theorem eLpNormW1_sub_le [OpensMeasurableSpace E] (hq : 1 ≤ q) (hp : 1 ≤ p) :
    eLpNormW1 q p Ω (u - v) μ ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω v μ := by
  rw [sub_eq_add_neg, ← eLpNormW1_neg (u := v)]
  exact eLpNormW1_add_le hq hp

/-- On a set of finite measure, the Sobolev norm for a smaller first exponent is at most a multiple
of the norm for a larger one. -/
theorem eLpNormW1_le_mul_of_exponent_le (hqr : q ≤ r) :
    eLpNormW1 q p Ω u μ ≤
      (μ Ω ^ (1 / q.toReal - 1 / r.toReal) + 1) * eLpNormW1 r p Ω u μ := by
  rw [eLpNormW1, eLpNormW1, mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left' le_add_self)
  by_cases hu : AEStronglyMeasurable u (μ.restrict Ω)
  · refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr hu).trans ?_
    rw [Measure.restrict_apply_univ, mul_comm]
    gcongr
    exact le_self_add
  · rw [eLpNorm_of_not_aestronglyMeasurable (p := r) hu, ENNReal.mul_top (by simp)]
    exact le_top

/-- On an open subset of `ℂ` with Lebesgue measure, the Sobolev norm with both exponents `p` is the
`W^{1,p}` norm `TauCeti.eLpNormWkp`. -/
theorem eLpNormW1_self_eq_eLpNormWkp_one {Ω : Opens ℂ} {u : ℂ → F} :
    eLpNormW1 p p Ω u = eLpNormWkp p Ω 1 u := by
  simp only [eLpNormW1, eLpNormWkp_succ, eLpNormWkp_zero, Opens.interior_coe]

section

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The Sobolev norm is computed by every weak derivative. -/
theorem HasWeakFDerivOn.eLpNormW1_eq (h : HasWeakFDerivOn μ Ω u D) :
    eLpNormW1 q p Ω u μ = eLpNorm u q (μ.restrict Ω) + eLpNorm D p (μ.restrict Ω) := by
  refine h.eLpNormW1_le.antisymm ?_
  rw [eLpNormW1]
  exact add_le_add le_rfl (le_iInf₂ fun D' h' => (eLpNorm_congr_ae (h.ae_eq h')).le)

/-- The `Lᵖ` norm of a weak derivative is at most the Sobolev norm. -/
theorem HasWeakFDerivOn.eLpNorm_le_eLpNormW1 (h : HasWeakFDerivOn μ Ω u D) :
    eLpNorm D p (μ.restrict Ω) ≤ eLpNormW1 q p Ω u μ :=
  h.eLpNormW1_eq (q := q) (p := p) ▸ le_add_self

/-- The Sobolev norm on the union of two open sets is at most the sum of the norms on them. -/
theorem eLpNormW1_sup_le (hq : 1 ≤ q) (hp : 1 ≤ p) :
    eLpNormW1 q p (Ω ⊔ Ω') u μ ≤ eLpNormW1 q p Ω u μ + eLpNormW1 q p Ω' u μ := by
  refine le_eLpNormW1_add_of_forall fun D D' hD hD' => ?_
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
  have hexp := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg (one_pos.trans_le hp).ne' hpq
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
    refine (ContinuousLinearMap.eLpNorm_flip_apply_le
      (measurable_fderiv ℝ _).aestronglyMeasurable hum (hm.mono hM') p).trans ?_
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

end TauCeti
