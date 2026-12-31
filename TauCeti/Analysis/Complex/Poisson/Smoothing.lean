/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Lp
import TauCeti.Analysis.Complex.Poisson.Semigroup
import TauCeti.Analysis.Complex.Poisson.Sharpness
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Young

/-!
# Poisson dilation between different Bochner spaces

At every radius in `[0,1)`, Poisson dilation is a bounded operator from any Bochner
`Lᵖ` to any Bochner `L^q` on the probability circle, for `1 ≤ p, q ≤ ∞`. The kernel
belongs to `L^q`, so Young's inequality applies even to `L¹` input.

For nonzero Banach targets, constants give a lower bound of one on the norm.
The norm is independent of the target and is nondecreasing in the radius.
When `p < q`, the radii where the norm is one form a closed interval starting at
zero. Its right endpoint is bounded above by the quadratic test on the first
Fourier mode. Closedness uses strong continuity on `L¹` and lower semicontinuity
of the `L^q` seminorm there, including for `q = ∞`.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.6.3.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (𝕜 p q) in
/-- Poisson dilation from `Lᵖ` to `L^q` at a radius strictly below one.
Both exponents may be infinite. The construction uses the Poisson kernel of
`poissonDilationLp` in Young’s `MemLp.convolutionLpL` with input exponent one. -/
def poissonDilationLpLq (ρ : Ico (0 : ℝ) 1) :
    Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ))) →L[𝕜]
      Lp E q (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  have := SMulCommClass.symm ℝ 𝕜 E
  have hr : ‖(ρ : ℂ)‖ < 1 := (Complex.norm_of_nonneg ρ.property.1).trans_lt ρ.property.2
  have hk : MemLp (fun t : UnitAddCircle ↦
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) • ContinuousLinearMap.id 𝕜 E)
      q AddCircle.haarAddCircle :=
    ((continuous_poissonKernel_toCircle hr).smul continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  (hk.convolutionLpL (p := 1) Fact.out (by simp [add_comm])).comp (Lp.ofExponentLEL 𝕜 E Fact.out)

/-- The output is represented by the pointwise Poisson integral of the input. -/
theorem coeFn_poissonDilationLpLq (ρ : Ico (0 : ℝ) 1)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLpLq 𝕜 p q ρ f =ᵐ[AddCircle.haarAddCircle] poissonDilation ρ f := by
  rw [poissonDilationLpLq, ContinuousLinearMap.comp_apply]
  refine (MemLp.coeFn_convolutionLpL _ _ _ _).trans (.of_forall fun x ↦ ?_)
  simp only [Lp.coeFn_ofExponentLEL, convolution_def, ContinuousLinearMap.id_apply,
    smul_apply, poissonDilation_apply ρ.property.2.ne]

/-- At equal exponents the smoothing operator agrees with the Poisson semigroup. -/
@[simp] theorem poissonDilationLpLq_self (ρ : Ico (0 : ℝ) 1) :
    poissonDilationLpLq 𝕜 (E := E) p p ρ =
      poissonDilationLp 𝕜 p ⟨ρ, ρ.property.1, ρ.property.2.le⟩ := by
  ext1 f
  exact Lp.ext ((coeFn_poissonDilationLpLq ρ f).trans (coeFn_poissonDilationLp
    ⟨ρ, ρ.property.1, ρ.property.2.le⟩ f).symm)

/-- At zero the output is the constant Haar average, in the requested exponent. -/
@[simp] theorem _root_.MeasureTheory.Lp.poissonDilationLpLq_zero
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLpLq 𝕜 p q 0 f =
      Lp.const q AddCircle.haarAddCircle (∫ x, f x ∂AddCircle.haarAddCircle) := by
  apply Lp.ext
  refine (coeFn_poissonDilationLpLq _ f).trans ?_
  rw [Set.Ico.coe_zero, poissonDilation_zero]
  exact (Lp.coeFn_const _ _ _).symm

/-- An operator norm bound is equivalent to the corresponding estimate on representatives. -/
theorem eNorm_poissonDilationLpLq_le_iff (ρ : Ico (0 : ℝ) 1) {K : ℝ≥0∞} :
    ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ₑ ≤ K ↔
      ∀ f : UnitAddCircle → E, MemLp f p AddCircle.haarAddCircle →
        eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
          K * eLpNorm f p AddCircle.haarAddCircle := by
  rw [ContinuousLinearMap.opENorm_le_iff]
  constructor
  · intro h f hf
    have he := (coeFn_poissonDilationLpLq (𝕜 := 𝕜) (q := q) ρ (hf.toLp f)).trans
      (poissonDilation_congr_ae _ hf.coeFn_toLp)
    simpa only [Lp.eNorm_toLp, Lp.eNorm_def, eLpNorm_congr_ae he,
      eLpNorm_congr_ae hf.coeFn_toLp] using h (hf.toLp f)
  · intro h f
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (coeFn_poissonDilationLpLq ρ f)]
    exact h f (Lp.memLp f)

variable [CompleteSpace E]

/-- Poisson dilation sends a constant in the input space to the same constant in the
output space. -/
@[simp] theorem poissonDilationLpLq_const (ρ : Ico (0 : ℝ) 1) (v : E) :
    poissonDilationLpLq 𝕜 p q ρ (Lp.const p AddCircle.haarAddCircle v) =
      Lp.const q AddCircle.haarAddCircle v := by
  apply Lp.ext
  refine (coeFn_poissonDilationLpLq ρ _).trans ?_
  refine (poissonDilation_congr_ae _ (Lp.coeFn_const p AddCircle.haarAddCircle v)).trans ?_
  exact (Filter.EventuallyEq.of_eq (poissonDilation_const ρ.property.1 ρ.property.2.le v)).trans
    (Lp.coeFn_const q AddCircle.haarAddCircle v).symm

/-- A Poisson contraction applied after smoothing gives smoothing at the product radius.
The contraction may have radius one, where it is the identity. -/
@[simp] theorem poissonDilationLp_poissonDilationLpLq (ρ : Icc (0 : ℝ) 1) (σ : Ico (0 : ℝ) 1)
    (f : Lp E p (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    poissonDilationLp 𝕜 q ρ (poissonDilationLpLq 𝕜 p q σ f) =
      poissonDilationLpLq 𝕜 p q ⟨ρ * σ, mul_nonneg ρ.property.1 σ.property.1,
        (mul_le_of_le_one_left σ.property.1 ρ.property.2).trans_lt σ.property.2⟩ f := by
  apply Lp.ext
  refine (coeFn_poissonDilationLp ρ _).trans ?_
  refine (poissonDilation_congr_ae _ (coeFn_poissonDilationLpLq σ f)).trans ?_
  rw [poissonDilation_poissonDilation ρ.property.1 ρ.property.2 σ.property.1 σ.property.2.le
    ((Lp.memLp f).integrable Fact.out)]
  symm
  exact coeFn_poissonDilationLpLq _ f

variable [Nontrivial E]

/-- Testing on a constant unit vector gives a lower bound of one at every radius. -/
theorem one_le_norm_poissonDilationLpLq (ρ : Ico (0 : ℝ) 1) :
    1 ≤ ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hp := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  simpa [Lp.norm_const _ _ _ hp, Lp.norm_const _ _ _ hq, hv] using
    (poissonDilationLpLq 𝕜 p q ρ).le_opNorm (Lp.const p AddCircle.haarAddCircle v)

/-- For a nonzero Banach target, testing all boundary data gives exactly the operator
norm bound. Inputs of infinite seminorm impose no further restriction, since the norm
is at least one. -/
theorem eNorm_poissonDilationLpLq_le_iff_forall (ρ : Ico (0 : ℝ) 1) {K : ℝ≥0∞} :
    ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ₑ ≤ K ↔
      ∀ f : UnitAddCircle → E, AEStronglyMeasurable f AddCircle.haarAddCircle →
        eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
          K * eLpNorm f p AddCircle.haarAddCircle := by
  constructor
  · intro h f _
    rcases eq_or_ne (eLpNorm f p AddCircle.haarAddCircle) ∞ with ht | ht
    · have hK : 1 ≤ K := le_trans (by
        rw [← ofReal_norm, ENNReal.one_le_ofReal]
        exact one_le_norm_poissonDilationLpLq ρ) h
      rw [ht, ENNReal.mul_top (zero_lt_one.trans_le hK).ne']
      exact le_top
    exact (eNorm_poissonDilationLpLq_le_iff ρ).mp h _
      ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p))).mpr ht.lt_top)
  · intro h
    exact (eNorm_poissonDilationLpLq_le_iff ρ).mpr fun f hf ↦ h f hf.aestronglyMeasurable

/-- The norm between two Bochner spaces is the norm for real scalar functions,
independently of the nonzero Banach target and the compatible scalar action. -/
theorem norm_poissonDilationLpLq_eq_real (ρ : Ico (0 : ℝ) 1) :
    ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ = ‖poissonDilationLpLq ℝ (E := ℝ) p q ρ‖ := by
  have he : ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ₑ =
      ‖poissonDilationLpLq ℝ (E := ℝ) p q ρ‖ₑ := by
    refine eq_of_forall_ge_iff fun K ↦ ?_
    rw [eNorm_poissonDilationLpLq_le_iff_forall, eNorm_poissonDilationLpLq_le_iff_forall]
    exact eLpNorm_poissonDilation_le_iff_scalar ρ.property.1 ρ.property.2.le p q K
  simpa only [toReal_eNorm] using congrArg ENNReal.toReal he

/-- For a nonzero Banach target, contractivity of the seminorms is equivalent to
operator norm exactly one. -/
theorem norm_poissonDilationLpLq_eq_one_iff (ρ : Ico (0 : ℝ) 1) :
    ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ = 1 ↔
      ∀ f : UnitAddCircle → E, MemLp f p AddCircle.haarAddCircle →
        MemLp (poissonDilation ρ f) q AddCircle.haarAddCircle ∧
        eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
          eLpNorm f p AddCircle.haarAddCircle := by
  rw [le_antisymm_iff, and_iff_left (one_le_norm_poissonDilationLpLq ρ),
    ← ENNReal.ofReal_le_one, ofReal_norm, eNorm_poissonDilationLpLq_le_iff]
  simp only [one_mul]
  refine ⟨fun h f hf ↦ ⟨?_, h f hf⟩, fun h f hf ↦ (h f hf).2⟩
  exact (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q))).mpr
    ((h f hf).trans_lt hf.eLpNorm_lt_top)

omit [Nontrivial E] in
/-- Moving the radius towards the boundary can only increase the operator norm. -/
theorem monotone_norm_poissonDilationLpLq :
    Monotone fun ρ ↦ ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ := by
  intro ρ σ h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hs : (0 : ℝ) < σ := ρ.property.1.trans_lt hlt
  let r : Icc (0 : ℝ) 1 :=
    ⟨ρ / (σ : ℝ), div_nonneg ρ.property.1 hs.le, (div_le_one hs).mpr h⟩
  have hr : (r : ℝ) * σ = ρ := by
    dsimp only [r]
    rw [div_mul_cancel₀ _ hs.ne']
  have he : poissonDilationLpLq 𝕜 (E := E) p q ρ =
      (poissonDilationLp 𝕜 q r).comp (poissonDilationLpLq 𝕜 p q σ) := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, poissonDilationLp_poissonDilationLpLq, hr,
      Subtype.coe_eta]
  simp only [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_poissonDilationLp_le r))

/-- The operator norm is one whenever the output exponent is no larger than the input
exponent. This includes the equal-exponent contractions. -/
theorem norm_poissonDilationLpLq_eq_one_of_le (ρ : Ico (0 : ℝ) 1) (h : q ≤ p) :
    ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ = 1 :=
  le_antisymm (by
    rw [← ENNReal.ofReal_le_one, ofReal_norm, eNorm_poissonDilationLpLq_le_iff_forall]
    intro f hf
    rw [one_mul]
    exact (eLpNorm_le_eLpNorm_of_exponent_le h).trans
      (eLpNorm_poissonDilation_le ρ.property.1 ρ.property.2.le hf Fact.out))
    (one_le_norm_poissonDilationLpLq ρ)

section Radius

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- For integrable boundary data, any output seminorm is lower semicontinuous in
the radius, even if it is infinite at radius one. -/
theorem _root_.MeasureTheory.Integrable.lowerSemicontinuous_eLpNorm_poissonDilation
    {f : UnitAddCircle → F}
    (hf : Integrable f AddCircle.haarAddCircle) (q : ℝ≥0∞) :
    LowerSemicontinuous fun ρ : Icc (0 : ℝ) 1 ↦
      eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle := by
  have hm := memLp_one_iff_integrable.mpr hf
  have he (ρ : Icc (0 : ℝ) 1) :
      eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle =
        eLpNorm (poissonDilationLp ℝ 1 ρ (hm.toLp f)) q AddCircle.haarAddCircle :=
    eLpNorm_congr_ae ((coeFn_poissonDilationLp ρ (hm.toLp f)).trans
      (poissonDilation_congr_ae _ hm.coeFn_toLp)).symm
  simp_rw [he]
  exact (lowerSemicontinuous_eLpNorm_Lp .rfl q).comp
    (continuous_poissonDilationLp_apply (𝕜 := ℝ) ENNReal.one_ne_top (hm.toLp f))

end Radius

/-- **Largest contractive radius.** For `1 ≤ p < q ≤ ∞`, the Poisson operators of norm
one are exactly those with radii in a closed interval `[0,r]`, where `r < 1` and
`r² (q - 1) ≤ p - 1`. Larger radii give norm strictly greater than one. -/
theorem exists_norm_poissonDilationLpLq_eq_one_iff_le (hpq : p < q) :
    ∃ r : Ico (0 : ℝ) 1, ENNReal.ofReal ((r : ℝ) ^ 2) * (q - 1) ≤ p - 1 ∧
      ∀ ρ : Ico (0 : ℝ) 1, ‖poissonDilationLpLq 𝕜 (E := E) p q ρ‖ = 1 ↔ ρ ≤ r := by
  let S := {ρ : Icc (0 : ℝ) 1 | ∀ f : UnitAddCircle → E, MemLp f p AddCircle.haarAddCircle →
    eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤ eLpNorm f p AddCircle.haarAddCircle}
  have hc : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun f ↦ isClosed_iInter fun hf ↦
      ((hf.integrable Fact.out).lowerSemicontinuous_eLpNorm_poissonDilation q).isClosed_preimage _
  have hp := (Fact.out : 1 ≤ p)
  have h0 : (0 : Icc (0 : ℝ) 1) ∈ S := fun _ hf ↦ by
    rw [Set.Icc.coe_zero]
    exact eLpNorm_poissonDilation_zero_le hf.aestronglyMeasurable hp
      (zero_lt_one.trans (hp.trans_lt hpq)).ne'
  obtain ⟨r, hr, hmax⟩ := hc.isCompact.exists_isGreatest ⟨0, h0⟩
  have ht := ofReal_sq_mul_sub_le_of_eLpNorm_poissonDilation_le (E := E)
    (p := p) (q := q) r.property.1 r.property.2
    (fun f hf ↦ hr f (hf.memLp_of_hasCompactSupport (.of_compactSpace _)))
  have hr1 : (r : ℝ) < 1 := by
    refine r.property.2.lt_of_ne fun he ↦ hpq.not_ge ?_
    simp only [he, one_pow, ENNReal.ofReal_one, one_mul] at ht
    simpa only [tsub_add_cancel_of_le hp, tsub_add_cancel_of_le (hp.trans hpq.le)] using
      add_le_add_left ht 1
  let r' : Ico (0 : ℝ) 1 := ⟨r, r.property.1, hr1⟩
  refine ⟨r', ht, fun ρ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact hmax (a := ⟨ρ, ρ.property.1, ρ.property.2.le⟩) fun f hf ↦
      ((norm_poissonDilationLpLq_eq_one_iff ρ).mp h f hf).2
  · have hle : ‖poissonDilationLpLq 𝕜 (E := E) p q r'‖ₑ ≤ 1 :=
      (eNorm_poissonDilationLpLq_le_iff r').mpr fun f hf ↦ by simpa only [one_mul] using hr f hf
    rw [← ofReal_norm, ENNReal.ofReal_le_one] at hle
    exact le_antisymm ((monotone_norm_poissonDilationLpLq h).trans hle)
      (one_le_norm_poissonDilationLpLq ρ)

end TauCeti
