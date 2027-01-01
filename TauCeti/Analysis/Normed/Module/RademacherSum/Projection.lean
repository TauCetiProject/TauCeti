/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming

/-!
# Change of exponent for bounded Rademacher projections

Uniform boundedness of the first-order Rademacher projections on finite cubes is independent
of the exponent in `(1, ∞)`. This is the exponent independence in the definition of
K-convexity. Kahane's inequality compares the moments of the output, which is a Rademacher
sum. Transposition under the integral pairing transfers a bound to the real continuous dual
at the conjugate exponent, without identifying the full dual of a Bochner space.

The seminorm of a projection on the cube is the random norm of its singleton Walsh coefficients
with independent real signs, at every exponent (`TauCeti.eLpNorm_rademacherProjection_eq_lawNorm`).

All statements use the real scalar structure, so they also apply to complex spaces by
restriction of scalars. Neither completeness nor reflexivity of the fibre is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 309–311.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The uniform cube seminorm of a sum of coordinate signs times vectors is the random norm of the
vectors with independent real Rademacher coefficients, at every exponent. -/
theorem eLpNorm_sum_walsh_singleton_smul_eq_lawNorm
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) (v : ι → E) :
    eLpNorm (fun x ↦ ∑ i, walsh {i} x • v i) p (uniformOn Set.univ) =
      Probability.rademacherMeasure.lawNorm p v := by
  have h := eLpNorm_comp_measurePreserving
    (.of_discrete : AEStronglyMeasurable (fun x ↦ ∑ i, walsh {i} x • v i) (uniformOn Set.univ))
    ((signCubeEquiv ι).measurePreserving_uniformOn_univ .of_discrete) (p := p)
  rw [← h, ← eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure]
  congr 1
  funext ε
  exact sum_walsh_singleton_signCubeEquiv_smul ε v

/-- The uniform cube seminorm of the first-order projection is the random norm of its singleton
Walsh coefficients with independent real Rademacher coefficients, at every exponent. -/
theorem eLpNorm_rademacherProjection_eq_lawNorm
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (f : (ι → ZMod 2) → E) :
    eLpNorm (rademacherProjection f) p (uniformOn Set.univ) =
      Probability.rademacherMeasure.lawNorm p (fun i ↦ walshCoeff f {i}) := by
  rw [← eLpNorm_sum_walsh_singleton_smul_eq_lawNorm, funext (rademacherProjection_apply f)]

/-- The uniform cube seminorm of the first-order projection is the Rademacher moment of
its singleton Walsh coefficients. -/
theorem eLpNorm_rademacherProjection_eq_ofReal_rademacherMoment
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (f : (ι → ZMod 2) → E) :
    eLpNorm (rademacherProjection f) (.ofReal p) (uniformOn Set.univ) =
      ENNReal.ofReal (rademacherMoment p (fun i ↦ walshCoeff f {i})) := by
  rw [eLpNorm_rademacherProjection_eq_lawNorm, Measure.lawNorm_rademacherMeasure hp]

/-- A real linear isometric embedding pulls a Rademacher projection bound back to the
domain at the same exponent and on the same cube. -/
theorem _root_.LinearIsometry.eLpNorm_rademacherProjection_le
    {E F : Type*} {p C : ℝ≥0∞} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (J : E →ₗᵢ[ℝ] F)
    (hC : ∀ g : (ι → ZMod 2) → F, eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
      C * eLpNorm g p (uniformOn Set.univ)) (f : (ι → ZMod 2) → E) :
    eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
      C * eLpNorm f p (uniformOn Set.univ) := by
  have hJ : (fun x ↦ J (rademacherProjection f x)) = rademacherProjection (fun x ↦ J (f x)) :=
    funext (J.toLinearMap.map_rademacherProjection f)
  have hiso (g : (ι → ZMod 2) → E) :
      eLpNorm (fun x ↦ J (g x)) p (uniformOn Set.univ) =
        eLpNorm g p (uniformOn Set.univ) :=
    eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun _ ↦ J.eNorm_map _)
  rw [← hiso f, ← hiso (rademacherProjection f), hJ]
  exact hC _

/-- At conjugate exponents the same bound holds for the Rademacher projection on a normed
space and on its real continuous dual. The endpoint exponents are included. -/
theorem rademacherProjection_bound_dual_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q C : ℝ≥0∞} [p.HolderConjugate q] :
    (∀ g : (ι → ZMod 2) → StrongDual ℝ E,
      eLpNorm (rademacherProjection g) q (uniformOn Set.univ) ≤
        C * eLpNorm g q (uniformOn Set.univ)) ↔
    (∀ f : (ι → ZMod 2) → E,
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ)) := by
  have htranspose (g : (ι → ZMod 2) → StrongDual ℝ E) (f : (ι → ZMod 2) → E) :
      (∫ x, g x (rademacherProjection f x) ∂uniformOn Set.univ) =
        ∫ x, rademacherProjection g x (f x) ∂uniformOn Set.univ := by
    simpa only [Probability.integral_uniformOn_univ_eq_expect] using
      expect_apply_rademacherProjection g f
  constructor
  · intro h f
    refine AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le
      (𝕜 := ℝ) (Y := ⊤) (q' := q) ?_ .of_discrete ?_
    · intro x r hr
      obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℝ x
      exact ⟨φ, Submodule.mem_top, hφ, by simpa [hφx] using hr⟩
    · intro g _ _
      rw [htranspose]
      calc
        _ ≤ eLpNorm (rademacherProjection g) q (uniformOn Set.univ) *
            eLpNorm f p (uniformOn Set.univ) := enorm_integral_clm_apply_le
        _ ≤ (C * eLpNorm g q (uniformOn Set.univ)) *
            eLpNorm f p (uniformOn Set.univ) := mul_le_mul' (h g) le_rfl
        _ = _ := by ac_rfl
  · intro h g
    apply AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le
      (.of_discrete) (p := p)
    intro f _
    rw [← htranspose]
    calc
      _ ≤ eLpNorm g q (uniformOn Set.univ) *
          eLpNorm (rademacherProjection f) p (uniformOn Set.univ) :=
        enorm_integral_clm_apply_le
      _ ≤ eLpNorm g q (uniformOn Set.univ) *
          (C * eLpNorm f p (uniformOn Set.univ)) := mul_le_mul' le_rfl (h f)
      _ = _ := by ac_rfl

/-- A Rademacher projection bound transfers to a larger finite exponent at the cost of
Kahane's constant. The coefficient is independent of the dimension. -/
theorem eLpNorm_rademacherProjection_le_of_exponent_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ f : (ι → ZMod 2) → E,
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ)) (f : (ι → ZMod 2) → E) :
    eLpNorm (rademacherProjection f) q (uniformOn Set.univ) ≤
      (kahaneConst p.toReal q.toReal : ℝ≥0∞) * C *
        eLpNorm f q (uniformOn Set.univ) := by
  have hptop : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hptop
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (hp.trans_le hpq).ne' hq
  have h := ENNReal.ofReal_le_ofReal (rademacherMoment_le_kahaneConst_mul hp0 hq0
    (fun i ↦ walshCoeff f {i}))
  rw [ENNReal.ofReal_mul (kahaneConst p.toReal q.toReal).coe_nonneg,
    ENNReal.ofReal_coe_nnreal,
    ← eLpNorm_rademacherProjection_eq_ofReal_rademacherMoment hp0,
    ← eLpNorm_rademacherProjection_eq_ofReal_rademacherMoment hq0,
    ENNReal.ofReal_toReal hptop, ENNReal.ofReal_toReal hq] at h
  exact h.trans (by
    calc
      _ ≤ (kahaneConst p.toReal q.toReal : ℝ≥0∞) *
          (C * eLpNorm f p (uniformOn Set.univ)) := mul_le_mul' le_rfl (hC f)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := uniformOn Set.univ) hpq)))

/-- Uniform boundedness of the Rademacher projections is independent of the exponent in
`(1, ∞)`. Thus K-convexity can be tested at any one exponent in this interval. -/
theorem exists_uniform_rademacherProjection_bound_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ≥0∞}
    (hp : 1 < p) (hq : 1 < q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞) :
    (∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ)) ↔
    (∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
      eLpNorm (rademacherProjection f) q (uniformOn Set.univ) ≤
        C * eLpNorm f q (uniformOn Set.univ)) := by
  suffices transfer : ∀ (p q : ℝ≥0∞), 1 < p → 1 < q → q ≠ ∞ →
      (∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
        eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
          C * eLpNorm f p (uniformOn Set.univ)) →
      ∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
        eLpNorm (rademacherProjection f) q (uniformOn Set.univ) ≤
          C * eLpNorm f q (uniformOn Set.univ) from
    ⟨transfer p q hp hq hqtop, transfer q p hq hp hptop⟩
  intro p q hp hq hqtop ⟨C, hC⟩
  by_cases hpq : p ≤ q
  · refine ⟨kahaneConst p.toReal q.toReal * C, fun n f ↦ ?_⟩
    simpa only [ENNReal.coe_mul] using
      eLpNorm_rademacherProjection_le_of_exponent_le (zero_lt_one.trans hp) hpq hqtop (hC n) f
  let : p.HolderConjugate p.conjExponent := .conjExponent hp.le
  let : q.HolderConjugate q.conjExponent := .conjExponent hq.le
  have horder : p.conjExponent ≤ q.conjExponent :=
    ENNReal.conjExponent_le_conjExponent (le_of_not_ge hpq)
  have hp' : 0 < p.conjExponent := ENNReal.HolderConjugate.pos p.conjExponent p
  have hq' : q.conjExponent ≠ ∞ := ENNReal.conjExponent_ne_top hq
  refine ⟨kahaneConst p.conjExponent.toReal q.conjExponent.toReal * C, fun n ↦ ?_⟩
  apply (rademacherProjection_bound_dual_iff (p := q) (q := q.conjExponent)).mp
  intro g
  simpa only [ENNReal.coe_mul] using
    eLpNorm_rademacherProjection_le_of_exponent_le hp' horder hq'
      ((rademacherProjection_bound_dual_iff (p := p) (q := p.conjExponent)).mpr (hC n)) g

end TauCeti
