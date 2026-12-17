/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Distributions.Rademacher.Moment
public import Mathlib.Probability.UniformOn
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Embedding finite supremum spaces by randomization

The Rademacher synthesis operator sends real coefficients `a` to the random sum
`∑ i, ε i • (a i • x i)` in Bochner `Lᵖ` on the uniform sign cube. For finite `p ≥ 1`,
its operator norm is exactly the Rademacher `p`-th moment of `x`. If every `x i` has
norm at least `θ > 0`, synthesis is bounded below by `θ` times the supremum norm.

In particular one can take the vectors `x i` themselves in a Bochner space. Applied
to martingale jumps, these estimates construct finite supremum spaces inside a
randomized Bochner space, with distortion controlled by the randomized terminal
norm divided by a common lower bound on the jump norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, proof of Theorem 4.3.3, pp. 306–307, and the authors' errata, p. 307.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
/-- On the uniform sign cube, the norm of the Bochner class of a signed sum is its
Rademacher moment. -/
theorem norm_toLp_sum_units_smul (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : ι → E) :
    ‖(MemLp.of_discrete (p := p) (μ := uniformOn (Set.univ : Set (ι → ℤˣ)))
      (f := fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i)).toLp (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i)‖ =
      rademacherMoment p.toReal x := by
  have hm := eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment
    (ENNReal.toReal_pos hp0 hp) x
  rw [ENNReal.ofReal_toReal hp] at hm
  rw [Lp.norm_toLp, hm, ENNReal.toReal_ofReal (rademacherMoment_nonneg _ _)]

private def rademacherSummand (p : ℝ≥0∞) (x : ι → E) (i : ι) :
    Lp E p (uniformOn (Set.univ : Set (ι → ℤˣ))) :=
  (MemLp.of_discrete (f := fun ε : ι → ℤˣ ↦ ε i • x i)).toLp
    (fun ε : ι → ℤˣ ↦ ε i • x i)

omit [DecidableEq ι] [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private theorem coeFn_rademacherSummand (x : ι → E) (i : ι) :
    rademacherSummand p x i =ᵐ[uniformOn (Set.univ : Set (ι → ℤˣ))]
      fun ε : ι → ℤˣ ↦ ε i • x i :=
  MemLp.coeFn_toLp _

/-- The Rademacher synthesis operator from the finite real supremum space to Bochner
`Lᵖ` on the uniform sign cube. The construction also makes sense at `p = ∞`. -/
def rademacherSynthesis (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → E) :
    PiLp ∞ (fun _ : ι ↦ ℝ) →L[ℝ]
      Lp E p (uniformOn (Set.univ : Set (ι → ℤˣ))) :=
  (Fintype.linearCombination ℝ (rademacherSummand p x)).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv ∞ ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap

omit [DecidableEq ι] in
/-- Synthesis has the expected random-sum representative. -/
theorem coeFn_rademacherSynthesis (x : ι → E) (a : PiLp ∞ (fun _ : ι ↦ ℝ)) :
    rademacherSynthesis p x a =ᵐ[uniformOn (Set.univ : Set (ι → ℤˣ))]
      fun ε : ι → ℤˣ ↦ ∑ i, ε i • (a i • x i) := by
  simp only [rademacherSynthesis, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_apply, Fintype.linearCombination_apply]
  have hsum : ⇑(∑ i, a i • rademacherSummand p x i) =ᵐ[
      uniformOn (Set.univ : Set (ι → ℤˣ))]
      fun ε ↦ ∑ i, a i • rademacherSummand p x i ε := by
    filter_upwards [Lp.coeFn_linearCombination
      ((Finsupp.linearEquivFunOnFinite ℝ ℝ ι).symm a.ofLp) (rademacherSummand p x)] with ε hε
    simpa only [Finsupp.linearCombination_eq_fintype_linearCombination_apply,
      Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply] using hε
  filter_upwards [hsum, (Filter.eventually_all).2
    (fun i ↦ coeFn_rademacherSummand (p := p) x i)] with ε hsum hx
  rw [hsum]
  exact sum_congr rfl fun i _ ↦ by rw [hx i, smul_comm]

/-- The norm of synthesis at a coefficient family is its weighted Rademacher moment. -/
@[simp]
theorem norm_rademacherSynthesis_apply (hp : p ≠ ∞) (x : ι → E)
    (a : PiLp ∞ (fun _ : ι ↦ ℝ)) :
    ‖rademacherSynthesis p x a‖ = rademacherMoment p.toReal (fun i ↦ a i • x i) := by
  rw [← norm_toLp_sum_units_smul
    (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))) hp]
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [coeFn_rademacherSynthesis (p := p) x a, MemLp.coeFn_toLp
    (MemLp.of_discrete (p := p) (μ := uniformOn (Set.univ : Set (ι → ℤˣ)))
      (f := fun ε : ι → ℤˣ ↦ ∑ i, ε i • (a i • x i)))] with ε h₁ h₂
  rw [h₁, h₂]

/-- The operator norm of Rademacher synthesis is exactly the moment of its vector family.
Thus real coefficient contraction loses no constant, including for complex fibres viewed
as real spaces. -/
@[simp]
theorem norm_rademacherSynthesis (hp : p ≠ ∞) (x : ι → E) :
    ‖rademacherSynthesis p x‖ = rademacherMoment p.toReal x := by
  have hp1 : 1 ≤ p.toReal := p.dichotomy.resolve_left hp
  apply le_antisymm
  · refine (rademacherSynthesis p x).opNorm_le_bound
      (rademacherMoment_nonneg _ _) fun a ↦ ?_
    rw [norm_rademacherSynthesis_apply hp]
    simpa only [WithLp.toLp_ofLp] using
      (rademacherMoment_smul_le_norm_toLp_top hp1 a.ofLp x).trans_eq (mul_comm _ _)
  · rcases isEmpty_or_nonempty ι with hι | hι
    · simp [rademacherMoment_of_isEmpty (zero_lt_one.trans_le hp1).ne']
    · let a : PiLp ∞ (fun _ : ι ↦ ℝ) := WithLp.toLp ∞ (fun _ ↦ 1)
      have ha : ‖a‖ = 1 := by simp [a]
      have hax : (fun i ↦ a i • x i) = x := by simp [a]
      have h := (rademacherSynthesis p x).le_opNorm a
      rwa [norm_rademacherSynthesis_apply hp, hax, ha, mul_one] at h

omit [DecidableEq ι] in
/-- Each coefficient is recovered in norm from synthesis, with the size of its vector as
the lower-bound factor. -/
theorem norm_mul_norm_le_norm_rademacherSynthesis_apply (hp : p ≠ ∞) (x : ι → E)
    (a : PiLp ∞ (fun _ : ι ↦ ℝ)) (i : ι) :
    ‖a i‖ * ‖x i‖ ≤ ‖rademacherSynthesis p x a‖ := by
  classical
  rw [norm_rademacherSynthesis_apply hp, ← norm_smul (a i) (x i)]
  exact norm_le_rademacherMoment (p := p.toReal)
    (p.dichotomy.resolve_left hp) (fun j ↦ a j • x j) i

omit [DecidableEq ι] in
/-- If the vectors have a common nonnegative lower bound, synthesis is bounded below on the
finite supremum space by that same bound. -/
theorem mul_norm_le_norm_rademacherSynthesis_apply (hp : p ≠ ∞) (x : ι → E)
    {θ : ℝ≥0} (hx : ∀ i, (θ : ℝ) ≤ ‖x i‖)
    (a : PiLp ∞ (fun _ : ι ↦ ℝ)) :
    (θ : ℝ) * ‖a‖ ≤ ‖rademacherSynthesis p x a‖ := by
  have h : ‖((θ : ℝ) • a).ofLp‖ ≤ ‖rademacherSynthesis p x a‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      simpa only [PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg θ.coe_nonneg,
        mul_comm] using
        (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg (a i))).trans
          (norm_mul_norm_le_norm_rademacherSynthesis_apply hp x a i)
  simpa only [PiLp.norm_ofLp, norm_smul, Real.norm_eq_abs, abs_of_nonneg θ.coe_nonneg] using h

omit [DecidableEq ι] in
/-- A positive lower bound on the vectors gives a quantitative linear embedding into
the randomized Bochner space. Combined with `norm_rademacherSynthesis`, its distortion
is at most the Rademacher moment divided by the lower bound. -/
theorem antilipschitzWith_rademacherSynthesis (hp : p ≠ ∞) (x : ι → E)
    {θ : ℝ≥0} (hθ : 0 < θ) (hx : ∀ i, (θ : ℝ) ≤ ‖x i‖) :
    AntilipschitzWith θ⁻¹ (rademacherSynthesis p x) := by
  refine (rademacherSynthesis p x).antilipschitz_of_bound fun a ↦ ?_
  have h := mul_norm_le_norm_rademacherSynthesis_apply hp x hx a
  simpa only [NNReal.coe_inv, div_eq_inv_mul] using (le_div_iff₀ (NNReal.coe_pos.mpr hθ)).2
    (by simpa only [mul_comm] using h)

omit [MeasurableSpace (ι → ℤˣ)] [MeasurableSingletonClass (ι → ℤˣ)] [NormedSpace ℝ E] in
/-- The moment of the Bochner classes of a finite family is its randomized seminorm.
This identifies randomization of functions with synthesis in the Bochner space. -/
theorem ofReal_rademacherMoment_toLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hp : p ≠ ∞) {d : ι → Ω → E} (hd : ∀ i, MemLp (d i) p μ) :
    ENNReal.ofReal (rademacherMoment p.toReal (fun i ↦ (hd i).toLp (d i))) =
      rademacherELpNorm d p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hm := eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment
    (ENNReal.toReal_pos hp0 hp) (fun i ↦ (hd i).toLp (d i))
  rw [ENNReal.ofReal_toReal hp] at hm
  rw [← hm, rademacherELpNorm_def]
  refine eLpNorm_congr_eNorm_ae
    (f := fun ε : ι → ℤˣ ↦ ∑ i, ε i • (hd i).toLp (d i))
    (g := fun ε : ι → ℤˣ ↦ eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ)
    .of_discrete .of_discrete ?_
  apply Filter.Eventually.of_forall
  intro ε
  rw [Lp.eNorm_def, eNorm_eq_self]
  apply eLpNorm_congr_ae
  have he (i : ι) : ⇑(ε i • (hd i).toLp (d i)) =ᵐ[μ] fun ω ↦ ε i • d i ω := by
    rcases Int.units_eq_one_or (ε i) with h | h <;>
      simp only [h, Units.smul_def, Units.val_one, Units.val_neg, one_smul, neg_smul]
    · exact (hd i).coeFn_toLp
    · exact (Lp.coeFn_neg _).trans (Filter.EventuallyEq.neg (hd i).coeFn_toLp)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ ε i • (hd i).toLp (d i)),
    Filter.eventually_all.mpr he] with ω hs ht
  rw [hs]
  exact Finset.sum_congr rfl fun i _ ↦ ht i

end TauCeti
