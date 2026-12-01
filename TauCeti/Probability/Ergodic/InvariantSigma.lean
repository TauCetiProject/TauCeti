/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ergodic.FixedSpace
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Invariant measurable representatives and pre-ergodic conditional expectations

Within the ambient-almost-everywhere strongly measurable real-valued functions, this file
identifies almost-everywhere invariance under a nonsingular endomorphism with almost-everywhere
strong measurability for Mathlib's invariant σ-algebra. It also records that for a pre-ergodic map
on a finite measure space, the invariant σ-algebra is `μ`-trivial, so conditional expectation given
`MeasurableSpace.invariants T` collapses almost everywhere to the constant space average.

The nontrivial direction replaces an almost invariant real-valued function by a pointwise
invariant representative.  For an ambient-measurable representative `g`, the replacement is the
real part of

`limsup (fun n => g (T^[n] ω))`.

Dropping the first term does not change this limsup, so the replacement is pointwise invariant.
Nonsingularity transports the original a.e. invariance along every iterate, making the replacement
a.e. equal to `g`.

## Main results

* `aestronglyMeasurable_invariants_of_comp_ae_eq` — an ambient-a.e. strongly measurable,
  a.e. invariant function has an invariant measurable representative;
* `aestronglyMeasurable_invariants_iff_comp_ae_eq` — the characteristic equivalence;
* `fixedSpace_eq_lpMeas_invariants` — the `Lᵖ` fixed space is exactly Mathlib's `lpMeas` subspace
  for the invariant σ-algebra;
* `PreErgodic.condExp_invariants_ae_eq_average` and
  `PreErgodic.condExp_invariants_ae_eq_integral` — conditional expectation given the invariant
  σ-algebra of a pre-ergodic map is almost everywhere the space average / integral (requiring no
  integrability hypothesis).

The invariant-representative construction and `Lᵖ` fixed-space proofs are adapted from
`cameronfreer/exchangeability`, `Exchangeability/Ergodic/ShiftInvariantRepresentatives.lean` and
`Exchangeability/Ergodic/InvariantSigma.lean`, at commit
`e0532e59ceff23edab44dda9ab0655debbc9cc22`.  This version is generalized from the path-space shift
to an arbitrary nonsingular endomorphism at the function level (and a measure-preserving one on
`Lᵖ`) and uses `MeasurableSpace.invariants` directly.
-/

public section

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## Invariant representatives -/

/-- A canonical pointwise invariant candidate obtained by taking the limsup along forward
orbits. -/
private def invariantRepresentative (T : Ω → Ω) (g : Ω → ℝ) : Ω → ℝ :=
  fun ω => (limsup (fun n : ℕ => (g ((T^[n]) ω) : EReal)) atTop).toReal

private theorem measurable_invariantRepresentative {T : Ω → Ω} (hT : Measurable T)
    {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (invariantRepresentative T g) := by
  apply measurable_ereal_toReal.comp
  apply Measurable.limsup
  intro n
  exact measurable_coe_real_ereal.comp (hg.comp (hT.iterate n))

omit [MeasurableSpace Ω] in
private theorem invariantRepresentative_comp (T : Ω → Ω) (g : Ω → ℝ) :
    invariantRepresentative T g ∘ T = invariantRepresentative T g := by
  funext ω
  apply congrArg EReal.toReal
  simpa only [invariantRepresentative, comp_apply, Function.iterate_succ_apply,
    Nat.succ_eq_add_one] using
    limsup_nat_add (fun n : ℕ => (g ((T^[n]) ω) : EReal)) 1

private theorem iterate_comp_ae_eq_of_comp_ae_eq {T : Ω → Ω}
    (hT : QuasiMeasurePreserving T μ μ) {g : Ω → ℝ} (hg : g ∘ T =ᵐ[μ] g) :
    ∀ n : ℕ, g ∘ T^[n] =ᵐ[μ] g := by
  intro n
  induction n with
  | zero => simp
  | succ n hn =>
      rw [Function.iterate_succ]
      exact (hT.ae_eq_comp hn).trans hg

private theorem invariantRepresentative_ae_eq {T : Ω → Ω}
    (hT : QuasiMeasurePreserving T μ μ) {g : Ω → ℝ} (hg : g ∘ T =ᵐ[μ] g) :
    invariantRepresentative T g =ᵐ[μ] g := by
  have hiter : ∀ᵐ ω ∂μ, ∀ n : ℕ, g ((T^[n]) ω) = g ω := by
    rw [ae_all_iff]
    exact fun n => iterate_comp_ae_eq_of_comp_ae_eq hT hg n
  filter_upwards [hiter] with ω hω
  have hconst :
      (fun n : ℕ => (g ((T^[n]) ω) : EReal)) = fun _ => (g ω : EReal) := by
    funext n
    exact congrArg (fun x : ℝ => (x : EReal)) (hω n)
  simp only [invariantRepresentative, hconst, limsup_const, EReal.toReal_coe]

/-- An ambient-almost-everywhere strongly measurable, almost-everywhere invariant real-valued
function has a representative measurable for Mathlib's invariant σ-algebra.

The nonsingular endomorphism is arbitrary: path-space shift is the specialization used by the
Koopman route to de Finetti's theorem. -/
theorem aestronglyMeasurable_invariants_of_comp_ae_eq {T : Ω → Ω} (hTm : Measurable T)
    (hT : QuasiMeasurePreserving T μ μ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hfix : f ∘ T =ᵐ[μ] f) :
    AEStronglyMeasurable[MeasurableSpace.invariants T] f μ := by
  let g := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hg_eq : g =ᵐ[μ] f := hf.ae_eq_mk.symm
  have hg_fix : g ∘ T =ᵐ[μ] g :=
    (hT.ae_eq_comp hg_eq).trans (hfix.trans hg_eq.symm)
  let g' := invariantRepresentative T g
  have hg'_meas : Measurable g' := measurable_invariantRepresentative hTm hg_meas
  have hg'_inv : g' ∘ T = g' := invariantRepresentative_comp T g
  have hg'_meas_inv : Measurable[MeasurableSpace.invariants T] g' :=
    (MeasurableSpace.measurable_invariants_dom.mpr
      ⟨hg'_meas, fun s _ => congrArg (fun q : Ω → ℝ => q ⁻¹' s) hg'_inv⟩)
  exact hg'_meas_inv.aestronglyMeasurable.congr
    ((invariantRepresentative_ae_eq hT hg_fix).trans hg_eq)

/-- A function almost-everywhere strongly measurable for the invariant σ-algebra is almost
everywhere fixed by composition. -/
theorem AEStronglyMeasurable.comp_ae_eq_of_invariants {T : Ω → Ω}
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E]
    (hT : QuasiMeasurePreserving T μ μ) {f : Ω → E}
    (hf : AEStronglyMeasurable[MeasurableSpace.invariants T] f μ) :
    f ∘ T =ᵐ[μ] f := by
  let g := hf.mk f
  have hg_meas : Measurable[MeasurableSpace.invariants T] g :=
    hf.stronglyMeasurable_mk.measurable
  have hg_eq : g =ᵐ[μ] f := hf.ae_eq_mk.symm
  exact (hT.ae_eq_comp hg_eq.symm).trans
    ((EventuallyEq.of_eq (MeasurableSpace.comp_eq_of_measurable_invariants hg_meas)).trans hg_eq)

/-- Within the ambient-almost-everywhere strongly measurable real-valued functions,
almost-everywhere strong measurability for the invariant σ-algebra is equivalent to
almost-everywhere invariance under composition. -/
@[simp]
theorem aestronglyMeasurable_invariants_iff_comp_ae_eq {T : Ω → Ω} (hTm : Measurable T)
    (hT : QuasiMeasurePreserving T μ μ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable[MeasurableSpace.invariants T] f μ ↔ f ∘ T =ᵐ[μ] f :=
  ⟨fun h => AEStronglyMeasurable.comp_ae_eq_of_invariants hT h,
    aestronglyMeasurable_invariants_of_comp_ae_eq hTm hT hf⟩

/-! ## The invariant subspace of `Lᵖ` -/

variable {p : ℝ≥0∞}

/-- Membership in the `Lᵖ` fixed space is equivalent to almost-everywhere strong measurability for
the invariant σ-algebra. -/
theorem mem_fixedSpace_iff_aestronglyMeasurable_invariants {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (f : Lp ℝ p μ) :
    f ∈ fixedSpace (𝕜 := ℝ) T hT ↔
      AEStronglyMeasurable[MeasurableSpace.invariants T] f μ := by
  rw [mem_fixedSpace_iff, compMeasurePreserving_eq_self_iff]
  exact
    (aestronglyMeasurable_invariants_iff_comp_ae_eq hT.measurable hT.quasiMeasurePreserving
      (Lp.aestronglyMeasurable f)).symm

/-- The `Lᵖ` fixed space of a measure-preserving endomorphism is the subspace of functions
almost-everywhere strongly measurable for its invariant σ-algebra. -/
theorem fixedSpace_eq_lpMeas_invariants (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    fixedSpace (𝕜 := ℝ) (E := ℝ) (p := p) T hT =
      lpMeas ℝ ℝ (MeasurableSpace.invariants T) p μ := by
  ext f
  rw [mem_fixedSpace_iff_aestronglyMeasurable_invariants hT,
    mem_lpMeas_iff_aestronglyMeasurable]

end Probability

end TauCeti

/-! ## Conditional expectation for pre-ergodic maps -/

namespace PreErgodic

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω} {T : Ω → Ω}

/-- On a finite measure space, the conditional expectation of any function given the invariant
σ-algebra of a pre-ergodic map is almost everywhere the constant space average `⨍ y, f y ∂μ`.
No integrability hypothesis is needed: when `f` is not integrable, both sides vanish. -/
theorem condExp_invariants_ae_eq_average [IsFiniteMeasure μ] (hT : PreErgodic T μ) (f : Ω → E) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ⨍ y, f y ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [Filter.EventuallyEq, ae_zero]
  have : NeZero μ := ⟨hμ⟩
  by_cases hf : Integrable f μ
  case neg =>
    rw [condExp_of_not_integrable hf, average_eq, integral_undef hf, smul_zero, Pi.zero_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T) hf
    (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases hT.measure_self_or_compl_eq_zero hs.1.nullMeasurableSet (Eq.eventuallyEqSet hs.2) with
    h0 | hfull
  · rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
  · rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hfull), integral_const, average_eq,
      smul_inv_smul₀ (measureReal_univ_ne_zero (μ := μ))]

/-- On a probability space, the conditional expectation of any function given the invariant
σ-algebra of a pre-ergodic map is almost everywhere the constant integral `∫ y, f y ∂μ`. -/
theorem condExp_invariants_ae_eq_integral [IsProbabilityMeasure μ] (hT : PreErgodic T μ)
    (f : Ω → E) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ∫ y, f y ∂μ := by
  simpa only [average_eq_integral] using hT.condExp_invariants_ae_eq_average f

end PreErgodic

namespace MeasureTheory.MeasurePreserving

open MeasurableSpace Set
open scoped MeasureTheory

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- If the invariant conditional expectations of a generating π-system of indicators are
almost surely constant, the transformation is ergodic. -/
theorem ergodic_of_condExp_indicator {S : Set (Set X)}
    (hT : MeasurePreserving T μ μ) (hS : IsPiSystem S) (hU : univ ∈ S)
    (hgen : mX = generateFrom S)
    (h : ∀ A ∈ S, μ[A.indicator (fun _ ↦ (1 : ℝ)) | invariants T] =ᵐ[μ]
      fun _ ↦ μ.real A) :
    Ergodic T μ := by
  apply Ergodic.of_preimage_eq hT
  intro B hBm hBi
  have hB : MeasurableSet[invariants T] B := measurableSet_invariants.2 ⟨hBm, hBi⟩
  have heq : μ.restrict B = μ B • μ := by
    apply Measure.ext_of_generateFrom_of_cover_subset hgen hS
      (T := {univ}) (singleton_subset_iff.2 hU) (countable_singleton _) (by simp)
      (by simp only [mem_singleton_iff]; rintro _ rfl; exact measure_ne_top _ _)
    intro A hA
    have hAm : MeasurableSet A := hgen.ge A (measurableSet_generateFrom hA)
    have htop : (μ B • μ) A ≠ ∞ := by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) htop).1
    have hi : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const _).indicator hAm
    calc
      (μ.restrict B).real A = ∫ x in B, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        (integral_indicator_one hAm).symm
      _ = ∫ x in B, (μ[A.indicator (fun _ ↦ (1 : ℝ)) | invariants T]) x ∂μ :=
        (setIntegral_condExp (invariants_le T) hi hB).symm
      _ = ∫ _ in B, μ.real A ∂μ := integral_congr_ae (ae_restrict_of_ae (h A hA))
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_ennreal_smul_apply, measureReal_def]
  have hzero : μ B * μ Bᶜ = 0 := by
    have hb := congrArg (fun ν : Measure X ↦ ν Bᶜ) heq
    rwa [Measure.restrict_apply hBm.compl, compl_inter_self, measure_empty,
      smul_apply, smul_eq_mul, eq_comm] at hb
  rw [eventuallyEmptyOrUniv_iff]
  exact (mul_eq_zero.1 hzero).symm.imp (fun h ↦ ae_iff.2 h)
    (fun h ↦ ae_iff.2 (by simpa using h))

end MeasureTheory.MeasurePreserving
