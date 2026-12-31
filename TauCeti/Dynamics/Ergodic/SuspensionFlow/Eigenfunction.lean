/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Carrier
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Dynamics.Ergodic.Action.Eigenfunction
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Diagonal
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.Measure.Prod.Translation

/-!
# Eigenfunctions and weak mixing of suspension flows

Let `T` preserve the s-finite measure `μ` and let `r` be a roof over `T`. A real number `a` is the
frequency of an eigenfunction of the suspension flow, that is, there is a measurable `f`, not almost
everywhere zero, with `f (t +ᵥ q) = exp(2πiat) f q` for every `t` and almost every `q`, if and only
if the *cohomological equation* `g (T x) = exp(2πia r x) g x` has a measurable solution `g` which is
not almost everywhere zero (`TauCeti.exists_eigenfunction_suspensionMeasure_iff`). The
eigenfunctions of frequency `a` are, up to null sets, the functions `(x, s) ↦ exp(2πias) g x` for
the solutions `g` (`TauCeti.suspensionEigenfunction`,
`TauCeti.exists_ae_eq_suspensionEigenfunction`).

Hence, for an integrable roof and `μ ≠ 0`, the suspension flow is weakly mixing for its normalised
measure if and only if `T` is ergodic and the equation has no such solution for `a ≠ 0`
(`TauCeti.weakMixingVAdd_suspensionProbability_iff`).

For a finite measure and a measurable integrable roof that is only almost everywhere positive, the
frequency criterion and, if `μ ≠ 0`, the weak mixing criterion also hold for the normalised measure
`TauCeti.carrierSuspensionProbability` of the suspension flow over the carrier. For an s-finite
measure they hold if the measurable integrable roof has conull carrier.

The converse half of the first equivalence is Fubini's theorem on `X × ℝ`: if `f` is an
eigenfunction of frequency `a`, then `(x, s) ↦ exp(-2πias) f (proj (x, s))` is almost invariant
under vertical translations, so it is almost everywhere a function `g x` of `x`
(`Measurable.exists_measurable_ae_eq_comp_fst_of_forall_add`).

## Main definitions

* `TauCeti.suspensionEigenfunction h a g`: the function `(x, s) ↦ exp(2πias) g x` on the suspension
  space.

## Main results

* `TauCeti.suspensionEigenfunction_vadd`: it satisfies the eigenfunction equation at the points over
  whose orbit `g` solves the cohomological equation.
* `TauCeti.exists_ae_eq_suspensionEigenfunction`: every measurable eigenfunction is of this form.
* `TauCeti.exists_eigenfunction_suspensionMeasure_iff`,
  `TauCeti.exists_eigenfunction_carrierSuspensionProbability_iff`: the frequencies of a suspension
  flow.
* `TauCeti.weakMixingVAdd_suspensionProbability_iff`,
  `TauCeti.weakMixingVAdd_carrierSuspensionProbability_iff`: the weak mixing criterion.

## References

* W. Parry, M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Proposition 6.2, pp. 93–94, over a subshift of finite type,
  where the frequency is `2πa`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped Real

namespace TauCeti

open SuspensionSpace

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {r : X → ℝ} {μ : Measure X}
  {h : IsSuspensionRoof T r} {a : ℝ} {g : X → ℂ}

/-! ### The eigenfunction of a solution -/

variable (h a g) in
/-- The function `(x, s) ↦ exp(2πias) g x` on the suspension space. If `g` solves the cohomological
equation `g (T x) = exp(2πia r x) g x`, it is an eigenfunction of the flow of frequency `a`. -/
def suspensionEigenfunction (q : SuspensionSpace h) : ℂ :=
  Complex.exp (2 * π * a * q.toProd.2 * Complex.I) * g q.toProd.1

theorem suspensionEigenfunction_apply (q : SuspensionSpace h) :
    suspensionEigenfunction h a g q =
      Complex.exp (2 * π * a * q.toProd.2 * Complex.I) * g q.toProd.1 := (rfl)

/-- On the base, the eigenfunction of `g` is `g`. -/
@[simp]
theorem suspensionEigenfunction_base (x : X) :
    suspensionEigenfunction h a g (base h x) = g x := by
  simp [suspensionEigenfunction_apply]

/-- The eigenfunction of `g` vanishes exactly over the zeros of `g`. -/
@[simp]
theorem suspensionEigenfunction_eq_zero_iff {q : SuspensionSpace h} :
    suspensionEigenfunction h a g q = 0 ↔ g q.toProd.1 = 0 := by
  simp [suspensionEigenfunction_apply, Complex.exp_ne_zero]

@[fun_prop]
theorem measurable_suspensionEigenfunction (hg : Measurable g) :
    Measurable (suspensionEigenfunction h a g) := by
  rw [funext (suspensionEigenfunction_apply (h := h) (a := a) (g := g))]
  fun_prop

/-- For a permutation `σ`, a solution `g (σ y) = exp(2πia r y) g y` of the cohomological equation
along the orbit of `x` is multiplied by `exp(2πia S_n r x)` after `n` steps. -/
theorem apply_zpow_eq_exp_birkhoffSumInt_mul {X : Type*} {σ : Equiv.Perm X} {r : X → ℝ} {a : ℝ}
    {g : X → ℂ} {x : X} (hx : ∀ n : ℤ, g (σ ((σ ^ n) x)) =
      Complex.exp (2 * π * a * r ((σ ^ n) x) * Complex.I) * g ((σ ^ n) x)) (n : ℤ) :
    g ((σ ^ n) x) =
      Complex.exp (2 * π * a * birkhoffSumInt σ r n x * Complex.I) * g x := by
  have step (n : ℤ) : g ((σ ^ (n + 1)) x) = Complex.exp (2 * π * a *
      r ((σ ^ n) x) * Complex.I) * g ((σ ^ n) x) := by
    rw [Equiv.Perm.zpow_add_one_apply]
    exact hx n
  have hexp (n : ℤ) : Complex.exp (2 * π * a * birkhoffSumInt σ r (n + 1) x * Complex.I) =
      Complex.exp (2 * π * a * r ((σ ^ n) x) * Complex.I) *
        Complex.exp (2 * π * a * birkhoffSumInt σ r n x * Complex.I) := by
    rw [← Complex.exp_add, birkhoffSumInt_add_one_apply]
    push_cast
    ring_nf
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih, hexp, ← mul_assoc]
  | pred n ih =>
    have h₁ := step (-(n : ℤ) - 1)
    have h₂ := hexp (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h₁ h₂
    rw [ih, h₂, mul_assoc] at h₁
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h₁).symm

/-- If `g` solves the cohomological equation along the orbit of `x`, its eigenfunction is
`exp(2πias) g x` at the projection of every point `(x, s)` of the vertical line over `x`. -/
theorem suspensionEigenfunction_proj {x : X}
    (hx : ∀ n : ℤ, g (T ((T.toEquiv ^ n) x)) =
      Complex.exp (2 * π * a * r ((T.toEquiv ^ n) x) * Complex.I) * g ((T.toEquiv ^ n) x)) (s : ℝ) :
    suspensionEigenfunction h a g (proj h (x, s)) =
      Complex.exp (2 * π * a * s * Complex.I) * g x := by
  rw [suspensionEigenfunction_apply, toProd_proj,
    apply_zpow_eq_exp_birkhoffSumInt_mul (σ := T.toEquiv) hx, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **The eigenfunction equation.** If `g` solves the cohomological equation along the orbit of the
base coordinate of `q`, its eigenfunction is multiplied by `exp(2πiat)` in time `t` at `q`. -/
theorem suspensionEigenfunction_vadd {q : SuspensionSpace h}
    (hq : ∀ n : ℤ, g (T ((T.toEquiv ^ n) q.toProd.1)) =
      Complex.exp (2 * π * a * r ((T.toEquiv ^ n) q.toProd.1) * Complex.I) *
        g ((T.toEquiv ^ n) q.toProd.1)) (t : ℝ) :
    suspensionEigenfunction h a g (t +ᵥ q) =
      Complex.exp (2 * π * a * t * Complex.I) * suspensionEigenfunction h a g q := by
  rw [vadd_def, suspensionEigenfunction_proj hq, suspensionEigenfunction_apply, ← mul_assoc,
    ← Complex.exp_add]
  push_cast
  ring_nf

/-- An almost everywhere solution of the cohomological equation gives an almost everywhere
eigenfunction. -/
theorem suspensionEigenfunction_vadd_ae_eq (hT : MeasurePreserving T μ μ)
    (hg : ∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) (t : ℝ) :
    (fun q ↦ suspensionEigenfunction h a g (t +ᵥ q)) =ᵐ[suspensionMeasure h μ]
      fun q ↦ Complex.exp (2 * π * a * t * Complex.I) * suspensionEigenfunction h a g q := by
  filter_upwards [quasiMeasurePreserving_toProd.ae (Measure.quasiMeasurePreserving_fst.ae
    (ae_all_iff.2 fun n : ℤ ↦ (hT.toEquiv_zpow n).quasiMeasurePreserving.ae hg))] with q hq
  exact suspensionEigenfunction_vadd hq t

/-- The eigenfunction of `g` is almost everywhere zero exactly when `g` is, if `g` is an almost
everywhere solution of the cohomological equation. -/
theorem suspensionEigenfunction_ae_eq_zero_iff [SFinite μ] (hT : MeasurePreserving T μ μ)
    (hg : ∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) :
    suspensionEigenfunction h a g =ᵐ[suspensionMeasure h μ] 0 ↔ g =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod ((ae_suspensionMeasure_iff hT).1 h0),
      ae_all_iff.2 fun n : ℤ ↦ (hT.toEquiv_zpow n).quasiMeasurePreserving.ae hg] with x hx hgx
    obtain ⟨s, hs⟩ := hx.exists
    rw [suspensionEigenfunction_proj hgx] at hs
    exact (mul_eq_zero.1 hs).resolve_left (Complex.exp_ne_zero _)
  · filter_upwards [quasiMeasurePreserving_toProd.ae (Measure.quasiMeasurePreserving_fst.ae h0)]
      with q hq
    exact suspensionEigenfunction_eq_zero_iff.2 hq

/-! ### Every eigenfunction comes from a solution -/

/-- **Eigenfunctions of a suspension flow.** Let `T` preserve the s-finite measure `μ`. Every a.e.
strongly measurable eigenfunction of the suspension flow of frequency `a` is almost everywhere
`(x, s) ↦ exp(2πias) g x` for a measurable solution `g` of the cohomological equation
`g (T x) = exp(2πia r x) g x`. -/
theorem exists_ae_eq_suspensionEigenfunction [SFinite μ] (hT : MeasurePreserving T μ μ)
    {f : SuspensionSpace h → ℂ} (hf : AEStronglyMeasurable f (suspensionMeasure h μ))
    (heig : ∀ t : ℝ, (fun q ↦ f (t +ᵥ q)) =ᵐ[suspensionMeasure h μ]
      fun q ↦ Complex.exp (2 * π * a * t * Complex.I) * f q) :
    ∃ g : X → ℂ, Measurable g ∧
      (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) ∧
      f =ᵐ[suspensionMeasure h μ] suspensionEigenfunction h a g := by
  -- The function `f` read on `X × ℝ`, with its rotation along the vertical lines removed.
  obtain ⟨f', hf', hff'⟩ := hf
  let F : X × ℝ → ℂ := fun p ↦ Complex.exp (-(2 * π * a * p.2 * Complex.I)) * f' (proj h p)
  have hF : Measurable F := by
    have := hf'.measurable
    fun_prop
  have hfF : ∀ᵐ p ∂μ.prod volume, f (proj h p) =
      Complex.exp (2 * π * a * p.2 * Complex.I) * F p := by
    filter_upwards [(ae_suspensionMeasure_iff hT).1 hff'] with p hp
    rw [hp, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  -- It is almost invariant under each vertical translation, so it is a function of `x`.
  have hshift (t : ℝ) : ∀ᵐ p ∂μ.prod volume, F (p.1, p.2 + t) = F p := by
    have hqmp : QuasiMeasurePreserving (fun p : X × ℝ ↦ (p.1, p.2 + t)) (μ.prod volume)
        (μ.prod volume) :=
      ((MeasurePreserving.id μ).prod (measurePreserving_add_right volume t)).quasiMeasurePreserving
    filter_upwards [hfF, hqmp.ae hfF, (ae_suspensionMeasure_iff hT).1 (heig t)] with p h₁ h₂ h₃
    rw [← vadd_proj, h₃, h₁, ← mul_assoc, ← Complex.exp_add] at h₂
    refine (mul_left_cancel₀ (Complex.exp_ne_zero _) (Eq.trans ?_ h₂)).symm
    push_cast
    ring_nf
  obtain ⟨g, hg, hFg⟩ := hF.exists_measurable_ae_eq_comp_fst_of_forall_add hshift
  have hfg : ∀ᵐ p ∂μ.prod volume, f (proj h p) =
      Complex.exp (2 * π * a * p.2 * Complex.I) * g p.1 := by
    filter_upwards [hfF, hFg] with p h₁ h₂
    rw [h₁, h₂]
  refine ⟨g, hg, ?_, ?_⟩
  · -- Compare the values on the lines over `x` and `T x`, which have the same projection.
    have hfl := Measure.ae_ae_of_ae_prod hfg
    filter_upwards [hfl, hT.quasiMeasurePreserving.ae hfl] with x h₁ h₂
    obtain ⟨s, h₁, h₂⟩ := (h₁.and ((eventually_sub_right_iff volume (r x)).2 h₂)).exists
    have hp := proj_zpow (h := h) 1 x s
    simp only [zpow_one, birkhoffSumInt_one_apply, MeasurableEquiv.coe_toEquiv] at hp
    rw [hp, h₁] at h₂
    refine (mul_left_cancel₀ (Complex.exp_ne_zero (2 * π * a * (s - r x : ℝ) * Complex.I))
      (Eq.trans ?_ h₂)).symm
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  · filter_upwards [quasiMeasurePreserving_toProd.ae hfg] with q hq
    rwa [proj_toProd] at hq

/-- **The frequencies of a suspension flow.** Let `T` preserve the s-finite measure `μ`. The
suspension flow has an a.e. strongly measurable eigenfunction of frequency `a`, not almost
everywhere zero, if and only if there is a measurable `g`, not almost everywhere zero, with
`g (T x) = exp(2πia r x) g x` for almost every `x`. The roof need not be integrable. -/
theorem exists_eigenfunction_suspensionMeasure_iff [SFinite μ] (h : IsSuspensionRoof T r)
    (hT : MeasurePreserving T μ μ) (a : ℝ) :
    (∃ f : SuspensionSpace h → ℂ, AEStronglyMeasurable f (suspensionMeasure h μ) ∧
      (∀ t : ℝ, (fun q ↦ f (t +ᵥ q)) =ᵐ[suspensionMeasure h μ]
        fun q ↦ Complex.exp (2 * π * a * t * Complex.I) * f q) ∧
      ¬ f =ᵐ[suspensionMeasure h μ] 0) ↔
    ∃ g : X → ℂ, Measurable g ∧
      (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) ∧ ¬ g =ᵐ[μ] 0 := by
  refine ⟨fun ⟨f, hf, heig, h0⟩ ↦ ?_, fun ⟨g, hg, heq, h0⟩ ↦
    ⟨suspensionEigenfunction h a g, (measurable_suspensionEigenfunction hg).aestronglyMeasurable,
      suspensionEigenfunction_vadd_ae_eq hT heq,
      mt (suspensionEigenfunction_ae_eq_zero_iff hT heq).1 h0⟩⟩
  obtain ⟨g, hg, heq, hfg⟩ := exists_ae_eq_suspensionEigenfunction hT hf heig
  exact ⟨g, hg, heq, fun hg0 ↦
    h0 (hfg.trans ((suspensionEigenfunction_ae_eq_zero_iff hT heq).2 hg0))⟩

/-- **The frequencies of a suspension flow**, for the normalised measure of an integrable roof. -/
theorem exists_eigenfunction_suspensionProbability_iff [SFinite μ] (h : IsSuspensionRoof T r)
    (hT : MeasurePreserving T μ μ) (hr : Integrable r μ) (a : ℝ) :
    (∃ f : SuspensionSpace h → ℂ, AEStronglyMeasurable f (suspensionProbability h μ) ∧
      (∀ t : ℝ, (fun q ↦ f (t +ᵥ q)) =ᵐ[suspensionProbability h μ]
        fun q ↦ Complex.exp (2 * π * a * t * Complex.I) * f q) ∧
      ¬ f =ᵐ[suspensionProbability h μ] 0) ↔
    ∃ g : X → ℂ, Measurable g ∧
      (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) ∧ ¬ g =ᵐ[μ] 0 := by
  simp only [aestronglyMeasurable_suspensionProbability_iff hr, ae_suspensionProbability hr]
  exact exists_eigenfunction_suspensionMeasure_iff h hT a

/-! ### Weak mixing -/

/-- **The weak mixing criterion for suspension flows.** For an integrable roof over an automorphism
`T` preserving the nonzero s-finite measure `μ`, the suspension flow is weakly mixing for its
normalised measure if and only if `T` is ergodic and, for `a ≠ 0`, every measurable solution of
`g (T x) = exp(2πia r x) g x` is almost everywhere zero. -/
theorem weakMixingVAdd_suspensionProbability_iff [SFinite μ] [NeZero μ] (h : IsSuspensionRoof T r)
    (hT : MeasurePreserving T μ μ) (hr : Integrable r μ) :
    WeakMixingVAdd ℝ (SuspensionSpace h) (suspensionProbability h μ) ↔
      Ergodic T μ ∧ ∀ a : ℝ, a ≠ 0 → ∀ g : X → ℂ, Measurable g →
        (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) → g =ᵐ[μ] 0 := by
  have := isProbabilityMeasure_suspensionProbability (h := h) hr
  have := vaddInvariantMeasure_suspensionProbability h hT
  have key (a : ℝ) := not_congr (exists_eigenfunction_suspensionProbability_iff h hT hr a)
  simp only [not_exists, not_and, not_not] at key
  rw [← ergodicVAdd_suspensionProbability_iff h hT hr]
  refine ⟨fun hw ↦ ⟨(weakMixingVAdd_real_iff_isWeaklyMixing.1 hw).ergodicVAdd, fun a ha ↦
    (key a).1 fun f hf heig ↦ ?_⟩, fun ⟨he, h0⟩ ↦
      weakMixingVAdd_real_iff_forall_eigenfunction.2 fun f hf a heig ↦ ?_⟩
  · by_contra hf0
    exact not_exists_ae_eq_const_of_eigenfunction ha heig hf0
      (weakMixingVAdd_real_iff_forall_eigenfunction.1 hw f hf a heig)
  · rcases eq_or_ne a 0 with rfl | ha
    · refine ErgodicVAdd.ae_eq_const_of_forall_ae_eq_comp_vadd₀ ℝ hf.aemeasurable.nullMeasurable
        fun t ↦ ?_
      simpa [comp_def] using heig t
    · exact ⟨0, (key a).2 (h0 a ha) f hf heig⟩

/-! ### Roofs that are positive almost everywhere -/

/-- If the carrier of the roof is conull, the cohomological equation has the same frequencies over
the carrier as over the whole base. -/
theorem exists_cohomological_suspensionCarrierEquiv_iff (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (a : ℝ) :
    (∃ g : suspensionCarrier T r → ℂ, Measurable g ∧
      (∀ᵐ x ∂μ.comap Subtype.val, g (suspensionCarrierEquiv T r x) =
        Complex.exp (2 * π * a * (r ∘ Subtype.val) x * Complex.I) * g x) ∧
      ¬ g =ᵐ[μ.comap Subtype.val] 0) ↔
    ∃ g : X → ℂ, Measurable g ∧
      (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) ∧ ¬ g =ᵐ[μ] 0 := by
  have hE := MeasurableEmbedding.subtypeVal (measurableSet_suspensionCarrier T hr)
  have hf := (isFactorMap_subtypeVal_suspensionCarrier hr hae).measurePreserving
  have hiff {P : X → Prop} :
      (∀ᵐ x : suspensionCarrier T r ∂μ.comap Subtype.val, P x) ↔ ∀ᵐ x ∂μ, P x := by
    rw [← hE.ae_map_iff, hf.map_eq]
  refine ⟨fun ⟨g, hg, heq, h0⟩ ↦ ?_, fun ⟨g, hg, heq, h0⟩ ↦
    ⟨g ∘ Subtype.val, hg.comp measurable_subtypeVal, ?_, fun h0' ↦ h0 (hiff.1 h0')⟩⟩
  · have hext (x : suspensionCarrier T r) : extend Subtype.val g 0 (x : X) = g x :=
      Subtype.val_injective.extend_apply g 0 x
    refine ⟨extend Subtype.val g 0, hE.measurable_extend hg measurable_const,
      hiff.1 (heq.mono fun x hx ↦ ?_), fun h0' ↦ h0 ((hiff.2 h0').mono fun x hx ↦ ?_)⟩
    · rw [← coe_suspensionCarrierEquiv, hext, hext]
      exact hx
    · rwa [hext] at hx
  · filter_upwards [hiff.2 heq] with x hx
    simpa only [comp_apply, coe_suspensionCarrierEquiv] using hx

/-- **The frequencies of a suspension flow**, for a measurable integrable roof with conull carrier
over an automorphism preserving an s-finite measure. -/
theorem exists_eigenfunction_carrierSuspensionProbability_iff_of_ae_mem [SFinite μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (hint : Integrable r μ) (a : ℝ) :
    (∃ f : CarrierSuspensionSpace T hr → ℂ,
      AEStronglyMeasurable f (carrierSuspensionProbability T hr μ) ∧
      (∀ t : ℝ, (fun q ↦ f (t +ᵥ q)) =ᵐ[carrierSuspensionProbability T hr μ]
        fun q ↦ Complex.exp (2 * π * a * t * Complex.I) * f q) ∧
      ¬ f =ᵐ[carrierSuspensionProbability T hr μ] 0) ↔
    ∃ g : X → ℂ, Measurable g ∧
      (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) ∧ ¬ g =ᵐ[μ] 0 := by
  have hf := (isFactorMap_subtypeVal_suspensionCarrier hr hae).measurePreserving
  rw [carrierSuspensionProbability_def, ← exists_cohomological_suspensionCarrierEquiv_iff hr hae]
  exact exists_eigenfunction_suspensionProbability_iff _
    (measurePreserving_suspensionCarrierEquiv hT hr) (hf.integrable_comp_of_integrable hint) a

/-- **The frequencies of a suspension flow.** Let `T` preserve the finite measure `μ` and let the
measurable roof `r` be integrable and positive almost everywhere. The suspension flow has an a.e.
strongly measurable eigenfunction of frequency `a`, not almost everywhere zero, if and only if there
is a measurable `g`, not almost everywhere zero, with `g (T x) = exp(2πia r x) g x` for almost every
`x`. -/
theorem exists_eigenfunction_carrierSuspensionProbability_iff [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x)
    (hint : Integrable r μ) (a : ℝ) :
    (∃ f : CarrierSuspensionSpace T hr → ℂ,
      AEStronglyMeasurable f (carrierSuspensionProbability T hr μ) ∧
      (∀ t : ℝ, (fun q ↦ f (t +ᵥ q)) =ᵐ[carrierSuspensionProbability T hr μ]
        fun q ↦ Complex.exp (2 * π * a * t * Complex.I) * f q) ∧
      ¬ f =ᵐ[carrierSuspensionProbability T hr μ] 0) ↔
    ∃ g : X → ℂ, Measurable g ∧
      (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) ∧ ¬ g =ᵐ[μ] 0 :=
  exists_eigenfunction_carrierSuspensionProbability_iff_of_ae_mem hT hr
    (ae_mem_suspensionCarrier hT hr hpos) hint a

/-- **The weak mixing criterion for suspension flows**, for a measurable integrable roof with conull
carrier over an automorphism preserving a nonzero s-finite measure. -/
theorem weakMixingVAdd_carrierSuspensionProbability_iff_of_ae_mem [SFinite μ] [NeZero μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r)
    (hae : ∀ᵐ x ∂μ, x ∈ suspensionCarrier T r) (hint : Integrable r μ) :
    WeakMixingVAdd ℝ (CarrierSuspensionSpace T hr) (carrierSuspensionProbability T hr μ) ↔
      Ergodic T μ ∧ ∀ a : ℝ, a ≠ 0 → ∀ g : X → ℂ, Measurable g →
        (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) → g =ᵐ[μ] 0 := by
  have hf := (isFactorMap_subtypeVal_suspensionCarrier hr hae).measurePreserving
  have := hf.neZero
  have key (a : ℝ) := not_congr (exists_cohomological_suspensionCarrierEquiv_iff hr hae a)
  simp only [not_exists, not_and, not_not] at key
  simp only [← key]
  rw [carrierSuspensionProbability_def, ← ergodic_suspensionCarrierEquiv_iff hr hae]
  exact weakMixingVAdd_suspensionProbability_iff _ (measurePreserving_suspensionCarrierEquiv hT hr)
    (hf.integrable_comp_of_integrable hint)

/-- **The weak mixing criterion for suspension flows.** Let `T` preserve the nonzero finite measure
`μ` and let the measurable roof `r` be integrable and positive almost everywhere. The suspension
flow is weakly mixing if and only if `T` is ergodic and, for `a ≠ 0`, every measurable solution of
`g (T x) = exp(2πia r x) g x` is almost everywhere zero. -/
theorem weakMixingVAdd_carrierSuspensionProbability_iff [IsFiniteMeasure μ] [NeZero μ]
    (hT : MeasurePreserving T μ μ) (hr : Measurable r) (hpos : ∀ᵐ x ∂μ, 0 < r x)
    (hint : Integrable r μ) :
    WeakMixingVAdd ℝ (CarrierSuspensionSpace T hr) (carrierSuspensionProbability T hr μ) ↔
      Ergodic T μ ∧ ∀ a : ℝ, a ≠ 0 → ∀ g : X → ℂ, Measurable g →
        (∀ᵐ x ∂μ, g (T x) = Complex.exp (2 * π * a * r x * Complex.I) * g x) → g =ᵐ[μ] 0 :=
  weakMixingVAdd_carrierSuspensionProbability_iff_of_ae_mem hT hr
    (ae_mem_suspensionCarrier hT hr hpos) hint

end TauCeti
