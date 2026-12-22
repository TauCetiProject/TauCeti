/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator

/-!
# Weighted seesaw identities for theta lifts

Let `Θ` be a theta kernel for hermitian spaces `S` and `T`, and `Θ'` one for `S'` and `T'`. Let
`N` and `M` be weights on `G(s)` and `G(s')`, with maps `n : G(s) → G(t')` and `m : G(s') → G(t)`,
such that the two kernels agree up to the weights:

  `N(g) θ' (ω' (x, n g) φ') = M(x) θ (ω (g, m x) φ)`.

Then a period of a lift for `Θ'` is a period of a lift for `Θ`:

  `∫ N(g) y(g) L'_{φ'} f (n g) dg = ∫ M(x) f(x) L_φ y (m x) dx`

for `y` and `f` of rapid decay. For the equality of kernels of a seesaw of dual pairs, with weights
`1`, this is the seesaw identity of Kudla. When `L_φ y` is a convolution `R(α) U` over the real
points, the right side is the average against `α` of the periods of `f` against the translates of
`U`. So if finite sums of these periods are proportional to a fixed vector, the same holds for the
sums of the periods of the lifts for `Θ'`, and by continuity the proportionality extends from a set
of data to the closure of its span.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.integral_mul_lift_comp_eq_of_kernel_eq`: the weighted
  seesaw identity.
* `TauCeti.FramedHermitianSpace.ThetaKernel.integral_mul_lift_comp_eq_integral_infiniteConv`: the
  seesaw identity when the lift for `Θ` is a convolution over the real points.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_forall_sum_integral_mul_lift_comp_eq`:
  proportional periods for `Θ` give proportional periods for `Θ'`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_continuousLinearMap_integral_mul_lift_comp`:
  the weighted period of a lift is a continuous linear form of the datum.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_forall_sum_integral_mul_lift_comp_eq_of_dense`:
  proportionality of periods extends from a set of data with dense span to all data.

## Attribution

Adapted from `New.Exchange.integrable_mul_weight_mul_forms`,
`New.Exchange.integral_kernel_mul_forms_eq_integral_periodPairing`,
`New.Exchange.exists_continuousLinearMap_eq_integral_kernel_mul_forms`,
`New.Exchange.mem_span_of_isSeesawMatched` and `New.Exchange.seesaw_periods` in
`src/Lib/Weil/Seesaw.lean` of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
kernels are those of pairs of hermitian spaces at data modulo an ideal and the functions are forms
of cusp types; here the kernels are arbitrary and the functions decay rapidly. The seesaw identity
goes back to S. Kudla, *Seesaw dual reductive pairs* (1984).
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction

namespace TauCeti.FramedHermitianSpace.ThetaKernel

open adelicUnitaryGroup

variable {E ι κ ι' κ' : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  {s : ι → ℤˣ} {t : κ → ℤˣ} {s' : ι' → ℤˣ} {t' : κ' → ℤˣ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  {S' : FramedHermitianSpace E s'} {T' : FramedHermitianSpace E t'}
  {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X'] [NormedSpace ℂ X']
  [MeasurableSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]
  [MeasurableSpace (adelicUnitaryGroup E t')] [OpensMeasurableSpace (adelicUnitaryGroup E t')]
  {ν : Measure (adelicUnitaryGroup E s)} [IsFiniteMeasure ν]
  {ν' : Measure (adelicUnitaryGroup E s')} [IsFiniteMeasure ν']

section Seesaw

variable (Θ : ThetaKernel S T X) (Θ' : ThetaKernel S' T' X')
  {N y : adelicUnitaryGroup E s → ℂ} {n : adelicUnitaryGroup E s → adelicUnitaryGroup E t'}
  {M f : adelicUnitaryGroup E s' → ℂ} {m : adelicUnitaryGroup E s' → adelicUnitaryGroup E t}

/-- **The weighted seesaw identity.** Suppose that the theta kernels `Θ` and `Θ'` agree up to
weights, `N(g) θ' (ω' (x, n g) φ') = M(x) θ (ω (g, m x) φ)`, where `N` has moderate growth, `n` is
measurable and the height of `n g` is at most a multiple of the height of `g`. Then
`∫ N(g) y(g) L'_{φ'} f (n g) dν = ∫ M(x) f(x) L_φ y (m x) dν'` for `y` and `f` of rapid decay, if
`N`, `y` and `f` are almost everywhere strongly measurable. Nothing else is asked of `M` and `m`. -/
theorem integral_mul_lift_comp_eq_of_kernel_eq (hN : S.HasModerateGrowth N)
    (hNm : AEStronglyMeasurable N ν) (hn : Measurable n)
    (hnB : ∃ B : ℝ, ∀ g, T'.height (n g) ≤ B * S.height g) (hy : S.HasRapidDecay y)
    (hym : AEStronglyMeasurable y ν) (hf : S'.HasRapidDecay f) (hfm : AEStronglyMeasurable f ν')
    {φ : X} {φ' : X'}
    (hker : ∀ g x, N g * Θ'.θ (Θ'.ω (x, n g) φ') = M x * Θ.θ (Θ.ω (g, m x) φ)) :
    ∫ g, N g * y g * Θ'.lift ν' φ' f (n g) ∂ν = ∫ x, M x * f x * Θ.lift ν φ y (m x) ∂ν' := by
  have hint := Θ'.integrable_mul_theta_omega_mul ν' ν hN hNm hy hym hn hnB hf hfm φ'
  calc ∫ g, N g * y g * Θ'.lift ν' φ' f (n g) ∂ν
      = ∫ g, ∫ x, N g * y g * (Θ'.θ (Θ'.ω (x, n g) φ') * f x) ∂ν' ∂ν := by
        simp only [lift_def, integral_const_mul]
    _ = ∫ x, ∫ g, N g * y g * (Θ'.θ (Θ'.ω (x, n g) φ') * f x) ∂ν ∂ν' :=
        integral_integral_swap hint
    _ = ∫ x, M x * f x * Θ.lift ν φ y (m x) ∂ν' := by
        simp only [lift_def, ← integral_const_mul]
        congr 1 with x
        congr 1 with g
        linear_combination y g * f x * hker g x

variable [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]
  [MeasurableMul₂ (adelicUnitaryGroup E t)] [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  {μt : Measure (infiniteAdelicUnitaryGroup E t)} [SFinite μt]
  {α : infiniteAdelicUnitaryGroup E t → ℂ}

omit [OpensMeasurableSpace (adelicUnitaryGroup E s')] in
/-- For an integrable `α` on the real points of `T`, a weight `M` of moderate growth, `f` of rapid
decay, both almost everywhere strongly measurable, a measurable `m` and a bounded continuous `U` on
`G(t)`, the function `(r, x) ↦ α(r) M(x) f(x) U(m(x) r)` is integrable. -/
private theorem integrable_mul_weight_mul_comp_mul_ofInfinite (hα : Integrable α μt)
    (hM : S'.HasModerateGrowth M) (hMm : AEStronglyMeasurable M ν') (hm : Measurable m)
    (hf : S'.HasRapidDecay f) (hfm : AEStronglyMeasurable f ν')
    (U : adelicUnitaryGroup E t →ᵇ ℂ) :
    Integrable (fun p : infiniteAdelicUnitaryGroup E t × adelicUnitaryGroup E s' ↦
      α p.1 * (M p.2 * f p.2 * U (m p.2 * ofInfinite E t p.1))) (μt.prod ν') := by
  obtain ⟨C, hC⟩ := S'.hasRapidDecay_iff.1 (hM.mul_hasRapidDecay hf) 0
  exact integrable_prod_mul_comp_mul_ofInfinite_of_measurable hα
    (.of_bound (hMm.mul hfm) C (.of_forall fun x ↦ by simpa using hC x)) hm
    U.continuous.measurable U.norm_coe_le_norm

/-- **The seesaw identity for a convolved lift.** Under the hypotheses of
`TauCeti.FramedHermitianSpace.ThetaKernel.integral_mul_lift_comp_eq_of_kernel_eq`, if moreover `M`
has moderate growth, `M` and `m` are measurable in the same sense as `N` and `n`, and
`L_φ y = R(α) U` for an integrable `α` and a bounded continuous `U`, then the weighted period of
`L'_{φ'} f` is the average against `α` of the periods of `f` against the translates of `U`. -/
theorem integral_mul_lift_comp_eq_integral_infiniteConv (hN : S.HasModerateGrowth N)
    (hNm : AEStronglyMeasurable N ν) (hn : Measurable n)
    (hnB : ∃ B : ℝ, ∀ g, T'.height (n g) ≤ B * S.height g) (hy : S.HasRapidDecay y)
    (hym : AEStronglyMeasurable y ν) (hf : S'.HasRapidDecay f) (hfm : AEStronglyMeasurable f ν')
    (hM : S'.HasModerateGrowth M) (hMm : AEStronglyMeasurable M ν') (hm : Measurable m)
    {φ : X} {φ' : X'}
    (hker : ∀ g x, N g * Θ'.θ (Θ'.ω (x, n g) φ') = M x * Θ.θ (Θ.ω (g, m x) φ))
    (hα : Integrable α μt) {U : adelicUnitaryGroup E t →ᵇ ℂ}
    (hU : Θ.lift ν φ y = infiniteConv μt α U) :
    ∫ g, N g * y g * Θ'.lift ν' φ' f (n g) ∂ν =
      ∫ r, α r * ∫ x, M x * f x * U (m x * ofInfinite E t r) ∂ν' ∂μt := by
  rw [Θ.integral_mul_lift_comp_eq_of_kernel_eq Θ' hN hNm hn hnB hy hym hf hfm hker, hU]
  simp only [infiniteConv_apply, ← integral_const_mul]
  rw [integral_integral_swap (f := fun r x ↦ α r * (M x * f x * U (m x * ofInfinite E t r)))
    (integrable_mul_weight_mul_comp_mul_ofInfinite hα hM hMm hm hf hfm U)]
  simp only [mul_left_comm (α _)]

end Seesaw

section Proportional

variable {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] (Θ : J → ThetaKernel S T X)
  (Θ' : J → ThetaKernel S' T' X') {u : ∀ j, I j → ℂ} {c : J → ℂ}
  {N y : ∀ j, I j → adelicUnitaryGroup E s → ℂ}
  {n : ∀ j, I j → adelicUnitaryGroup E s → adelicUnitaryGroup E t'}
  {f : ∀ j, I j → adelicUnitaryGroup E s' → ℂ}

/-- **Proportional periods along a seesaw.** For each `j` in any type `J` consider a finite family,
indexed by `i`, of functions, weights and data satisfying the hypotheses of
`TauCeti.FramedHermitianSpace.ThetaKernel.integral_mul_lift_comp_eq_integral_infiniteConv` for the
kernels `Θ j` and `Θ' j`, where the lifts for `Θ j` are convolutions `R(α) (U j i)` with one
integrable `α`. If for every real point `r` of `T` the sums over `i` of the periods of `f j i`
against the translate by `r` of `U j i` are the multiple `β(r) c j` of a fixed vector `c`, then the
sums of the periods of the lifts for `Θ' j` are a multiple of `c`. -/
theorem exists_forall_sum_integral_mul_lift_comp_eq
    [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]
    [MeasurableMul₂ (adelicUnitaryGroup E t)] [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
    {μt : Measure (infiniteAdelicUnitaryGroup E t)} [SFinite μt]
    {α : infiniteAdelicUnitaryGroup E t → ℂ} {M : ∀ j, I j → adelicUnitaryGroup E s' → ℂ}
    {m : ∀ j, I j → adelicUnitaryGroup E s' → adelicUnitaryGroup E t}
    (hN : ∀ j i, S.HasModerateGrowth (N j i)) (hNm : ∀ j i, AEStronglyMeasurable (N j i) ν)
    (hn : ∀ j i, Measurable (n j i))
    (hnB : ∀ j i, ∃ B : ℝ, ∀ g, T'.height (n j i g) ≤ B * S.height g)
    (hy : ∀ j i, S.HasRapidDecay (y j i)) (hym : ∀ j i, AEStronglyMeasurable (y j i) ν)
    (hf : ∀ j i, S'.HasRapidDecay (f j i)) (hfm : ∀ j i, AEStronglyMeasurable (f j i) ν')
    (hM : ∀ j i, S'.HasModerateGrowth (M j i)) (hMm : ∀ j i, AEStronglyMeasurable (M j i) ν')
    (hm : ∀ j i, Measurable (m j i)) {φ : ∀ j, I j → X} {φ' : ∀ j, I j → X'}
    (hker : ∀ j i g x, N j i g * (Θ' j).θ ((Θ' j).ω (x, n j i g) (φ' j i)) =
      M j i x * (Θ j).θ ((Θ j).ω (g, m j i x) (φ j i)))
    (hα : Integrable α μt) {U : ∀ j, I j → adelicUnitaryGroup E t →ᵇ ℂ}
    (hU : ∀ j i, (Θ j).lift ν (φ j i) (y j i) = infiniteConv μt α (U j i))
    (hprop : ∀ r, ∃ β : ℂ, ∀ j,
      ∑ i, u j i * ∫ x, M j i x * f j i x * U j i (m j i x * ofInfinite E t r) ∂ν' = β * c j) :
    ∃ β : ℂ, ∀ j,
      ∑ i, u j i * ∫ g, N j i g * y j i g * (Θ' j).lift ν' (φ' j i) (f j i) (n j i g) ∂ν =
        β * c j := by
  choose β hβ using hprop
  refine ⟨∫ r, α r * β r ∂μt, fun j ↦ ?_⟩
  have hint (i : I j) : Integrable (fun r ↦
      α r * ∫ x, M j i x * f j i x * U j i (m j i x * ofInfinite E t r) ∂ν') μt := by
    simpa only [integral_const_mul] using (integrable_mul_weight_mul_comp_mul_ofInfinite hα
      (hM j i) (hMm j i) (hm j i) (hf j i) (hfm j i) (U j i)).integral_prod_left
  calc ∑ i, u j i * ∫ g, N j i g * y j i g * (Θ' j).lift ν' (φ' j i) (f j i) (n j i g) ∂ν
      = ∑ i, ∫ r, u j i *
          (α r * ∫ x, M j i x * f j i x * U j i (m j i x * ofInfinite E t r) ∂ν') ∂μt := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, (Θ j).integral_mul_lift_comp_eq_integral_infiniteConv (Θ' j)
          (hN j i) (hNm j i) (hn j i) (hnB j i) (hy j i) (hym j i) (hf j i) (hfm j i) (hM j i)
          (hMm j i) (hm j i) (hker j i) hα (hU j i)]
    _ = ∫ r, α r * β r * c j ∂μt := by
        rw [← integral_finsetSum _ fun i _ ↦ (hint i).const_mul _]
        refine integral_congr_ae (.of_forall fun r ↦ ?_)
        simp only [mul_assoc, ← hβ r j, Finset.mul_sum, mul_left_comm (α r)]
    _ = (∫ r, α r * β r ∂μt) * c j := integral_mul_const _ _

/-- For a complete space of data, the weighted period `φ' ↦ ∫ N(g) y(g) L'_{φ'} f (n g) dν` of a
lift is a continuous linear form of the datum. Here `N` has moderate growth, `y` and `f` have rapid
decay, all three are almost everywhere strongly measurable, `n` is measurable, and the height of
`n g` is at most a multiple of the height of `g`. -/
theorem exists_continuousLinearMap_integral_mul_lift_comp [CompleteSpace X']
    (Θ' : ThetaKernel S' T' X')
    {N y : adelicUnitaryGroup E s → ℂ} {n : adelicUnitaryGroup E s → adelicUnitaryGroup E t'}
    {f : adelicUnitaryGroup E s' → ℂ} (hN : S.HasModerateGrowth N)
    (hNm : AEStronglyMeasurable N ν) (hn : Measurable n)
    (hnB : ∃ B : ℝ, ∀ g, T'.height (n g) ≤ B * S.height g) (hy : S.HasRapidDecay y)
    (hym : AEStronglyMeasurable y ν) (hf : S'.HasRapidDecay f)
    (hfm : AEStronglyMeasurable f ν') :
    ∃ L : X' →L[ℂ] ℂ, ∀ φ' : X', L φ' = ∫ g, N g * y g * Θ'.lift ν' φ' f (n g) ∂ν := by
  obtain ⟨Λ, hΛ⟩ := Θ'.exists_continuousLinearMap_lift ν' hf hfm
  have hint (φ' : X') : Integrable (fun g ↦ ((N g * y g) • Λ (n g)) φ') ν := by
    have h := (Θ'.integrable_mul_theta_omega_mul ν' ν hN hNm hy hym hn hnB hf hfm φ'
      ).integral_prod_left
    simpa only [integral_const_mul, ← lift_def, hΛ, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] using h
  obtain ⟨L, hL⟩ := ContinuousLinearMap.exists_apply_eq_integral hint
  exact ⟨L, fun φ' ↦ by simp [hL, hΛ]⟩

/-- **Proportionality of periods extends by continuity.** Let `N j i`, `n j i`, `y j i` and `f j i`
satisfy the hypotheses of
`TauCeti.FramedHermitianSpace.ThetaKernel.exists_continuousLinearMap_integral_mul_lift_comp`, with a
complete space of data, and let the data of the lifts for `Θ' j` depend on `p` through continuous
linear maps `D j i`. If for every `p` in a set with dense span the sums of the weighted periods are
a multiple of a fixed vector `c`, then this holds for every `p`. -/
theorem exists_forall_sum_integral_mul_lift_comp_eq_of_dense [CompleteSpace X'] {P : Type*}
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    (hN : ∀ j i, S.HasModerateGrowth (N j i)) (hNm : ∀ j i, AEStronglyMeasurable (N j i) ν)
    (hn : ∀ j i, Measurable (n j i))
    (hnB : ∀ j i, ∃ B : ℝ, ∀ g, T'.height (n j i g) ≤ B * S.height g)
    (hy : ∀ j i, S.HasRapidDecay (y j i)) (hym : ∀ j i, AEStronglyMeasurable (y j i) ν)
    (hf : ∀ j i, S'.HasRapidDecay (f j i)) (hfm : ∀ j i, AEStronglyMeasurable (f j i) ν')
    (D : ∀ j, I j → P →L[ℂ] X') {A : Set P} (hA : Dense (Submodule.span ℂ A : Set P))
    (hprop : ∀ p ∈ A, ∃ β : ℂ, ∀ j,
      ∑ i, u j i * ∫ g, N j i g * y j i g * (Θ' j).lift ν' (D j i p) (f j i) (n j i g) ∂ν =
        β * c j) (p : P) :
    ∃ β : ℂ, ∀ j,
      ∑ i, u j i * ∫ g, N j i g * y j i g * (Θ' j).lift ν' (D j i p) (f j i) (n j i g) ∂ν =
        β * c j := by
  choose Λ hΛ using fun j i ↦ (Θ' j).exists_continuousLinearMap_integral_mul_lift_comp
    (hN j i) (hNm j i) (hn j i) (hnB j i) (hy j i) (hym j i) (hf j i) (hfm j i)
  let L : P →L[ℂ] J → ℂ := .pi fun j ↦ ∑ i, u j i • (Λ j i ∘L D j i)
  have hL (q : P) (j : J) : L q j =
      ∑ i, u j i * ∫ g, N j i g * y j i g * (Θ' j).lift ν' (D j i q) (f j i) (n j i g) ∂ν := by
    simp [L, ← hΛ]
  have hmem (q : P) : L q ∈ Submodule.span ℂ {c} ↔ ∃ β : ℂ, ∀ j,
      ∑ i, u j i * ∫ g, N j i g * y j i g * (Θ' j).lift ν' (D j i q) (f j i) (n j i g) ∂ν =
        β * c j := by
    simp only [Submodule.mem_span_singleton, funext_iff, Pi.smul_apply, smul_eq_mul, hL, eq_comm]
  -- The line through `c` is closed, so its preimage under `L` contains the closure of the span.
  have hclosed : IsClosed ((Submodule.span ℂ {c}).comap L.toLinearMap : Set P) :=
    (Submodule.isClosed_of_finiteDimensional (Submodule.span ℂ {c})).preimage L.continuous
  have hle : Submodule.span ℂ A ≤ (Submodule.span ℂ {c}).comap L.toLinearMap :=
    Submodule.span_le.2 fun q hq ↦ (hmem q).2 (hprop q hq)
  exact (hmem p).1 (hclosed.closure_subset_iff.2 hle (hA p))

end Proportional

end TauCeti.FramedHermitianSpace.ThetaKernel
