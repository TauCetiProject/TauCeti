/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.InnerLimit
import TauCeti.Dynamics.Ergodic.Action.Mixing.L2
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Correlations of complex observables

For a self-map `S` of a measure space `(X, μ)` and complex observables `f` and `g`, the correlation
of `f ∘ S` with `g` is

`∫ f (S x) * conj (g x) dμ - (∫ f dμ) * conj (∫ g dμ)`

(`TauCeti.observableCorrelation`). It is meant for measure-preserving `S`, where `f ∘ S` and `f`
have the same integral if `f` is a.e. strongly measurable; in general the mean of `f` is subtracted,
not that of `f ∘ S`. The correlation at time `t` of an action of `ℝ` is that of the time-`t` map
(`TauCeti.flowCorrelation`), and the correlation at time `n` of a map `T` is that of `T^[n]`
(`TauCeti.mapCorrelation`). The conjugate is on the observable that is not moved, so an
eigenfunction `f (t +ᵥ x) = exp (2 π i α t) f x` with `∫ f = 0` and `∫ ‖f‖² = 1` has
`flowCorrelation μ f f t = exp (2 π i α t)`.

A measure-preserving action on a probability space is mixing along a filter exactly when the
correlations of all square-integrable complex observables tend to `0` along it, and it suffices to
check observables in a set with dense span in `L²`. The correlation of `F` and `G` in `L²` is
`⟪G, (U - P) F⟫`, with `U` the pullback by `S` and `P` the projection to the constants. The
operators `U - P` are uniformly bounded, so convergence to `0` passes from a set with dense span to
all of `L²` in each variable.

## Main definitions

* `TauCeti.observableCorrelation`, `TauCeti.flowCorrelation`, `TauCeti.mapCorrelation`.

## Main results

* `TauCeti.norm_observableCorrelation_le`: on a probability space, the correlation of observables
  bounded by `M` and `N` is at most `2 M N`.
* `MeasureTheory.MeasurePreserving.norm_observableCorrelation_add_I_mul_le`: a bound `b` for the
  correlations of the real and imaginary parts of two observables gives the bound `4 b` for the
  observables.
* `TauCeti.mixingAlong_iff_tendsto_observableCorrelation`: the `L²` correlation test for mixing
  along a filter, and `TauCeti.mixingAlong_of_tendsto_observableCorrelation_of_dense_span`: it
  suffices to test a set with dense span.
* `TauCeti.addMixingAlong_iff_tendsto_flowCorrelation`,
  `TauCeti.mixingAlong_iterateMulAct_iff_tendsto_mapCorrelation`: the test for flows and maps.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {S : X → X} {f f' g g' : X → ℂ}

/-- The correlation `∫ f (S x) * conj (g x) dμ - (∫ f dμ) * conj (∫ g dμ)` of the observables
`f ∘ S` and `g`, for measure-preserving `S`, where `∫ f ∘ S dμ = ∫ f dμ` if `f` is a.e. strongly
measurable. In general the mean of `f` is subtracted, not that of `f ∘ S`. -/
noncomputable def observableCorrelation (μ : Measure X) (S : X → X) (f g : X → ℂ) : ℂ :=
  ∫ x, f (S x) * conj (g x) ∂μ - (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)

/-- The correlation at time `t` of two observables for an action of `ℝ`:
`∫ f (t +ᵥ x) * conj (g x) dμ - (∫ f dμ) * conj (∫ g dμ)`. -/
noncomputable def flowCorrelation [VAdd ℝ X] (μ : Measure X) (f g : X → ℂ) (t : ℝ) : ℂ :=
  observableCorrelation μ (t +ᵥ ·) f g

/-- The correlation at time `n` of two observables for a map `T`:
`∫ f (T^[n] x) * conj (g x) dμ - (∫ f dμ) * conj (∫ g dμ)`. -/
noncomputable def mapCorrelation (μ : Measure X) (T : X → X) (f g : X → ℂ) (n : ℕ) : ℂ :=
  observableCorrelation μ T^[n] f g

theorem observableCorrelation_def : observableCorrelation μ S f g =
    ∫ x, f (S x) * conj (g x) ∂μ - (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ) :=
  (rfl)

theorem flowCorrelation_eq_observableCorrelation [VAdd ℝ X] (t : ℝ) :
    flowCorrelation μ f g t = observableCorrelation μ (t +ᵥ ·) f g :=
  (rfl)

theorem mapCorrelation_eq_observableCorrelation (T : X → X) (n : ℕ) :
    mapCorrelation μ T f g n = observableCorrelation μ T^[n] f g :=
  (rfl)

theorem flowCorrelation_def [VAdd ℝ X] (t : ℝ) : flowCorrelation μ f g t =
    ∫ x, f (t +ᵥ x) * conj (g x) ∂μ - (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ) :=
  (rfl)

theorem mapCorrelation_def (T : X → X) (n : ℕ) : mapCorrelation μ T f g n =
    ∫ x, f (T^[n] x) * conj (g x) ∂μ - (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ) :=
  (rfl)

/-- For a quasi-measure-preserving map, the correlation depends only on the classes of the
observables modulo null sets. -/
theorem observableCorrelation_congr_ae (hS : QuasiMeasurePreserving S μ μ)
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    observableCorrelation μ S f g = observableCorrelation μ S f' g' := by
  rw [observableCorrelation, observableCorrelation, integral_congr_ae hf, integral_congr_ae hg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hS.ae_eq_comp hf, hg] with x hx hx'
  simp only [Function.comp_apply] at hx
  rw [hx, hx']

/-- A constant observable on a probability space has zero correlation with every observable. -/
@[simp]
theorem observableCorrelation_const_left [IsProbabilityMeasure μ] (c : ℂ) :
    observableCorrelation μ S (fun _ ↦ c) g = 0 := by
  simp [observableCorrelation, integral_const_mul, integral_conj]

/-- A constant observable on a probability space has zero correlation with every observable, at
every time of an action of `ℝ`. -/
@[simp]
theorem flowCorrelation_const_left [VAdd ℝ X] [IsProbabilityMeasure μ] (c : ℂ) (t : ℝ) :
    flowCorrelation μ (fun _ ↦ c) g t = 0 := by
  rw [flowCorrelation_eq_observableCorrelation, observableCorrelation_const_left]

/-- A constant observable on a probability space has zero correlation with every observable, at
every time of a map. -/
@[simp]
theorem mapCorrelation_const_left [IsProbabilityMeasure μ] (T : X → X) (c : ℂ) (n : ℕ) :
    mapCorrelation μ T (fun _ ↦ c) g n = 0 := by
  rw [mapCorrelation_eq_observableCorrelation, observableCorrelation_const_left]

/-- Every a.e. strongly measurable observable has zero correlation with a constant one, for a
measure-preserving map of a probability space. -/
theorem observableCorrelation_const_right [IsProbabilityMeasure μ] (hS : MeasurePreserving S μ μ)
    (hf : AEStronglyMeasurable f μ) (c : ℂ) : observableCorrelation μ S f (fun _ ↦ c) = 0 := by
  have h : ∫ x, f (S x) ∂μ = ∫ x, f x ∂μ := by
    rw [← integral_map hS.measurable.aemeasurable (by rwa [hS.map_eq]), hS.map_eq]
  simp [observableCorrelation, integral_mul_const, h]

/-- Every a.e. strongly measurable observable has zero correlation with a constant one on a
probability space, at every time of a measure-preserving action of `ℝ`. -/
theorem flowCorrelation_const_right [VAdd ℝ X] [MeasurableConstVAdd ℝ X]
    [VAddInvariantMeasure ℝ X μ] [IsProbabilityMeasure μ] (hf : AEStronglyMeasurable f μ) (c : ℂ)
    (t : ℝ) : flowCorrelation μ f (fun _ ↦ c) t = 0 := by
  rw [flowCorrelation_eq_observableCorrelation,
    observableCorrelation_const_right (measurePreserving_vadd t μ) hf]

/-- Every a.e. strongly measurable observable has zero correlation with a constant one on a
probability space, at every time of a measure-preserving map. -/
theorem mapCorrelation_const_right [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) (hf : AEStronglyMeasurable f μ) (c : ℂ) (n : ℕ) :
    mapCorrelation μ T f (fun _ ↦ c) n = 0 := by
  rw [mapCorrelation_eq_observableCorrelation, observableCorrelation_const_right (hT.iterate n) hf]

/-- The correlation is additive in the moved observable, when the observables and the products in
the correlations are integrable. -/
theorem observableCorrelation_add_left (hf : Integrable f μ) (hf' : Integrable f' μ)
    (hfg : Integrable (fun x ↦ f (S x) * conj (g x)) μ)
    (hfg' : Integrable (fun x ↦ f' (S x) * conj (g x)) μ) :
    observableCorrelation μ S (f + f') g =
      observableCorrelation μ S f g + observableCorrelation μ S f' g := by
  simp only [observableCorrelation, Pi.add_apply, add_mul, integral_add hfg hfg',
    integral_add hf hf']
  ring

/-- The correlation is additive in the fixed observable, when the observables and the products in
the correlations are integrable. -/
theorem observableCorrelation_add_right (hg : Integrable g μ) (hg' : Integrable g' μ)
    (hfg : Integrable (fun x ↦ f (S x) * conj (g x)) μ)
    (hfg' : Integrable (fun x ↦ f (S x) * conj (g' x)) μ) :
    observableCorrelation μ S f (g + g') =
      observableCorrelation μ S f g + observableCorrelation μ S f g' := by
  simp only [observableCorrelation, Pi.add_apply, map_add, mul_add, integral_add hfg hfg',
    integral_add hg hg']
  ring

/-- The correlation is linear under scalar multiplication of the moved observable. -/
theorem observableCorrelation_const_mul_left (c : ℂ) :
    observableCorrelation μ S (fun x ↦ c * f x) g = c * observableCorrelation μ S f g := by
  simp only [observableCorrelation, mul_assoc, integral_const_mul, mul_sub]

/-- The correlation is conjugate-linear under scalar multiplication of the fixed observable. -/
theorem observableCorrelation_const_mul_right (c : ℂ) :
    observableCorrelation μ S f (fun x ↦ c * g x) = conj c * observableCorrelation μ S f g := by
  simp only [observableCorrelation, map_mul, mul_left_comm _ (conj c), integral_const_mul, mul_sub]

/-- The correlation of real observables is the real number `∫ (f ∘ S) g dμ - ∫ f dμ ∫ g dμ`. -/
theorem observableCorrelation_ofReal (f g : X → ℝ) :
    observableCorrelation μ S (fun x ↦ f x) (fun x ↦ g x) =
      ((∫ x, f (S x) * g x ∂μ - (∫ x, f x ∂μ) * ∫ x, g x ∂μ : ℝ) : ℂ) := by
  simp only [observableCorrelation, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_sub]

/-- **Correlations of complex observables from those of real ones.** If the four correlations of
the real observables `u`, `v` with `p`, `q` are at most `b`, then the correlation of `u + i v` and
`p + i q` is at most `4 b`. -/
theorem _root_.MeasureTheory.MeasurePreserving.norm_observableCorrelation_add_I_mul_le
    [IsFiniteMeasure μ] (hS : MeasurePreserving S μ μ) {u v p q : X → ℝ} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) (hp : MemLp p 2 μ) (hq : MemLp q 2 μ)
    {b : ℝ} (hup : |∫ x, u (S x) * p x ∂μ - (∫ x, u x ∂μ) * ∫ x, p x ∂μ| ≤ b)
    (huq : |∫ x, u (S x) * q x ∂μ - (∫ x, u x ∂μ) * ∫ x, q x ∂μ| ≤ b)
    (hvp : |∫ x, v (S x) * p x ∂μ - (∫ x, v x ∂μ) * ∫ x, p x ∂μ| ≤ b)
    (hvq : |∫ x, v (S x) * q x ∂μ - (∫ x, v x ∂μ) * ∫ x, q x ∂μ| ≤ b) :
    ‖observableCorrelation μ S (fun x ↦ u x + Complex.I * v x) fun x ↦ p x + Complex.I * q x‖ ≤
      4 * b := by
  have hI {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (fun x ↦ Complex.I * f x) 2 μ :=
    hf.ofReal.const_mul Complex.I
  have h1 {f : X → ℂ} (hf : MemLp f 2 μ) : Integrable f μ := hf.integrable one_le_two
  have h2 {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      Integrable (fun x ↦ f (S x) * conj (g x)) μ :=
    (hf.comp_measurePreserving hS).integrable_mul hg.star
  have hreal {f g : X → ℝ} (h : |∫ x, f (S x) * g x ∂μ - (∫ x, f x ∂μ) * ∫ x, g x ∂μ| ≤ b) :
      ‖observableCorrelation μ S (fun x ↦ f x) fun x ↦ g x‖ ≤ b := by
    rwa [observableCorrelation_ofReal, Complex.norm_real]
  -- The correlation of a real observable `f` with `p + i q` is at most `b + b`.
  have hright {f : X → ℝ} (hf : MemLp f 2 μ)
      (hfp : |∫ x, f (S x) * p x ∂μ - (∫ x, f x ∂μ) * ∫ x, p x ∂μ| ≤ b)
      (hfq : |∫ x, f (S x) * q x ∂μ - (∫ x, f x ∂μ) * ∫ x, q x ∂μ| ≤ b) :
      ‖observableCorrelation μ S (fun x ↦ f x) fun x ↦ p x + Complex.I * q x‖ ≤ b + b := by
    have h := observableCorrelation_add_right (S := S) (f := fun x ↦ (f x : ℂ))
      (h1 hp.ofReal) (h1 (hI hq)) (h2 hf.ofReal hp.ofReal) (h2 hf.ofReal (hI hq))
    rw [observableCorrelation_const_mul_right] at h
    refine (congrArg norm h).trans_le ((norm_add_le _ _).trans (add_le_add (hreal hfp) ?_))
    rw [norm_mul, RCLike.norm_conj, Complex.norm_I, one_mul]
    exact hreal hfq
  have hpq := hp.ofReal.add (hI hq)
  have h := observableCorrelation_add_left (h1 hu.ofReal) (h1 (hI hv)) (h2 hu.ofReal hpq)
    (h2 (hI hv) hpq)
  rw [observableCorrelation_const_mul_left] at h
  refine (congrArg norm h).trans_le ((norm_add_le _ _).trans ?_)
  rw [norm_mul, Complex.norm_I, one_mul]
  exact (add_le_add (hright hu hup huq) (hright hv hvp hvq)).trans_eq (by ring)

/-- Exchanging the observables and replacing a measure-preserving map by a left inverse conjugates
the correlation, when `f` and `g ∘ S'` are a.e. strongly measurable. -/
theorem observableCorrelation_swap {S' : X → X} (hS : MeasurePreserving S μ μ)
    (hS' : Function.LeftInverse S' S) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable (fun x ↦ g (S' x)) μ) :
    observableCorrelation μ S' g f = conj (observableCorrelation μ S f g) := by
  have h : ∫ x, g (S' x) * conj (f x) ∂μ = ∫ x, g x * conj (f (S x)) ∂μ := by
    have hm : AEStronglyMeasurable (fun x ↦ g (S' x) * conj (f x)) (μ.map S) := by
      rw [hS.map_eq]
      exact hg.mul (Complex.continuous_conj.comp_aestronglyMeasurable hf)
    rw [← hS.map_eq, integral_map hS.measurable.aemeasurable hm, hS.map_eq]
    simp only [hS' _]
  simp only [observableCorrelation, h, map_sub, map_mul, ← integral_conj, Complex.conj_conj]
  congr 1
  · exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  · exact mul_comm _ _

/-- On a probability space, the correlation of observables bounded by `M` and `N` is at most
`2 M N`. -/
theorem norm_observableCorrelation_le [IsProbabilityMeasure μ] {M N : ℝ} (hf : ∀ x, ‖f x‖ ≤ M)
    (hg : ∀ x, ‖g x‖ ≤ N) : ‖observableCorrelation μ S f g‖ ≤ 2 * M * N := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀⟩ := hX
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf x₀)
  have h₁ : ‖∫ x, f (S x) * conj (g x) ∂μ‖ ≤ M * N := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun x ↦ by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hf _) (hg x) (norm_nonneg _) hM)
  have h₂ : ‖∫ x, f x ∂μ‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hf)
  have h₃ : ‖∫ x, g x ∂μ‖ ≤ N := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hg)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  linarith [mul_le_mul h₂ h₃ (norm_nonneg _) hM]

/-- Correlations are invariant under a measure-preserving semiconjugacy: the correlation of
observables `f` and `g` on the factor is that of their pullbacks, when `f`, `f ∘ S'` and `g` are
a.e. strongly measurable. -/
theorem observableCorrelation_comp {S' : Y → Y} {π : X → Y} (hπ : MeasurePreserving π μ ν)
    (h : ∀ x, π (S x) = S' (π x)) {f g : Y → ℂ} (hf : AEStronglyMeasurable f ν)
    (hf' : AEStronglyMeasurable (fun y ↦ f (S' y)) ν) (hg : AEStronglyMeasurable g ν) :
    observableCorrelation μ S (f ∘ π) (g ∘ π) = observableCorrelation ν S' f g := by
  have key {u : Y → ℂ} (hu : AEStronglyMeasurable u ν) : ∫ x, u (π x) ∂μ = ∫ y, u y ∂ν := by
    rw [← integral_map hπ.measurable.aemeasurable (by rwa [hπ.map_eq]), hπ.map_eq]
  simp only [observableCorrelation, Function.comp_apply, h, key hf, key hg]
  exact congrArg (· - _) (key (hf'.mul (Complex.continuous_conj.comp_aestronglyMeasurable hg)))

/-- Correlations are invariant under a measure-preserving conjugacy by a measurable equivalence. No
measurability of the maps or observables is needed. -/
theorem observableCorrelation_comp_measurableEquiv {S' : Y → Y} (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) (h : ∀ x, e (S x) = S' (e x)) (f g : Y → ℂ) :
    observableCorrelation μ S (f ∘ e) (g ∘ e) = observableCorrelation ν S' f g := by
  simp only [observableCorrelation, Function.comp_apply, h, he.integral_comp' f,
    he.integral_comp' g, he.integral_comp' fun y ↦ f (S' y) * conj (g y)]

section L2

variable [IsProbabilityMeasure μ]

/-- Pullback by a measure-preserving map minus the projection to the constants, on `L²`. -/
private noncomputable def centeredPullback (hS : MeasurePreserving S μ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ S hS).toContinuousLinearMap -
    (innerSL ℂ (Lp.const 2 μ (1 : ℂ))).smulRight (Lp.const 2 μ (1 : ℂ))

private theorem norm_centeredPullback_le (hS : MeasurePreserving S μ μ) :
    ‖centeredPullback hS‖ ≤ 2 := by
  have h1 : ‖Lp.const 2 μ (1 : ℂ)‖ ≤ 1 := by simpa using Lp.norm_const_le (p := 2) (μ := μ) (1 : ℂ)
  refine (norm_sub_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  have h2 := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ S hS).norm_toContinuousLinearMap_le
  nlinarith [norm_nonneg (Lp.const 2 μ (1 : ℂ))]

private theorem inner_centeredPullback (hS : MeasurePreserving S μ μ) (F G : Lp ℂ 2 μ) :
    ⟪G, centeredPullback hS F⟫_ℂ = observableCorrelation μ S F G := by
  have hU : ⟪G, Lp.compMeasurePreservingₗᵢ ℂ S hS F⟫_ℂ = ∫ x, F (S x) * conj (G x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving F hS] with x hx
    rw [RCLike.inner_apply]
    exact congrArg (· * _) hx
  simp [centeredPullback, inner_sub_right, inner_smul_right, hU, L2.inner_const_right,
    observableCorrelation_def]

end L2

section Mixing

variable {M : Type*} [SMul M X] [MeasurableConstSMul M X] [SMulInvariantMeasure M X μ]
  [IsProbabilityMeasure μ] {l : Filter M}

omit [SMulInvariantMeasure M X μ] in
/-- The correlation of two square-integrable observables as a matrix coefficient on `L²`. -/
private theorem observableCorrelation_eq_inner_toLp (hS : MeasurePreserving S μ μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    observableCorrelation μ S f g = ⟪hg.toLp g, centeredPullback hS (hf.toLp f)⟫_ℂ := by
  rw [inner_centeredPullback]
  exact observableCorrelation_congr_ae hS.quasiMeasurePreserving hf.coeFn_toLp.symm
    hg.coeFn_toLp.symm

/-- **Complex correlations and mixing.** A measure-preserving action on a probability space is
mixing along `l` if and only if the correlations of all square-integrable complex observables tend
to `0` along `l`. -/
@[to_additive addMixingAlong_iff_tendsto_observableCorrelation /-- **Complex correlations and
mixing.** A measure-preserving additive action on a probability space is mixing along `l` if and
only if the correlations of all square-integrable complex observables tend to `0` along `l`. -/]
theorem mixingAlong_iff_tendsto_observableCorrelation :
    MixingAlong M X μ l ↔ ∀ ⦃f g : X → ℂ⦄, MemLp f 2 μ → MemLp g 2 μ →
      Tendsto (fun m : M ↦ observableCorrelation μ (m • ·) f g) l (𝓝 0) := by
  constructor
  · intro h f g hf hg
    have hS (m : M) := measurePreserving_smul m μ
    -- For real observables this is the real `L²` test.
    have hreal {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Tendsto (fun m : M ↦
        ⟪hv.ofReal.toLp (fun x ↦ (v x : ℂ)), centeredPullback (hS m)
          (hu.ofReal.toLp fun x ↦ (u x : ℂ))⟫_ℂ) l (𝓝 0) := by
      simp only [← observableCorrelation_eq_inner_toLp, observableCorrelation_ofReal]
      have := (h.tendsto_integral_mul hv hu).sub_const ((∫ x, v x ∂μ) * ∫ x, u x ∂μ)
      rw [sub_self] at this
      rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.tendsto 0).comp (this.congr fun m ↦ congrArg₂ (· - ·)
        (integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)) (mul_comm _ _))
    -- Split both observables into real and imaginary parts.
    have hre {u : X → ℂ} (hu : MemLp u 2 μ) : MemLp (fun x ↦ (u x).re) 2 μ := hu.re
    have him {u : X → ℂ} (hu : MemLp u 2 μ) : MemLp (fun x ↦ (u x).im) 2 μ := hu.im
    have hsplit {u : X → ℂ} (hu : MemLp u 2 μ) : hu.toLp u =
        (hre hu).ofReal.toLp (fun x ↦ ((u x).re : ℂ)) +
          Complex.I • (him hu).ofReal.toLp (fun x ↦ ((u x).im : ℂ)) := by
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
      simp [mul_comm Complex.I]
    -- The correlation is a combination of the four real ones, each of which tends to `0`.
    have key := ((hreal (hre hf) (hre hg)).add
      ((hreal (hre hf) (him hg)).const_mul (conj Complex.I))).add
        (((hreal (him hf) (hre hg)).add
          ((hreal (him hf) (him hg)).const_mul (conj Complex.I))).const_mul Complex.I)
    simp only [mul_zero, add_zero] at key
    refine key.congr fun m ↦ ?_
    rw [observableCorrelation_eq_inner_toLp (hS m) hf hg, hsplit hf, hsplit hg]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
  · intro h
    refine mixingAlong_iff_tendsto_integral_mul.2 fun f g hf hg ↦ ?_
    have := ((Complex.continuous_re.tendsto 0).comp (h hg.ofReal hf.ofReal)).add_const
      ((∫ x, f x ∂μ) * ∫ x, g x ∂μ)
    simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, observableCorrelation_ofReal,
      Complex.ofReal_re, Complex.zero_re, zero_add] at this
    refine this.congr fun m ↦ ?_
    rw [mul_comm (∫ x, g x ∂μ), sub_add_cancel]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

/-- **Testing mixing on a set with dense span.** A measure-preserving action on a probability space
is mixing along `l` if the correlations of `F` and `G` tend to `0` along `l` for all `F` and `G` in
a subset of `L²` whose span is dense. -/
@[to_additive addMixingAlong_of_tendsto_observableCorrelation_of_dense_span /-- **Testing mixing on
a set with dense span.** A measure-preserving additive action on a probability space is mixing along
`l` if the correlations of `F` and `G` tend to `0` along `l` for all `F` and `G` in a subset of `L²`
whose span is dense. -/]
theorem mixingAlong_of_tendsto_observableCorrelation_of_dense_span {D : Set (Lp ℂ 2 μ)}
    (hD : Dense (Submodule.span ℂ D : Set (Lp ℂ 2 μ)))
    (h : ∀ F ∈ D, ∀ G ∈ D,
      Tendsto (fun m : M ↦ observableCorrelation μ (m • ·) F G) l (𝓝 0)) :
    MixingAlong M X μ l := by
  have hS (m : M) := measurePreserving_smul m μ
  refine mixingAlong_iff_tendsto_observableCorrelation.2 fun f g hf hg ↦ ?_
  simp only [observableCorrelation_eq_inner_toLp (hS _) hf hg]
  have key := ContinuousLinearMap.tendsto_inner_apply_of_dense_span (l := l) hD hD (B := 0)
    (.of_forall fun m ↦ norm_centeredPullback_le (hS m)) (fun F hF G hG ↦ by
      simpa only [inner_centeredPullback, zero_apply, inner_zero_right] using h F hF G hG)
    (hf.toLp f) (hg.toLp g)
  simpa only [zero_apply, inner_zero_right] using key

end Mixing

section Flow

variable [VAdd ℝ X] [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ] [IsProbabilityMeasure μ]
  {l : Filter ℝ}

/-- A measure-preserving flow on a probability space is mixing along `l` if and only if the
correlations of all square-integrable complex observables tend to `0` along `l`. -/
theorem addMixingAlong_iff_tendsto_flowCorrelation :
    AddMixingAlong ℝ X μ l ↔ ∀ ⦃f g : X → ℂ⦄, MemLp f 2 μ → MemLp g 2 μ →
      Tendsto (flowCorrelation μ f g) l (𝓝 0) := by
  simp only [addMixingAlong_iff_tendsto_observableCorrelation,
    ← flowCorrelation_eq_observableCorrelation]

end Flow

/-- A measure-preserving map of a probability space is mixing if and only if the correlations of all
square-integrable complex observables tend to `0`. -/
theorem mixingAlong_iterateMulAct_iff_tendsto_mapCorrelation [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) :
    MixingAlong (IterateMulAct T) X μ (map IterateMulAct.mk atTop) ↔
      ∀ ⦃f g : X → ℂ⦄, MemLp f 2 μ → MemLp g 2 μ →
        Tendsto (mapCorrelation μ T f g) atTop (𝓝 0) := by
  have : MeasurableSMul (IterateMulAct T) X := measurableSMul_iterateMulAct.2 hT.measurable
  have := hT.smulInvariantMeasure_iterateMulAct
  simp only [mixingAlong_iff_tendsto_observableCorrelation, tendsto_map'_iff, Function.comp_def,
    IterateMulAct.mk_smul, ← mapCorrelation_eq_observableCorrelation]

end TauCeti
