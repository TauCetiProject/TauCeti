/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Vector pre-Brownian motion relative to a filtration

A pre-Brownian motion `W : ℝ≥0 → Ω → E` in a real inner-product space
(`TauCeti.Probability.IsPreBrownian`) is a **pre-Brownian motion relative to the filtration `ℱ`**
(`TauCeti.Probability.IsFilteredPreBrownian ℱ W P`) if it is adapted to `ℱ` and, for `s ≤ t`, the
increment `W t - W s` is independent of `ℱ s`; then every normalized projection
`‖u‖⁻¹ ⟪u, W⟫` is a scalar pre-Brownian motion relative to `ℱ`.

In coordinates, a family `B : ι → ℝ≥0 → Ω → ℝ` of independent pre-Brownian coordinates
(`TauCeti.Probability.IsPreBrownianVector`) is a **vector pre-Brownian motion relative to the
filtration `ℱ`** (`TauCeti.Probability.IsFilteredPreBrownianVector ℱ B P`) if every coordinate is
adapted to `ℱ` and, for `s ≤ t`, the whole vector increment `(B i t - B i s)ᵢ` is independent of
`ℱ s`. This is the vector form of `TauCeti.Probability.IsFilteredPreBrownianReal`. Independence
of the joint increment, and not merely of each coordinate increment, is what stochastic calculus
with several driving coordinates needs: the mixed terms `(B i t - B i s) (B j t - B j s)` of a
multidimensional Taylor expansion are only controlled relative to `ℱ s` through it. Expanding
the coordinates along an orthonormal basis turns the coordinate predicate into the basis-free one.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownian`: the basis-free predicate.
* `TauCeti.Probability.IsFilteredPreBrownian.isFilteredPreBrownianReal_norm_inv_mul_inner`: for
  `u ≠ 0`, the normalized projection `‖u‖⁻¹ ⟪u, W⟫` is a pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.IsFilteredPreBrownian.congr`: an adapted modification of a pre-Brownian
  motion relative to `ℱ` is one.
* `TauCeti.Probability.IsFilteredPreBrownian.ambientNullAugmentation`: the ambient-measurable null
  events can be adjoined to `ℱ`.
* `TauCeti.Probability.IsFilteredPreBrownianVector`: the coordinate predicate.
* `TauCeti.Probability.IsFilteredPreBrownian.isFilteredPreBrownianVector_of_orthonormal`: in a
  separable space, the inner products with an orthonormal family form a vector pre-Brownian motion
  relative to `ℱ`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownianReal`: each coordinate
  is a pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.isFilteredPreBrownianVector_unique_iff`: with a single coordinate, the
  coordinate predicate is the scalar one.
* `TauCeti.Probability.IsFilteredPreBrownianVector.precomp`: restricting to a subfamily of
  coordinates preserves the predicate.
* `TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownianReal_sum_mul`: for a
  finite index type and `∑ i, u i ^ 2 = 1`, the linear combination `∑ i, u i * B i` is a
  pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.isFilteredPreBrownian_sum_smul`: expanding the
  coordinates along a finite orthonormal basis gives a pre-Brownian motion relative to `ℱ`.
* `TauCeti.Probability.IsPreBrownianVector.isFilteredPreBrownianVector_natural`: a vector
  pre-Brownian motion with countably many coordinates is a vector pre-Brownian motion relative to
  its natural filtration.
* `TauCeti.Probability.IsPreBrownian.isFilteredPreBrownian_natural`: a pre-Brownian motion in a
  separable Hilbert space with strongly measurable values is a pre-Brownian motion relative to its
  natural filtration.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §2.1 and §3.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}

section InnerProduct

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {W : ℝ≥0 → Ω → E}

/-- `W : ℝ≥0 → Ω → E` is a **pre-Brownian motion relative to the filtration `ℱ`** in the real
inner-product space `E` under `P`: it is a vector pre-Brownian motion, it is adapted to `ℱ`, and
for `s ≤ t` the increment `W t - W s` is independent of `ℱ s`. -/
structure IsFilteredPreBrownian (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → E)
    (P : Measure Ω := by volume_tac) : Prop extends IsPreBrownian W P where
  /-- `W t` is `ℱ t`-measurable. -/
  adapted : Adapted ℱ W
  /-- The increment `W t - W s` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t → Indep (.comap (W t - W s) inferInstance) (ℱ s) P

/-- For `u ≠ 0`, the normalized projection `‖u‖⁻¹ * ⟪u, W⟫` of a pre-Brownian motion relative to
`ℱ` is a scalar pre-Brownian motion relative to `ℱ`. -/
theorem IsFilteredPreBrownian.isFilteredPreBrownianReal_norm_inv_mul_inner
    [OpensMeasurableSpace E] (hW : IsFilteredPreBrownian ℱ W P) {u : E} (hu : u ≠ 0) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ ‖u‖⁻¹ * ⟪u, W t ω⟫) P where
  toIsPreBrownianReal := hW.toIsPreBrownian.isPreBrownianReal_norm_inv_mul_inner hu
  adapted t := (by fun_prop : Measurable fun x : E ↦ ‖u‖⁻¹ * ⟪u, x⟫).comp (hW.adapted t)
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    have hfun : ((fun ω ↦ ‖u‖⁻¹ * ⟪u, W t ω⟫) - fun ω ↦ ‖u‖⁻¹ * ⟪u, W s ω⟫) =
        (fun x : E ↦ ‖u‖⁻¹ * ⟪u, x⟫) ∘ (W t - W s) := by
      funext ω
      simp [inner_sub_right, mul_sub]
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun x : E ↦ ‖u‖⁻¹ * ⟪u, x⟫).comap_le

/-- A modification `V` of a pre-Brownian motion `W` relative to `ℱ` is a pre-Brownian motion
relative to `ℱ`, if `V` is adapted to `ℱ`. -/
theorem IsFilteredPreBrownian.congr {V : ℝ≥0 → Ω → E} (hW : IsFilteredPreBrownian ℱ W P)
    (hV : Adapted ℱ V) (h : ∀ t, W t =ᵐ[P] V t) : IsFilteredPreBrownian ℱ V P where
  toIsPreBrownian := hW.toIsPreBrownian.congr h
  adapted := hV
  indep_sub s t hst := (hW.indep_sub hst).comap_congr_left ((h t).sub (h s))

/-- A pre-Brownian motion relative to `ℱ` stays one if the ambient-measurable null events are
adjoined to `ℱ`, without completing the ambient measurable space. -/
theorem IsFilteredPreBrownian.ambientNullAugmentation (hW : IsFilteredPreBrownian ℱ W P) :
    IsFilteredPreBrownian (Filtration.ambientNullAugmentation P ℱ) W P where
  toIsPreBrownian := hW.toIsPreBrownian
  adapted t := (hW.adapted t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t) le_rfl
  indep_sub _ _ hst := (hW.indep_sub hst).ambientNullAugmentation_right

end InnerProduct

/-- `B` is a **coordinate vector pre-Brownian motion relative to the filtration `ℱ`** under `P`:
its coordinates are independent pre-Brownian motions, each coordinate is adapted to `ℱ`, and for
`s ≤ t` the vector increment `(B i t - B i s)ᵢ` is independent of `ℱ s`. -/
structure IsFilteredPreBrownianVector (ℱ : Filtration ℝ≥0 mΩ) (B : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop extends IsPreBrownianVector B P where
  /-- Each coordinate is adapted to `ℱ`. -/
  adapted : ∀ i, Adapted ℱ (B i)
  /-- The vector increment `(B i t - B i s)ᵢ` is independent of `ℱ s`. -/
  indep_sub ⦃s t : ℝ≥0⦄ : s ≤ t →
    Indep (.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance) (ℱ s) P

/-- In a separable space, the inner products of a pre-Brownian motion relative to `ℱ` with an
orthonormal family, finite or infinite, form a vector pre-Brownian motion relative to `ℱ`. -/
theorem IsFilteredPreBrownian.isFilteredPreBrownianVector_of_orthonormal
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {W : ℝ≥0 → Ω → E} (hW : IsFilteredPreBrownian ℱ W P) {v : ι → E}
    (hv : Orthonormal ℝ v) : IsFilteredPreBrownianVector ℱ (fun i t ω ↦ ⟪v i, W t ω⟫) P where
  toIsPreBrownianVector := hW.toIsPreBrownian.isPreBrownianVector_of_orthonormal hv
  adapted i t := (by fun_prop : Measurable fun x : E ↦ ⟪v i, x⟫).comp (hW.adapted t)
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    have hfun : (fun ω i ↦ ⟪v i, W t ω⟫ - ⟪v i, W s ω⟫) =
        (fun x i ↦ ⟪v i, x⟫) ∘ (W t - W s) := by
      ext ω i
      simp [inner_sub_right]
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun (x : E) i ↦ ⟪v i, x⟫) (by fun_prop) hfun

namespace IsFilteredPreBrownianVector

/-- Every measurable function of the vector increment `(B i t - B i s)ᵢ` is independent of
`ℱ s`. -/
theorem indep_comp_sub (hB : IsFilteredPreBrownianVector ℱ B P) {s t : ℝ≥0} (hst : s ≤ t)
    {β : Type*} [MeasurableSpace β] {f : (ι → ℝ) → β} (hf : Measurable f) :
    Indep (.comap (fun ω ↦ f fun i ↦ B i t ω - B i s ω) inferInstance) (ℱ s) P := by
  refine indep_of_indep_of_le_left (hB.indep_sub hst) ?_
  rw [show (fun ω ↦ f fun i ↦ B i t ω - B i s ω) = f ∘ fun ω i ↦ B i t ω - B i s ω from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- Each coordinate of a vector pre-Brownian motion relative to `ℱ` is a pre-Brownian motion
relative to `ℱ`. -/
theorem isFilteredPreBrownianReal (hB : IsFilteredPreBrownianVector ℱ B P) (i : ι) :
    IsFilteredPreBrownianReal ℱ (B i) P where
  toIsPreBrownianReal := hB.isPreBrownianReal i
  adapted := hB.adapted i
  indep_sub s t hst := by
    have h := hB.indep_comp_sub hst (measurable_pi_apply i)
    have hfun : B i t - B i s = fun ω ↦ B i t ω - B i s ω := by
      funext ω
      simp
    rwa [hfun]

/-- Restricting coordinates along an injective map preserves
`TauCeti.Probability.IsFilteredPreBrownianVector`. -/
theorem precomp {κ : Type*} {g : κ → ι} (hg : Function.Injective g)
    (hB : IsFilteredPreBrownianVector ℱ B P) :
    IsFilteredPreBrownianVector ℱ (fun k ↦ B (g k)) P where
  toIsPreBrownianVector := hB.toIsPreBrownianVector.precomp hg
  adapted k := hB.adapted (g k)
  indep_sub _ _ hst := hB.indep_comp_sub hst (f := fun x k ↦ x (g k)) (by fun_prop)

/-- A linear combination `∑ i, u i * B i` of the coordinates of a finite vector pre-Brownian
motion relative to `ℱ`, with coefficients of unit Euclidean norm, is a pre-Brownian motion
relative to `ℱ`. -/
theorem isFilteredPreBrownianReal_sum_mul [Fintype ι] (hB : IsFilteredPreBrownianVector ℱ B P)
    {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ ∑ i, u i * B i t ω) P where
  toIsPreBrownianReal := hB.toIsPreBrownianVector.isPreBrownianReal_sum_mul hu
  adapted t := Finset.measurable_sum _ fun i _ ↦ (hB.adapted i t).const_mul (u i)
  indep_sub s t hst := by
    have h := hB.indep_comp_sub hst (f := fun x ↦ ∑ i, u i * x i) (by fun_prop)
    have hfun : ((fun ω ↦ ∑ i, u i * B i t ω) - fun ω ↦ ∑ i, u i * B i s ω) =
        fun ω ↦ ∑ i, u i * (B i t ω - B i s ω) := by
      funext ω
      simp [mul_sub, Finset.sum_sub_distrib]
    rwa [hfun]

/-- Expanding the coordinates of a finite vector pre-Brownian motion relative to `ℱ` along an
orthonormal basis `b` of `E` gives a pre-Brownian motion relative to `ℱ` in `E`. -/
theorem isFilteredPreBrownian_sum_smul [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hB : IsFilteredPreBrownianVector ℱ B P)
    (b : OrthonormalBasis ι ℝ E) :
    IsFilteredPreBrownian ℱ (fun t ω ↦ ∑ i, B i t ω • b i) P where
  toIsPreBrownian := hB.toIsPreBrownianVector.isPreBrownian_sum_smul b
  adapted t := (by fun_prop : Continuous fun x : ι → ℝ ↦ ∑ i, x i • b i).measurable.comp
    ((@measurable_pi_iff _ _ _ (ℱ t) _ _).2 fun i ↦ hB.adapted i t)
  indep_sub s t hst := by
    have h := hB.indep_comp_sub hst
      (by fun_prop : Continuous fun x : ι → ℝ ↦ ∑ i, x i • b i).measurable
    have hfun : ((fun ω ↦ ∑ i, B i t ω • b i) - fun ω ↦ ∑ i, B i s ω • b i) =
        fun ω ↦ ∑ i, (B i t ω - B i s ω) • b i := by
      funext ω
      simp [sub_smul, Finset.sum_sub_distrib]
    rwa [hfun]

end IsFilteredPreBrownianVector

/-- For a single coordinate, `IsFilteredPreBrownianVector ℱ B P` holds iff the coordinate is a
pre-Brownian motion relative to `ℱ`. -/
@[simp]
theorem isFilteredPreBrownianVector_unique_iff [Unique ι] :
    IsFilteredPreBrownianVector ℱ B P ↔ IsFilteredPreBrownianReal ℱ (B default) P := by
  refine ⟨fun h ↦ h.isFilteredPreBrownianReal default, fun h ↦
    ⟨isPreBrownianVector_unique_iff.2 h.toIsPreBrownianReal,
      fun i ↦ Unique.eq_default i ▸ h.adapted, fun s t hst ↦ ?_⟩⟩
  refine indep_of_indep_of_le_left (h.indep_sub hst) ?_
  exact MeasurableSpace.comap_le_comap_of_eq_comp (fun (x : ℝ) (_ : ι) ↦ x) (by fun_prop) (by
    ext ω i
    simp [Unique.eq_default i])

/-- A vector pre-Brownian motion with countably many coordinates is a vector pre-Brownian motion
relative to its natural filtration, generated by the vector process `t ↦ (B i t)ᵢ`: by the
weak Markov property `TauCeti.Probability.IsPreBrownianVector.indepFun_sub_past`, the vector
increments after time `s` are independent of `(B i u)_{i, u ≤ s}`. -/
theorem IsPreBrownianVector.isFilteredPreBrownianVector_natural [Countable ι]
    (hB : IsPreBrownianVector B P) (hmeas : ∀ t, StronglyMeasurable fun ω i ↦ B i t ω) :
    IsFilteredPreBrownianVector (Filtration.natural (fun t ω i ↦ B i t ω) hmeas) B P where
  toIsPreBrownianVector := hB
  adapted i t :=
    (measurable_pi_apply i).comp (Filtration.stronglyAdapted_natural hmeas t).measurable
  indep_sub s t hst := by
    rw [Filtration.natural_eq_comap]
    refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp (hB.indepFun_sub_past hst))
      ?_
    -- The past of the vector process is the past of the coordinate family, with the time and
    -- coordinate arguments swapped.
    have hswap : (fun ω (u : Set.Iic s) i ↦ B i u ω) =
        (fun (x : ι → Set.Iic s → ℝ) (u : Set.Iic s) i ↦ x i u) ∘
          fun ω i (u : Set.Iic s) ↦ B i u ω := rfl
    rw [hswap, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable
      fun (x : ι → Set.Iic s → ℝ) (u : Set.Iic s) i ↦ x i u).comap_le

/-- A pre-Brownian motion in a separable real Hilbert space, all of whose values are strongly
measurable, is a pre-Brownian motion relative to its natural filtration. This extends the scalar
theorem `ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownianReal_natural` to Hilbert spaces.
-/
theorem IsPreBrownian.isFilteredPreBrownian_natural [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {W : ℝ≥0 → Ω → E} (hW : IsPreBrownian W P) (hmeas : ∀ t, StronglyMeasurable (W t)) :
    IsFilteredPreBrownian (Filtration.natural W hmeas) W P where
  toIsPreBrownian := hW
  adapted := (Filtration.stronglyAdapted_natural hmeas).adapted
  indep_sub _ _ hst :=
    hW.hasIndepIncrements.indep_comap_sub_natural hmeas hW.eval_zero_ae_eq_zero hst

end TauCeti.Probability
