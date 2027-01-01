/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import TauCeti.Topology.ContinuousMap.ScaleFrom
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Kernel.Randomization

/-!
# Laws of continuous paths with a given initial law

Let `μ` be a law on the space `C(T, E)` of continuous paths, for example Wiener measure, where `E`
is a second-countable space with a continuous addition and measurable open sets. Adding a constant
`x` to a path of law `μ` gives a path of law `W_x`, and `x ↦ W_x` is a kernel
(`MeasureTheory.Measure.startKernel`). For an initial law `r` on `E` the mixture `∫ W_x r(dx)` is
`μ.startKernel ∘ₘ r`. It is the law of `ξ + W` for independent `ξ` of law `r` and `W` of law `μ`.
The kernel is constructed in the same way as the Lindley kernel
`MeasureTheory.Measure.lindleyKernel`, and the formula for the mixture is proved like
`MeasureTheory.Measure.bind_lindleyKernel`.

Now let `E` be a topological commutative group, written additively, second-countable and with its
Borel σ-algebra. Let `μ` and `r` be probability laws, and suppose that `μ`-almost every path is zero
at a base time `t₀`. Then under the mixture the initial value `ω t₀` has law `r` and is independent
of the centred path `ω - ω t₀`, which has law `μ`, and these properties determine the mixture. If
moreover `T` is linearly ordered, second-countable and locally compact, `t₀` is its least time and
`μ` has independent increments, then the mixture is the only law on paths for which the initial
value has law `r` and is independent of the centred path, the increments are independent, and each
increment has the same law as under `μ`.

## Main definitions and results

* `MeasureTheory.Measure.startKernel`: the kernel `x ↦ W_x`, with values `startKernel_apply`.

The following results are in the namespace `MeasureTheory.Measure`.

* `startKernel_comp_eq_map_prod`, `hasLaw_const_add_startKernel_comp`: the mixture is the law of
  the sum of an initial value of law `r` and an independent path of law `μ`.
* `map_startKernel`, `map_comp_startKernel`, `map_scaleFrom_startKernel`: the image of the kernel
  under measurable maps of path spaces that commute with adding constants, such as restriction to a
  shorter time interval, and scaling about the initial value.
* `hasLaw_eval_startKernel_comp`, `map_scaleFrom_zero_startKernel_comp`: if `μ` is a probability
  law and `μ`-almost every path is zero at `t₀`, then the initial value has law `r` under the
  mixture, and scaling by `0` gives constant paths.
* `eq_startKernel_comp_iff`, `eq_startKernel_comp_iff_hasIndepIncrements`: the characterisations
  of the mixture described above, for probability laws `μ` and `r`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §2.5.A.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {T E Ω : Type*} [TopologicalSpace T] [TopologicalSpace E] [MeasurableSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {μ : Measure C(T, E)} {r : Measure E} {t₀ : T}

section Add

variable [Add E] [ContinuousAdd E]

/-- The kernel which sends `x` to the law of `x + ω`, where the path `ω` has the s-finite law `μ`.
For this, the sum of a constant `x` and a path `ω` has to be measurable in `(x, ω)`, which holds if
`E` is second-countable and its open sets are measurable (`startKernel_apply`). If this sum is not
measurable, or if `μ` is not s-finite, then this is the zero kernel. -/
noncomputable def startKernel (μ : Measure C(T, E)) : Kernel E C(T, E) :=
  (Kernel.id ×ₖ Kernel.const E μ).map fun p ↦ .const T p.1 + p.2

/-- The definition of `startKernel`, with no assumption on `μ` or on the measurability of the
addition. -/
theorem startKernel_def (μ : Measure C(T, E)) :
    startKernel μ = (Kernel.id ×ₖ Kernel.const E μ).map fun p ↦ .const T p.1 + p.2 := by
  rfl

/-- As for the product of measures, the kernel is zero if `μ` is not s-finite. -/
@[simp]
theorem startKernel_of_not_sfinite (hμ : ¬ SFinite μ) : startKernel μ = 0 := by
  cases isEmpty_or_nonempty E
  · exact Kernel.ext fun x ↦ isEmptyElim x
  rw [startKernel, Kernel.prod_of_not_isSFiniteKernel_right _
    (mt Kernel.isSFiniteKernel_const.mp hμ), Kernel.map_zero]

/-- The kernel is s-finite for every `μ`. -/
instance isSFiniteKernel_startKernel : IsSFiniteKernel (startKernel μ) := by
  unfold startKernel
  infer_instance

/-- The kernel for a finite measure on paths is a finite kernel. -/
instance isFiniteKernel_startKernel [IsFiniteMeasure μ] : IsFiniteKernel (startKernel μ) := by
  unfold startKernel
  infer_instance

variable [SecondCountableTopology E] [OpensMeasurableSpace E]

/-- For s-finite `μ`, the kernel at `x` is the image of `μ` under adding the constant `x`, if `E` is
second-countable and its open sets are measurable. -/
@[simp]
theorem startKernel_apply [SFinite μ] (x : E) :
    startKernel μ x = μ.map (.const T x + ·) :=
  Kernel.map_id_prod_const_apply μ _ measurable_vadd x

/-- The kernel for a probability law on paths is a Markov kernel. -/
instance isMarkovKernel_startKernel [IsProbabilityMeasure μ] :
    IsMarkovKernel (startKernel μ) :=
  Kernel.IsMarkovKernel.map _ measurable_vadd

/-- The mixture over `r` is the image of `r.prod μ` under adding the first component, as a constant
path, to the second. -/
theorem startKernel_comp_eq_map_prod :
    startKernel μ ∘ₘ r = (r.prod μ).map fun p ↦ .const T p.1 + p.2 := by
  by_cases hμ : SFinite μ
  · rw [funext (startKernel_apply (μ := μ))]
    exact (Measure.map_uncurry_prod_eq_bind_map r μ (f := fun x ω ↦ .const T x + ω)
      (measurable_vadd (M := E) (α := C(T, E))).aemeasurable).symm
  · simp [startKernel_of_not_sfinite hμ, Measure.prod_eq_zero_of_not_sfinite hμ]

/-- Let `μ` be s-finite. If a measurable map of path spaces commutes with adding constants, then the
image of the kernel for `μ` is the kernel for the image of `μ`. This applies to restrictions and
other changes of time, and to `ContinuousMap.scaleFrom`. -/
theorem map_startKernel [SFinite μ] {S : Type*} [TopologicalSpace S]
    {G : C(T, E) → C(S, E)} (hG : Measurable G)
    (h : ∀ x ω, G (.const T x + ω) = .const S x + G ω) :
    (startKernel μ).map G = startKernel (μ.map G) := by
  ext1 x
  have hT : Measurable fun ω : C(T, E) ↦ .const T x + ω := measurable_const_vadd x
  have hS : Measurable fun ω : C(S, E) ↦ .const S x + ω := measurable_const_vadd x
  rw [Kernel.map_apply _ hG, startKernel_apply, startKernel_apply, Measure.map_map hG hT,
    Measure.map_map hS hG]
  exact congrArg μ.map (funext fun ω ↦ h x ω)

/-- Changing time by `φ`, for example restricting paths to a shorter time interval, turns the kernel
for an s-finite `μ` into the kernel for the image of `μ`. -/
theorem map_comp_startKernel [SFinite μ] {S : Type*} [TopologicalSpace S] (φ : C(S, T)) :
    (startKernel μ).map (fun ω ↦ ω.comp φ) = startKernel (μ.map fun ω ↦ ω.comp φ) :=
  map_startKernel φ.continuous_precomp.measurable fun _ _ ↦ by
    rw [ContinuousMap.add_comp, ContinuousMap.const_comp]

/-- Let `P` be a finite measure. If under `P` the random variable `ξ` has law `r`, the random path
`W` has law `μ`, and they are independent, then the path `ξ + W` has the mixture over `r` as its
law. -/
theorem hasLaw_const_add_startKernel_comp [IsFiniteMeasure P] {ξ : Ω → E} {W : Ω → C(T, E)}
    (hξ : HasLaw ξ r P) (hW : HasLaw W μ P) (h : IndepFun ξ W P) :
    HasLaw (fun ω ↦ .const T (ξ ω) + W ω) (startKernel μ ∘ₘ r) P := by
  have : IsFiniteMeasure r := hξ.map_eq ▸ inferInstance
  have : IsFiniteMeasure μ := hW.map_eq ▸ inferInstance
  exact h.hasLaw_apply_bind (f := fun x ω ↦ .const T x + ω) hξ hW
    (measurable_vadd (M := E) (α := C(T, E))).aemeasurable
    (.of_forall fun x ↦ (startKernel_apply x).symm)

end Add

/-! ### Paths which are zero at the base time -/

/-- If `μ` is a probability law under which the path is almost surely zero at the base time, then
the initial value has law `r` under the mixture over `r`, for every measure `r`. -/
theorem hasLaw_eval_startKernel_comp [AddZeroClass E] [ContinuousAdd E] [SecondCountableTopology E]
    [BorelSpace E] [IsProbabilityMeasure μ] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) :
    HasLaw (fun ω ↦ ω t₀) r (startKernel μ ∘ₘ r) := by
  refine ⟨(ContinuousMap.measurable_eval t₀).aemeasurable, ?_⟩
  have hadd : Measurable fun p : E × C(T, E) ↦ .const T p.1 + p.2 := measurable_vadd
  rw [startKernel_comp_eq_map_prod, Measure.map_map (ContinuousMap.measurable_eval t₀) hadd]
  refine (Measure.map_congr ?_).trans (measurePreserving_fst (μ := r) (ν := μ)).map_eq
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with p hp
  simp [hp]

variable [AddCommGroup E] [IsTopologicalAddGroup E] [SecondCountableTopology E]

section Scale

variable [OpensMeasurableSpace E] {R : Type*} [CommRing R] [Module R E] [ContinuousConstSMul R E]

/-- If `μ` is s-finite and `μ`-almost every path is zero at the base time, then scaling paths by `c`
about their initial value turns the kernel for `μ` into the kernel for the image of `μ` under
`ω ↦ c • ω`. -/
theorem map_scaleFrom_startKernel [SFinite μ] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) (c : R) :
    (startKernel μ).map (ContinuousMap.scaleFrom R t₀ c) = startKernel (μ.map (c • ·)) := by
  rw [map_startKernel (ContinuousMap.scaleFrom R t₀ c).continuous.measurable
    (ContinuousMap.scaleFrom_const_add t₀ c)]
  exact congrArg startKernel (Measure.map_congr
    (h0.mono fun ω hω ↦ ContinuousMap.scaleFrom_of_apply_eq_zero c hω))

/-- If `μ` is a probability law under which the path is almost surely zero at the base time, then
scaling the mixture over `r` by `0` about the initial value gives the image of `r` under the map
which sends `x` to the constant path `x`. -/
theorem map_scaleFrom_zero_startKernel_comp [IsProbabilityMeasure μ] (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) :
    (startKernel μ ∘ₘ r).map (ContinuousMap.scaleFrom R t₀ 0) = r.map (.const T) := by
  have hadd : Measurable fun p : E × C(T, E) ↦ .const T p.1 + p.2 := measurable_vadd
  rw [startKernel_comp_eq_map_prod, Measure.map_map
    (ContinuousMap.scaleFrom R t₀ 0).continuous.measurable hadd]
  conv_rhs => rw [← (measurePreserving_fst (μ := r) (ν := μ)).map_eq,
    Measure.map_map ContinuousMap.continuous_const'.measurable measurable_fst]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with p hp
  ext
  simp [hp]

end Scale

variable [BorelSpace E]

/-- Under the mixture over `r`, the pair of the initial value and the centred path has law
`r.prod μ`, provided that `μ`-almost every path is zero at the base time. -/
theorem map_eval_sub_startKernel_comp (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) :
    (startKernel μ ∘ₘ r).map (fun ω ↦ (ω t₀, ω - .const T (ω t₀))) = r.prod μ := by
  have hadd : Measurable fun p : E × C(T, E) ↦ .const T p.1 + p.2 := measurable_vadd
  rw [startKernel_comp_eq_map_prod, Measure.map_map
    (ContinuousMap.measurable_eval_prodMk_sub_const_eval t₀) hadd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with p hp
  ext <;> simp [hp]

/-- If `μ`-almost every path is zero at the base time, then a law `ν` on paths is the mixture over
`r` if and only if the pair of the initial value and the centred path has law `r.prod μ` under
`ν`. -/
theorem eq_startKernel_comp_iff_map_eq (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) {ν : Measure C(T, E)} :
    ν = startKernel μ ∘ₘ r ↔ ν.map (fun ω ↦ (ω t₀, ω - .const T (ω t₀))) = r.prod μ := by
  refine ⟨fun h ↦ h ▸ map_eval_sub_startKernel_comp h0, fun h ↦ ?_⟩
  have hadd : Measurable fun p : E × C(T, E) ↦ .const T p.1 + p.2 := measurable_vadd
  rw [startKernel_comp_eq_map_prod, ← h,
    Measure.map_map hadd (ContinuousMap.measurable_eval_prodMk_sub_const_eval t₀)]
  simp [Function.comp_def]

/-- Let `μ` be a probability law under which the path is almost surely zero at the base time, and
let `r` be a probability law on `E`. A measure `ν` on paths is the mixture over `r` if and only if
under `ν` the initial value has law `r`, the centred path has law `μ`, and the two are
independent. -/
theorem eq_startKernel_comp_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure r]
    (h0 : ∀ᵐ ω ∂μ, ω t₀ = 0) {ν : Measure C(T, E)} :
    ν = startKernel μ ∘ₘ r ↔ HasLaw (fun ω ↦ ω t₀) r ν ∧
      HasLaw (fun ω ↦ ω - .const T (ω t₀)) μ ν ∧
      IndepFun (fun ω ↦ ω t₀) (fun ω ↦ ω - .const T (ω t₀)) ν := by
  rw [eq_startKernel_comp_iff_map_eq h0]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, h⟩ ↦
    have := h₁.isProbabilityMeasure
    (h.hasLaw_prod h₁ h₂).map_eq⟩
  have hp : HasLaw (fun ω ↦ (ω t₀, ω - .const T (ω t₀))) (r.prod μ) ν :=
    ⟨(ContinuousMap.measurable_eval_prodMk_sub_const_eval t₀).aemeasurable, h⟩
  have := hp.isProbabilityMeasure
  have h₁ : HasLaw (fun ω ↦ ω t₀) r ν := measurePreserving_fst.hasLaw.comp hp
  have h₂ : HasLaw (fun ω ↦ ω - .const T (ω t₀)) μ ν := measurePreserving_snd.hasLaw.comp hp
  exact ⟨h₁, h₂, (indepFun_iff_hasLaw_prodMk_prod h₁ h₂).2 hp⟩

variable [LocallyCompactSpace T] [SecondCountableTopology T] in
/-- Let the time set be linearly ordered, second-countable and locally compact. Let `μ` be a law
under which the path is almost surely zero at the least time and has independent increments, and let
`r` be a probability law on `E`. A measure `ν` on paths is the mixture over `r` if and only if under
`ν` the initial value has law `r` and is independent of the centred path, the increments are
independent, and each increment has the same law as under `μ`. -/
theorem eq_startKernel_comp_iff_hasIndepIncrements [LinearOrder T] [OrderBot T]
    [IsProbabilityMeasure r] (h0 : ∀ᵐ ω ∂μ, ω ⊥ = 0)
    (hμ : HasIndepIncrements (fun t (ω : C(T, E)) ↦ ω t) μ) {ν : Measure C(T, E)} :
    ν = startKernel μ ∘ₘ r ↔ HasLaw (fun ω ↦ ω ⊥) r ν ∧
      IndepFun (fun ω ↦ ω ⊥) (fun ω ↦ ω - .const T (ω ⊥)) ν ∧
      HasIndepIncrements (fun t (ω : C(T, E)) ↦ ω t) ν ∧
      ∀ s t, s ≤ t → HasLaw (fun ω ↦ ω t - ω s) (μ.map fun ω ↦ ω t - ω s) ν := by
  have := hμ.isProbabilityMeasure
  have hsub (s t : T) : Measurable fun ω : C(T, E) ↦ ω t - ω s :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  have hc : Measurable fun ω : C(T, E) ↦ ω - .const T (ω ⊥) :=
    measurable_snd.comp (ContinuousMap.measurable_eval_prodMk_sub_const_eval ⊥)
  rw [eq_startKernel_comp_iff h0]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h, hi⟩ ↦ ⟨hi, ?_, fun s t _ ↦ ?_⟩,
    fun ⟨hi, hν, hl⟩ ↦ ⟨⟨hc.aemeasurable, ?_⟩, hi⟩⟩
  · -- The centred path has the same increments as the path.
    have hd : IdentDistrib (fun ω t ↦ ω t) (fun (ω : C(T, E)) t ↦ (ω - .const T (ω ⊥)) t) μ ν :=
      (HasLaw.id.identDistrib h).comp ContinuousMap.measurable_coeFun
    simpa using (hμ.of_identDistrib hd).add_left fun ω ↦ ω ⊥
  · simpa using (hasLaw_map (hsub s t).aemeasurable).fun_comp h
  · refine TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq fun I ↦ ?_
    rw [Measure.map_map (ContinuousMap.measurable_finsetRestrict I) hc]
    refine (HasIndepIncrements.identDistrib_finset (X := fun t (ω : C(T, E)) ↦ ω t - ω ⊥)
      (Y := fun t (ω : C(T, E)) ↦ ω t)
      (by simpa [neg_add_eq_sub] using hν.add_left fun ω ↦ -ω ⊥) hμ (hsub ⊥)
      ContinuousMap.measurable_eval (.of_forall fun ω ↦ sub_self _) h0
      (fun s t hst ↦ ⟨by fun_prop, (hsub s t).aemeasurable, ?_⟩) I).map_eq
    simpa using (hl s t hst).map_eq

end MeasureTheory.Measure
