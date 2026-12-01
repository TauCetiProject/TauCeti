/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.Normed.Module.Dual.Separable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ScalarTests

/-!
# Weakly measurable functions into separable Hilbert spaces and separable duals

A function `h : α → E` into an inner product space is *weakly measurable* when every scalar
function `t ↦ ⟪v, h t⟫` is measurable. **Pettis' measurability theorem** says that a weakly
measurable function with essentially separable range is strongly measurable. This file proves the
cases of a separable inner product space and of a separable dual space, with almost everywhere
strong measurability on both sides:

* `TauCeti.aestronglyMeasurable_iff_forall_inner`: `h : α → E` is almost everywhere strongly
  measurable exactly when each `t ↦ ⟪v, h t⟫` is;
* `TauCeti.aestronglyMeasurable_strongDual_iff_forall_apply`: if the dual of a normed space `E` is
  separable, a function `g : α → StrongDual 𝕜 E` is almost everywhere strongly measurable in the
  operator norm exactly when each `t ↦ g t v` is;
* `MeasureTheory.MemLp.clm_apply_of_forall_aestronglyMeasurable`: for such `E`, if
  `A t : F →L[𝕜] E*` is essentially bounded and weakly measurable, `t ↦ A t x y` measurable for all
  `x, y`, then `t ↦ A t (u t)` lies in `Lᵖ(E*)` for every `u ∈ Lᵖ(F)`.

The dual of a separable Hilbert space is separable (`TauCeti.separableSpace_strongDual`), and so is
that of a separable Banach space with a coercive bounded bilinear form
(`IsCoercive.separableSpace_strongDual`).

The third statement is what evolution equations need. A time-dependent operator
`A(t) : V →L[ℝ] V*` with merely measurable coefficients is in general only weakly measurable, and
not measurable for the operator norm, but if `V*` is separable, as it is for a separable Hilbert
space `V` such as `H¹₀(Ω)`, and `u ∈ L²(0, T; V)`, the function `t ↦ A(t) u(t)` is a genuine element
of `L²(0, T; V*)`.

## Proof

Let `U n` be the span of the first `n + 1` terms of a dense sequence in `E`. The orthogonal
projection onto `U n` is a finite sum `∑ i, ⟪b i, x⟫ • b i` over an orthonormal basis `b` of
`U n`, so `t ↦ P_{U n} (h t)` is almost everywhere strongly measurable, and it converges to `h t`
because the `U n` increase to a dense subspace (`Submodule.starProjection_tendsto_self`).

If the dual of `E` is separable, then so is `E`. The evaluations at a dense sequence of `E` separate
the points of the dual, so they generate its Borel `σ`-algebra
(`TauCeti.evalMeasurableSpace_eq_borel_of_separating`). After changing `g` on a null set, these
countably many evaluations of `g` are measurable, and hence so is `g`.

## References

* B. J. Pettis, *On integration in vector spaces*, Trans. Amer. Math. Soc. **44** (1938),
  277–304.
* J. Diestel, J. J. Uhl, *Vector Measures*, Mathematical Surveys **15**, AMS, 1977, Chapter II,
  §1, Theorem 2.
-/

public section

open MeasureTheory Filter Set Submodule TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace TauCeti

section InnerProduct

variable {α 𝕜 E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [SeparableSpace E]

/-- **Pettis' theorem in a separable inner product space.** A function into a separable inner
product space is almost everywhere strongly measurable exactly when it is weakly measurable, that
is, when each of its coordinates `t ↦ ⟪v, h t⟫` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_iff_forall_inner {h : α → E} :
    AEStronglyMeasurable h μ ↔ ∀ v, AEStronglyMeasurable (fun t ↦ ⟪v, h t⟫_𝕜) μ := by
  refine ⟨fun hh v ↦ hh.const_inner, fun hh ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_dense_seq E
  -- The spans `U n` of the initial segments of `d` increase to a dense subspace.
  set U : ℕ → Submodule 𝕜 E := fun n ↦ span 𝕜 (d '' Iic n)
  have hU : Monotone U := fun _ _ hmn ↦ span_mono (image_mono (Iic_subset_Iic.2 hmn))
  have : ∀ n, FiniteDimensional 𝕜 (U n) := fun n ↦
    FiniteDimensional.span_of_finite 𝕜 ((finite_Iic n).image d)
  have hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, topologicalClosure_coe]
    refine closure_mono ?_ (hd x)
    rintro _ ⟨n, rfl⟩
    exact mem_iSup_of_mem n (subset_span ⟨n, self_mem_Iic, rfl⟩)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
    (ae_of_all _ fun t ↦ starProjection_tendsto_self U hU (h t) hdense)
  -- Each projection is a finite sum of coordinates against an orthonormal basis of `U n`.
  set b := stdOrthonormalBasis 𝕜 (U n)
  have hsum : (fun t ↦ (U n).starProjection (h t)) =
      fun t ↦ ∑ i, ⟪(b i : E), h t⟫_𝕜 • (b i : E) := by
    funext t
    rw [starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hh _).smul_const _

end InnerProduct

section Dual

variable {α 𝕜 E : Type*} {_ : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace (StrongDual 𝕜 E)]

/-- **Pettis' theorem for a separable dual.** If the dual of a normed space `E` is separable, then a
function into it is almost everywhere strongly measurable in the operator norm exactly when each of
its evaluations `t ↦ g t v` is almost everywhere strongly measurable. This applies to separable
Hilbert spaces and, for example, to `c₀`. -/
theorem aestronglyMeasurable_strongDual_iff_forall_apply {g : α → StrongDual 𝕜 E} :
    AEStronglyMeasurable g μ ↔ ∀ v, AEStronglyMeasurable (fun t ↦ g t v) μ := by
  refine ⟨fun hg v ↦ hg.apply_continuousLinearMap v, fun hg ↦ ?_⟩
  have : SeparableSpace E := separableSpace_of_separableSpace_strongDual 𝕜 E
  obtain ⟨v, hv⟩ := exists_dense_seq E
  -- On a measurable set `s` of full measure, the evaluations at a dense sequence are measurable.
  have hae : ∀ᵐ t ∂μ, ∀ n, g t (v n) = (hg (v n)).mk _ t :=
    ae_all_iff.2 fun n ↦ (hg (v n)).ae_eq_mk
  obtain ⟨s, hs, hsm, hsg⟩ := hae.exists_measurable_mem
  refine ⟨s.indicator g, ?_, by filter_upwards [hs] with t ht using (indicator_of_mem ht g).symm⟩
  -- These evaluations separate the points of the dual, so they generate its Borel `σ`-algebra.
  borelize (StrongDual 𝕜 E)
  have hborel : evalMeasurableSpace
      (range fun n ↦ ContinuousLinearMap.apply 𝕜 𝕜 (v n)) = borel (StrongDual 𝕜 E) :=
    evalMeasurableSpace_eq_borel_of_separating fun φ hφ ↦ ContinuousLinearMap.coeFn_injective <|
      φ.continuous.ext_on hv continuous_zero <| by
        rintro _ ⟨n, rfl⟩
        exact hφ _ (mem_range_self n)
  have hm : Measurable[_, evalMeasurableSpace
      (range fun n ↦ ContinuousLinearMap.apply 𝕜 𝕜 (v n))] (s.indicator g) := by
    refine measurable_evalMeasurableSpace_iff.2 ?_
    rintro _ ⟨n, rfl⟩
    convert ((hg (v n)).stronglyMeasurable_mk.measurable.indicator hsm) using 1
    ext t
    by_cases ht : t ∈ s <;> simp [ht, hsg]
  rw [hborel] at hm
  have : SecondCountableTopology (StrongDual 𝕜 E) := UniformSpace.secondCountable_of_separable _
  exact Measurable.stronglyMeasurable hm

end Dual

end TauCeti

namespace MeasureTheory

variable {α 𝕜 E F : Type*} {_ : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace (StrongDual 𝕜 E)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Weakly measurable operator families act on `Lᵖ`.** Let `E` be a normed space with separable
dual, such as a separable Hilbert space, and let `A t : F →L[𝕜] E*` be essentially bounded by `Λ`
and weakly measurable: `t ↦ A t x y` is almost everywhere strongly measurable for all `x, y`. Then
`t ↦ A t (u t)` lies in `Lᵖ(E*)` for every `u ∈ Lᵖ(F)`. -/
theorem MemLp.clm_apply_of_forall_aestronglyMeasurable {p : ℝ≥0∞} {u : α → F}
    {A : α → F →L[𝕜] StrongDual 𝕜 E} {Λ : ℝ} (hu : MemLp u p μ)
    (hA : ∀ x y, AEStronglyMeasurable (fun t ↦ A t x y) μ) (hA_bound : ∀ᵐ t ∂μ, ‖A t‖ ≤ Λ) :
    MemLp (fun t ↦ A t (u t)) p μ := by
  refine hu.of_le_mul (c := Λ) (TauCeti.aestronglyMeasurable_strongDual_iff_forall_apply.2
    fun y ↦ hu.aestronglyMeasurable.apply_of_forall_of_continuousAt (g := fun t x ↦ A t x y)
      (fun x ↦ hA x y)
      (ae_of_all _ fun t ↦ ((ContinuousLinearMap.apply 𝕜 𝕜 y).comp (A t)).continuous.continuousAt))
    ?_
  filter_upwards [hA_bound] with t ht
  exact (A t).le_of_opNorm_le ht (u t)

end MeasureTheory
