/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Geometry.Manifold.Current.TestForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Geometry.Manifold.Current.Chart.Pullback
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# A countable family of test forms with dense values at every point

On a second countable manifold without boundary there are countably many test `k`-forms whose values
at each point `x` are dense in the space of alternating `k`-forms on `T_x M`. They are the finite
rational linear combinations of cutoffs of forms with constant coefficients in countably many
charts. The family is given as the range of an additive map from the countable group `ℕ →₀ ℚ`, so it
is closed under addition and under multiplication by rational numbers.

Consider a condition on a point and an alternating `k`-form at that point. If it holds almost
everywhere for the values of each test form, then off a single null set it holds, at each point, for
a countable family of alternating `k`-forms which is dense there. This is how a field of functionals
on the spaces of alternating forms is assembled from scalar densities in
`TauCeti.Current.polarDensity`.

## Main results

* `TauCeti.TestForm.exists_addMonoidHom_forall_denseRange`: the countable family.
* `TauCeti.TestForm.ae_exists_denseRange`: a condition which holds almost everywhere for each test
  form holds, off a single null set, for a dense set of alternating `k`-forms at each point.
-/

public section

open Bundle Function MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions Manifold

namespace TauCeti.TestForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ}

/-- Near a point, countably many test forms take dense sets of values. -/
private theorem exists_nhds_countable_forall_dense (x : M) :
    ∃ U ∈ 𝓝 x, ∃ S : Set (TestForm I M k), S.Countable ∧
      ∀ y ∈ U, Dense ((fun s : TestForm I M k ↦ formEquiv s y) '' S) := by
  have := FiniteDimensional.proper ℝ (E [⋀^Fin k]→L[ℝ] ℝ)
  obtain ⟨χ, hχs, hχc, hχ, -, hχx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (extChartAt_target_mem_nhds (I := I) x)
  let φ (a : E [⋀^Fin k]→L[ℝ] ℝ) : 𝓓(extChartTargetOpens I x, E [⋀^Fin k]→L[ℝ] ℝ) :=
    ⟨fun z ↦ χ z • a, hχ.smul contDiff_const, hχc.smul_right,
      (tsupport_smul_subset_left χ fun _ ↦ a).trans
        (hχs.trans_eq (coe_extChartTargetOpens x).symm)⟩
  have hφ (a : E [⋀^Fin k]→L[ℝ] ℝ) (z : E) : φ a z = χ z • a := by
    simp only [φ, TestFunction.coe_mk]
  refine ⟨(extChartAt I x).source ∩ {y | χ (extChartAt I x y) ≠ 0}, ?_,
    range fun n ↦ chartExtendCLM x (φ (denseSeq _ n)), countable_range _, fun y ⟨hy, hyχ⟩ ↦ ?_⟩
  · refine Filter.inter_mem (extChartAt_source_mem_nhds x) ?_
    exact (hχ.continuous.continuousAt.comp (continuousAt_extChartAt x)).eventually_ne
      (hχx.trans_ne one_ne_zero)
  · obtain ⟨L, hL⟩ : ∃ L : TangentSpace I y ≃L[ℝ] E, (L : TangentSpace I y →L[ℝ] E) =
        mfderiv I 𝓘(ℝ, E) (extChartAt I x) y := isInvertible_mfderiv_extChartAt hy
    -- The value at `y` of the form with coefficients `a` is a nonzero multiple of the image of `a`
    -- under the linear equivalence `e` given by pullback along the derivative `L` of the chart.
    let e : (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
      L.symm.continuousAlternatingMapCongrLeft
    let P : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
      χ (extChartAt I x y) • (e : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)
    have hP (a : E [⋀^Fin k]→L[ℝ] ℝ) : formEquiv (chartExtendCLM x (φ a)) y = P a := by
      have he (b : E [⋀^Fin k]→L[ℝ] ℝ) :
          e b = b.compContinuousLinearMap (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) := by
        simp only [e, ContinuousLinearEquiv.continuousAlternatingMapCongrLeft_apply,
          ContinuousLinearEquiv.symm_symm, hL]
      have hD : formEquiv (chartExtendCLM x (φ a)) y = e (φ a (extChartAt I x y)) :=
        (formEquiv_chartExtendCLM_apply_of_mem x _ hy).trans (he _).symm
      rw [hD, hφ, map_smul, smul_apply, ContinuousLinearEquiv.coe_coe]
    have hsurj : Surjective P := fun η ↦ by
      obtain ⟨b, hb⟩ := e.surjective ((χ (extChartAt I x y))⁻¹ • η)
      refine ⟨b, ?_⟩
      rw [smul_apply, ContinuousLinearEquiv.coe_coe, hb, smul_inv_smul₀ hyχ]
    rw [← range_comp]
    refine (hsurj.denseRange.comp (denseRange_denseSeq _) P.continuous).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n, hP _⟩

/-- **A countable family of test forms with dense values at every point.** On a second countable
manifold without boundary there is an additive map `Φ` from the countable group `ℕ →₀ ℚ` to the
test `k`-forms such that, for every point `x`, the values `Φ c x` are dense in the space of
alternating `k`-forms on the tangent space at `x`. -/
theorem exists_addMonoidHom_forall_denseRange [SecondCountableTopology M] :
    ∃ Φ : (ℕ →₀ ℚ) →+ TestForm I M k, ∀ x : M, DenseRange fun c ↦ formEquiv (Φ c) x := by
  choose U hU S hS hdense using exists_nhds_countable_forall_dense (I := I) (M := M) (k := k)
  obtain ⟨t, ht, htU⟩ := TopologicalSpace.countable_cover_nhds hU
  -- The union of the local families, together with zero so that it is not empty.
  obtain ⟨w, hw⟩ := ((ht.biUnion fun x _ ↦ hS x).insert 0).exists_eq_range (insert_nonempty _ _)
  let Φ : (ℕ →₀ ℚ) →+ TestForm I M k := Finsupp.liftAddHom fun n ↦
    ((LinearMap.toSpanSingleton ℝ (TestForm I M k) (w n)).toAddMonoidHom.comp
      (algebraMap ℚ ℝ).toAddMonoidHom)
  have hΦ (n : ℕ) : Φ (Finsupp.single n 1) = w n := by simp [Φ]
  refine ⟨Φ, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ t, x ∈ U y := by simpa using htU.ge (mem_univ x)
  refine (hdense y x hxy).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨n, rfl⟩ : s ∈ range w := hw ▸ mem_insert_of_mem _ (mem_biUnion hy hs)
  exact ⟨Finsupp.single n 1, congrArg (fun s : TestForm I M k ↦ formEquiv s x) (hΦ n)⟩

/-- A property of a point and an alternating form which holds almost everywhere for each test form
holds, at almost every point, for all members of a countable family of forms which is dense in the
space of alternating `k`-forms there. -/
theorem ae_exists_denseRange [SecondCountableTopology M] [MeasurableSpace M] {ν : Measure M}
    {p : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) → Prop}
    (h : ∀ s : TestForm I M k, ∀ᵐ x ∂ν, p x (formEquiv s x)) :
    ∀ᵐ x ∂ν, ∃ e : (ℕ →₀ ℚ) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, DenseRange e ∧ ∀ c, p x (e c) := by
  obtain ⟨Φ, hΦ⟩ := exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  filter_upwards [ae_all_iff.2 fun c ↦ h (Φ c)] with x hx
  exact ⟨_, hΦ x, hx⟩

end TauCeti.TestForm
