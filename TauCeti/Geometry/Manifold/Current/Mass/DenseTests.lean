/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.TestForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.Current.ChartPullback
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# A countable family of test forms with dense values at every point

On a second countable manifold without boundary there are countably many test `k`-forms whose values
at each point `x` are dense in the space of alternating `k`-forms on `T_x M`. They are cutoffs of
the forms with constant coefficients in countably many charts. The family is given as the range of
an additive map from the countable group `ℕ →₀ ℚ`, so it is closed under addition and under
multiplication by rational numbers.

A statement about all points and all covectors, tested almost everywhere on this family, holds off
a single null set. This is how a measurable field of functionals on the spaces of alternating forms
is assembled from scalar densities in `TauCeti.Current.polarDensity`.

## Main results

* `TauCeti.TestForm.exists_addMonoidHom_forall_denseRange`: the countable family.
-/

public section

open Bundle Function Set TopologicalSpace Topology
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
  · obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
    -- The value at `y` of the form with coefficients `a` is the image of `a` under a
    -- surjective continuous linear map.
    let D : TangentSpace I y →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x) y
    let P : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
      χ (extChartAt I x y) • ContinuousAlternatingMap.compContinuousLinearMapCLM D
    have hPa (a : E [⋀^Fin k]→L[ℝ] ℝ) :
        P a = χ (extChartAt I x y) • a.compContinuousLinearMap D := by
      simp only [P, smul_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    have hP (a : E [⋀^Fin k]→L[ℝ] ℝ) : formEquiv (chartExtendCLM x (φ a)) y = P a := by
      have hD : formEquiv (chartExtendCLM x (φ a)) y =
          (φ a (extChartAt I x y)).compContinuousLinearMap D :=
        formEquiv_chartExtendCLM_apply_of_mem x _ hy
      rw [hD, hφ, hPa, ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
        ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_smul]
    have hsurj : Surjective P := fun η ↦ by
      let b : E [⋀^Fin k]→L[ℝ] ℝ := η.compContinuousLinearMap
        (L.symm : TangentSpace 𝓘(ℝ, E) (extChartAt I x y) →L[ℝ] _)
      refine ⟨(χ (extChartAt I x y))⁻¹ • b, (P.map_smul _ b).trans ?_⟩
      have hb : P b = χ (extChartAt I x y) • η := by
        rw [hPa]
        congr 1
        ext v
        simp only [b, D, ← hL]
        exact congrArg η (funext fun i ↦ L.symm_apply_apply (v i))
      rw [hb, inv_smul_smul₀ hyχ]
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

end TauCeti.TestForm
