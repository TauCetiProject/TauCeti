/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
public import TauCeti.Geometry.Manifold.Density.TopForm
public import TauCeti.Geometry.Manifold.Orientation.TopForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Oriented integration of a top form against its measure

A top form `φ` on a manifold `M` of dimension `k` can be integrated in two ways: as an oriented
integral `∫_M φ` against an orientation `o` (`TauCeti.integralTopForm`), and through its measure
`|φ|` (`TauCeti.RoughForm.measure`), which uses no orientation. This file proves that the two agree
when `φ` is nonnegative for `o`, that is, when the density `φ.toDensity o` of `φ` is nonnegative:
for a continuous such form and a continuous compactly supported function `f`,

`∫_M f φ = ∫ f d|φ|`

(`TauCeti.RoughForm.integralTopForm_fun_smul_eq_integral_measure`). On a compact manifold the
integral of `φ` is the total mass of `|φ|`
(`TauCeti.RoughForm.integralTopForm_eq_measureReal_univ`). A continuous nowhere-vanishing top form
is nonnegative for the orientation it determines (`TauCeti.Manifold.Orientation.ofTopForm`), whose
density is `|φ|` (`TauCeti.RoughForm.toDensity_ofTopForm_apply`), so its oriented integrals are
integrals against its measure
(`TauCeti.RoughForm.integralTopForm_ofTopForm_fun_smul_eq_integral_measure`). This turns identities
proved for oriented integrals of forms, such as Stokes' theorem or the dependence of `∫_M φ` on the
de Rham class of `φ` only, into statements about the measure `|φ|`, for instance about the
Liouville measure of a symplectic form.

The proof passes through the orientation-free integral of densities: `∫_M f φ` is the integral of
the density `f · φ.toDensity o` (`TauCeti.integralTopForm_eq_integralDensity`). Over the disjointed
pieces of a finite chart cover of the support of `f`, both that density integral and `∫ f d|φ|`
are coordinate integrals of `f` weighted by a coefficient of `φ`
(`TauCeti.integralDensity_eq_sum_disjointed_chart_integrals`,
`TauCeti.RoughForm.setIntegral_measure_of_subset`), and the two coefficients agree because a
nonnegative density of a top form is the absolute value of the form
(`TauCeti.RoughForm.toDensity_apply_eq_abs`). This holds in every dimension, including dimension
`0`, and on manifolds with boundary or corners.

## Main results

* `TauCeti.RoughForm.integralTopForm_fun_smul_eq_integral_measure`: `∫_M f φ = ∫ f d|φ|` for a
  continuous top form `φ` nonnegative for the orientation.
* `TauCeti.RoughForm.integralTopForm_eq_measureReal_univ`: on a compact manifold `∫_M φ` is the
  total mass of `|φ|`.
* `TauCeti.RoughForm.toDensity_ofTopForm_apply`: the density of a nowhere-vanishing top form for
  the orientation it determines is its absolute value.
* `TauCeti.RoughForm.integralTopForm_ofTopForm_fun_smul_eq_integral_measure`,
  `TauCeti.RoughForm.integralTopForm_ofTopForm_eq_measureReal_univ`: the same identities for the
  orientation determined by a nowhere-vanishing top form.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (integration of top forms and of densities).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped Manifold

namespace TauCeti

namespace RoughForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

/-- **The density of a top form for the orientation it determines** is the absolute value of the
form. -/
@[simp]
theorem toDensity_ofTopForm_apply (hk : finrank ℝ E = k) {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 0 φ) (h0 : ∀ x, φ x ≠ 0) (x : M) (v : Fin k → TangentSpace I x) :
    φ.toDensity (Manifold.Orientation.ofTopForm hk φ hφ h0) x v = |φ x v| := by
  have := (Manifold.Orientation.ofTopForm hk φ hφ h0).fact_finrank_tangentSpace x
  set b : Basis (Fin k) ℝ (TangentSpace I x) := finBasisOfFinrankEq ℝ E hk
  refine φ.toDensity_apply_eq_abs (b := b) ?_ v
  have hb := Manifold.Orientation.orientation_eq_ite_orientationAt_ofTopForm hk hφ h0 b
  split_ifs at hb with h
  · exact (φ.toDensity_apply_of_orientation_eq hb).symm ▸ h.le
  · exact (φ.toDensity_apply_of_orientation_eq_neg hb).symm ▸ neg_nonneg.2 (not_lt.1 h)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [hk : Fact (finrank ℝ E = k)]

/-- **Oriented integration against a nonnegative top form is integration against its measure.**
Let `φ` be a continuous top form whose density for the orientation `o` is nonnegative, so that `φ`
is nonnegative on positively oriented bases and nonpositive on the others. For a continuous
compactly supported function `f`, the oriented integral of the top form `f φ` is the integral of
`f` against the measure `|φ|`: `∫_M f φ = ∫ f d|φ|`. -/
theorem integralTopForm_fun_smul_eq_integral_measure (o : Manifold.Orientation I M (Fin k))
    {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (hpos : ∀ x (v : Fin k → TangentSpace I x), 0 ≤ φ.toDensity o x v) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    integralTopForm o (fun x ↦ f x • φ x) = ∫ x, f x ∂φ.measure := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : IsLocallyFiniteMeasure φ.measure := isLocallyFiniteMeasure_measure hφ
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b := finBasisOfFinrankEq ℝ E hk.out
  have hd : IntegrableDensity (fun x ↦ f x • φ.toDensity o x) := by
    rw [← RoughForm.toDensity_fun_smul, integrableDensity_toDensity_iff]
    exact (hφ.fun_smul_of_continuous hf).integrableTopForm
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)) b
  rw [integralTopForm_eq_integralDensity, RoughForm.toDensity_fun_smul]
  -- Compute both integrals on the disjointed pieces of a chart cover of the support of `f`.
  obtain ⟨n, α, u, _, hu, hcover⟩ := exists_finite_precompact_chart_cover (I := I) hc
  have hpiece (i : Fin n) : disjointed u i ⊆ (extChartAt I (α i)).source :=
    (disjointed_subset u i).trans (hu i).2.1
  have hmeas (i : Fin n) : MeasurableSet (disjointed u i) := by
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hu j).1.measurableSet)
  have hsupp : {x | f x • φ.toDensity o x ≠ 0} ⊆ ⋃ i, u i := fun x hx ↦
    hcover (subset_tsupport _ fun h ↦ hx (by simp [h]))
  rw [integralDensity_eq_sum_disjointed_chart_integrals hd b α u
      (fun i ↦ (hu i).1.isChartMeasurable) (fun i ↦ (hu i).2.1) hsupp,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i, disjointed u i) fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (by rw [iUnion_disjointed]; exact hcover h),
    integral_iUnion_fintype hmeas (disjoint_disjointed u)
      fun i ↦ (hf.integrable_of_hasCompactSupport hc).integrableOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_measure_of_subset hφ (hmeas i) (hpiece i)]
  refine setIntegral_congr_fun ((hmeas i).image_extChartAt (α i) (hpiece i)) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [RoughDensity.inChartAt_fun_smul,
    RoughDensity.inChartAt_of_mem_target _ b _ ((extChartAt I (α i)).map_source (hpiece i hx)),
    φ.toDensity_apply_eq_abs (hpos _ (finBasisOfFinrankEq ℝ E hk.out))]
  simp only [RoughForm.inChartAt_apply, smul_eq_mul, mul_comm]
  rfl

/-- **The integral of a nonnegative top form is its total mass.** On a compact manifold, the
oriented integral of a continuous top form whose density for the orientation is nonnegative is the
total mass of its measure: `∫_M φ = |φ|(M)`. -/
theorem integralTopForm_eq_measureReal_univ [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (hpos : ∀ x (v : Fin k → TangentSpace I x), 0 ≤ φ.toDensity o x v) :
    integralTopForm o φ = φ.measure.real univ := by
  simpa only [one_smul, integral_const, smul_eq_mul, mul_one] using
    integralTopForm_fun_smul_eq_integral_measure o hφ hpos (f := fun _ ↦ (1 : ℝ))
      continuous_const (HasCompactSupport.of_compactSpace _)

/-- For the orientation determined by a continuous nowhere-vanishing top form `φ`, the oriented
integral of `f φ`, for a continuous compactly supported function `f`, is the integral of `f`
against the measure `|φ|`. -/
theorem integralTopForm_ofTopForm_fun_smul_eq_integral_measure {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 0 φ) (h0 : ∀ x, φ x ≠ 0) {f : M → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    integralTopForm (Manifold.Orientation.ofTopForm hk.out φ hφ h0) (fun x ↦ f x • φ x) =
      ∫ x, f x ∂φ.measure :=
  integralTopForm_fun_smul_eq_integral_measure _ hφ
    (fun x v ↦ (toDensity_ofTopForm_apply hk.out hφ h0 x v).symm ▸ abs_nonneg _) hf hc

/-- On a compact manifold, the integral of a continuous nowhere-vanishing top form for the
orientation it determines is the total mass of its measure. -/
theorem integralTopForm_ofTopForm_eq_measureReal_univ [CompactSpace M] {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 0 φ) (h0 : ∀ x, φ x ≠ 0) :
    integralTopForm (Manifold.Orientation.ofTopForm hk.out φ hφ h0) φ = φ.measure.real univ :=
  integralTopForm_eq_measureReal_univ _ hφ
    fun x v ↦ (toDensity_ofTopForm_apply hk.out hφ h0 x v).symm ▸ abs_nonneg _

end RoughForm

end TauCeti
