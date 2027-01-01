/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
public import TauCeti.Geometry.Manifold.Sobolev.Colocal.WeakDifferential
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv.Norm
import TauCeti.Geometry.Manifold.Measure.MemLpLoc.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Norm.Comparison
import TauCeti.Geometry.Manifold.Sobolev.Map.Norm

/-!
# Homogeneous energy classes of measurable maps between manifolds

Let `M` and `N` be manifolds without boundary, with `N` finite-dimensional, and let `ν` and `ν'` be
compatible continuous tangent norms on `M` and `N` (`TauCeti.IsContinuousTangentNorm`), such as the
norms of continuous Riemannian metrics. A map `u : M → N` that is only measurable is in the *local
homogeneous energy class*, `TauCeti.MemHomogeneousW1pLocM I J p ν ν' u`, when it has a colocal weak
differential `Du` (`TauCeti.HasColocalWeakMFDeriv`) whose norm `x ↦ ‖Du x‖`, the operator norm for
`ν x` and `ν' (u x)`, is locally `Lᵖ` on `M`. For a measure `μ` on `M` it is in the *homogeneous
energy class*, `TauCeti.MemHomogeneousW1pM I J p ν ν' μ u`, when this norm is in `Lᵖ(μ)`. The
definition uses no embedding of `N` and does not ask `u` to be continuous.

The map `u` itself is not required to satisfy any integrability condition: the classes with a
condition on the distance from `u` to a point are in
`TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Inhomogeneous`.

The results on measurability, independence of the differential, comparison of tangent norms and
composition assume that `N` is Hausdorff and second countable; for composition with `g : N → P` the
same is assumed of `P`. Locality assumes in addition that `M` is second countable, and the
comparison with `W^{1,p}_loc(M, N)` that `M` is second countable and `N` is Hausdorff. The
descriptions of the local class by a density measure assume that `M` is Hausdorff. For the global
classes, invariance under changes on null sets, independence of the differential, comparison and
composition also assume that `M` is Lindelöf.

## Main results

* `TauCeti.HasColocalWeakMFDeriv.isChartAEMeasurableMap_mfderivNorm`: `‖Du‖` is measurable.
* `TauCeti.HasColocalWeakMFDeriv.memHomogeneousW1pLocM_iff`,
  `TauCeti.HasColocalWeakMFDeriv.memHomogeneousW1pM_iff`: membership can be tested on any colocal
  weak differential of `u`. `TauCeti.MemHomogeneousW1pLocM.congr_ae` and
  `TauCeti.MemHomogeneousW1pM.congr_ae`: the classes do not see changes of `u` on null sets.
* `TauCeti.memHomogeneousW1pLocM_iff_of_iSup_eq_top`: the local class is a local notion on `M`.
* `TauCeti.IsPositiveDensityMeasure.memHomogeneousW1pLocM_iff`: the local class is given by local
  `Lᵖ` membership for any positive continuous density measure `μ`; so it does not depend on `μ`. On
  a compact manifold it is the global class
  (`TauCeti.IsPositiveDensityMeasure.memHomogeneousW1pLocM_iff_memHomogeneousW1pM`).
* `TauCeti.MemHomogeneousW1pLocM.of_forall_isCompact_le_smul`,
  `TauCeti.MemHomogeneousW1pM.of_le_smul`: comparison of the classes for different tangent norms and
  measures. The local class does not depend on the tangent norms of `M`
  (`TauCeti.memHomogeneousW1pLocM_iff_of_isContinuousTangentNorm`). It may depend on those of `N`,
  since a discontinuous map can send a compact set to a set on which two continuous tangent norms
  are not comparable.
* `TauCeti.isSobolevMap_iff_memHomogeneousW1pLocM`: a continuous map is in the local class exactly
  when it is in `W^{1,p}_loc(M, N)`; so for continuous maps the class does not depend on the tangent
  norms.
* `TauCeti.MemHomogeneousW1pLocM.contMDiff_comp`, `TauCeti.MemHomogeneousW1pM.contMDiff_comp`:
  composition with a `C¹` map `g : N → P` of bounded differential preserves the classes, provided
  that `g ∘ u` is colocally weakly differentiable. This holds for proper `g`, but bounded
  differential alone does not give it.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), Definition 2.1 (the homogeneous
  class, for Riemannian metrics and the Hilbert–Schmidt norm of the differential).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {E H M E' H' N E'' H'' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [MeasurableSpace N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] [MeasurableSpace P]
  {p q : ℝ≥0∞} {u v : M → N} {Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)}
  {ν ν₂ : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' ν₂' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}
  {ν'' : ∀ z : P, Seminorm ℝ (TangentSpace K z)}

/-! ### The classes -/

variable (I J) in
/-- The *local homogeneous energy class* for tangent norms `ν` on `M` and `ν'` on `N`: the map `u`
has a colocal weak differential whose norm is locally `Lᵖ`. The map `u` need not be continuous. The
notion is meant for a finite-dimensional target. -/
def MemHomogeneousW1pLocM (p : ℝ≥0∞) (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x))
    (ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)) (u : M → N) : Prop :=
  ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
    HasColocalWeakMFDeriv I J u Du ∧ MemLpLocM I p (mfderivNorm ν ν' u Du)

variable (I J) in
/-- The *homogeneous energy class* for tangent norms `ν` on `M` and `ν'` on `N` and a measure
`μ` on `M`: the map `u` has a colocal weak differential whose norm is in `Lᵖ(μ)`. The map `u` need
not be continuous. The notion is meant for a finite-dimensional target. -/
def MemHomogeneousW1pM [MeasurableSpace M] (p : ℝ≥0∞) (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x))
    (ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)) (μ : Measure M) (u : M → N) : Prop :=
  ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
    HasColocalWeakMFDeriv I J u Du ∧ MemLp (mfderivNorm ν ν' u Du) p μ

/-- Unfolding characterization of `MemHomogeneousW1pLocM`. -/
theorem memHomogeneousW1pLocM_iff :
    MemHomogeneousW1pLocM I J p ν ν' u ↔
      ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
        HasColocalWeakMFDeriv I J u Du ∧ MemLpLocM I p (mfderivNorm ν ν' u Du) :=
  Iff.rfl

/-- Unfolding characterization of `MemHomogeneousW1pM`. -/
theorem memHomogeneousW1pM_iff [MeasurableSpace M] {μ : Measure M} :
    MemHomogeneousW1pM I J p ν ν' μ u ↔
      ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
        HasColocalWeakMFDeriv I J u Du ∧ MemLp (mfderivNorm ν ν' u Du) p μ :=
  Iff.rfl

/-- A member of the local homogeneous energy class is colocally weakly differentiable. -/
theorem MemHomogeneousW1pLocM.isColocallyWeaklyDifferentiable
    (hu : MemHomogeneousW1pLocM I J p ν ν' u) : IsColocallyWeaklyDifferentiable I J u :=
  hu.choose_spec.1.isColocallyWeaklyDifferentiable

/-- A member of the homogeneous energy class is colocally weakly differentiable. -/
theorem MemHomogeneousW1pM.isColocallyWeaklyDifferentiable [MeasurableSpace M] {μ : Measure M}
    (hu : MemHomogeneousW1pM I J p ν ν' μ u) : IsColocallyWeaklyDifferentiable I J u :=
  hu.choose_spec.1.isColocallyWeaklyDifferentiable

/-- The local homogeneous energy classes decrease in the exponent. -/
theorem MemHomogeneousW1pLocM.mono_exponent [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hu : MemHomogeneousW1pLocM I J p ν ν' u) (hqp : q ≤ p) :
    MemHomogeneousW1pLocM I J q ν ν' u :=
  hu.imp fun _ h ↦ ⟨h.1, h.2.mono_exponent hqp⟩

/-- Constant maps are in the local homogeneous energy class, for every exponent. -/
@[simp]
theorem memHomogeneousW1pLocM_const [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (c : N) :
    MemHomogeneousW1pLocM I J p ν ν' fun _ : M ↦ c := by
  refine ⟨_, hasColocalWeakMFDeriv_const c, ?_⟩
  rw [mfderivNorm_zero]
  exact memLpLocM_zero

/-- Constant maps are in the homogeneous energy class, for every exponent and every measure. -/
@[simp]
theorem memHomogeneousW1pM_const [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [MeasurableSpace M] {μ : Measure M} (c : N) :
    MemHomogeneousW1pM I J p ν ν' μ fun _ : M ↦ c := by
  refine ⟨_, hasColocalWeakMFDeriv_const c, ?_⟩
  rw [mfderivNorm_zero]
  exact MemLp.zero

section Haar

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M]

/-- Changing a map on a null set of `M` keeps it in the local homogeneous energy class. -/
theorem MemHomogeneousW1pLocM.congr_ae (hu : MemHomogeneousW1pLocM I J p ν ν' u)
    (h : u =ᶠ[Manifold.ae I M] v) : MemHomogeneousW1pLocM I J p ν ν' v := by
  obtain ⟨Du, hDu, hL⟩ := hu
  exact ⟨_, hDu.congr_ae h, hL.congr_ae (h.mono fun x hx ↦
    (mfderivNorm_tangentSpaceCast_comp hx).symm)⟩

/-- Changing a map on a null set of `M` keeps it in the homogeneous energy class of a positive
continuous density measure. -/
theorem MemHomogeneousW1pM.congr_ae [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {μ : Measure M} (hμ : IsPositiveDensityMeasure I μ) (hu : MemHomogeneousW1pM I J p ν ν' μ u)
    (h : u =ᶠ[Manifold.ae I M] v) : MemHomogeneousW1pM I J p ν ν' μ v := by
  obtain ⟨Du, hDu, hL⟩ := hu
  refine ⟨_, hDu.congr_ae h, hL.ae_eq ?_⟩
  rw [Filter.EventuallyEq, hμ.ae_eq]
  exact h.mono fun x hx ↦ (mfderivNorm_tangentSpaceCast_comp hx).symm

variable [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N]
  [SecondCountableTopology N]

/-! ### Measurability and independence of the differential -/

omit [(volume : Measure E).IsAddHaarMeasure] [J.Boundaryless] in
/-- **Measurability of the norm of a colocal weak differential.** The norm of a colocal weak
differential, for compatible continuous tangent norms, is chart almost-everywhere measurable, if `N`
is Hausdorff and second countable. -/
theorem HasColocalWeakMFDeriv.isChartAEMeasurableMap_mfderivNorm [OpensMeasurableSpace N]
    (hDu : HasColocalWeakMFDeriv I J u Du) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') : IsChartAEMeasurableMap I (mfderivNorm ν ν' u Du) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have := metrizableSpace_of_t3_secondCountable N
  exact hDu.isChartMeasurableMFDeriv
    |>.isChartAEMeasurableMap_mfderivNorm_of_isChartAEMeasurableMap
      hDu.isColocallyWeaklyDifferentiable.isChartAEMeasurableMap hν hν'

/-- **Independence of the differential.** Membership in the local homogeneous energy class can be
tested on any colocal weak differential, if `N` is Hausdorff and second countable. -/
theorem HasColocalWeakMFDeriv.memHomogeneousW1pLocM_iff (hDu : HasColocalWeakMFDeriv I J u Du) :
    MemHomogeneousW1pLocM I J p ν ν' u ↔ MemLpLocM I p (mfderivNorm ν ν' u Du) := by
  refine ⟨fun ⟨D, hD, hL⟩ ↦ hL.congr_ae ?_, fun h ↦ ⟨Du, hDu, h⟩⟩
  filter_upwards [hD.ae_eq hDu] with x hx
  rw [mfderivNorm_apply, mfderivNorm_apply, hx]

/-- **Independence of the differential.** Membership in the homogeneous energy class of a positive
continuous density measure can be tested on any colocal weak differential, if `M` is Lindelöf and
`N` is Hausdorff and second countable. -/
theorem HasColocalWeakMFDeriv.memHomogeneousW1pM_iff [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] {μ : Measure M} (hμ : IsPositiveDensityMeasure I μ)
    (hDu : HasColocalWeakMFDeriv I J u Du) :
    MemHomogeneousW1pM I J p ν ν' μ u ↔ MemLp (mfderivNorm ν ν' u Du) p μ := by
  refine ⟨fun ⟨D, hD, hL⟩ ↦ hL.ae_eq ?_, fun h ↦ ⟨Du, hDu, h⟩⟩
  rw [Filter.EventuallyEq, hμ.ae_eq]
  filter_upwards [hD.ae_eq hDu] with x hx
  rw [mfderivNorm_apply, mfderivNorm_apply, hx]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N]
  [SecondCountableTopology N]

/-! ### Density measures on the source -/

section Density

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] {μ : Measure M}

omit [IsManifold I 1 M] in
/-- **Independence of the density.** For every positive continuous density measure `μ` on `M`, a map
is in the local homogeneous energy class exactly when it has a colocal weak differential whose norm
is in `Lᵖ(μ)` on every compact set. -/
theorem IsPositiveDensityMeasure.memHomogeneousW1pLocM_iff (hμ : IsPositiveDensityMeasure I μ) :
    MemHomogeneousW1pLocM I J p ν ν' u ↔
      ∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
        HasColocalWeakMFDeriv I J u Du ∧ MemLpLoc p univ (mfderivNorm ν ν' u Du) μ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ hμ.memLpLocM_iff

omit [IsManifold I 1 M] in
/-- For a positive continuous density measure, the homogeneous energy class is contained in the
local one. -/
theorem MemHomogeneousW1pM.memHomogeneousW1pLocM (hu : MemHomogeneousW1pM I J p ν ν' μ u)
    (hμ : IsPositiveDensityMeasure I μ) : MemHomogeneousW1pLocM I J p ν ν' u :=
  hu.imp fun _ h ↦ ⟨h.1, hμ.memLpLocM_iff.2 (h.2.restrict univ).memLpLoc⟩

omit [IsManifold I 1 M] in
/-- On a compact manifold, the local homogeneous energy class is the global one, for every positive
continuous density measure. -/
theorem IsPositiveDensityMeasure.memHomogeneousW1pLocM_iff_memHomogeneousW1pM [CompactSpace M]
    (hμ : IsPositiveDensityMeasure I μ) :
    MemHomogeneousW1pLocM I J p ν ν' u ↔ MemHomogeneousW1pM I J p ν ν' μ u :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ hμ.memLpLocM_iff_memLp

end Density

variable [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J 1 N] [T2Space N]
  [SecondCountableTopology N]

/-! ### Comparison of tangent norms -/

omit [J.Boundaryless] in
/-- **Comparison of the local classes.** Let `u` be in the local homogeneous energy class for `ν`
and `ν'`. If on every compact subset of `M` the target norms satisfy `ν₂' (u x) ≤ b • ν' (u x)`
almost everywhere, for some `b`, then `u` is in the class for `ν₂` and `ν₂'`. No comparison of the
source norms `ν` and `ν₂` is needed. -/
theorem MemHomogeneousW1pLocM.of_forall_isCompact_le_smul [OpensMeasurableSpace N]
    (hu : MemHomogeneousW1pLocM I J p ν ν' u) (hν : IsContinuousTangentNorm I M ν)
    (hν₂ : IsContinuousTangentNorm I M ν₂) (hν' : IsContinuousTangentNorm J N ν')
    (hν₂' : IsContinuousTangentNorm J N ν₂')
    (hb : ∀ A : Set M, IsCompact A → ∃ b : ℝ≥0, ∀ᶠ x in Manifold.ae I M, x ∈ A →
      ν₂' (u x) ≤ b • ν' (u x)) : MemHomogeneousW1pLocM I J p ν₂ ν₂' u := by
  obtain ⟨Du, hDu, hL⟩ := hu
  refine ⟨Du, hDu, hL.of_forall_isCompact_norm_le (fun x ↦ (isChartAEMeasurableMap_iff.1
    (hDu.isChartAEMeasurableMap_mfderivNorm hν₂ hν₂') x).aestronglyMeasurable) fun A hA ↦ ?_⟩
  obtain ⟨a, ha⟩ := hν.exists_forall_le_smul_of_isCompact hν₂ hA
  obtain ⟨b, hb⟩ := hb A hA
  refine ⟨a * b, hb.mono fun x hx hxA ↦ ?_⟩
  rw [Real.norm_of_nonneg (mfderivNorm_nonneg x), Real.norm_of_nonneg (mfderivNorm_nonneg x)]
  exact mfderivNorm_le_mul_mfderivNorm hν hν' (ha x hxA) (hx hxA)

omit [J.Boundaryless] in
/-- **Independence of the source norms.** The local homogeneous energy class does not depend on the
compatible continuous tangent norms of the source. -/
theorem memHomogeneousW1pLocM_iff_of_isContinuousTangentNorm [OpensMeasurableSpace N]
    (hν : IsContinuousTangentNorm I M ν) (hν₂ : IsContinuousTangentNorm I M ν₂)
    (hν' : IsContinuousTangentNorm J N ν') :
    MemHomogeneousW1pLocM I J p ν ν' u ↔ MemHomogeneousW1pLocM I J p ν₂ ν' u := by
  have h1 (A : Set M) (_ : IsCompact A) : ∃ b : ℝ≥0, ∀ᶠ x in Manifold.ae I M, x ∈ A →
      ν' (u x) ≤ b • ν' (u x) := ⟨1, .of_forall fun x _ ↦ by rw [one_smul]⟩
  exact ⟨fun h ↦ h.of_forall_isCompact_le_smul hν hν₂ hν' hν' h1,
    fun h ↦ h.of_forall_isCompact_le_smul hν₂ hν hν' hν' h1⟩

omit [J.Boundaryless] in
/-- **Comparison of the global classes.** Let `u` be in the homogeneous energy class for `ν`, `ν'`
and `μ`, and let `μ₂` be a positive continuous density measure with `μ₂ ≤ C • μ`. If almost
everywhere `ν x ≤ a • ν₂ x` and `ν₂' (u x) ≤ b • ν' (u x)`, then `u` is in the class for `ν₂`, `ν₂'`
and `μ₂`. The corresponding bounds for the `Lᵖ` norms are
`TauCeti.eLpNorm_mfderivNorm_le_of_le_smul` and
`TauCeti.rpow_div_mul_eLpNorm_mfderivNorm_le_of_smul_le`. -/
theorem MemHomogeneousW1pM.of_le_smul [OpensMeasurableSpace N] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] {μ μ₂ : Measure M} {a b : ℝ≥0} {C : ℝ≥0∞}
    (hu : MemHomogeneousW1pM I J p ν ν' μ u) (hν : IsContinuousTangentNorm I M ν)
    (hν₂ : IsContinuousTangentNorm I M ν₂) (hν' : IsContinuousTangentNorm J N ν')
    (hν₂' : IsContinuousTangentNorm J N ν₂') (hμ₂ : IsPositiveDensityMeasure I μ₂) (hC : C ≠ ∞)
    (hμ : μ₂ ≤ C • μ) (ha : ∀ᵐ x ∂μ₂, ν x ≤ a • ν₂ x)
    (hb : ∀ᵐ x ∂μ₂, ν₂' (u x) ≤ b • ν' (u x)) : MemHomogeneousW1pM I J p ν₂ ν₂' μ₂ u :=
  hu.imp fun _ h ↦ ⟨h.1, memLp_mfderivNorm_of_le_smul hν hν' hC hμ ha hb
    (hμ₂.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
      (h.1.isChartAEMeasurableMap_mfderivNorm hν₂ hν₂')) h.2⟩

/-! ### Composition with maps of bounded differential -/

section Comp

variable [FiniteDimensional ℝ E''] [K.Boundaryless] [IsManifold K 1 P]
  [T2Space P] [SecondCountableTopology P] [OpensMeasurableSpace P] [I.Boundaryless]

/-- **Composition, local classes.** Let `g : N → P` be a `C¹` map whose differential is bounded for
the norms `ν'` and `ν''`, along `u` and on every compact subset of `M`. If `u` is in the local
homogeneous energy class and `g ∘ u` is colocally weakly differentiable, then `g ∘ u` is in the
local homogeneous energy class. The last hypothesis cannot be omitted; it holds for proper `g`
(`TauCeti.IsColocallyWeaklyDifferentiable.contMDiff_comp_of_isProperMap`). -/
theorem MemHomogeneousW1pLocM.contMDiff_comp (hu : MemHomogeneousW1pLocM I J p ν ν' u)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν')
    (hν'' : IsContinuousTangentNorm K P ν'') {g : N → P} (hg : ContMDiff J K 1 g)
    (hgu : IsColocallyWeaklyDifferentiable I K (g ∘ u))
    (hb : ∀ A : Set M, IsCompact A → ∃ c : ℝ≥0, ∀ᶠ x in Manifold.ae I M, x ∈ A →
      ∀ w, ν'' (g (u x)) (mfderiv J K g (u x) w) ≤ c * ν' (u x) w) :
    MemHomogeneousW1pLocM I K p ν ν'' (g ∘ u) := by
  obtain ⟨Du, hDu, hL⟩ := hu
  have hD := hDu.contMDiff_comp hg hgu
  refine ⟨_, hD, hL.of_forall_isCompact_norm_le (fun x ↦ (isChartAEMeasurableMap_iff.1
    (hD.isChartAEMeasurableMap_mfderivNorm hν hν'') x).aestronglyMeasurable) fun A hA ↦ ?_⟩
  obtain ⟨c, hc⟩ := hb A hA
  refine ⟨c, hc.mono fun x hx hxA ↦ ?_⟩
  rw [Real.norm_of_nonneg (mfderivNorm_nonneg x), Real.norm_of_nonneg (mfderivNorm_nonneg x)]
  exact mfderivNorm_comp_le_mul hν hν' (hx hxA)

/-- **Composition, global classes.** Let `g : N → P` be a `C¹` map whose differential is bounded by
`c` for the norms `ν'` and `ν''`, almost everywhere along `u`. If `u` is in the homogeneous energy
class of a positive continuous density measure and `g ∘ u` is colocally weakly differentiable, then
`g ∘ u` is in the homogeneous energy class. The last hypothesis cannot be omitted; it holds for
proper `g` (`TauCeti.IsColocallyWeaklyDifferentiable.contMDiff_comp_of_isProperMap`). -/
theorem MemHomogeneousW1pM.contMDiff_comp [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {μ : Measure M} (hu : MemHomogeneousW1pM I J p ν ν' μ u) (hμ : IsPositiveDensityMeasure I μ)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν')
    (hν'' : IsContinuousTangentNorm K P ν'') {g : N → P} (hg : ContMDiff J K 1 g)
    (hgu : IsColocallyWeaklyDifferentiable I K (g ∘ u)) {c : ℝ≥0}
    (hc : ∀ᵐ x ∂μ, ∀ w, ν'' (g (u x)) (mfderiv J K g (u x) w) ≤ c * ν' (u x) w) :
    MemHomogeneousW1pM I K p ν ν'' μ (g ∘ u) := by
  obtain ⟨Du, hDu, hL⟩ := hu
  have hD := hDu.contMDiff_comp hg hgu
  refine ⟨_, hD, hL.of_le_mul (c := c) (hμ.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
    (hD.isChartAEMeasurableMap_mfderivNorm hν hν'')) (hc.mono fun x hx ↦ ?_)⟩
  rw [Real.norm_of_nonneg (mfderivNorm_nonneg x), Real.norm_of_nonneg (mfderivNorm_nonneg x)]
  exact mfderivNorm_comp_le_mul hν hν' hx

end Comp

/-! ### Open subsets of the source -/

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J 1 N] [T2Space N] [SecondCountableTopology N] in
/-- A member of the local homogeneous energy class of `M` restricts to a member of that of an open
subset `U`, for the restriction of the tangent norms to `U`. -/
theorem MemHomogeneousW1pLocM.comp_subtypeVal (hu : MemHomogeneousW1pLocM I J p ν ν' u)
    (U : Opens M) :
    MemHomogeneousW1pLocM I J p
      (fun x : U ↦ (ν x).comp (mfderiv I I ((↑) : U → M) x).toLinearMap) ν'
      (u ∘ ((↑) : U → M)) := by
  obtain ⟨Du, hDu, hL⟩ := hu
  refine ⟨_, hDu.comp_subtypeVal U, ?_⟩
  rw [funext (mfderivNorm_comp_subtype_val (ν := ν) (ν' := ν') (Df := Du) U)]
  exact hL.comp_subtypeVal U

variable [I.Boundaryless] [OpensMeasurableSpace N] [SecondCountableTopology M]

/-- **Locality.** On a second countable manifold covered by open sets `U i`, a map is in the local
homogeneous energy class exactly when each of its restrictions is, for the restrictions of the
tangent norms. -/
theorem memHomogeneousW1pLocM_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    MemHomogeneousW1pLocM I J p ν ν' u ↔ ∀ i, MemHomogeneousW1pLocM I J p
      (fun x : U i ↦ (ν x).comp (mfderiv I I ((↑) : U i → M) x).toLinearMap) ν'
      (u ∘ ((↑) : U i → M)) := by
  refine ⟨fun hu i ↦ hu.comp_subtypeVal (U i), fun h ↦ ?_⟩
  obtain ⟨Du, hDu⟩ := ((isColocallyWeaklyDifferentiable_iff_of_iSup_eq_top hU).2 fun i ↦
    (h i).isColocallyWeaklyDifferentiable).exists_hasColocalWeakMFDeriv
  refine ⟨Du, hDu, (memLpLocM_iff_of_iSup_eq_top hU).2 fun i ↦ ?_⟩
  have hi := (hDu.comp_subtypeVal (U i)).memHomogeneousW1pLocM_iff.1 (h i)
  rwa [funext (mfderivNorm_comp_subtype_val (ν := ν) (ν' := ν') (Df := Du) (U i))] at hi

/-! ### Continuous maps -/

omit [SecondCountableTopology N] [OpensMeasurableSpace N] in
/-- **Continuous maps.** On a second countable manifold, a continuous map is in `W^{1,p}_loc(M, N)`
exactly when it is in the local homogeneous energy class, for any compatible continuous tangent
norms. By `TauCeti.hasColocalWeakMFDeriv_iff_hasWeakMFDerivMap` the differentials are the same. -/
theorem isSobolevMap_iff_memHomogeneousW1pLocM [BorelSpace N] (hu : Continuous u)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    IsSobolevMap I J p u ↔ MemHomogeneousW1pLocM I J p ν ν' u := by
  rw [isSobolevMap_iff_exists_memLpLocM_mfderivNorm hν hν', and_iff_right hu]
  exact exists_congr fun _ ↦ and_congr_left' (hasColocalWeakMFDeriv_iff_hasWeakMFDerivMap hu).symm

end Haar

end TauCeti
