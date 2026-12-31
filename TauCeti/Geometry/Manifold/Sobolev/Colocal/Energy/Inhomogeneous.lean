/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Homogeneous
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
import TauCeti.Geometry.Manifold.Measure.MemLpLoc.Opens

/-!
# Inhomogeneous energy classes of measurable maps between manifolds

Let `M` and `N` be manifolds without boundary with compatible continuous tangent norms `ν` and `ν'`,
where `N` is finite-dimensional and has a distance compatible with its topology, and let `y₀` be a
point of `N`. The inhomogeneous energy classes ask of a map `u : M → N`, in addition to the
condition on the norm of its colocal weak differential that defines the homogeneous classes of
`TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Homogeneous`, that the distance
`x ↦ dist (u x) y₀` be `Lᵖ`:

* `TauCeti.MemInhomogeneousW1pLocM I J p ν ν' y₀ u`: both are locally `Lᵖ` on `M`.
* `TauCeti.MemInhomogeneousW1pM I J p ν ν' y₀ μ u`: both are in `Lᵖ(μ)`, for a measure `μ` on `M`.

The distance is part of the data. It need not be related to the tangent norms `ν'`: on a connected
Riemannian manifold the geodesic distance is one choice.

The results on comparison of tangent norms and composition assume that `N` is Hausdorff and second
countable; for composition with `g : N → P` the same is assumed of `P`. Locality assumes in addition
that `M` is second countable, and the comparison with `W^{1,p}_loc(M, N)` that `M` is second
countable and `N` is Hausdorff. The descriptions of the local class by a density measure assume that
`M` is Hausdorff. For the global classes, invariance under changes on null sets, change of
basepoint, comparison and composition also assume that `M` is Lindelöf.

## Main results

* `TauCeti.memInhomogeneousW1pLocM_iff_of_basepoint`: the local class does not depend on the
  basepoint. The global class does not when `μ` is finite
  (`TauCeti.IsPositiveDensityMeasure.memInhomogeneousW1pM_iff_of_basepoint`) or `p = ∞`
  (`TauCeti.IsPositiveDensityMeasure.memInhomogeneousW1pM_top_iff_of_basepoint`). For finite `p` and
  infinite `μ` it can: a constant map with value `y₁` is in the class with basepoint `y₁`, and it is
  not in the class with basepoint `y₀` if `dist y₁ y₀ ≠ 0`
  (`TauCeti.memInhomogeneousW1pM_const_iff`).
* `TauCeti.IsPositiveDensityMeasure.memInhomogeneousW1pLocM_iff`: the local class is given by local
  `Lᵖ` membership for any positive continuous density measure `μ`; so it does not depend on `μ`.
* `TauCeti.MemInhomogeneousW1pLocM.of_forall_isCompact_le_smul`,
  `TauCeti.MemInhomogeneousW1pM.of_le_smul`: comparison of the classes for different tangent norms
  and measures. The local class does not depend on the tangent norms of `M`
  (`TauCeti.memInhomogeneousW1pLocM_iff_of_isContinuousTangentNorm`).
* `TauCeti.memInhomogeneousW1pLocM_iff_of_iSup_eq_top`: the local class is a local notion on `M`.
* `TauCeti.isSobolevMap_iff_memInhomogeneousW1pLocM`: a continuous map is in the local class exactly
  when it is in `W^{1,p}_loc(M, N)`.
* `TauCeti.MemInhomogeneousW1pLocM.contMDiff_comp`, `TauCeti.MemInhomogeneousW1pM.contMDiff_comp`:
  composition with a `C¹` map `g : N → P` of bounded differential and at most linear distance
  growth, `dist (g y) z₀ ≤ A + B * dist y y₀` along `u`, preserves the classes, provided that
  `g ∘ u` is colocally weakly differentiable. For the local class the bounds are only needed on
  compact subsets of `M`. For the global class the constant `A` must also be in `Lᵖ(μ)`, as when
  `μ` is finite, `p = ∞` or `A = 0`.

For functions with values in a finite-dimensional normed space, the local class is
`W^{1,p}_loc(M; F)`: see `TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Function`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {E H M E' H' N E'' H'' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [PseudoMetricSpace N] [ChartedSpace H' N] [MeasurableSpace N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [PseudoMetricSpace P] [ChartedSpace H'' P] [MeasurableSpace P]
  {p q : ℝ≥0∞} {u v : M → N} {ν ν₂ : ∀ x : M, Seminorm ℝ (TangentSpace I x)}
  {ν' ν₂' : ∀ y : N, Seminorm ℝ (TangentSpace J y)} {ν'' : ∀ z : P, Seminorm ℝ (TangentSpace K z)}
  {y₀ : N} {z₀ : P}

/-! ### The classes -/

variable (I J) in
/-- The *local inhomogeneous energy class* for tangent norms `ν` on `M` and `ν'` on `N` and a
basepoint `y₀ : N`: the map `u` is in the local homogeneous energy class and its distance to `y₀` is
locally `Lᵖ`. -/
def MemInhomogeneousW1pLocM (p : ℝ≥0∞) (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x))
    (ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)) (y₀ : N) (u : M → N) : Prop :=
  MemHomogeneousW1pLocM I J p ν ν' u ∧ MemLpLocM I p fun x ↦ dist (u x) y₀

variable (I J) in
/-- The *inhomogeneous energy class* for tangent norms `ν` on `M` and `ν'` on `N`, a basepoint
`y₀ : N` and a measure `μ` on `M`: the map `u` is in the homogeneous energy class and its distance
to `y₀` is in `Lᵖ(μ)`. -/
def MemInhomogeneousW1pM [MeasurableSpace M] (p : ℝ≥0∞)
    (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)) (ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y))
    (y₀ : N) (μ : Measure M) (u : M → N) : Prop :=
  MemHomogeneousW1pM I J p ν ν' μ u ∧ MemLp (fun x ↦ dist (u x) y₀) p μ

/-- Unfolding characterization of `MemInhomogeneousW1pLocM`. -/
theorem memInhomogeneousW1pLocM_iff :
    MemInhomogeneousW1pLocM I J p ν ν' y₀ u ↔
      MemHomogeneousW1pLocM I J p ν ν' u ∧ MemLpLocM I p fun x ↦ dist (u x) y₀ :=
  Iff.rfl

/-- Unfolding characterization of `MemInhomogeneousW1pM`. -/
theorem memInhomogeneousW1pM_iff [MeasurableSpace M] {μ : Measure M} :
    MemInhomogeneousW1pM I J p ν ν' y₀ μ u ↔
      MemHomogeneousW1pM I J p ν ν' μ u ∧ MemLp (fun x ↦ dist (u x) y₀) p μ :=
  Iff.rfl

/-- The local inhomogeneous energy class is contained in the homogeneous one. -/
theorem MemInhomogeneousW1pLocM.memHomogeneousW1pLocM
    (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u) : MemHomogeneousW1pLocM I J p ν ν' u := hu.1

/-- The inhomogeneous energy class is contained in the homogeneous one. -/
theorem MemInhomogeneousW1pM.memHomogeneousW1pM [MeasurableSpace M] {μ : Measure M}
    (hu : MemInhomogeneousW1pM I J p ν ν' y₀ μ u) : MemHomogeneousW1pM I J p ν ν' μ u := hu.1

/-- The distance to the basepoint of a member of the local inhomogeneous class is locally
`Lᵖ`. -/
theorem MemInhomogeneousW1pLocM.memLpLocM_dist (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u) :
    MemLpLocM I p fun x ↦ dist (u x) y₀ := hu.2

/-- The distance to the basepoint of a member of the inhomogeneous class is in `Lᵖ(μ)`. -/
theorem MemInhomogeneousW1pM.memLp_dist [MeasurableSpace M] {μ : Measure M}
    (hu : MemInhomogeneousW1pM I J p ν ν' y₀ μ u) : MemLp (fun x ↦ dist (u x) y₀) p μ := hu.2

/-- The local inhomogeneous energy classes decrease in the exponent. -/
theorem MemInhomogeneousW1pLocM.mono_exponent [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u) (hqp : q ≤ p) :
    MemInhomogeneousW1pLocM I J q ν ν' y₀ u :=
  ⟨hu.1.mono_exponent hqp, hu.2.mono_exponent hqp⟩

section Haar

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Constant maps are in the local inhomogeneous energy class, for every exponent and every
basepoint. -/
@[simp]
theorem memInhomogeneousW1pLocM_const (c : N) :
    MemInhomogeneousW1pLocM I J p ν ν' y₀ fun _ : M ↦ c :=
  ⟨memHomogeneousW1pLocM_const c, memLpLocM_const _⟩

/-- A constant map with value `c` is in the inhomogeneous energy class for the basepoint `y₀`
exactly when the constant function `dist c y₀` is in `Lᵖ(μ)`. So for `p ≠ ∞` and an infinite
measure `μ`, it is in the class only if `dist c y₀ = 0`. -/
@[simp]
theorem memInhomogeneousW1pM_const_iff [MeasurableSpace M] {μ : Measure M} {c : N} :
    MemInhomogeneousW1pM I J p ν ν' y₀ μ (fun _ : M ↦ c) ↔
      MemLp (fun _ : M ↦ dist c y₀) p μ :=
  and_iff_right (memHomogeneousW1pM_const c)

variable [IsManifold I 1 M]

/-- Changing a map on a null set of `M` keeps it in the local inhomogeneous energy class. -/
theorem MemInhomogeneousW1pLocM.congr_ae (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u)
    (h : u =ᶠ[Manifold.ae I M] v) : MemInhomogeneousW1pLocM I J p ν ν' y₀ v :=
  ⟨hu.1.congr_ae h, hu.2.congr_ae (h.fun_comp fun y ↦ dist y y₀)⟩

/-- Changing a map on a null set of `M` keeps it in the inhomogeneous energy class of a positive
continuous density measure. -/
theorem MemInhomogeneousW1pM.congr_ae [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {μ : Measure M} (hμ : IsPositiveDensityMeasure I μ)
    (hu : MemInhomogeneousW1pM I J p ν ν' y₀ μ u) (h : u =ᶠ[Manifold.ae I M] v) :
    MemInhomogeneousW1pM I J p ν ν' y₀ μ v :=
  ⟨hu.1.congr_ae hμ h, hu.2.ae_eq ((hμ.ae_eq ▸ h :).fun_comp fun y ↦ dist y y₀)⟩

/-! ### Change of basepoint -/

/-- The local inhomogeneous energy class for one basepoint is contained in that for any other. -/
theorem MemInhomogeneousW1pLocM.of_basepoint [OpensMeasurableSpace N]
    (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u) (y₁ : N) :
    MemInhomogeneousW1pLocM I J p ν ν' y₁ u :=
  ⟨hu.1, hu.1.isColocallyWeaklyDifferentiable.isChartAEMeasurableMap
    |>.memLpLocM_dist_of_forall_isCompact_le hu.2 fun _ _ ↦
      ⟨dist y₀ y₁, 1, .of_forall fun x _ ↦ by
        rw [one_mul, add_comm]
        exact dist_triangle _ _ _⟩⟩

/-- **Independence of the basepoint, local class.** The local inhomogeneous energy class does not
depend on the basepoint. -/
theorem memInhomogeneousW1pLocM_iff_of_basepoint [OpensMeasurableSpace N] (y₀ y₁ : N) :
    MemInhomogeneousW1pLocM I J p ν ν' y₀ u ↔ MemInhomogeneousW1pLocM I J p ν ν' y₁ u :=
  ⟨fun hu ↦ hu.of_basepoint y₁, fun hu ↦ hu.of_basepoint y₀⟩

section Global

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {μ : Measure M}

/-- A member of the inhomogeneous energy class for the basepoint `y₀` is in the class for `y₁`,
provided that the constant function `dist y₀ y₁` is in `Lᵖ(μ)`. -/
theorem MemInhomogeneousW1pM.of_basepoint [OpensMeasurableSpace N]
    (hu : MemInhomogeneousW1pM I J p ν ν' y₀ μ u) (hμ : IsPositiveDensityMeasure I μ) {y₁ : N}
    (hy : MemLp (fun _ : M ↦ dist y₀ y₁) p μ) : MemInhomogeneousW1pM I J p ν ν' y₁ μ u :=
  ⟨hu.1, hu.1.isColocallyWeaklyDifferentiable.isChartAEMeasurableMap.memLp_dist_of_le (B := 1) hμ
    hu.2 hy (.of_forall fun x ↦ by
      rw [one_mul, add_comm]
      exact dist_triangle _ _ _)⟩

/-- **Independence of the basepoint, finite measure.** For a finite positive continuous density
measure, the inhomogeneous energy class does not depend on the basepoint. -/
theorem IsPositiveDensityMeasure.memInhomogeneousW1pM_iff_of_basepoint [OpensMeasurableSpace N]
    [IsFiniteMeasure μ] (hμ : IsPositiveDensityMeasure I μ) (y₀ y₁ : N) :
    MemInhomogeneousW1pM I J p ν ν' y₀ μ u ↔ MemInhomogeneousW1pM I J p ν ν' y₁ μ u :=
  ⟨fun hu ↦ hu.of_basepoint hμ (memLp_const _), fun hu ↦ hu.of_basepoint hμ (memLp_const _)⟩

/-- **Independence of the basepoint, `p = ∞`.** For `p = ∞`, the inhomogeneous energy class does not
depend on the basepoint. -/
theorem IsPositiveDensityMeasure.memInhomogeneousW1pM_top_iff_of_basepoint
    [OpensMeasurableSpace N] (hμ : IsPositiveDensityMeasure I μ) (y₀ y₁ : N) :
    MemInhomogeneousW1pM I J ∞ ν ν' y₀ μ u ↔ MemInhomogeneousW1pM I J ∞ ν ν' y₁ μ u :=
  ⟨fun hu ↦ hu.of_basepoint hμ (memLp_top_const _), fun hu ↦ hu.of_basepoint hμ (memLp_top_const _)⟩

end Global

/-! ### Density measures on the source -/

section Density

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] {μ : Measure M}

omit [IsManifold I 1 M] in
/-- **Independence of the density.** For every positive continuous density measure `μ` on `M`, a map
is in the local inhomogeneous energy class exactly when it has a colocal weak differential whose
norm is in `Lᵖ(μ)` on every compact set, and its distance to the basepoint is too. -/
theorem IsPositiveDensityMeasure.memInhomogeneousW1pLocM_iff (hμ : IsPositiveDensityMeasure I μ) :
    MemInhomogeneousW1pLocM I J p ν ν' y₀ u ↔
      (∃ Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x),
        HasColocalWeakMFDeriv I J u Du ∧ MemLpLoc p univ (mfderivNorm ν ν' u Du) μ) ∧
      MemLpLoc p univ (fun x ↦ dist (u x) y₀) μ :=
  and_congr hμ.memHomogeneousW1pLocM_iff hμ.memLpLocM_iff

omit [IsManifold I 1 M] in
/-- For a positive continuous density measure, the inhomogeneous energy class is contained in the
local one. -/
theorem MemInhomogeneousW1pM.memInhomogeneousW1pLocM (hu : MemInhomogeneousW1pM I J p ν ν' y₀ μ u)
    (hμ : IsPositiveDensityMeasure I μ) : MemInhomogeneousW1pLocM I J p ν ν' y₀ u :=
  ⟨hu.1.memHomogeneousW1pLocM hμ, hμ.memLpLocM_iff.2 (hu.2.restrict univ).memLpLoc⟩

omit [IsManifold I 1 M] in
/-- On a compact manifold, the local inhomogeneous energy class is the global one, for every
positive continuous density measure. -/
theorem IsPositiveDensityMeasure.memInhomogeneousW1pLocM_iff_memInhomogeneousW1pM [CompactSpace M]
    (hμ : IsPositiveDensityMeasure I μ) :
    MemInhomogeneousW1pLocM I J p ν ν' y₀ u ↔ MemInhomogeneousW1pM I J p ν ν' y₀ μ u :=
  and_congr hμ.memHomogeneousW1pLocM_iff_memHomogeneousW1pM hμ.memLpLocM_iff_memLp

end Density

/-! ### Comparison of tangent norms, locality and continuous maps -/

variable [FiniteDimensional ℝ E'] [IsManifold J 1 N] [T2Space N]

section Comparison

variable [SecondCountableTopology N] [OpensMeasurableSpace N]

/-- **Comparison of the local classes.** Let `u` be in the local inhomogeneous energy class for `ν`
and `ν'`. If on every compact subset of `M` the target norms satisfy `ν₂' (u x) ≤ b • ν' (u x)`
almost everywhere, for some `b`, then `u` is in the class for `ν₂` and `ν₂'`. No comparison of the
source norms `ν` and `ν₂` is needed. -/
theorem MemInhomogeneousW1pLocM.of_forall_isCompact_le_smul
    (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u) (hν : IsContinuousTangentNorm I M ν)
    (hν₂ : IsContinuousTangentNorm I M ν₂) (hν' : IsContinuousTangentNorm J N ν')
    (hν₂' : IsContinuousTangentNorm J N ν₂')
    (hb : ∀ A : Set M, IsCompact A → ∃ b : ℝ≥0, ∀ᶠ x in Manifold.ae I M, x ∈ A →
      ν₂' (u x) ≤ b • ν' (u x)) : MemInhomogeneousW1pLocM I J p ν₂ ν₂' y₀ u :=
  ⟨hu.1.of_forall_isCompact_le_smul hν hν₂ hν' hν₂' hb, hu.2⟩

/-- **Independence of the source norms.** The local inhomogeneous energy class does not depend on
the compatible continuous tangent norms of the source. -/
theorem memInhomogeneousW1pLocM_iff_of_isContinuousTangentNorm
    (hν : IsContinuousTangentNorm I M ν) (hν₂ : IsContinuousTangentNorm I M ν₂)
    (hν' : IsContinuousTangentNorm J N ν') :
    MemInhomogeneousW1pLocM I J p ν ν' y₀ u ↔ MemInhomogeneousW1pLocM I J p ν₂ ν' y₀ u :=
  and_congr_left' (memHomogeneousW1pLocM_iff_of_isContinuousTangentNorm hν hν₂ hν')

/-- **Comparison of the global classes.** Let `u` be in the inhomogeneous energy class for `ν`, `ν'`
and `μ`, and let `μ₂` be a positive continuous density measure with `μ₂ ≤ C • μ`. If almost
everywhere `ν x ≤ a • ν₂ x` and `ν₂' (u x) ≤ b • ν' (u x)`, then `u` is in the class for `ν₂`, `ν₂'`
and `μ₂`. -/
theorem MemInhomogeneousW1pM.of_le_smul [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {μ μ₂ : Measure M} {a b : ℝ≥0} {C : ℝ≥0∞} (hu : MemInhomogeneousW1pM I J p ν ν' y₀ μ u)
    (hν : IsContinuousTangentNorm I M ν) (hν₂ : IsContinuousTangentNorm I M ν₂)
    (hν' : IsContinuousTangentNorm J N ν') (hν₂' : IsContinuousTangentNorm J N ν₂')
    (hμ₂ : IsPositiveDensityMeasure I μ₂) (hC : C ≠ ∞) (hμ : μ₂ ≤ C • μ)
    (ha : ∀ᵐ x ∂μ₂, ν x ≤ a • ν₂ x) (hb : ∀ᵐ x ∂μ₂, ν₂' (u x) ≤ b • ν' (u x)) :
    MemInhomogeneousW1pM I J p ν₂ ν₂' y₀ μ₂ u :=
  ⟨hu.1.of_le_smul hν hν₂ hν' hν₂' hμ₂ hC hμ ha hb, hu.2.of_measure_le_smul hC hμ⟩

end Comparison

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ E']
  [IsManifold J 1 N] [T2Space N] in
/-- A member of the local inhomogeneous energy class of `M` restricts to a member of that of an open
subset `U`, for the restriction of the tangent norms to `U`. -/
theorem MemInhomogeneousW1pLocM.comp_subtypeVal (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u)
    (U : Opens M) :
    MemInhomogeneousW1pLocM I J p
      (fun x : U ↦ (ν x).comp (mfderiv I I ((↑) : U → M) x).toLinearMap) ν' y₀
      (u ∘ ((↑) : U → M)) :=
  ⟨hu.1.comp_subtypeVal U, hu.2.comp_subtypeVal U⟩

variable [I.Boundaryless] [J.Boundaryless] [SecondCountableTopology M]

/-- **Locality.** On a second countable manifold covered by open sets `U i`, a map is in the local
inhomogeneous energy class exactly when each of its restrictions is, for the restrictions of the
tangent norms. -/
theorem memInhomogeneousW1pLocM_iff_of_iSup_eq_top [SecondCountableTopology N]
    [OpensMeasurableSpace N] {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    MemInhomogeneousW1pLocM I J p ν ν' y₀ u ↔ ∀ i, MemInhomogeneousW1pLocM I J p
      (fun x : U i ↦ (ν x).comp (mfderiv I I ((↑) : U i → M) x).toLinearMap) ν' y₀
      (u ∘ ((↑) : U i → M)) :=
  (and_congr (memHomogeneousW1pLocM_iff_of_iSup_eq_top hU)
    (memLpLocM_iff_of_iSup_eq_top hU)).trans forall_and.symm

/-- **Continuous maps.** On a second countable manifold, a continuous map is in `W^{1,p}_loc(M, N)`
exactly when it is in the local inhomogeneous energy class, for any compatible continuous tangent
norms and any basepoint. -/
theorem isSobolevMap_iff_memInhomogeneousW1pLocM [BorelSpace N] (hu : Continuous u)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') (y₀ : N) :
    IsSobolevMap I J p u ↔ MemInhomogeneousW1pLocM I J p ν ν' y₀ u :=
  (isSobolevMap_iff_memHomogeneousW1pLocM hu hν hν').trans
    (and_iff_left (hu.dist continuous_const).memLpLocM).symm

omit [SecondCountableTopology M]

/-! ### Composition with maps of bounded differential -/

section Comp

variable [SecondCountableTopology N] [FiniteDimensional ℝ E''] [K.Boundaryless] [IsManifold K 1 P]
  [T2Space P] [SecondCountableTopology P] [OpensMeasurableSpace P]

/-- **Composition, local classes.** Let `g : N → P` be a `C¹` map whose differential is bounded for
the norms `ν'` and `ν''`, along `u` and on every compact subset of `M`. Let also
`dist (g y) z₀ ≤ A + B * dist y y₀` along `u` on every compact subset of `M`, for constants `A` and
`B` that may depend on the subset. If `u` is in the local inhomogeneous energy class and `g ∘ u` is
colocally weakly differentiable, then `g ∘ u` is in the local inhomogeneous energy class. -/
theorem MemInhomogeneousW1pLocM.contMDiff_comp (hu : MemInhomogeneousW1pLocM I J p ν ν' y₀ u)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν')
    (hν'' : IsContinuousTangentNorm K P ν'') {g : N → P} (hg : ContMDiff J K 1 g)
    (hgu : IsColocallyWeaklyDifferentiable I K (g ∘ u))
    (hb : ∀ A : Set M, IsCompact A → ∃ c : ℝ≥0, ∀ᶠ x in Manifold.ae I M, x ∈ A →
      ∀ w, ν'' (g (u x)) (mfderiv J K g (u x) w) ≤ c * ν' (u x) w)
    (hd : ∀ S : Set M, IsCompact S → ∃ A B : ℝ, ∀ᶠ x in Manifold.ae I M, x ∈ S →
      dist (g (u x)) z₀ ≤ A + B * dist (u x) y₀) :
    MemInhomogeneousW1pLocM I K p ν ν'' z₀ (g ∘ u) :=
  ⟨hu.1.contMDiff_comp hν hν' hν'' hg hgu hb,
    hgu.isChartAEMeasurableMap.memLpLocM_dist_of_forall_isCompact_le hu.2 hd⟩

/-- **Composition, global classes.** Let `g : N → P` be a `C¹` map whose differential is bounded by
`c` for the norms `ν'` and `ν''`, with `dist (g y) z₀ ≤ A + B * dist y y₀`, almost everywhere along
`u`, where the constant function `A` is in `Lᵖ(μ)`; this holds if `μ` is finite, as on a compact
manifold, if `p = ∞`, or if `A = 0`. If `u` is in the inhomogeneous energy class of a positive
continuous density measure and `g ∘ u` is colocally weakly differentiable, then `g ∘ u` is in the
inhomogeneous energy class. -/
theorem MemInhomogeneousW1pM.contMDiff_comp [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {μ : Measure M} (hu : MemInhomogeneousW1pM I J p ν ν' y₀ μ u)
    (hμ : IsPositiveDensityMeasure I μ) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') (hν'' : IsContinuousTangentNorm K P ν'') {g : N → P}
    (hg : ContMDiff J K 1 g) (hgu : IsColocallyWeaklyDifferentiable I K (g ∘ u)) {c : ℝ≥0}
    (hc : ∀ᵐ x ∂μ, ∀ w, ν'' (g (u x)) (mfderiv J K g (u x) w) ≤ c * ν' (u x) w) {A B : ℝ}
    (hA : MemLp (fun _ : M ↦ A) p μ) (hd : ∀ᵐ x ∂μ, dist (g (u x)) z₀ ≤ A + B * dist (u x) y₀) :
    MemInhomogeneousW1pM I K p ν ν'' z₀ μ (g ∘ u) :=
  ⟨hu.1.contMDiff_comp hμ hν hν' hν'' hg hgu hc,
    hgu.isChartAEMeasurableMap.memLp_dist_of_le hμ hu.2 hA hd⟩

end Comp

end Haar

end TauCeti
