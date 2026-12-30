/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DirichletEnergy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import TauCeti.Geometry.Manifold.Riemannian.MapEnergy.Density
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# The energy of a map between Riemannian manifolds

Let `u : M → N` be a map between Riemannian manifolds, with energy density `e(u) = ½ |du|²`
(`TauCeti.Manifold.energyDensity`). Its **energy** on a set `K ⊆ M` is

`E(u; K) = ∫_K e(u) dV ∈ [0, ∞]`,

the integral being taken for the Riemannian volume of `M`. The energy of `u` is `E(u; M)`, and
harmonic maps are its critical points. As a function of `K` it is the measure with density `e(u)`.
It is finite on compact sets when `u` is `C¹`, and it is invariant under isometries of the source
and of the target.

The factor `½` is included. So for a real function `φ` the energy is half of
`TauCeti.Manifold.dirichletEnergyOn`, when the squared length of the gradient is integrable.

## Main definitions

* `TauCeti.Manifold.energyOn`: the energy `E(u; K)`, with values in `[0, ∞]`.

## Main results

* `TauCeti.Manifold.withDensity_energyDensity_apply`: `K ↦ E(u; K)` is the measure with
  density `e(u)`.
* `IsCompact.energyOn_lt_top`, `ContMDiff.energyOn_lt_top_of_isCompact`: a `C¹` map has finite
  energy on compact sets.
* `TauCeti.RiemannianIsometry.energyOn_comp_left`, `TauCeti.RiemannianIsometry.energyOn_comp_right`:
  invariance under isometries of the target and of the source.
* `TauCeti.Manifold.energyOn_eq_mapDirichletEnergyOn`: on a Euclidean source, the energy is
  `TauCeti.mapDirichletEnergyOn`.
* `TauCeti.Manifold.toReal_energyOn_eq_dirichletEnergyOn_div_two`: the energy of a real function
  is half its Dirichlet energy.
* `TauCeti.Manifold.toReal_energyOn_Ioc_eq_energy`: the energy of a curve is
  `TauCeti.Manifold.energy`.
* `TauCeti.Manifold.energyOn_id`: the identity of an `m`-dimensional manifold has energy
  `(m / 2) Vol(K)` on `K`.

## References

* J. Eells, J. H. Sampson, *Harmonic mappings of Riemannian manifolds*, Amer. J. Math. 86 (1964),
  109–160, Chapter I.
* M. Karpukhin, D. Stern, *Existence of harmonic maps and eigenvalue optimization in higher
  dimensions*, Invent. Math. 236 (2024), §2.
-/

public section

open Bundle MeasureTheory Set
open scoped ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable (I J) in
/-- The **energy** `E(u; K) = ∫_K e(u) dV ∈ [0, ∞]` of a map `u : M → N` between Riemannian
manifolds on a set `K`, where `e(u) = ½ |du|²` and `dV` is the Riemannian volume of `M`. The energy
of `u` is `energyOn I J u univ`. -/
def energyOn (u : M → N) (K : Set M) : ℝ≥0∞ :=
  ∫⁻ x in K, ENNReal.ofReal (energyDensity I J u x) ∂riemannianVolume I M

variable {u v : M → N} {K L : Set M}

/-- The energy is the integral of the energy density. -/
theorem energyOn_def (u : M → N) (K : Set M) :
    energyOn I J u K =
      ∫⁻ x in K, ENNReal.ofReal (energyDensity I J u x) ∂riemannianVolume I M :=
  (rfl)

/-- The energy of `u`, as a function of the set, is the measure with density `e(u)` with respect to
the Riemannian volume. -/
theorem withDensity_energyDensity_apply (u : M → N) (K : Set M) :
    (riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (energyDensity I J u x)) K =
      energyOn I J u K := by
  -- A Lindelöf manifold is second countable, so its volume, being locally finite, is `σ`-finite.
  have : SecondCountableTopology H := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H M
  exact withDensity_apply' _ K

/-- When the energy density is almost everywhere strongly measurable on `K`, the energy as a real
number is its Bochner integral. -/
theorem toReal_energyOn_eq_integral
    (h : AEStronglyMeasurable (energyDensity I J u) ((riemannianVolume I M).restrict K)) :
    (energyOn I J u K).toReal = ∫ x in K, energyDensity I J u x ∂riemannianVolume I M := by
  rw [energyOn_def, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x ↦ energyDensity_nonneg u x) h]

/-- The energy is monotone in the set. -/
@[gcongr]
theorem energyOn_mono (h : K ⊆ L) : energyOn I J u K ≤ energyOn I J u L :=
  lintegral_mono_set h

/-- The energy on the empty set vanishes. -/
@[simp]
theorem energyOn_empty (u : M → N) : energyOn I J u ∅ = 0 :=
  setLIntegral_empty _

/-- The energy adds over disjoint sets, the second of which is measurable. -/
theorem energyOn_union (u : M → N) (hL : MeasurableSet L) (h : Disjoint K L) :
    energyOn I J u (K ∪ L) = energyOn I J u K + energyOn I J u L :=
  lintegral_union hL h

/-- A constant map has zero energy. -/
@[simp]
theorem energyOn_const (y : N) (K : Set M) : energyOn I J (fun _ : M ↦ y) K = 0 := by
  simp [energyOn_def]

/-- Maps which agree near almost every point of `K` have the same energy on `K`. -/
theorem energyOn_congr_ae (h : ∀ᵐ x ∂(riemannianVolume I M).restrict K, u =ᶠ[𝓝 x] v) :
    energyOn I J u K = energyOn I J v K :=
  lintegral_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx.energyDensity_eq)

/-- If the differential of `u` preserves the lengths of tangent vectors at every point of a
measurable set `K`, the energy of `u` on `K` is `(m / 2) Vol(K)`, with `m` the dimension of the
source. -/
theorem energyOn_eq_mul_riemannianVolume (hK : MeasurableSet K)
    (h : ∀ x ∈ K, ∀ w, ‖mfderiv I J u x w‖ = ‖w‖) :
    energyOn I J u K = ENNReal.ofReal (Module.finrank ℝ E / 2) * riemannianVolume I M K := by
  rw [energyOn_def, setLIntegral_congr_fun hK fun x hx ↦
    congrArg ENNReal.ofReal (energyDensity_eq_finrank_div_two (h x hx)), setLIntegral_const]

/-- The energy of the identity map of an `m`-dimensional Riemannian manifold on a set `K` is
`(m / 2) Vol(K)`. -/
@[simp]
theorem energyOn_id (K : Set M) :
    energyOn I I (id : M → M) K =
      ENNReal.ofReal (Module.finrank ℝ E / 2) * riemannianVolume I M K := by
  simp only [energyOn_def, energyDensity_id, setLIntegral_const]

/-- The energy of a real function is half its Dirichlet energy
`TauCeti.Manifold.dirichletEnergyOn`, which omits the factor `½`, when the squared length of the
gradient is almost everywhere strongly measurable on `K`. -/
theorem toReal_energyOn_eq_dirichletEnergyOn_div_two {φ : M → ℝ}
    (h : AEStronglyMeasurable (fun x ↦ ‖mgradient I φ x‖ ^ 2)
      ((riemannianVolume I M).restrict K)) :
    (energyOn I 𝓘(ℝ) φ K).toReal = dirichletEnergyOn I φ K / 2 := by
  have he : energyDensity I 𝓘(ℝ) φ = fun x ↦ ‖mgradient I φ x‖ ^ 2 / 2 :=
    funext (energyDensity_eq_norm_sq_mgradient_div_two φ)
  rw [toReal_energyOn_eq_integral (he ▸ (h.aemeasurable.div_const 2).aestronglyMeasurable), he,
    integral_div, dirichletEnergyOn_def]

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

attribute [local instance] instIsContinuousRiemannianBundleInnerProductSpace

/-- On a Euclidean source, the energy is `TauCeti.mapDirichletEnergyOn`. -/
theorem energyOn_eq_mapDirichletEnergyOn (u : F → N) (K : Set F) :
    energyOn 𝓘(ℝ, F) J u K = mapDirichletEnergyOn J u K := by
  rw [energyOn_def, riemannianVolume_eq_volume, mapDirichletEnergyOn_eq_lintegral]
  simp only [energyDensity_eq_mapDirichletEnergyDensity]

/-- The energy of a curve on the interval `(a, b]`, as a map from the real line, is its energy
`TauCeti.Manifold.energy` between the parameters `a` and `b`, when its squared speed is almost
everywhere strongly measurable on `(a, b]`. -/
theorem toReal_energyOn_Ioc_eq_energy {γ : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (h : AEStronglyMeasurable (fun t ↦ ‖curveVelocity J γ t‖ ^ 2) (volume.restrict (Ioc a b))) :
    (energyOn 𝓘(ℝ, ℝ) J γ (Ioc a b)).toReal = energy J γ a b := by
  have he : energyDensity 𝓘(ℝ, ℝ) J γ = fun t ↦ ‖curveVelocity J γ t‖ ^ 2 / 2 :=
    funext (energyDensity_eq_norm_sq_curveVelocity_div_two γ)
  rw [toReal_energyOn_eq_integral, riemannianVolume_eq_volume, he, integral_div, energy_def,
    intervalIntegral.integral_of_le hab]
  rw [riemannianVolume_eq_volume, he]
  exact (h.aemeasurable.div_const 2).aestronglyMeasurable

end Euclidean

end TauCeti.Manifold

section Finite

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace J y)]
  {u : M → N} {K : Set M}

/-- A map which is `C¹` at every point of a compact set `K` has finite energy on `K`. -/
theorem IsCompact.energyOn_lt_top (hK : IsCompact K) (hu : ∀ x ∈ K, ContMDiffAt I J 1 u x) :
    energyOn I J u K < ∞ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    fun x hx ↦ (hu x hx).continuousAt_energyDensity.continuousWithinAt
  refine setLIntegral_lt_top_of_le_nnreal hK.measure_lt_top.ne ⟨C.toNNReal, fun x hx ↦ ?_⟩
  exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hx))

/-- A `C¹` map has finite energy on every compact set. -/
theorem ContMDiff.energyOn_lt_top_of_isCompact (hu : ContMDiff I J 1 u) (hK : IsCompact K) :
    energyOn I J u K < ∞ :=
  hK.energyOn_lt_top fun x _ ↦ hu x

end Finite

namespace TauCeti

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]

/-- **Invariance of the energy under isometries of the target**: `E(φ ∘ u; S) = E(u; S)`. -/
@[simp]
theorem RiemannianIsometry.energyOn_comp_left (φ : RiemannianIsometry J K N P) (u : M → N)
    (S : Set M) : energyOn I K (φ ∘ u) S = energyOn I J u S := by
  simp only [energyOn_def, energyDensity_comp_left]

/-- **Invariance of the energy under isometries of the source**: `E(u ∘ ψ; ψ⁻¹(S)) = E(u; S)`. -/
@[simp]
theorem RiemannianIsometry.energyOn_comp_right [FiniteDimensional ℝ E'] [IsManifold J 1 N]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    [IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace J y)]
    (ψ : RiemannianIsometry I J M N) (u : N → P) (S : Set N) :
    energyOn I K (u ∘ ψ) (ψ ⁻¹' S) = energyOn J K u S := by
  have hemb : MeasurableEmbedding ψ := by
    simpa using ψ.toDiffeomorph.toHomeomorph.measurableEmbedding
  simp only [energyOn_def, energyDensity_comp_right]
  exact ψ.measurePreserving_riemannianVolume.setLIntegral_comp_preimage_emb hemb
    (fun y ↦ ENNReal.ofReal (energyDensity J K u y)) S

end TauCeti

end
