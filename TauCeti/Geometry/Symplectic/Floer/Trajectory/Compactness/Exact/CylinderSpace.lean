/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Convergence
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The space of Floer cylinders in a compact subset of an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, which need not be compact, and let
`Q ⊆ M` be compact, such as a sublevel set of the radial coordinate on the completion of a Liouville
domain. Let `H` be a smooth time-dependent Hamiltonian and `J_t` a smooth family of almost complex
structures tamed by `ω`. This file studies the space of all Floer cylinders with values in `Q`
(`TauCeti.SmoothTwoForm.floerCylinderSpace`), with the compact-open topology.

* It is metrizable (`TauCeti.SmoothTwoForm.metrizableSpace_floerCylinderSpace`): a smooth map from
  `M` to a Euclidean space that is injective on `Q` embeds it in a space of maps to a normed space.
* It is compact (`isCompact_floerCylinderSpace_of_mextDeriv_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`). Indeed, it is sequentially compact by compactness
  without bubbling, for which exactness of `ω` replaces a bound on the energies.
* Convergence in it is convergence in `C¹` on compact subsets of the cylinder
  (`tendstoLocallyUniformlyOn_fderiv_of_tendsto_floerCylinderSpace`, in the same namespace), so
  the action of the loop at any height `s` depends continuously on the cylinder
  (`continuousOn_exactLoopAction_floerCylinderSpace` and, for the loop at `s = 0` on the subspace,
  `continuous_exactLoopAction_floerCylinderSpace`, in the same namespace).
* The translates of a cylinder converge to the stationary cylinder over the limit of its loops
  along `s → ±∞` (`exists_tendsto_translationFlow_floerCylinderSpace`, in the same namespace).

The ends of the cylinders do not enter, and the energy may escape along them: the space contains the
cylinders with values in `Q` between any two one-periodic orbits, and also the limits of their
translates, which may run between other orbits. That the cylinders between two orbits have values
in `Q` is a separate input, such as the maximum principle on the completion of a Liouville domain.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Floer cylinders in the completion of a Liouville domain).
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The topology of the space of Floer cylinders with values in a compact set `Q` is that of
locally uniform convergence after a continuous map `f`, into a Hausdorff space, that is injective
on `Q`. -/
private theorem isInducing_postcomp_floerCylinderSpace {F : Type*} [TopologicalSpace F]
    [T2Space F] (hQ : IsCompact Q) {f : M → F} (hf : Continuous f) (hf_inj : InjOn f Q) :
    IsInducing fun u : floerCylinderSpace ω H J Q ↦ (⟨f, hf⟩ : C(M, F)).comp u.val :=
  ContinuousMap.isInducing_postcomp_of_injOn hQ (e := ⟨f, hf⟩) hf_inj
    fun _ hu ↦ (mem_floerCylinderSpace.1 hu).2

omit [I.Boundaryless] in
/-- **The space of Floer cylinders with values in a compact set is metrizable**, for the
compact-open topology, also when `M` is not. -/
theorem metrizableSpace_floerCylinderSpace (hQ : IsCompact Q) :
    MetrizableSpace (floerCylinderSpace ω H J Q) := by
  obtain ⟨n, f, hf, hf_inj, -⟩ := hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  exact (isInducing_postcomp_floerCylinderSpace hQ hf.continuous hf_inj).isEmbedding.metrizableSpace

namespace IsNondegenerate

variable (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
  (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
    (univ ×ˢ (extChartAt I β).target))
  (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))

include hω hα hQ hH hJ hJt

/-- Every sequence of Floer cylinders with values in `Q` has a subsequence converging to one of
them, in the compact-open topology and in `C¹` on compact subsets of the cylinder. -/
private theorem exists_subseq_tendsto_floerCylinderSpace (u : ℕ → floerCylinderSpace ω H J Q) :
    ∃ (φ : ℕ → ℕ) (v : floerCylinderSpace ω H J Q), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      ∀ x ∈ Q, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ (u (φ n)).val))
        (fderiv ℝ (extChartAt I x ∘ v.val)) atTop (v.val ⁻¹' (extChartAt I x).source) := by
  -- Convergence of Floer cylinders is measured after a smooth Euclidean map injective on `Q`.
  obtain ⟨n, f, hf, hf_inj, -⟩ := hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  have hcyl (β : M) := hω
    |>.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := ⊤)
      hH hJ β
  have hu (n : ℕ) := mem_floerCylinderSpace.1 (u n).property
  obtain ⟨φ, v, hφ, hv, hvQ, hvper, hconv, -, hd, hvfl, -⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_subseq_of_mextDeriv_eq hα hQ (Ks := fun _ _ ↦ 0)
      (Kt := fun w ↦ H w.2) (J := fun w ↦ J w.2) contMDiff_const
      ((Floer.contMDiff_uncurry_comp_snd hH).of_le (by simp))
      (fun β ↦ (hcyl β).1.of_le (by simp)) (fun z ↦ hJt z.2)
      (fun z ↦ Floer.exists_smoothAlmostComplexStructure_apply_eq hJ z.2)
      (hf.of_le (m := 1) (by simp)) hf_inj
      (fun n ↦ (hu n).1.contMDiff hω hH hJ) (fun n ↦ (hu n).1.apply_add_one)
      (fun n ↦ (hu n).2) fun n ↦ (hu n).1.isComplexLinearMap
  refine ⟨φ, ⟨⟨v, hv.continuous⟩, mem_floerCylinderSpace.2 ⟨⟨hv, hvper, hvfl⟩, hvQ⟩⟩, hφ, ?_, hd⟩
  rw [(isInducing_postcomp_floerCylinderSpace hQ hf.continuous hf_inj).tendsto_nhds_iff]
  exact ContinuousMap.tendsto_of_tendstoLocallyUniformly hconv

/-- **The space of Floer cylinders with values in a compact set is compact**, for the compact-open
topology, when `ω = dα` is exact. No bound on the energies is assumed. -/
theorem isCompact_floerCylinderSpace_of_mextDeriv_eq : IsCompact (floerCylinderSpace ω H J Q) := by
  have := metrizableSpace_floerCylinderSpace (ω := ω) (H := H) (J := J) hQ
  let := metrizableSpaceMetric (floerCylinderSpace ω H J Q)
  refine isCompact_iff_compactSpace.2 (compactSpace_iff_seqCompactSpace.2 ⟨fun u _ ↦ ?_⟩)
  obtain ⟨φ, v, hφ, h, -⟩ :=
    hω.exists_subseq_tendsto_floerCylinderSpace hα hQ hH hJ hJt u
  exact ⟨v, mem_univ v, φ, hφ, h⟩

/-- **The translates of a Floer cylinder converge to the stationary cylinder over the limit of its
loops.** Let `u` be a Floer cylinder with values in the compact set `Q` whose loops converge
pointwise to `x` along a filter `l` of heights invariant under translation, such as `atBot` or
`atTop`. Then the translates `u(· + c, ·)` converge along `l`, in the compact-open topology, to a
Floer cylinder `v` with values in `Q` with `v(s, t) = x(t)`. -/
theorem exists_tendsto_translationFlow_floerCylinderSpace {u : C(ℝ × ℝ, M)}
    (hu : u ∈ floerCylinderSpace ω H J Q) {l : Filter ℝ} [l.NeBot]
    (hl : ∀ s : ℝ, Tendsto (fun c ↦ s + c) l l) {x : ℝ → M}
    (hx : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) :
    ∃ v ∈ floerCylinderSpace ω H J Q, (∀ z, v z = x z.2) ∧
      Tendsto (fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) l (𝓝 v) := by
  have hK := hω.isCompact_floerCylinderSpace_of_mextDeriv_eq hα hQ hH hJ hJt
  have hmem (c : ℝ) := isInvariant_translationFlow_floerCylinderSpace c hu
  -- Every cluster point of the translates is the stationary cylinder over `x`.
  have key {v : C(ℝ × ℝ, M)}
      (hv : MapClusterPt v l fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) (z : ℝ × ℝ) :
      v z = x z.2 := by
    have h₁ := hv.continuousAt_comp (continuous_eval_const z).continuousAt
    have h₂ : Tendsto ((fun w : C(ℝ × ℝ, M) ↦ w z) ∘
        fun c ↦ translationFlow ((1, 0) : ℝ × ℝ) c u) l (𝓝 (x z.2)) :=
      ((hx z.2).comp (hl z.1)).congr fun c ↦ by simp [Prod.add_def]
    exact eq_of_nhds_neBot (h₁.clusterPt.mono h₂).neBot
  obtain ⟨v, hvK, hv⟩ := hK.exists_mapClusterPt (f := l) (tendsto_principal.2 (.of_forall hmem))
  exact ⟨v, hvK, key hv, hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hmem) fun w _ hw ↦
    ContinuousMap.ext fun z ↦ (key hw z).trans (key hv z).symm⟩

/-- **Converging Floer cylinders converge in `C¹`.** If Floer cylinders with values in the compact
set `Q` converge to one in the compact-open topology, then so do their derivatives in the charts at
points of `Q`, locally uniformly. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_tendsto_floerCylinderSpace
    {u : ℕ → floerCylinderSpace ω H J Q} {v : floerCylinderSpace ω H J Q}
    (h : Tendsto u atTop (𝓝 v)) {x : M} (hx : x ∈ Q) :
    TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ (u n).val))
      (fderiv ℝ (extChartAt I x ∘ v.val)) atTop (v.val ⁻¹' (extChartAt I x).source) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_subseq
    ((isOpen_extChartAt_source x).preimage v.val.continuous).isLocallyClosed fun ψ hψ ↦ ?_
  obtain ⟨φ, v', hφ, hv', hd⟩ :=
    hω.exists_subseq_tendsto_floerCylinderSpace hα hQ hH hJ hJt (u ∘ ψ)
  obtain rfl := tendsto_nhds_unique hv' ((h.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop)
  exact ⟨φ, hφ, hd x hx⟩

/-- **The action is continuous on the space of Floer cylinders** with values in the compact set `Q`,
for the compact-open topology: the action `A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt` of the loop
`γ = u(s, ·)` at any height `s` depends continuously on `u`, since convergence of cylinders is
convergence in `C¹`. -/
theorem continuousOn_exactLoopAction_floerCylinderSpace (s : ℝ) :
    ContinuousOn (fun u : C(ℝ × ℝ, M) ↦ exactLoopAction α.val H fun t ↦ u (s, t))
      (floerCylinderSpace ω H J Q) := by
  have := metrizableSpace_floerCylinderSpace (ω := ω) (H := H) (J := J) hQ
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace G M
  have hH' : Continuous fun p : floerCylinderSpace ω H J Q × ℝ ↦ H p.2 (p.1.val (s, p.2)) :=
    hH.continuous.comp (by fun_prop : Continuous fun p : floerCylinderSpace ω H J Q × ℝ ↦
      (p.2, p.1.val (s, p.2)))
  rw [continuousOn_iff_continuous_domRestrict]
  simp only [Set.domRestrict_def, exactLoopAction_def]
  refine .sub ?_ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH' 0 1)
  refine continuous_iff_seqContinuous.2 fun u v huv ↦ ?_
  have hv := mem_floerCylinderSpace.1 v.property
  exact ((α.isSmoothForm.of_le (by simp)).tendsto_pathIntegral_apply_prodMk
    (.of_forall fun n ↦ (mem_floerCylinderSpace.1 (u n).property).1.contMDiff_one)
    hv.1.contMDiff_one
    ((continuous_subtypeVal.tendsto v).comp huv) fun t _ ↦
      hω.tendstoLocallyUniformlyOn_fderiv_of_tendsto_floerCylinderSpace hα hQ hH hJ hJt huv
        (hv.2 (s, t))).neg

/-- **The action is continuous on the space of Floer cylinders** with values in the compact set `Q`:
the action of the loop at `s = 0` depends continuously on the Floer cylinder. This is
`TauCeti.SmoothTwoForm.IsNondegenerate.continuousOn_exactLoopAction_floerCylinderSpace`, read on
the subspace. -/
theorem continuous_exactLoopAction_floerCylinderSpace :
    Continuous fun u : floerCylinderSpace ω H J Q ↦ exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  (hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt 0).domRestrict

end IsNondegenerate

end TauCeti.SmoothTwoForm
