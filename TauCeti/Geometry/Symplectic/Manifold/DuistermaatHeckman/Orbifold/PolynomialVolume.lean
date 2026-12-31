/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Orbifold.Volume
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Geometry.Lie.Tangent.Dual
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber.Trivialization
import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.PolynomialDensity
import TauCeti.Geometry.Symplectic.Manifold.Volume.Family
import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Orbifold reduced volumes are polynomial on each chamber

Let a torus `G` of dimension `n` act on a connected symplectic manifold `(M, σ)` of dimension
`2 (r + n)`, with proper moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`),
and let `C ⊆ 𝔤*` be a connected open set of regular values, such as a chamber. For `c ∈ C` the
reduced space `μ⁻¹(c) / G` is an orbifold of dimension `2 r`: the stabilizers over `C` are finite,
but may be nontrivial. It is presented by the proper étale groupoid of a family of slices
`s : Y → μ⁻¹(c)` meeting every orbit, and its symplectic volume is the weighted integral
(`TauCeti.Quiver.weightedIntegral`) of `α ^ r / r!` for the reduced form `α = s^* σ`, in which each
point counts with the inverse of the order of its stabilizer. This file shows that these orbifold
volumes are the values at `c` of one polynomial of degree at most `r`
(`exists_totalDegree_le_weightedIntegral_volumeForm_eq_eval`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`). The equality holds at every `c ∈ C`, for every
presentation of the level and every family of slices. The action need not be free or effective, and
neither the levels nor the presentations need be connected.

The proof compares two descriptions of the density of the Duistermaat–Heckman measure over `C`.

* It is a polynomial of degree at most `r`
  (`exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`).
* It is `(2π)ⁿ` times the orbifold volume
  (`duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_weightedIntegral`).

Both are identities of measures, so they determine the volumes only for almost every `c`. To reach
every `c₀ ∈ C`, trivialize the levels near `c₀` (`TauCeti.IsLevelTrivialization`): the given
presentation of the level at `c₀` and its slices then present all the levels near `c₀`, with reduced
forms varying smoothly with `c`. The orbifold volumes of such a family are continuous in `c`
(`TauCeti.SmoothTwoForm.continuous_weightedIntegral_volumeForm_of_mpullback_prodMk`), and two
continuous functions that agree almost everywhere on an open set are equal there.

## Main results

* `exists_totalDegree_le_weightedIntegral_volumeForm_eq_eval`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`: on a connected open set of regular values, the
  orbifold volumes of the reduced spaces are given by one polynomial of total degree at most half
  the dimension of the reduced spaces.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2.
* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371.
-/

public section

noncomputable section

open CategoryTheory Function MeasureTheory Module MulAction Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

universe u v uEZ uHZ uF uK

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {C : Set (StrongDual ℝ E)}

section Local

variable [T2Space G] {ι : Type*} [Fintype ι] {b : Basis ι ℝ (GroupLieAlgebra I G)}
  {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [MulAction G Z]

omit [I.Boundaryless] [FiniteDimensional ℝ EZ] in
/-- **Trivializing the levels near a regular value.** Let `C` be an open set of regular values of a
proper moment map, and let `i : Z → M` present the level at `c₀ ∈ C`. Over a ball `U` around `c₀` in
the coordinates of a basis of `𝔤`, contained in `C`, the levels have a trivialization with fibre `Z`
that extends `i`. -/
private theorem exists_isLevelTrivialization_nhds [T2Space M] [SigmaCompactSpace M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hC : IsOpen C) (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥)
    {κ : StrongDual ℝ E ≃L[ℝ] (ι → ℝ)} (hκ : ∀ (c : Module.Dual ℝ (GroupLieAlgebra I G)) j,
      κ (LinearMap.toContinuousLinearMap c : StrongDual ℝ E) j = c (b j))
    {c₀ : StrongDual ℝ E} (hc₀ : c₀ ∈ C) {i : Z → M}
    (hi : Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i) (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    (hrange : range i =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c₀}) :
    ∃ (U : Opens (ι → ℝ)) (hU : κ c₀ ∈ U) (Θ : Z × U → M),
      (∀ c, κ c ∈ U → c ∈ C) ∧ IsLevelTrivialization 𝓘(ℝ, E') IZ μ b U Θ ∧
        ∀ z, Θ (z, ⟨κ c₀, hU⟩) = i z := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E')) ∞
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hC.preimage κ.symm.continuous) (κ c₀) (by simpa)
  let U : Opens (ι → ℝ) := ⟨Metric.ball (κ c₀) ε, Metric.isOpen_ball⟩
  have hUC (c : StrongDual ℝ E) (hc : κ c ∈ U) : c ∈ C := by simpa using hball hc
  have : ContractibleSpace U :=
    Convex.contractibleSpace (convex_ball (κ c₀) ε) ⟨_, Metric.mem_ball_self hε⟩
  have hcomp : (fun x j ↦ μ x (b j)) =
      κ ∘ fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    funext fun x ↦ funext fun j ↦ (hκ (μ x) j).symm
  have hμb : IsProperMap fun x j ↦ μ x (b j) :=
    hcomp ▸ κ.toHomeomorph.isProperMap.comp hμp
  obtain ⟨Θ, hΘ, hΘ₀⟩ := h.toIsMomentMap.exists_isLevelTrivialization_of_contractibleSpace
    h.apply_smul_eq b (U := U) (hμb.restrictPreimage _)
    (fun x hx ↦ (h.toIsMomentMap.differential_surjective_iff
      (hσ.nondegenerate_bilinFormAt x)).2
        (hreg x (hUC _ (mem_of_eq_of_mem (congrFun hcomp x).symm hx))))
    (c₀ := (Lie.dualEquivStrongDual ℝ I G).symm c₀) (u₀ := ⟨κ c₀, Metric.mem_ball_self hε⟩)
    (fun j ↦ by rw [← hκ, Lie.toContinuousLinearMap_dualEquivStrongDual_symm]) hi
    (hrange.trans (Lie.preimage_toContinuousLinearMap_singleton μ c₀)) hiG
  exact ⟨U, Metric.mem_ball_self hε, Θ, hUC, hΘ, hΘ₀⟩

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ E']
  [IsManifold 𝓘(ℝ, E') ∞ M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] [FiniteDimensional ℝ EZ]
  [IZ.Boundaryless] [IsManifold IZ ∞ Z] in
/-- The slice of a level trivialization at the coordinates of `c` is onto the level at `c`, read in
the continuous dual. -/
private theorem range_slice_eq_preimage {κ : StrongDual ℝ E ≃L[ℝ] (ι → ℝ)}
    (hκ : ∀ (c : Module.Dual ℝ (GroupLieAlgebra I G)) j,
      κ (LinearMap.toContinuousLinearMap c : StrongDual ℝ E) j = c (b j))
    {U : Opens (ι → ℝ)} {Θ : Z × U → M} (hΘ : IsLevelTrivialization 𝓘(ℝ, E') IZ μ b U Θ)
    {c : StrongDual ℝ E} {u : U} (hu : (u : ι → ℝ) = κ c) :
    range (fun z ↦ Θ (z, u)) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} := by
  rw [Lie.preimage_toContinuousLinearMap_singleton]
  exact hΘ.range_slice fun j ↦ by rw [← hκ, Lie.toContinuousLinearMap_dualEquivStrongDual_symm, hu]

variable [ContMDiffSMul I IZ ∞ G Z]
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y] {s : Y → Z}
  {U : Opens (ι → ℝ)} {Θ : Z × U → M}

omit [I.Boundaryless] [T2Space G] [CompactSpace G] in
/-- **The reduced forms of a trivialized family of levels.** Let `Θ : Z × U → M` trivialize the
levels over a set `U` of locally free values, and let `s : Y → Z` be a family of slices. Then for
every `u ∈ U` the form `(Θ (s ·, u))^* σ` is a symplectic form on `Y`. -/
private theorem isSymplectic_mpullback_slice (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ EZ + finrank ℝ E = finrank ℝ E')
    (hΘ : IsLevelTrivialization 𝓘(ℝ, E') IZ μ b U Θ)
    (hreg : ∀ p, (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy (Θ p) = ⊥)
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2) (u : U) :
    IsSymplectic (SmoothForm.mpullback (fun y ↦ Θ (s y, u))
      ((hΘ.isSmoothEmbedding_slice u).contMDiff.comp
        (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ) := by
  have hi := hΘ.isSmoothEmbedding_slice u
  -- By the trivialization `μ` is constant on the slice at `u`.
  have hμ (z z' : Z) : μ (Θ (z', u)) = μ (Θ (z, u)) :=
    b.ext fun j ↦ by rw [hΘ.apply_basis, hΘ.apply_basis]
  refine h.toIsMomentMap.isSymplectic_mpullback_comp_of_isLocalDiffeomorph_smul hσ
    hi.contMDiff (hi.isImmersion.mfderiv_injective (by simp)) (fun g z ↦ hΘ.map_smul g z u)
    (fun z ↦ ?_) hs
  -- The slice at `u` maps into the level of `Θ (z, u)`, and has its dimension.
  exact (h.toIsMomentMap.range_mfderiv_eq_ker_mfderiv_toContinuousLinearMap
    (i := fun z ↦ Θ (z, u)) (hσ.isNondegenerate.nondegenerate_bilinFormAt _) (hreg (z, u))
    (.of_forall fun z' ↦ by rw [hμ z z'])
    (hi.isImmersion.mfderiv_injective (by simp) z) hdim).trans
      (h.toIsMomentMap.ker_mfderiv_toContinuousLinearMap _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  [FiniteDimensional ℝ E'] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] [FiniteDimensional ℝ EZ]
  [IZ.Boundaryless] [IsManifold IZ ∞ Z] [ContMDiffSMul I IZ ∞ G Z] [J.Boundaryless] in
/-- **Weighted integrals over a trivialized family of levels are continuous.** In the setting of
`isSymplectic_mpullback_slice`, let the slices meet every orbit of the compact fibre `Z`. Then the
weighted integrals of the volume forms of `(Θ (s ·, u))^* σ` are nonnegative and depend continuously
on `u`. -/
private theorem continuous_weightedIntegral_mpullback_slice [CompactSpace Z] {r : ℕ}
    (hr : finrank ℝ F = 2 * r) (hΘ : IsLevelTrivialization 𝓘(ℝ, E') IZ μ b U Θ)
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ g : G, ∃ y, g • s y = z) {α : U → SmoothTwoForm J Y}
    (hα : ∀ u, (α u).IsNondegenerate)
    (hασ : ∀ u, (α u).val = TauCeti.mpullback J 𝓘(ℝ, E') (fun y ↦ Θ (s y, u)) σ.val) :
    (∀ u, 0 ≤ Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y))
        ((hα u).volumeOrientation hr) ((α u).volumeForm r).val) ∧
      Continuous fun u ↦ Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y))
        ((hα u).volumeOrientation hr) ((α u).volumeForm r).val := by
  let S := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y)
  have hs' : ContMDiff J IZ ∞ s := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  -- Compactness of `Z` provides a compact set of slice points meeting every orbit.
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨_, hK, hKC⟩ := InducedCategory.exists_isCompact_forall_nonempty_hom_of_isOpenMap_smul
    hs.isLocalHomeomorph.isOpenMap hsurj
  -- The forms are the slices of one smooth form on `U × Y`.
  have hf : ContMDiff (𝓘(ℝ, ι → ℝ).prod J) 𝓘(ℝ, E') ∞ fun p : U × Y ↦ Θ (s p.2, p.1) :=
    hΘ.isSmoothEmbedding.contMDiff.comp ((hs'.comp contMDiff_snd).prodMk contMDiff_fst)
  refine ⟨fun u ↦ (hα u).weightedIntegral_volumeForm_nonneg (C := S) hr,
    continuous_weightedIntegral_volumeForm_of_mpullback_prodMk (C := S)
      (τ := SmoothForm.mpullback _ hf σ) hα (fun u ↦ ?_) hr (InducedCategory.continuous_target _)
      hK hKC⟩
  rw [hασ, SmoothForm.coe_mpullback]
  have hu : ContMDiff J (𝓘(ℝ, ι → ℝ).prod J) ∞ (Prod.mk u : Y → U × Y) :=
    contMDiff_const.prodMk contMDiff_id
  exact mpullback_comp (hu.mdifferentiable (by simp)) (hf.mdifferentiable (by simp)) _

/-- **The Duistermaat–Heckman density near a value of `C`.** Near every `c₀ ∈ C`, the density of the
Duistermaat–Heckman measure relative to the dual measure of the period lattice is `(2π)ⁿ` times a
continuous function whose value at `c₀` is the orbifold volume of the level at `c₀`. -/
private theorem exists_continuousOn_restrict_eq [ConnectedSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N r n : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ F = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)] [CompactSpace Z] [T2Space Z]
    [T2Space Y] [SecondCountableTopology Y] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hn : finrank ℝ E = n) (hN : r + n = N) (hEZ : finrank ℝ EZ = 2 * r + n)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hC : IsOpen C) (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x = ⊥)
    {c₀ : StrongDual ℝ E} (hc₀ : c₀ ∈ C) {i : Z → M}
    (hi : Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i) (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    (hrange : range i =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c₀})
    (hs : IsLocalDiffeomorph (I.prod J) IZ ∞ fun p : G × Y ↦ p.1 • s p.2)
    (hsurj : ∀ z, ∃ g : G, ∃ y, g • s y = z) {α : SmoothTwoForm J Y} (hα : α.IsNondegenerate)
    (hασ : α.val = TauCeti.mpullback J 𝓘(ℝ, E') (i ∘ s) σ.val) :
    ∃ V ⊆ C, IsOpen V ∧ c₀ ∈ V ∧ ∃ f : StrongDual ℝ E → ℝ, ContinuousOn f V ∧ (∀ c, 0 ≤ f c) ∧
      f c₀ = Quiver.weightedIntegral
        (C := InducedCategory (ActionCategory G Z) fun y : Y ↦ ActionCategory.objEquiv G Z (s y))
        (hα.volumeOrientation Fact.out) (α.volumeForm r).val ∧
      (σ.duistermaatHeckmanMeasure N
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict V =
        ENNReal.ofReal (2 * Real.pi) ^ n •
          (isIntegralLattice_periodLatticeMap I G).dualMeasure.withDensity
            (V.indicator fun c ↦ ENNReal.ofReal (f c)) := by
  classical
  have : SigmaCompactSpace M := hμp.sigmaCompactSpace
  let b : Basis (Fin (finrank ℝ E)) ℝ (GroupLieAlgebra I G) :=
    finBasisOfFinrankEq ℝ _ (finrank_tangentSpace (I := I) (1 : G))
  -- The coordinates of `𝔤*` in the basis dual to `b`.
  let κ := (b.dualBasis.map (Lie.dualEquivStrongDual ℝ I G)).equivFunL
  have hκ (c : Module.Dual ℝ (GroupLieAlgebra I G)) j :
      κ (LinearMap.toContinuousLinearMap c : StrongDual ℝ E) j = c (b j) := by
    rw [← Lie.dualEquivStrongDual_apply, Basis.equivFunL_apply, Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Basis.dualBasis_repr]
  obtain ⟨U, hU, Θ, hUC, hΘ, hΘ₀⟩ := h.exists_isLevelTrivialization_nhds hσ.isNondegenerate hμp
    hC hreg hκ hc₀ hi hiG hrange
  have hΘκ (z : Z) (u : U) :
      κ (LinearMap.toContinuousLinearMap (μ (Θ (z, u))) : StrongDual ℝ E) = u :=
    funext fun j ↦ (hκ _ j).trans (hΘ.apply_basis z u j)
  have hdim : finrank ℝ EZ + finrank ℝ E = finrank ℝ E' := by
    rw [hEZ, hn, (Fact.out : finrank ℝ E' = 2 * N)]
    omega
  -- The reduced forms on the slices, for all values near `c₀` at once.
  let β (u : U) : SmoothTwoForm J Y := SmoothForm.mpullback (fun y ↦ Θ (s y, u))
    ((hΘ.isSmoothEmbedding_slice u).contMDiff.comp
      (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ
  have hβσ (u : U) : (β u).val = TauCeti.mpullback J 𝓘(ℝ, E') (fun y ↦ Θ (s y, u)) σ.val :=
    SmoothForm.coe_mpullback _ _ σ
  have hβ (u : U) : (β u).IsNondegenerate := (h.isSymplectic_mpullback_slice hσ hdim hΘ
    (fun p ↦ hreg _ (hUC _ (mem_of_eq_of_mem (hΘκ p.1 p.2) p.2.property))) hs u).isNondegenerate
  obtain ⟨hnonneg, hcont⟩ := continuous_weightedIntegral_mpullback_slice (r := r) Fact.out hΘ hs
    hsurj hβ hβσ
  -- Outside `U` the value of the parameter plays no role.
  let ρ (c : StrongDual ℝ E) : U := if hc : κ c ∈ U then ⟨κ c, hc⟩ else ⟨κ c₀, hU⟩
  have hρ {c : StrongDual ℝ E} (hc : κ c ∈ U) : (ρ c : Fin (finrank ℝ E) → ℝ) = κ c := by
    simp only [ρ, dite_eq_left hc]
  have hρc : ContinuousOn ρ (κ ⁻¹' U) := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (κ.continuous.continuousOn.congr fun c hc ↦ hρ hc)
  have hβ₀ : β (ρ c₀) = α := by
    refine Subtype.ext ?_
    rw [hβσ, hασ, show ρ c₀ = ⟨κ c₀, hU⟩ from Subtype.ext (hρ hU)]
    exact congrArg (TauCeti.mpullback J 𝓘(ℝ, E') · σ.val) (funext fun y ↦ hΘ₀ (s y))
  refine ⟨κ ⁻¹' U, hUC, U.isOpen.preimage κ.continuous, hU, _, hcont.comp_continuousOn hρc,
    fun c ↦ hnonneg (ρ c), ?_, ?_⟩
  · simp only [Function.comp_apply, hβ₀]
  · exact h.duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_weightedIntegral hσ hn hN hEZ
      (U.isOpen.preimage κ.continuous) (Z := fun _ ↦ Z) (Y := fun _ ↦ Y)
      (i := fun c z ↦ Θ (z, ρ c)) (fun c _ ↦ hΘ.isSmoothEmbedding_slice (ρ c))
      (fun c _ g z ↦ hΘ.map_smul g z (ρ c))
      (fun c hc ↦ range_slice_eq_preimage hκ hΘ (hρ hc))
      (fun _ _ ↦ hs) (fun _ _ ↦ hsurj) (fun c ↦ hβ (ρ c)) fun c _ ↦ hβσ (ρ c)

end Local

/-- **Orbifold reduced volumes are polynomial on each chamber.** Let `μ` be the proper moment map of
a torus `G` of dimension `n` acting on a connected symplectic manifold `(M, σ)` of dimension
`2 (r + n)`, let `B` be a basis of `𝔤*`, and let `C ⊆ 𝔤*` be a connected open set of regular values.
Then there is a polynomial `Q` of total degree at most `r` whose value at every `c ∈ C`, in the
coordinates of `B`, is the symplectic volume of the reduced orbifold `μ⁻¹(c) / G`.

The volume is computed on any presentation. Let `i : Z → M` be an equivariant smooth embedding onto
the level at `c`, and let `s : Y → Z` be a family of slices meeting every orbit, that is, a map
whose slice map `(g, y) ↦ g • s y` is a surjective local diffeomorphism. The reduced form is
`α = (i ∘ s)^* σ`, and the volume is the weighted integral of `α ^ r / r!`, in the symplectic
orientation, over the étale groupoid with objects `Y` whose arrows from `y` to `y'` are the `g ∈ G`
with `g • s y = s y'`. So each point is weighted by the inverse of the order of its full stabilizer
in `G`, including the elements acting trivially on `M`. The polynomial depends on none of these
choices. -/
theorem exists_totalDegree_le_weightedIntegral_volumeForm_eq_eval [ConnectedSpace G]
    [PreconnectedSpace M] [T2Space M] {n r : ℕ} (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hE' : finrank ℝ E' = 2 * (r + n))
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hC : IsOpen C) (hCc : IsPreconnected C)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      IsRegularPoint 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ r ∧ ∀ c ∈ C,
      ∀ {EZ : Type uEZ} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
        {HZ : Type uHZ} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless],
        finrank ℝ EZ = 2 * r + n →
      ∀ (Z : Type u) [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [MulAction G Z]
        (i : Z → M), Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i →
        (∀ (g : G) z, i (g • z) = g • i z) →
        range i = (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} →
      ∀ {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {K : Type uK} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
        (hF : finrank ℝ F = 2 * r),
      ∀ (Y : Type v) [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y] [T2Space Y]
        [SecondCountableTopology Y] (s : Y → Z),
        IsLocalDiffeomorph (I.prod J) IZ ∞ (fun p : G × Y ↦ p.1 • s p.2) →
        (∀ z, ∃ g : G, ∃ y, g • s y = z) →
      ∀ (α : SmoothTwoForm J Y) (hα : α.IsNondegenerate),
        α.val = TauCeti.mpullback J 𝓘(ℝ, E') (i ∘ s) σ.val →
        Quiver.weightedIntegral
            (C := InducedCategory (ActionCategory G Z) fun y : Y ↦
              ActionCategory.objEquiv G Z (s y))
            (hα.volumeOrientation hF) (α.volumeForm r).val =
          MvPolynomial.eval (B.equivFun c) Q := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SigmaCompactSpace M := hμp.sigmaCompactSpace
  borelize M (StrongDual ℝ E)
  have : Fact (finrank ℝ E' = 2 * (r + n)) := ⟨hE'⟩
  have hn : finrank ℝ E = n := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq.symm.trans
      Subspace.dual_finrank_eq, finrank_eq_card_basis B, Fintype.card_fin]
  obtain ⟨Q, hQ, hQ0, hDH⟩ :=
    h.exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_smul_withDensity_dualMeasure
      (r := r) hσ B rfl hμp hC hCc hreg
  refine ⟨Q, hQ, fun c hc EZ _ _ _ HZ _ IZ _ hEZ Z _ _ _ _ i hi hiG hrange F _ _ _ K _ J _ hF
    Y _ _ _ _ _ s hs hsurj α hα hασ ↦ ?_⟩
  have : Fact (finrank ℝ F = 2 * r) := ⟨hF⟩
  have : ContMDiffSMul I IZ ∞ G Z := hi.contMDiffSMul contMDiff_id hiG
  have : T2Space Z := hi.isEmbedding.t2Space
  have : CompactSpace Z := hμp.compactSpace_of_isInducing_of_range_eq hi.isEmbedding.isInducing
    hrange
  obtain ⟨V, hVC, hV, hcV, f, hf, hf0, hfc, hDHV⟩ := h.exists_continuousOn_restrict_eq hσ hn rfl hEZ
    hμp hC (fun x hx ↦ (h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff
      (hσ.isNondegenerate.nondegenerate_bilinFormAt x)).1 (isRegularPoint_iff.1 (hreg x hx)))
    hc hi hiG hrange hs hsurj hα hασ
  -- Over `V` both densities present the same measure and are continuous, so they agree at `c`.
  have hQc : Continuous fun c ↦ MvPolynomial.eval (B.equivFun c) Q :=
    (MvPolynomial.continuous_eval Q).comp (continuous_equivFun_basis B)
  have hπ : ENNReal.ofReal (2 * Real.pi) ^ n ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hCV := congrArg (·.restrict V) hDH
  simp only [Measure.restrict_restrict_of_subset hVC, hDHV, Measure.restrict_smul,
    withDensity_indicator hC.measurableSet, withDensity_indicator hV.measurableSet,
    restrict_withDensity hV.measurableSet] at hCV
  have hν := congrArg ((ENNReal.ofReal (2 * Real.pi) ^ n)⁻¹ • ·) hCV
  simp only [smul_smul, ENNReal.inv_mul_cancel hπ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    one_smul] at hν
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.continuous_ofReal.comp_continuousOn hf |>.aemeasurable hV.measurableSet)
    (ENNReal.continuous_ofReal.comp hQc).aemeasurable).1 hν
  have heq := Measure.eqOn_open_of_ae_eq hae hV (ENNReal.continuous_ofReal.comp_continuousOn hf)
    (ENNReal.continuous_ofReal.comp hQc).continuousOn hcV
  exact hfc.symm.trans ((ENNReal.ofReal_eq_ofReal_iff (hf0 c) (hQ0 c hc)).1 heq)

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
