/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Density
public import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The Duistermaat–Heckman density over free regular values

Let a commutative Lie group `G` of dimension `n`, every element of which is an exponential, such as
a torus, act smoothly on a Lindelöf (equivalently, second-countable) manifold `M` of dimension
`2N = 2 (r + n)`, preserving a nondegenerate two-form `σ`, with momentum map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`). Let `B` be a basis of `𝔤*` dual to generators `R`
of the period lattice of the exponential map, and let `C ⊆ 𝔤*` be an open set of values over which
the action is free. For `c ∈ C` the reduced space `X_c = μ⁻¹(c) / G` has dimension `2r` and carries
the reduced form `τ_c`. This file proves the theorem of Duistermaat and Heckman over `C`: the
Duistermaat–Heckman measure `μ_* |σᴺ / N!|` restricted to `C` is the lattice-normalised Lebesgue
measure, the image of Lebesgue measure under `a ↦ ∑ⱼ aⱼ Bⱼ`, with density

`c ↦ (2π)ⁿ vol(X_c, τ_c)`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity`).
The reduced spaces enter only through their defining properties: for each `c ∈ C`, a smooth
embedding `i_c : P_c → M` onto the level `μ⁻¹(c)` and a differentiable surjection
`π_c : P_c → X_c` whose fibres are the orbits, with `π_c^* τ_c = i_c^* σ`.

The proof glues the local formula of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`
over a cover of `μ⁻¹(C)` by saturations of sections.

* **Sections through free points.** Through every point `x` with trivial stabilizer there is a
  section `s` of the momentum map over an open set `U ⊆ 𝔤* × ℝ^{2r}`, smooth on `U`, meeting every
  orbit at most once, whose saturation `{g • s p | p ∈ U}` is an open neighbourhood of `x`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_section_mem_isOpen_saturation`). It is a
  slice transverse to the orbit (`IsLocalDiffeomorphAt.exists_isOpen_smul_slice`) read in a chart
  that straightens the momentum map along it, which is a submersion at `x` since the stabilizer is
  trivial.
* **Gluing.** Since `M` is second countable, countably many such saturations cover `μ⁻¹(C)`, and
  their disjointed parts are measurable and invariant. On each part the local formula computes the
  Duistermaat–Heckman measure, with density `(2π)ⁿ` times the reduced volume of the slices of the
  part. Over a level `c`, the slices of the parts, read in `X_c`, are disjoint and cover `X_c`, so
  these reduced volumes add up to `vol(X_c, τ_c)`.

For `r = 0` the reduced spaces are points, and the theorem recovers the density `2π` of the
height function on the sphere over the open interval of heights
(`TauCeti.duistermaatHeckmanMeasure_sphereAreaForm_height`) and of the reversed circle action on
`ℂ` over the positive values, for which `μ⁻¹[0, R]` has area `2πR`
(`Module.Basis.duistermaatHeckmanMeasure_weightMomentMap_neg`).

When `μ` is proper, the oriented reduced volumes are given by one polynomial over a star-shaped
set of regular values (`exists_totalDegree_le_integralTopForm_mpullback_volumeForm_eq_eval`, in the
namespace `TauCeti.SmoothTwoForm.IsMomentMap`). Identifying them with the reduced Liouville volumes
here, so that the density is a polynomial on such sets, and showing that the critical values form a
null set are not part of this file.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_section_mem_isOpen_saturation`: a section of
  the momentum map through a free point, with open saturation.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity`:
  over an open set of values with free action, the Duistermaat–Heckman measure is
  lattice-normalised Lebesgue measure with density `(2π)ⁿ` times the reduced volume.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Section 3.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP}
  {n r : ℕ} {R : Fin n → E}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### Sections through free points -/

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [I.Boundaryless] [ChartedSpace H G]
  [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M]
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- A slice `φ` of the action, on whose tube `G × U₀` the slice map `(g, w) ↦ g • φ w` is
injective and a local homeomorphism, read in a chart `ψ` in which the momentum map along the
slice `m ∘ φ` is the first coordinate of a linear equivalence `L`, gives a section
`p ↦ φ (ψ⁻¹ (L⁻¹ p))` of the momentum map over any open set `C` of values, meeting every orbit at
most once, with open saturation. -/
private theorem exists_section_of_slice {m : M → StrongDual ℝ E} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : W → M} {U₀ : Set W} (hU₀ : IsOpen U₀)
    (hφ : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, E') ∞ φ U₀)
    (hinj : InjOn (fun p : G × W ↦ p.1 • φ p.2) (univ ×ˢ U₀))
    (hloc : IsLocalHomeomorphOn (fun p : G × W ↦ p.1 • φ p.2) (univ ×ˢ U₀))
    {ψ : OpenPartialHomeomorph W W} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, W) ∞ W)
    (L : W ≃L[ℝ] StrongDual ℝ E × (Fin (2 * r) → ℝ))
    (hL : ∀ y ∈ ψ.target, m (φ (ψ.symm y)) = (L y).1)
    {w₀ : W} (hw₀ : w₀ ∈ ψ.source) (hw₀U : w₀ ∈ U₀) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hw₀C : m (φ w₀) ∈ C) :
    ∃ U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)), IsOpen U ∧ (∀ p ∈ U, p.1 ∈ C) ∧
      ∃ s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M,
        ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U ∧
        (∀ p ∈ U, m (s p) = p.1) ∧
        (∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p') ∧
        IsOpen {y | ∃ g : G, ∃ p ∈ U, g • s p = y} ∧
        φ w₀ ∈ {y | ∃ g : G, ∃ p ∈ U, g • s p = y} := by
  set A : Set W := (ψ.target ∩ ψ.symm ⁻¹' U₀) ∩ (fun y ↦ (L y).1) ⁻¹' C
  have hA : IsOpen A := (ψ.isOpen_inter_preimage_symm hU₀).inter (hC.preimage (by fun_prop))
  have hmem (p : StrongDual ℝ E × (Fin (2 * r) → ℝ)) (hp : L.symm p ∈ A) :
      m (φ (ψ.symm (L.symm p))) = p.1 :=
    (hL _ hp.1.1).trans (by rw [L.apply_symm_apply])
  -- The saturation is the image of the open tube over `ψ⁻¹(A)` under the slice map.
  have hsat : {y | ∃ g : G, ∃ p ∈ L.symm ⁻¹' A, g • φ (ψ.symm (L.symm p)) = y} =
      (fun p : G × W ↦ p.1 • φ p.2) '' (univ ×ˢ (ψ.symm '' A)) := by
    ext y
    constructor
    · rintro ⟨g, p, hp, rfl⟩
      exact ⟨(g, ψ.symm (L.symm p)), ⟨mem_univ _, L.symm p, hp, rfl⟩, rfl⟩
    · rintro ⟨⟨g, _⟩, ⟨-, a, ha, rfl⟩, rfl⟩
      exact ⟨g, L a, by rwa [mem_preimage, L.symm_apply_apply], by rw [L.symm_apply_apply]⟩
  have hw₀A : ψ w₀ ∈ A := ⟨⟨ψ.map_source hw₀, by rwa [mem_preimage, ψ.left_inv hw₀]⟩,
    by rw [mem_preimage, ← hL _ (ψ.map_source hw₀), ψ.left_inv hw₀]; exact hw₀C⟩
  refine ⟨L.symm ⁻¹' A, hA.preimage L.symm.continuous, fun p hp ↦ hmem p hp ▸ ?_,
    fun p ↦ φ (ψ.symm (L.symm p)), ?_, hmem, ?_, ?_, ?_⟩
  · simpa [hmem p hp] using hp.2
  · exact hφ.comp ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
      L.symm.contDiff.contMDiff.contMDiffOn fun _ hp ↦ hp.1.1) fun _ hp ↦ hp.1.2
  · intro p hp p' hp' g hg
    have h1 := hinj (show (g, ψ.symm (L.symm p)) ∈ univ ×ˢ U₀ from ⟨mem_univ _, hp.1.2⟩)
      (show ((1 : G), ψ.symm (L.symm p')) ∈ univ ×ˢ U₀ from ⟨mem_univ _, hp'.1.2⟩)
      (hg.trans (one_smul _ _).symm)
    exact L.symm.injective (ψ.symm.injOn hp.1.1 hp'.1.1 (congrArg Prod.snd h1))
  · rw [hsat]
    have hQ : IsOpen (ψ.symm '' A) := ψ.symm.isOpen_image_of_subset_source hA fun _ hy ↦ hy.1.1
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzs : z ∈ univ ×ˢ U₀ := by
      obtain ⟨y, hy, hyz⟩ := hz.2
      exact ⟨mem_univ _, hyz ▸ hy.1.2⟩
    rw [← hloc.map_nhds_eq hzs]
    exact Filter.image_mem_map ((isOpen_univ.prod hQ).mem_nhds hz)
  · refine ⟨1, L (ψ w₀), by rwa [mem_preimage, L.symm_apply_apply], ?_⟩
    beta_reduce
    rw [one_smul, L.symm_apply_apply, ψ.left_inv hw₀]

omit [I.Boundaryless] [T2Space G] in
/-- Along a slice transverse to the orbit through a regular point `x`, the momentum map is a
submersion at `x`: its differential kills the orbit directions, so a complement of the orbit
tangent space is mapped onto `𝔤*`. -/
private theorem surjective_mfderiv_comp_extChartAt_symm_add (h : σ.HamiltonianTorusData μ)
    {x : M} (hsurj : Surjective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x))
    {W : Submodule ℝ E'}
    (hW : IsCompl ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x) W) :
    Surjective (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, StrongDual ℝ E)
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
        fun w : W ↦ (extChartAt 𝓘(ℝ, E') x).symm (extChartAt 𝓘(ℝ, E') x x + W.subtypeL w)) 0) := by
  have hx0 : (extChartAt 𝓘(ℝ, E') x).symm (extChartAt 𝓘(ℝ, E') x x + W.subtypeL 0) = x := by
    simp
  have hd := (((h.toIsMomentMap.contMDiff_toContinuousLinearMap
    ((extChartAt 𝓘(ℝ, E') x).symm (extChartAt 𝓘(ℝ, E') x x + W.subtypeL 0))).mdifferentiableAt
      (by simp)).hasMFDerivAt).comp 0 (hasMFDerivAt_extChartAt_symm_add x W.subtypeL)
  rw [hd.mfderiv, hx0]
  intro v
  obtain ⟨u, rfl⟩ := hsurj v
  obtain ⟨o, ho, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top :
    u ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).orbitTangent x ⊔ W)
  -- The momentum map is invariant, so its differential kills the orbit directions.
  have hker := orbitTangent_fundamental_le_ker_mfderiv (I := I) (G := G)
    (JQ := 𝓘(ℝ, StrongDual ℝ E)) (p := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) (Filter.Eventually.of_forall fun g ↦ by simp only [h.apply_smul_eq]) ho
  have ho0 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x o = 0 := hker
  have h2 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x (o + w) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, StrongDual ℝ E)
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x w := by
    rw [map_add, ho0, zero_add]
  exact ⟨⟨w, hw⟩, h2.symm⟩

/-- **Sections through a free point.** Let `σ` be nondegenerate on a manifold of dimension
`2 (r + dim G)`, and let `x` be a point with trivial stabilizer under a proper action. Then for
every open set `C` of values containing `μ x` there is a section `s` of the momentum map over an
open set `U ⊆ 𝔤* × ℝ^{2r}` of parameters with first coordinates in `C`, smooth on `U`, with
`μ (s (c, b)) = c`, meeting every orbit at most once, whose saturation `{g • s p | p ∈ U}` is an
open neighbourhood of `x`. -/
theorem exists_section_mem_isOpen_saturation [T2Space M] [ProperSMul G M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hdim : finrank ℝ E' = 2 * r + 2 * finrank ℝ E) {x : M}
    (hx : MulAction.stabilizer G x = ⊥) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hxC : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C) :
    ∃ U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)), IsOpen U ∧ (∀ p ∈ U, p.1 ∈ C) ∧
      ∃ s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M,
        ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U ∧
        (∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1) ∧
        (∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p') ∧
        IsOpen {y | ∃ g : G, ∃ p ∈ U, g • s p = y} ∧
        x ∈ {y | ∃ g : G, ∃ p ∈ U, g • s p = y} := by
  set a := InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M
  have hiso : a.isotropy x = ⊥ := by
    have : Subsingleton (MulAction.stabilizer G x) := by rw [hx]; infer_instance
    exact (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := I) (I' := 𝓘(ℝ, E'))).1
      inferInstance
  have hsurj := (h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff
    (hσ.nondegenerate_bilinFormAt x)).2 hiso
  -- A slice through `x` in a chart, transverse to the orbit.
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ E', IsCompl (a.orbitTangent x) W :=
    Submodule.exists_isCompl _
  set φ : W → M := fun w ↦ (extChartAt 𝓘(ℝ, E') x).symm (extChartAt 𝓘(ℝ, E') x x + W.subtypeL w)
  have hx0 : φ 0 = x := by simp [φ]
  obtain ⟨U₀, hU₀, h0, hinj, hloc⟩ :=
    (isLocalDiffeomorphAt_smul_extChartAt_symm (G := G) hiso hW).exists_isOpen_smul_slice
      (σ := φ) (by rwa [hx0])
  set D := {w : W | extChartAt 𝓘(ℝ, E') x x + W.subtypeL w ∈ (extChartAt 𝓘(ℝ, E') x).target}
  have hD : IsOpen (U₀ ∩ D) := hU₀.inter (isOpen_setOf_extChartAt_add_mem_target x W.subtypeL)
  have hφ : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, E') ∞ φ (U₀ ∩ D) :=
    (contMDiffOn_extChartAt_symm_add x W.subtypeL).mono inter_subset_right
  -- Along the slice the momentum map is a submersion at `x`; straighten it in a chart `ψ`.
  obtain ⟨ψ, L, hψ0, hψ, -, hψL⟩ :=
    ContMDiffOn.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv
      (h.toIsMomentMap.contMDiff_toContinuousLinearMap.comp_contMDiffOn hφ) hD
      ⟨h0, zero_mem_setOf_extChartAt_add_mem_target x W.subtypeL⟩ (by simp)
      (surjective_mfderiv_comp_extChartAt_symm_add h hsurj hW)
  have hk : finrank ℝ (Fin (2 * r) → ℝ) =
      finrank ℝ (Fin (finrank ℝ W - finrank ℝ (StrongDual ℝ E)) → ℝ) := by
    have h1 : finrank ℝ (a.orbitTangent x) + finrank ℝ W = finrank ℝ E' :=
      Submodule.finrank_add_eq_of_isCompl hW
    have h2 : finrank ℝ (a.orbitTangent x) = finrank ℝ E :=
      InfinitesimalAction.finrank_orbitTangent_of_isotropy_eq_bot _ _ hiso
    have h3 : finrank ℝ (StrongDual ℝ E) = finrank ℝ E :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
        Subspace.dual_finrank_eq
    simp only [Module.finrank_fin_fun]
    omega
  set L' := L.trans ((ContinuousLinearEquiv.refl ℝ (StrongDual ℝ E)).prodCongr
    (ContinuousLinearEquiv.ofFinrankEq hk).symm)
  have hL' : ∀ y ∈ ψ.target, (LinearMap.toContinuousLinearMap (μ (φ (ψ.symm y))) :
      StrongDual ℝ E) = (L' y).1 := by
    intro y hy
    have hy' : y ∈ (ψ.extend 𝓘(ℝ, W)).target := by simpa [OpenPartialHomeomorph.extend_target]
    simpa [L', OpenPartialHomeomorph.extend_coe_symm] using hψL hy'
  obtain ⟨U, hU, hUC, s, hs, hμs, hsinj, hsat, hxsat⟩ := exists_section_of_slice
    (m := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (r := r)
    hD hφ (hinj.mono (prod_mono_right inter_subset_left)) (hloc.isLocalHomeomorphOn.mono
      (prod_mono_right inter_subset_left)) hψ L' hL' hψ0
    ⟨h0, zero_mem_setOf_extChartAt_add_mem_target x W.subtypeL⟩ hC (by rwa [hx0])
  exact ⟨U, hU, hUC, s, hs, hμs, hsinj, hsat, hx0 ▸ hxsat⟩

/-! ### Gluing the local formula over the levels -/

omit [IsManifold 𝓘(ℝ, E') ∞ M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- A commutative Lie group in which every element is an exponential, and the exponentials of the
`2π Rᵢ` are trivial for vectors `Rᵢ` dual to a basis `B` of `𝔤*`, is compact: it is the image of
the box `[0, 2π]ⁿ` under `θ ↦ exp (∑ᵢ θᵢ Rᵢ)`. -/
private theorem compactSpace_of_forall_exists_mulInvariantExp
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1) :
    CompactSpace G := by
  have hc : Continuous fun θ : Fin n → ℝ ↦
      mulInvariantExp (I := I) (G := G) (∑ i, θ i • R i : E) :=
    (contMDiff_mulInvariantExp (I := I) (G := G)).continuous.comp (by fun_prop)
  refine ⟨((isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).image
    hc).of_isClosed_subset isClosed_univ fun g _ ↦ ?_⟩
  have hsub := setOf_smul_subset_image_sectionAngleMap (I := I) (G := G) (M := G) (r := 0)
    (D := ⇑B) (s := fun _ ↦ 1) (U := univ) hexp hper (B.sum_apply_smul_eq_of_dual hRB)
    (B.sum_apply_smul_self_eq_of_dual hRB)
  obtain ⟨⟨θ, _, _⟩, ⟨hθ, -⟩, hg⟩ := hsub (a := g) ⟨g, 0, mem_univ _, by simp⟩
  exact ⟨θ, fun i _ ↦ Ico_subset_Icc_self (hθ i (mem_univ i)), by
    simpa only [sectionAngleMap_apply, smul_eq_mul, mul_one] using hg⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [T2Space G] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] [MulAction G M]
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- A map into the image of a smooth embedding `i`, smooth on an open set `V`, lifts through `i`
to a map smooth on `V`. -/
private theorem contMDiffAt_invFun_comp {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    [Nonempty P] {i : P → M} (hi : Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ i)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M} {V : Set F} (hV : IsOpen V)
    (hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ f V) (hfi : ∀ b ∈ V, f b ∈ range i) {b : F}
    (hb : b ∈ V) :
    ContMDiffAt 𝓘(ℝ, F) IP ∞ (invFun i ∘ f) b ∧ i ∘ (invFun i ∘ f) =ᶠ[𝓝 b] f := by
  have heq : i ∘ (invFun i ∘ f) =ᶠ[𝓝 b] f :=
    Filter.eventually_of_mem (hV.mem_nhds hb) fun b' hb' ↦ invFun_eq (hfi b' hb')
  have hfb := hf.contMDiffAt (hV.mem_nhds hb)
  exact ⟨(ContMDiffAt.iff_comp_isImmersionAt (hi.isImmersion.isImmersionAt _)).2
    ⟨hi.isEmbedding.isInducing.continuousAt_iff.2 (hfb.continuousAt.congr heq.symm),
      hfb.congr_of_eventuallyEq heq⟩, heq⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G] [T2Space G]
  [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- **A slice of a section read in a reduced space.** Let `i : P → M` be a smooth embedding onto
the level `m⁻¹(c)` and `π : P → X` a differentiable map whose fibres lie in orbits, with
`π^* τ = i^* σ`. For a section `s` of `m` over an open set `U`, meeting every orbit at most once,
the slice `b ↦ s (c, b)` read in `X`, `q = π ∘ i⁻¹ ∘ s (c, ·)`, is differentiable and injective
on `{b | (c, b) ∈ U}`, and there it pulls `τ` back to the form the slice pulls `σ` back to. -/
private theorem reducedSlice_spec {m : M → StrongDual ℝ E} {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [Nonempty P]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] {i : P → M}
    {π : P → X} {τ : SmoothTwoForm J X} (hi : Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ i)
    (hπ : MDifferentiable IP J π) (hfib : ∀ p p', π p = π p' → ∃ g : G, g • i p = i p')
    (hτ : TauCeti.mpullback IP J π τ.val = TauCeti.mpullback IP 𝓘(ℝ, E') i σ.val)
    {c : StrongDual ℝ E} (hrange : range i = m ⁻¹' {c})
    {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))} {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, m (s p) = p.1) (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p') :
    MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ invFun i ∘ fun b ↦ s (c, b))
        {b | (c, b) ∈ U} ∧
      InjOn (π ∘ invFun i ∘ fun b ↦ s (c, b)) {b | (c, b) ∈ U} ∧
      ∀ b ∈ {b | (c, b) ∈ U},
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
          TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (π ∘ invFun i ∘ fun b ↦ s (c, b)) τ.val b := by
  have hV : IsOpen {b | (c, b) ∈ U} := hU.preimage (by fun_prop)
  have hsV : ContMDiffOn 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') ∞ (fun b ↦ s (c, b)) {b | (c, b) ∈ U} :=
    hs.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun _ hb ↦ hb
  have hmem (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U) : s (c, b) ∈ range i :=
    hrange ▸ (hμs _ hb : m (s (c, b)) = c)
  have hlift (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U) :=
    contMDiffAt_invFun_comp hi hV hsV hmem (b := b) hb
  refine ⟨fun b hb ↦ (MDifferentiableAt.comp b (hπ _)
    ((hlift b hb).1.mdifferentiableAt (by simp))).mdifferentiableWithinAt,
    fun b hb b' hb' hbb' ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hfib _ _ hbb'
    simp only [comp_apply] at hg
    rw [invFun_eq (hmem b hb), invFun_eq (hmem b' hb')] at hg
    exact congrArg Prod.snd (hinj _ hb _ hb' g hg)
  · have hℓ := (hlift b hb).1.mdifferentiableAt (by simp)
    have hiℓ : MDifferentiableAt IP 𝓘(ℝ, E') i ((invFun i ∘ fun b ↦ s (c, b)) b) :=
      (hi.isImmersion.isImmersionAt _).contMDiffAt.mdifferentiableAt (by simp)
    rw [(hlift b hb).2.symm.mpullback_eq, mpullback_comp_at hℓ hiℓ, ← hτ,
      ← mpullback_comp_at hℓ (hπ _)]

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [T2Space G] [FiniteDimensional ℝ E'] in
/-- **The slices of disjoint invariant pieces of saturations tile a reduced space.** Let
`i : P → M` be a smooth embedding onto the level `m⁻¹(c)` of an invariant map `m`, and `π : P → X`
a differentiable map onto a manifold `X` whose fibres are the orbits, with `π^* τ = i^* σ`. Let
`s k` be sections of `m` over open sets `U k`, meeting every orbit at most once, and `T k` disjoint
measurable invariant sets in their saturations, covering the level. Then the integrals of the
absolute fibre volume densities over the slices `{b | (c, b) ∈ U k, s k (c, b) ∈ T k}` add up to
the Liouville volume of `X`. -/
private theorem tsum_setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_univ
    [T2Space M] [Fact (finrank ℝ E'' = 2 * r)] {m : M → StrongDual ℝ E}
    (hm : ∀ (g : G) (x : M), m (g • x) = m x) {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] {i : P → M} {π : P → X}
    {τ : SmoothTwoForm J X} (hi : Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ i)
    (hπ : MDifferentiable IP J π) (hπsurj : Surjective π)
    (hfib : ∀ p p', π p = π p' ↔ ∃ g : G, g • i p = i p')
    (hτ : TauCeti.mpullback IP J π τ.val = TauCeti.mpullback IP 𝓘(ℝ, E') i σ.val)
    {c : StrongDual ℝ E} (hrange : range i = m ⁻¹' {c})
    {U : ℕ → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ℕ → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} {T : ℕ → Set M} (hU : ∀ k, IsOpen (U k))
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s k) (U k))
    (hμs : ∀ k, ∀ p ∈ U k, m (s k p) = p.1)
    (hinj : ∀ k, ∀ p ∈ U k, ∀ p' ∈ U k, ∀ g : G, g • s k p = s k p' → p = p')
    [MeasurableSpace M] [BorelSpace M] (hT : ∀ k, MeasurableSet (T k))
    (hTG : ∀ k, ∀ g : G, ∀ x ∈ T k, g • x ∈ T k) (hTd : Pairwise (Disjoint on T))
    (hTsat : ∀ k, T k ⊆ {x | ∃ g : G, ∃ p ∈ U k, g • s k p = x})
    (hcover : m ⁻¹' {c} ⊆ ⋃ k, T k) :
    ∑' k, ∫⁻ b in {b | (c, b) ∈ U k ∧ s k (c, b) ∈ T k},
        ENNReal.ofReal |σ.fiberVolumeDensity r (s k) (c, b)| = τ.liouvilleMeasure r univ := by
  have hmem (k : ℕ) (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U k) : s k (c, b) ∈ range i :=
    hrange ▸ (hμs k _ hb : m (s k (c, b)) = c)
  rcases isEmpty_or_nonempty P with hP | hP
  · -- Over an empty level the slices and the reduced space are empty.
    have : IsEmpty X := ⟨fun y ↦ isEmptyElim (hπsurj y).choose⟩
    have hW (k : ℕ) : {b | (c, b) ∈ U k ∧ s k (c, b) ∈ T k} = ∅ :=
      eq_empty_of_forall_notMem fun b hb ↦ isEmptyElim (hmem k b hb.1).choose
    simp [hW, univ_eq_empty_iff.2 ‹IsEmpty X›]
  have hq (k : ℕ) := reducedSlice_spec (r := r) (σ := σ) hi hπ (fun p p' ↦ (hfib p p').1) hτ
    hrange (hU k) (hs k) (hμs k) (hinj k)
  have hV (k : ℕ) : IsOpen {b | (c, b) ∈ U k} := (hU k).preimage (by fun_prop)
  have hc : Continuous fun b : Fin (2 * r) → ℝ ↦ (c, b) := by fun_prop
  have hV (k : ℕ) : IsOpen {b | (c, b) ∈ U k} := (hU k).preimage hc
  have hW (k : ℕ) : MeasurableSet {b | (c, b) ∈ U k ∧ s k (c, b) ∈ T k} :=
    (ContinuousOn.measurableSet_preimage_inter (s := {b | (c, b) ∈ U k})
      ((hs k).continuousOn.comp hc.continuousOn fun _ hb ↦ hb) (hV k).measurableSet (hT k)).congr
        (ext fun _ ↦ and_comm)
  have hiℓ (k : ℕ) (b : Fin (2 * r) → ℝ) (hb : (c, b) ∈ U k) :
      i (invFun i (s k (c, b))) = s k (c, b) := invFun_eq (hmem k b hb)
  -- Each slice integral is the reduced volume of the image of the slice in `X`.
  rw [tsum_congr fun k ↦ SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image
    (hV k) (fun b hb ↦ ((hs k).contMDiffAt ((hU k).mem_nhds hb)).mdifferentiableAt (by simp))
    (hq k).1 (hq k).2.1 (hq k).2.2 (hW k) fun _ hb ↦ hb.1, ← measure_iUnion]
  · congr 1
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨p, rfl⟩ := hπsurj y
    have hpc : i p ∈ m ⁻¹' {c} := hrange ▸ mem_range_self p
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover hpc)
    obtain ⟨g, ⟨c', b⟩, hp', hgp'⟩ := hTsat k hk
    obtain rfl : c' = c := by
      have h1 := hμs k _ hp'
      rw [← hm g, hgp'] at h1
      exact h1.symm.trans hpc
    refine mem_iUnion.2 ⟨k, b, ⟨hp', by simpa [← hgp'] using hTG k g⁻¹ _ hk⟩, (hfib _ _).2 ⟨g, ?_⟩⟩
    rw [comp_apply, hiℓ k b hp', hgp']
  · intro k l hkl
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ ⟨b', hb', hbb'⟩
    obtain ⟨g, hg⟩ := (hfib _ _).1 hbb'
    simp only [comp_apply] at hg
    rw [hiℓ l b' hb'.1, hiℓ k b hb.1] at hg
    exact Set.disjoint_left.1 (hTd hkl) hb.2 (hg ▸ hTG l g _ hb'.2)
  · exact fun k ↦ (hW k).image_of_continuousOn_injOn ((hq k).1.continuousOn.mono fun _ hb ↦ hb.1)
      ((hq k).2.1.mono fun _ hb ↦ hb.1)

/-- **Countably many sections cover the free regular part.** If every point over an open set `C`
of values has trivial stabilizer under a proper action, then countably many sections of the
momentum map over open sets of parameters with first coordinates in `C`, each meeting every orbit
at most once, have open saturations covering `μ⁻¹(C)`. -/
private theorem exists_seq_section [T2Space M] [SecondCountableTopology M] [ProperSMul G M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (hdim : finrank ℝ E' = 2 * r + 2 * finrank ℝ E) {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    (hne : {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C}.Nonempty) :
    ∃ (U : ℕ → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ)))
      (s : ℕ → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M),
      (∀ k, IsOpen (U k)) ∧ (∀ k, ∀ p ∈ U k, p.1 ∈ C) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s k) (U k)) ∧
      (∀ k, ∀ p ∈ U k, (LinearMap.toContinuousLinearMap (μ (s k p)) : StrongDual ℝ E) = p.1) ∧
      (∀ k, ∀ p ∈ U k, ∀ p' ∈ U k, ∀ g : G, g • s k p = s k p' → p = p') ∧
      (∀ k, IsOpen {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) ∧
      ⋃ k, {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y} =
        {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} := by
  choose U hU hUC s hs hμs hinj hopen hmem using
    fun x : {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} ↦
      h.exists_section_mem_isOpen_saturation (r := r) hσ hdim (hfree x x.property) hC
        x.property
  have hall : ⋃ x, {y | ∃ g : G, ∃ p ∈ U x, g • s x p = y} =
      {x | (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C} := by
    refine Subset.antisymm (iUnion_subset fun x ↦ ?_) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hmem _⟩
    rintro _ ⟨g, p, hp, rfl⟩
    rw [mem_ofPred_eq, h.apply_smul_eq, hμs x p hp]
    exact hUC x p hp
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable _ hopen
  obtain ⟨f, rfl⟩ := hTc.exists_eq_range (by
    obtain ⟨y, hy⟩ := hne
    rw [← hall, ← hTU] at hy
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 hy
    exact ⟨x, hx⟩)
  refine ⟨fun k ↦ U (f k), fun k ↦ s (f k), fun k ↦ hU _, fun k ↦ hUC _, fun k ↦ hs _,
    fun k ↦ hμs _, fun k ↦ hinj _, fun k ↦ hopen _, ?_⟩
  rw [← hall, ← hTU, biUnion_range]

/-- **Gluing the local formula over disjoint pieces of saturations.** Let `T k` be disjoint
measurable invariant sets, each in the saturation of a section `s k` as in
`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`.
The pushforward along the momentum map of the Liouville measure of their union is the image under
`a ↦ ∑ⱼ aⱼ Bⱼ` of Lebesgue measure with density `(2π)ⁿ` times the sum over `k` of the integrals of
`|J|` over the slices `{b | (c, b) ∈ U k, s k (c, b) ∈ T k}` of the level `c = ∑ⱼ aⱼ Bⱼ`. -/
private theorem map_liouvilleMeasure_restrict_iUnion_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {U : ℕ → Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}
    {s : ℕ → StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : ∀ k, IsOpen (U k))
    (hs : ∀ k, ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ (s k) (U k))
    (hμs : ∀ k, ∀ p ∈ U k, (LinearMap.toContinuousLinearMap (μ (s k p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ k, ∀ p ∈ U k, MulAction.stabilizer G (s k p) = ⊥)
    (hinj : ∀ k, ∀ p ∈ U k, ∀ p' ∈ U k, ∀ g : G, g • s k p = s k p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {T : ℕ → Set M}
    (hT : ∀ k, MeasurableSet (T k)) (hTG : ∀ k, ∀ g : G, ∀ x ∈ T k, g • x ∈ T k)
    (hTd : Pairwise (Disjoint on T))
    (hTsat : ∀ k, T k ⊆ {x | ∃ g : G, ∃ p ∈ U k, g • s k p = x}) :
    ((σ.liouvilleMeasure N).restrict (⋃ k, T k)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦ ∑' k,
          ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U k ∧ s k (∑ j, a j • B j, b) ∈ T k},
            ENNReal.ofReal |σ.fiberVolumeDensity r (s k) (∑ j, a j • B j, b)|).map
          fun a ↦ ∑ j, a j • B j := by
  have hμ : Measurable fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.measurable
  have hL : Measurable fun a : Fin n → ℝ ↦ ∑ j, a j • B j :=
    (by fun_prop : Continuous fun a : Fin n → ℝ ↦ ∑ j, a j • B j).measurable
  have hk (k : ℕ) := h.map_liouvilleMeasure_restrict_inter_eq_withDensity B (hU k) (hs k)
    (hμs k) (hfree k) (hinj k) hexp hRB hper hlat hN (hT k) (hTG k)
  rw [Measure.restrict_iUnion hTd hT, Measure.map_sum hμ.aemeasurable]
  ext1 A hA
  rw [Measure.sum_apply _ hA, smul_apply, Measure.map_apply hL hA,
    withDensity_apply _ (hL hA), smul_eq_mul, lintegral_tsum fun k ↦
      (SmoothTwoForm.aemeasurable_setLIntegral_fiberVolumeDensity σ B (hU k) (hs k)
        (hT k)).restrict, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hk' := hk k
  rw [inter_eq_right.2 (hTsat k)] at hk'
  rw [hk', smul_apply, Measure.map_apply hL hA, withDensity_apply _ (hL hA), smul_eq_mul]

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
/-- If no point has momentum in `C`, then every reduced space over `C` is empty: the indicator of
`C` weighted by the reduced volumes vanishes. -/
private theorem indicator_liouvilleMeasure_univ_eq_zero [Fact (finrank ℝ E'' = 2 * r)]
    {m : M → StrongDual ℝ E} {C : Set (StrongDual ℝ E)}
    {P : StrongDual ℝ E → Type*} {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)]
    [∀ c, ChartedSpace H'' (X c)] [∀ c, IsManifold J ∞ (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hrange : ∀ c ∈ C, range (i c) = m ⁻¹' {c}) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hne : m ⁻¹' C = ∅) (c : StrongDual ℝ E) :
    C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) c = 0 := by
  refine indicator_apply_eq_zero.2 fun hc ↦ ?_
  have : IsEmpty (X c) := ⟨fun y ↦ by
    obtain ⟨p, -⟩ := hπsurj c hc y
    have hp := hrange c hc ▸ mem_range_self (f := i c) p
    exact hne.subset (show _ ∈ C from (mem_singleton_iff.1 hp).symm ▸ hc)⟩
  rw [univ_eq_empty_iff.2 this, measure_empty]

/-- **The Duistermaat–Heckman measure over free regular values.** Let `μ` be the momentum map of
Hamiltonian torus data for a nondegenerate two-form `σ` on a Lindelöf manifold `M` of dimension
`2N`, `B` a basis of `𝔤*` dual to generators `R` of the period lattice, and `C` an open set of
values over which the action is free. For each `c ∈ C` let `i c : P c → M` be a smooth embedding
onto the level `μ⁻¹(c)`, and `π c : P c → X c` a differentiable surjection onto a manifold of
dimension `2r = 2N - 2n` whose fibres are the orbits, with `(π c)^* (τ c) = (i c)^* σ`: `X c` is
the reduced space with its reduced form `τ c`. Then the Duistermaat–Heckman measure restricted to
`C` is the lattice-normalised Lebesgue measure, the image of Lebesgue measure under
`a ↦ ∑ⱼ aⱼ Bⱼ`, with density `c ↦ (2π)ⁿ vol(X c, τ c)`. -/
theorem duistermaatHeckmanMeasure_restrict_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    {P : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (P c)] [∀ c, ChartedSpace HP (P c)]
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)] {i : ∀ c, P c → M}
    {π : ∀ c, P c → X c} {τ : ∀ c, SmoothTwoForm J (X c)}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E') ∞ (i c))
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c})
    (hπ : ∀ c ∈ C, MDifferentiable IP J (π c)) (hπsurj : ∀ c ∈ C, Surjective (π c))
    (hfib : ∀ c ∈ C, ∀ p p', π c p = π c p' ↔ ∃ g : G, g • i c p = i c p')
    (hτ : ∀ c ∈ C, TauCeti.mpullback IP J (π c) (τ c).val =
      TauCeti.mpullback IP 𝓘(ℝ, E') (i c) σ.val) :
    (σ.duistermaatHeckmanMeasure N
        fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) (∑ j, a j • B j)).map
          fun a ↦ ∑ j, a j • B j := by
  have hμ : Continuous fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def,
    Measure.restrict_map hμ.measurable hC.measurableSet]
  rcases eq_empty_or_nonempty
    ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' C) with hne | hne
  · have h0 : (fun a : Fin n → ℝ ↦
        C.indicator (fun c ↦ (τ c).liouvilleMeasure r univ) (∑ j, a j • B j)) = 0 :=
      funext fun a ↦ indicator_liouvilleMeasure_univ_eq_zero (J := J) hrange hπsurj hne _
    rw [hne, Measure.restrict_empty, Measure.map_zero, h0, withDensity_zero, Measure.map_zero,
      smul_zero]
  have : CompactSpace G := compactSpace_of_forall_exists_mulInvariantExp B hexp hRB hper
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E')) ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have hdim : finrank ℝ E' = 2 * r + 2 * finrank ℝ E := by
    rw [Fact.out (p := finrank ℝ E' = 2 * N), ← hN, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := E) (F' := ℝ)).finrank_eq.symm.trans Subspace.dual_finrank_eq,
      Module.finrank_eq_card_basis B, Fintype.card_fin]
    ring
  have := ChartedSpace.secondCountable_of_lindelof E' M
  obtain ⟨U, s, hU, hUC, hs, hμs, hinj, hopen, hcov⟩ := exists_seq_section h hσ hdim hC hfree hne
  -- Disjoint invariant pieces of the saturations of the sections tile the preimage of `C`.
  have hsat (k : ℕ) (g : G) (x : M) (hx : x ∈ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) :
      g • x ∈ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y} := by
    obtain ⟨g', p, hp, rfl⟩ := hx
    exact ⟨g * g', p, hp, mul_smul g g' _⟩
  have hTG (k : ℕ) (g : G) (x : M) (hx : x ∈ disjointed
      (fun k ↦ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) k) :
      g • x ∈ disjointed (fun k ↦ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) k := by
    rw [disjointed_eq_inter_compl] at hx ⊢
    simp only [mem_inter_iff, mem_iInter₂, mem_compl_iff] at hx ⊢
    exact ⟨hsat k g x hx.1, fun l hl hgx ↦ hx.2 l hl (by simpa using hsat l g⁻¹ _ hgx)⟩
  have hTU : ⋃ k, disjointed (fun k ↦ {y | ∃ g : G, ∃ p ∈ U k, g • s k p = y}) k =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' C :=
    iUnion_disjointed.trans hcov
  have hTm := MeasurableSet.disjointed fun k ↦ (hopen k).measurableSet
  rw [← hTU, map_liouvilleMeasure_restrict_iUnion_eq_withDensity h B hU hs hμs
    (fun k p hp ↦ hfree _ (by rw [hμs k p hp]; exact hUC k p hp)) hinj hexp hRB hper hlat hN hTm
    hTG (disjoint_disjointed _) (disjointed_subset _)]
  refine congrArg _ (congrArg _ (congrArg _ (funext fun a ↦ ?_)))
  by_cases ha : ∑ j, a j • B j ∈ C
  · rw [indicator_of_mem ha]
    exact tsum_setLIntegral_fiberVolumeDensity_eq_liouvilleMeasure_univ
      (m := fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
      (fun g x ↦ by simp only [h.apply_smul_eq]) (hi _ ha) (hπ _ ha) (hπsurj _ ha) (hfib _ ha)
      (hτ _ ha) (hrange _ ha) hU hs hμs hinj hTm hTG (disjoint_disjointed _)
      (disjointed_subset _) ((preimage_mono (singleton_subset_iff.2 ha)).trans hTU.symm.subset)
  · rw [indicator_of_notMem ha]
    exact tsum_eq_zero_iff.2 fun k ↦ setLIntegral_measure_zero _ _
      (measure_mono_null (fun b hb ↦ (ha (hUC k _ hb.1)).elim) measure_empty)

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
