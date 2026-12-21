/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedVolume
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LevelFlow
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Symmetry

/-!
# The Duistermaat–Heckman density is polynomial on star-shaped sets of free values

Let a commutative Lie group `G` of dimension `n`, every element of which is an exponential, such as
a torus, act smoothly on a manifold `M` of dimension `2N = 2 (r + n)`, preserving a symplectic form
`σ`, with momentum map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`) which is proper.
Let `B` be a basis of `𝔤*` dual to generators `R` of the period lattice of the exponential map, and
let `U ⊆ 𝔤*` be an open set of values over which the action is free, star-shaped around a value
`c₀` whose level is connected, such as a convex subset of a chamber containing `c₀`. This file
proves that the Duistermaat–Heckman measure restricted to `U` has a polynomial density of total
degree at most `r = dim M / 2 - n` with respect to the lattice-normalised Lebesgue measure: in the
coordinates `a` of `c = ∑ⱼ aⱼ Bⱼ` there is a polynomial `Q` with

`μ_* |σᴺ / N!| = (2π)ⁿ Q(a) da` over `U`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`).

All the levels over `U` are presented by the regular level `L₀ = μ⁻¹(c₀)`: the equivariant
transport of levels along the segment `[c₀, c]`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`)
gives a `G`-equivariant smooth embedding of `L₀` onto each level `μ⁻¹(c)`, whose reduced form is a
symplectic form `τ_c` on the one orbit space `L₀ ⧸ G`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback`).
The Duistermaat–Heckman density over free values is `(2π)ⁿ` times the Liouville volume of `τ_c`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity_orbitRelQuotient`),
and these volumes are given over `U` by one polynomial of total degree at most `r`, through the
curvature of a connection on the principal bundle `L₀ → L₀ ⧸ G`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval`).

The connectedness of the level over `c₀` is a hypothesis; that the critical values of `μ` form a
null set is not part of this file.

## Main results

The result is in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity`: over an open set of
  free values, star-shaped around a value with connected level, the Duistermaat–Heckman measure has
  a polynomial density of total degree at most `dim M / 2 - n` with respect to the
  lattice-normalised Lebesgue measure.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type u} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {n r : ℕ} {R : Fin n → E}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The reduced symplectic form of a presentation of a level.** Let `G` act smoothly, freely and
properly on a manifold `Z`, and let `i : Z → M` be a `G`-equivariant smooth embedding into the level
`μ⁻¹(c)` whose tangent images are the kernels of `dμ`. Then the orbit space `Z ⧸ G`, with the
manifold structure of the quotient manifold theorem, carries a symplectic form `τ` with
`π^* τ = i^* σ` for the orbit map `π : Z → Z ⧸ G`. -/
private theorem exists_isSymplectic_mpullback_quotientMk_eq (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [FiniteDimensional ℝ EZ] [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
    [IZ.Boundaryless] [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
    [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z] [ProperSMul G Z] [IsCancelSMul G Z] {i : Z → M}
    (hi : Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ i) (hiG : ∀ (g : G) z, i (g • z) = g • i z)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} (hμi : ∀ z, μ (i z) = c)
    (hrange : ∀ z, LinearMap.range (mfderiv IZ 𝓘(ℝ, E') i z).toLinearMap =
      LinearMap.ker (h.differential (i z))) :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IZ Z
    ∃ τ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
        (MulAction.orbitRel.Quotient G Z),
      τ.IsSymplectic ∧
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Z))
            (ProperSMul.contMDiff_quotientMk (I := I) (G := G) (I' := IZ) (M := Z)) τ =
          SmoothForm.mpullback i hi.contMDiff σ := by
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G IZ Z
  have hc : lieAnnihilator ℝ (GroupLieAlgebra I G) c = ⊤ :=
    Module.Dual.lieAnnihilator_eq_top_of_mem_invariants fun g ↦ by
      rw [Lie.coadjointRepresentation_eq_one, one_apply_eq_self]
  -- The vertical vectors of `Z → Z ⧸ G` are the orbit directions, which `di` sends injectively
  -- onto the orbit directions of `M`.
  have hker (z : Z) : (mfderiv IZ 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
      (Quotient.mk (MulAction.orbitRel G Z)) z).ker =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) c).toSubmodule.map
        ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).eval (i z))).comap
        (mfderiv IZ 𝓘(ℝ, E') i z).toLinearMap := by
    rw [ProperSMul.ker_mfderiv_quotientMk, hc, LieSubalgebra.top_toSubmodule, Submodule.map_top]
    have hfund (ξ : GroupLieAlgebra I G) :
        mfderiv IZ 𝓘(ℝ, E') i z (fundamentalVectorField IZ ξ z) =
          fundamentalVectorField 𝓘(ℝ, E') ξ (i z) :=
      mfderiv_fundamentalVectorField_of_map_smul ((hi.contMDiff z).mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (n := 1) z).mdifferentiableAt one_ne_zero) (hiG · z) ξ
    ext v
    simp only [Submodule.mem_comap, LinearMap.mem_range, InfinitesimalAction.mem_orbitTangent_iff,
      InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ ▸ (hfund ξ).symm⟩,
      fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hi.isImmersion.mfderiv_injective (by simp) z ((hfund ξ).trans hξ)⟩⟩
  obtain ⟨τ, hτ, -⟩ := h.toIsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback
    hσ h.mpullback_smul hi.contMDiff hμi hrange
    (ProperSMul.isSubmersion_quotientMk (I := I) (G := G) (I' := IZ) (M := Z))
    Quotient.mk_surjective hker (fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I) g)
    (fun g z ↦ Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit z g)))
    (fun z z' hzz' ↦
      MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hzz'.symm)))
    id hiG
  exact ⟨τ, hτ⟩

omit [LieGroup I ∞ G] [TopologicalSpace M] [MulAction G M] in
/-- The level of `μ` over a continuous linear functional `c` on `𝔤` is its level over `c` read as a
linear functional. -/
private theorem preimage_toContinuousLinearMap_symm (c : StrongDual ℝ E) :
    μ ⁻¹' {(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := GroupLieAlgebra I G)
      (F' := ℝ)).symm c} =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} :=
  Set.ext fun _ ↦ LinearEquiv.eq_symm_apply _

omit [LieGroup I ∞ G] in
/-- Read as a set of linear functionals, a set `U` of continuous linear functionals on `𝔤` which is
star-shaped around `c₀` is star-shaped around `c₀`, and it contains the points of `U`. -/
private theorem starConvex_preimage_toContinuousLinearMap {c₀ : StrongDual ℝ E}
    {U : Set (StrongDual ℝ E)} (hU : StarConvex ℝ c₀ U) :
    StarConvex ℝ ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := GroupLieAlgebra I G)
      (F' := ℝ)).symm c₀) {c | (LinearMap.toContinuousLinearMap c : StrongDual ℝ E) ∈ U} ∧
    ∀ c ∈ U, (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := GroupLieAlgebra I G)
      (F' := ℝ)).symm c ∈ {c | (LinearMap.toContinuousLinearMap c : StrongDual ℝ E) ∈ U} := by
  let φ := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := GroupLieAlgebra I G) (F' := ℝ)
  have hφ (c : StrongDual ℝ E) : (φ (φ.symm c) : StrongDual ℝ E) = c := φ.apply_symm_apply c
  refine ⟨StarConvex.linear_preimage φ.toLinearMap ?_, fun c hc ↦ ?_⟩
  · change StarConvex ℝ (φ (φ.symm c₀) : StrongDual ℝ E) U
    rwa [hφ]
  · change (φ (φ.symm c) : StrongDual ℝ E) ∈ U
    rwa [hφ]

/-- **Vectors dual to a basis of `𝔤*` form a basis of `𝔤`.** -/
private theorem exists_basis_coe_eq (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0) : ∃ b : Basis (Fin n) ℝ E, ⇑b = R := by
  have hE : finrank ℝ E = n :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
      Subspace.dual_finrank_eq).symm.trans ((finrank_eq_card_basis B).trans (Fintype.card_fin n))
  refine ⟨basisOfTopLeSpanOfCardEqFinrank R (fun ξ _ ↦ ?_) (by rw [Fintype.card_fin, hE]),
    coe_basisOfTopLeSpanOfCardEqFinrank _ _ _⟩
  rw [← B.sum_apply_smul_eq_of_dual hRB ξ]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

omit [LieGroup I ∞ G] [MulAction G M] in
/-- **A proper momentum map has proper coordinates.** Read in the basis `b = R` of `𝔤` dual to a
basis `B` of `𝔤*`, a momentum map which is proper into `𝔤*` has proper coordinates. -/
private theorem isProperMap_apply_basis (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0) {b : Basis (Fin n) ℝ E} (hb : ⇑b = R)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) :
    IsProperMap fun x i ↦ μ x (b i) := by
  have hrepr (y : StrongDual ℝ E) : B.equivFun y = fun j ↦ y (R j) := by
    conv_lhs => rw [← B.sum_apply_smul_self_eq_of_dual hRB y, ← B.equivFun_symm_apply]
    exact B.equivFun.apply_symm_apply _
  have hcoord : (fun x i ↦ μ x (b i)) = B.equivFunL ∘
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
    funext x i
    rw [comp_apply, Basis.equivFunL_apply, ← Basis.equivFun_apply, hrepr]
    exact congrArg (μ x) (congrFun hb i)
  rw [hcoord]
  exact B.equivFunL.toHomeomorph.isProperMap.comp hμp

/-- **A free compact level presents itself.** If `G` is compact and acts freely on a compact level
`μ⁻¹(c)`, the level is a compact manifold `Z`, modelled on `ℝᵐ` for `m = dim M - dim 𝔤`, on which
`G` acts smoothly, freely and properly, with a `G`-equivariant smooth embedding onto `μ⁻¹(c)`. -/
private theorem exists_level [T2Space M] [CompactSpace G] (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsNondegenerate) {c : StrongDual ℝ E}
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = c →
      MulAction.stabilizer G x = ⊥)
    (hc : IsCompact ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c}))
    {m : ℕ} (hm : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = m) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : ChartedSpace (Fin m → ℝ) Z)
      (_ : IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ Z) (_ : MulAction G Z)
      (_ : ContMDiffSMul I 𝓘(ℝ, Fin m → ℝ) ∞ G Z) (_ : ProperSMul G Z) (_ : IsCancelSMul G Z)
      (_ : CompactSpace Z) (i : Z → M), Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, E') ∞ i ∧
        (∀ (g : G) z, i (g • z) = g • i z) ∧
        range i = (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} := by
  obtain ⟨c', hc'⟩ : ∃ c', μ ⁻¹' {c'} =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} :=
    ⟨_, preimage_toContinuousLinearMap_symm c⟩
  have hfree' (x : M) (hx : μ x = c') : MulAction.stabilizer G x = ⊥ :=
    hfree x (hc'.subset (show x ∈ μ ⁻¹' {c'} from hx))
  have hreg (x : M) (hx : μ x = c') : Surjective (h.differential x) :=
    h.differential_surjective_of_stabilizer_eq_bot (hσ.nondegenerate_bilinFormAt x) (hfree' x hx)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, E')) ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  let _ := h.levelSubMulActionChartedSpace c' hreg hm
  let _ := h.levelMulAction c' h.apply_smul_eq
  have hrange : range (Subtype.val : h.levelSubMulAction c' → M) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} := by
    rw [Subtype.range_coe, h.coe_levelSubMulAction, hc']
  exact ⟨h.levelSubMulAction c', inferInstance, inferInstance,
    h.isManifold_levelSubMulAction hreg hm, inferInstance,
    h.contMDiffSMul_levelMulAction c' (IL := I) h.apply_smul_eq hreg hm,
    h.properSMul_levelMulAction (c := c') h.apply_smul_eq,
    h.isCancelSMul_levelMulAction h.apply_smul_eq hfree',
    isCompact_iff_compactSpace.1 (by rwa [h.coe_levelSubMulAction, hc']), Subtype.val,
    h.isSmoothEmbedding_coe_levelSubMulAction hreg hm, h.coe_smul_levelMulAction h.apply_smul_eq,
    hrange⟩

/-- **One presentation of a level presents all the levels over a star-shaped set of regular
values.** Let `G` be compact, `μ` proper, read in a basis `b` of `𝔤`, and `dμ` surjective over a set
`U` of values star-shaped around `c₀`. Let `G` act smoothly, freely and properly on a manifold `Z`,
presented as the level over `c₀` by a `G`-equivariant smooth embedding. Then for every `c ∈ U`
there are a `G`-equivariant smooth embedding `i : Z → M` onto the level `μ⁻¹(c)` and a symplectic
form `τ` on `Z ⧸ G` with `π^* τ = i^* σ` for the orbit map `π : Z → Z ⧸ G`. -/
private theorem exists_isSmoothEmbedding_isSymplectic [T2Space M] [CompactSpace G]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (b : Basis (Fin n) ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    {c₀ : StrongDual ℝ E} {U : Set (StrongDual ℝ E)} (hU : StarConvex ℝ c₀ U)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      Surjective (h.differential x))
    {m : ℕ} (hm : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = m) {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace (Fin m → ℝ) Z] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ Z]
    [MulAction G Z] [ContMDiffSMul I 𝓘(ℝ, Fin m → ℝ) ∞ G Z] [ProperSMul G Z] [IsCancelSMul G Z]
    {i₀ : Z → M}
    (hi₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, E') ∞ i₀)
    (hi₀G : ∀ (g : G) z, i₀ (g • z) = g • i₀ z)
    (hi₀μ : range i₀ = (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c₀})
    (c : StrongDual ℝ E) :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G 𝓘(ℝ, Fin m → ℝ) Z
    ∃ (i : Z → M) (τ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E (Fin m → ℝ))
        (MulAction.orbitRel.Quotient G Z)),
      c ∈ U → ∃ hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, E') ∞ i,
        (∀ (g : G) z, i (g • z) = g • i z) ∧
        range i = (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c} ∧
        τ.IsSymplectic ∧
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Z))
            (ProperSMul.contMDiff_quotientMk (I := I) (G := G) (I' := 𝓘(ℝ, Fin m → ℝ)) (M := Z)) τ =
          SmoothForm.mpullback i hi.contMDiff σ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SigmaCompactSpace M := hμp.sigmaCompactSpace
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G 𝓘(ℝ, Fin m → ℝ) Z
  by_cases hc : c ∈ U
  swap
  · exact ⟨i₀, 0, fun hc' ↦ absurd hc' hc⟩
  -- Read the values as linear functionals: the segment from `c₀` to `c` consists of regular values.
  let φ := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := GroupLieAlgebra I G) (F' := ℝ)
  obtain ⟨hU', hmem⟩ := starConvex_preimage_toContinuousLinearMap (I := I) (G := G) hU
  have hseg (x : M) (hx : μ x ∈ segment ℝ (φ.symm c₀) (φ.symm c)) : Surjective (h.differential x) :=
    hreg x (hU'.segment_subset (hmem c hc) hx)
  have hreg₁ (x : M) (hx : μ x = φ.symm c) := hseg x (hx ▸ right_mem_segment ℝ _ _)
  -- Carry `Z` onto the level `μ⁻¹(c)` by an equivariant diffeomorphism.
  let _ := h.levelSubMulActionChartedSpace (φ.symm c) hreg₁ hm
  let _ := h.levelMulAction (φ.symm c) h.apply_smul_eq
  have := h.isManifold_levelSubMulAction hreg₁ hm
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hm
  obtain ⟨e, -, he, -⟩ := h.toIsMomentMap.exists_equivariant_diffeomorph_and_homotopy
    h.apply_smul_eq b hμp hseg hi₀ hemb hi₀G (h.coe_smul_levelMulAction h.apply_smul_eq)
    (hi₀μ.trans (preimage_toContinuousLinearMap_symm (μ := μ) c₀).symm)
    (by rw [Subtype.range_coe, h.coe_levelSubMulAction])
  have hi := isSmoothEmbedding_comp_diffeomorph e hemb
  have hiG (g : G) (z : Z) : (Subtype.val ∘ e) (g • z) = g • (Subtype.val ∘ e) z := by
    rw [comp_apply, comp_apply, he, h.coe_smul_levelMulAction]
  obtain ⟨τ, hτ, hτσ⟩ := exists_isSymplectic_mpullback_quotientMk_eq h hσ hi hiG (c := φ.symm c)
    (fun z ↦ h.mem_levelSubMulAction.1 (e z).property) fun z ↦ by
      rw [(e.isLocalDiffeomorph _).range_mfderiv_comp (by simp)]
      exact h.range_mfderiv_coe_levelSubMulAction hreg₁ hm (e z)
  refine ⟨_, τ, fun _ ↦ ⟨hi, hiG, ?_, hτ, hτσ⟩⟩
  rw [range_comp, EquivLike.range_eq_univ, image_univ, Subtype.range_coe, h.coe_levelSubMulAction]
  exact preimage_toContinuousLinearMap_symm c

/-- **The reduced volumes of a torus action are polynomial over a star-shaped set of regular
values.** Let `G` be compact, `μ` proper, read in a basis `b` of `𝔤`, and `dμ` surjective over a set
`U` of values star-shaped around a value `c₀` with connected level. Let the levels `μ⁻¹(c)`,
`c ∈ U`, be presented by `G`-equivariant smooth embeddings `i c : Z → M` of one compact manifold `Z`
on which `G` acts smoothly and freely, with symplectic reduced forms `τ c` on `Z ⧸ G` of dimension
`2 r`. Then the Liouville volumes of the `τ c` are given over `U` by one polynomial of total degree
at most `r` in the coordinates `c (b j)`. -/
private theorem exists_totalDegree_le_liouvilleMeasure_univ_eq [T2Space M] [CompactSpace G]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsClosed) (b : Basis (Fin n) ℝ (GroupLieAlgebra I G))
    (hμp : IsProperMap fun x i ↦ μ x (b i)) {c₀ : StrongDual ℝ E} {U : Set (StrongDual ℝ E)}
    (hU : StarConvex ℝ c₀ U)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      Surjective (h.differential x))
    (hlevel : IsPreconnected
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c₀}))
    {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
    [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z]
    [ProperSMul G Z] [IsCancelSMul G Z] [CompactSpace Z]
    [MeasurableSpace (MulAction.orbitRel.Quotient G Z)]
    [BorelSpace (MulAction.orbitRel.Quotient G Z)]
    [Fact (finrank ℝ (ProperSMul.QuotientModelSpace E EZ) = 2 * r)] {i : StrongDual ℝ E → Z → M}
    (hi : ∀ c ∈ U, Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ (i c))
    (hiG : ∀ c ∈ U, ∀ (g : G) z, i c (g • z) = g • i c z)
    (hiμ : ∀ c ∈ U, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c}) :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IZ Z
    ∀ {τ : StrongDual ℝ E → SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
        (MulAction.orbitRel.Quotient G Z)},
      (∀ c ∈ U, (τ c).IsSymplectic) →
      (∀ c (hc : c ∈ U), SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Z))
          (ProperSMul.contMDiff_quotientMk (I := I) (G := G) (I' := IZ) (M := Z)) (τ c) =
        SmoothForm.mpullback (i c) (hi c hc).contMDiff σ) →
      ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ r ∧ ∀ c ∈ U,
        (τ c).liouvilleMeasure r univ = ENNReal.ofReal (MvPolynomial.eval (fun j ↦ c (b j)) Q) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SigmaCompactSpace M := hμp.sigmaCompactSpace
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G IZ Z
  intro τ hτ hτσ
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, fun _ h ↦ (Set.notMem_empty _ h).elim⟩
  have hc₀ := hU.mem hne
  let φ := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := GroupLieAlgebra I G) (F' := ℝ)
  have hφ (c : StrongDual ℝ E) : (φ (φ.symm c) : StrongDual ℝ E) = c := φ.apply_symm_apply c
  obtain ⟨hU', hmem⟩ := starConvex_preimage_toContinuousLinearMap (I := I) (G := G) hU
  -- A connection on `Z → Z ⧸ G` and the curvature components it gives on `Z ⧸ G`.
  let _ := ProperSMul.orbitRelFiberBundle I G IZ Z
  have := ProperSMul.contMDiffFiberBundle_orbitRelFiber (I := I) (G := G) (I' := IZ) (M := Z)
  have := ProperSMul.principalBundle_orbitRelFiber (I := I) (G := G) (I' := IZ) (M := Z)
  obtain ⟨A, hA⟩ := PrincipalBundle.exists_isConnectionForm (B := MulAction.orbitRel.Quotient G Z)
    (G := G) (IB := 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)) (IG := I) (P := orbitRelFiber G Z)
  have hβ (a b : GroupLieAlgebra I G) : (0 : E →L[ℝ] E →L[ℝ] E) a b = ⁅a, b⁆ := by
    rw [trivial_lie_zero]
    rfl
  have hcoadj (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (g : G) :
      Lie.coadjointRepresentation ℝ I G g ν = ν := by
    rw [Lie.coadjointRepresentation_eq_one, one_apply_eq_self]
  choose F hF using fun j ↦
    (ProperSMul.existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature hA hβ
      (hcoadj (b.coord j))).exists
  -- The reduced volumes, indexed by linear functionals, are polynomial.
  obtain ⟨Q, hQ, hQτ⟩ := h.toIsMomentMap.exists_totalDegree_le_liouvilleMeasure_real_univ_eq_eval
    hσ h.mpullback_smul h.apply_smul_eq b hμp
    hU' hreg (fun c _ ↦ hcoadj _)
    (hi _ hc₀) (hiG _ hc₀)
    ((hiμ _ hc₀).trans (preimage_toContinuousLinearMap_symm (μ := μ) c₀).symm)
    ((preimage_toContinuousLinearMap_symm (μ := μ) c₀).symm ▸ hlevel) hA hβ (n := r)
    (P := fun _ ↦ Z) (i := fun c ↦ i (φ c)) (fun c hc ↦ hi (φ c) hc) (fun c hc ↦ hiG (φ c) hc)
    (fun c hc ↦ (hiμ (φ c) hc).trans (preimage_toContinuousLinearMap_symm (μ := μ) (φ c)).symm)
    (SmoothForm.mem_closedForms_iff_isClosed.2 (hτ _ hc₀).isClosed) (hτ _ hc₀).isNondegenerate
    (fun j ↦ SmoothForm.mem_closedForms_iff_isClosed.2
      (ProperSMul.isClosed_of_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature hβ
        (hcoadj (b.coord j)) (hF j)))
    (hτσ _ hc₀) hF (fun c hc ↦ SmoothForm.mem_closedForms_iff_isClosed.2 (hτ (φ c) hc).isClosed)
    (τ := fun c ↦ τ (φ c)) (fun c hc ↦ (hτ (φ c) hc).isNondegenerate) fun c hc ↦ hτσ (φ c) hc
  refine ⟨Q, hQ, fun c hc ↦ ?_⟩
  have hc' := hQτ (φ.symm c) (hmem c hc)
  simp only [hφ] at hc'
  rw [← ofReal_measureReal (measure_ne_top _ _), hc']
  rfl

/-- **A polynomial reduced volume is a polynomial Duistermaat–Heckman density.** In
`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity_orbitRelQuotient`,
let all the levels be presented by one manifold `Z`, and let the Liouville volumes of the reduced
forms be given over `C` by a polynomial `Q` in the coordinates `c (Rⱼ)`. Then the
Duistermaat–Heckman measure restricted to `C` is the image under `a ↦ ∑ⱼ aⱼ Bⱼ` of the measure
with density `(2π)ⁿ Q(a)` on the coordinates `a` of the points of `C`. -/
private theorem duistermaatHeckmanMeasure_restrict_eq_withDensity_eval [I.Boundaryless]
    [T2Space G] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {N : ℕ}
    [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {C : Set (StrongDual ℝ E)} (hC : IsOpen C)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ C →
      MulAction.stabilizer G x = ⊥)
    {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
    [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z]
    [ProperSMul G Z] [IsCancelSMul G Z] [MeasurableSpace (MulAction.orbitRel.Quotient G Z)]
    [BorelSpace (MulAction.orbitRel.Quotient G Z)] [LindelofSpace (MulAction.orbitRel.Quotient G Z)]
    [Fact (finrank ℝ (ProperSMul.QuotientModelSpace E EZ) = 2 * r)] {i : StrongDual ℝ E → Z → M}
    (hi : ∀ c ∈ C, Manifold.IsSmoothEmbedding IZ 𝓘(ℝ, E') ∞ (i c))
    (hiG : ∀ c ∈ C, ∀ (g : G) z, i c (g • z) = g • i c z)
    (hrange : ∀ c ∈ C, range (i c) =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c}) :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IZ Z
    ∀ {τ : StrongDual ℝ E → SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
        (MulAction.orbitRel.Quotient G Z)} {Q : MvPolynomial (Fin n) ℝ},
      (∀ c (hc : c ∈ C), SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Z))
          (ProperSMul.contMDiff_quotientMk (I := I) (G := G) (I' := IZ) (M := Z)) (τ c) =
        SmoothForm.mpullback (i c) (hi c hc).contMDiff σ) →
      (∀ c ∈ C, (τ c).liouvilleMeasure r univ =
        ENNReal.ofReal (MvPolynomial.eval (fun j ↦ c (R j)) Q)) →
      (σ.duistermaatHeckmanMeasure N
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict C =
        ENNReal.ofReal (2 * Real.pi) ^ n •
          (volume.withDensity (((fun a : Fin n → ℝ ↦ ∑ j, a j • B j) ⁻¹' C).indicator
            fun a ↦ ENNReal.ofReal (MvPolynomial.eval a Q))).map fun a ↦ ∑ j, a j • B j := by
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G IZ Z
  intro τ Q hτ hQ
  rw [h.duistermaatHeckmanMeasure_restrict_eq_withDensity_orbitRelQuotient hσ B hexp hRB hper hlat
    hN hC hfree (P := fun _ ↦ Z) hi hiG hrange (τ := τ) hτ]
  refine congrArg _ (congrArg _ (congrArg _ (funext fun a ↦ ?_)))
  by_cases ha : ∑ j, a j • B j ∈ C
  · rw [indicator_of_mem ha, indicator_of_mem (show a ∈ (fun a ↦ ∑ j, a j • B j) ⁻¹' C from ha),
      hQ _ ha]
    have hBR (j : Fin n) : (∑ k, a k • B k) (R j) = a j := by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, hRB,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrArg (fun v ↦ ENNReal.ofReal (MvPolynomial.eval v Q)) (funext hBR)
  · rw [indicator_of_notMem ha,
      indicator_of_notMem (show a ∉ (fun a ↦ ∑ j, a j • B j) ⁻¹' C from ha)]

/-- **The Duistermaat–Heckman density is polynomial on a star-shaped set of free values.** Let a
commutative Lie group `G` of dimension `n`, every element of which is an exponential, act smoothly
on a manifold `M` of dimension `2N = 2 (r + n)`, preserving a symplectic form `σ`, with proper
momentum map `μ : M → 𝔤*`. Let `B` be a basis of `𝔤*` dual to generators `R` of the period lattice
of the exponential map, and let `U ⊆ 𝔤*` be an open set of values over which the action is free,
star-shaped around a value `c₀` with connected level `μ⁻¹(c₀)`, such as a convex subset of a
chamber containing `c₀`. Then there is a
polynomial `Q` of total degree at most `r = dim M / 2 - n` such that the Duistermaat–Heckman
measure restricted to `U` is the image under `a ↦ ∑ⱼ aⱼ Bⱼ` of the measure with density
`(2π)ⁿ Q(a)` on the coordinates `a` of the points of `U`: the density `(2π)ⁿ vol(μ⁻¹(c) / G)` of
`TauCeti.SmoothTwoForm.HamiltonianTorusData.duistermaatHeckmanMeasure_restrict_eq_withDensity_orbitRelQuotient`
is a polynomial in the coordinates `c (Rᵢ)` of `c ∈ U`. -/
theorem exists_totalDegree_le_duistermaatHeckmanMeasure_restrict_eq_withDensity [I.Boundaryless]
    [T2Space G] [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] {N : ℕ}
    [Fact (finrank ℝ E' = 2 * N)] [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    {c₀ : StrongDual ℝ E} {U : Set (StrongDual ℝ E)} (hU : IsOpen U) (hUc : StarConvex ℝ c₀ U)
    (hfree : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      MulAction.stabilizer G x = ⊥)
    (hlevel : IsPreconnected
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) ⁻¹' {c₀})) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ r ∧
      (σ.duistermaatHeckmanMeasure N
          fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).restrict U =
        ENNReal.ofReal (2 * Real.pi) ^ n •
          (volume.withDensity (((fun a : Fin n → ℝ ↦ ∑ j, a j • B j) ⁻¹' U).indicator
            fun a ↦ ENNReal.ofReal (MvPolynomial.eval a Q))).map fun a ↦ ∑ j, a j • B j := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  have hc₀ := hUc.mem hne
  have : SigmaCompactSpace M := hμp.sigmaCompactSpace
  obtain ⟨b, hb⟩ := exists_basis_coe_eq B hRB
  have hE : finrank ℝ E = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have hw : ∀ _ : Fin n, IsUnit (2 * Real.pi) := fun _ ↦ Real.two_pi_pos.ne'.isUnit
  have : CompactSpace G := compactSpace_of_span_eq_top_of_mulInvariantExp_eq_one hexp
    ((congrArg (fun v ↦ Submodule.span ℝ (range v))
      (funext fun i ↦ by rw [b.isUnitSMul_apply hw, hb])).trans (b.isUnitSMul hw).span_eq) hper
  have hμb := isProperMap_apply_basis B hRB hb hμp
  have hreg (x : M) (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U) :
      Surjective (h.differential x) :=
    h.differential_surjective_of_stabilizer_eq_bot (hσ.isNondegenerate.nondegenerate_bilinFormAt x)
      (hfree x hx)
  have hm : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = 2 * r + n := by
    rw [Fact.out (p := finrank ℝ E' = 2 * N), ← hN]
    change _ - finrank ℝ E = _
    omega
  -- The level `L₀ = μ⁻¹(c₀)` presents every level over `U`, with reduced forms on `L₀ ⧸ G`.
  obtain ⟨L₀, _, _, _, _, _, _, _, _, i₀, hi₀, hi₀G, hi₀μ⟩ := exists_level h hσ.isNondegenerate
    (c := c₀) (fun x hx ↦ hfree x (hx ▸ hc₀)) (hμp.isCompact_preimage isCompact_singleton) hm
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G 𝓘(ℝ, Fin (2 * r + n) → ℝ) L₀
  choose i τ hiτ using
    exists_isSmoothEmbedding_isSymplectic h hσ b hμb hUc hreg hm hi₀ hi₀G hi₀μ
  -- The reduced volumes are polynomial, and they are the density.
  let _ : MeasurableSpace (MulAction.orbitRel.Quotient G L₀) := borel _
  have : BorelSpace (MulAction.orbitRel.Quotient G L₀) := ⟨rfl⟩
  have : Fact (finrank ℝ (ProperSMul.QuotientModelSpace E (Fin (2 * r + n) → ℝ)) = 2 * r) :=
    ⟨by rw [ProperSMul.finrank_quotientModelSpace, finrank_fin_fun, hE]; omega⟩
  obtain ⟨Q, hQ, hQτ⟩ := exists_totalDegree_le_liouvilleMeasure_univ_eq h hσ.isClosed b hμb hUc
    (r := r) hreg hlevel (fun c hc ↦ (hiτ c hc).fst) (fun c hc ↦ (hiτ c hc).snd.1)
    (fun c hc ↦ (hiτ c hc).snd.2.1) (τ := τ) (fun c hc ↦ (hiτ c hc).snd.2.2.1)
    fun c hc ↦ (hiτ c hc).snd.2.2.2
  exact ⟨Q, hQ, duistermaatHeckmanMeasure_restrict_eq_withDensity_eval h hσ.isNondegenerate B hexp
    hRB hper hlat hN hU hfree (fun c hc ↦ (hiτ c hc).fst) (fun c hc ↦ (hiτ c hc).snd.1)
    (fun c hc ↦ (hiτ c hc).snd.2.1) (τ := τ) (fun c hc ↦ (hiτ c hc).snd.2.2.2)
    fun c hc ↦ (hQτ c hc).trans (congrArg (fun v ↦ ENNReal.ofReal (MvPolynomial.eval v Q))
      (funext fun j ↦ congrArg c (congrFun hb j)))⟩

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
