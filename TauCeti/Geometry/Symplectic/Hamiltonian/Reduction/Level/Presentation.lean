/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Flow
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Symmetry

/-!
# Presentations of the levels of a Hamiltonian torus action

Let a commutative Lie group `G`, such as a torus, act smoothly on a manifold `M`, preserving a
symplectic form `σ`, with momentum map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`).
A *presentation* of the level `μ⁻¹(c)` is a manifold `Z` on which `G` acts smoothly, freely and
properly, with a `G`-equivariant smooth embedding `i : Z → M` onto `μ⁻¹(c)`. The coadjoint action
of `G` is trivial, so the reduced space at `c` is the orbit space `Z ⧸ G`, with the manifold
structure of the quotient manifold theorem. This file shows:

* **The reduced form.** The orbit space `Z ⧸ G` of a presentation carries a unique symplectic form
  `τ` with `π^* τ = i^* σ` for the orbit map `π : Z → Z ⧸ G`; an equivariant immersion into the
  level suffices
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`).
* **The level presents itself.** When `G` acts properly on `M` and freely on the level `μ⁻¹(c)`,
  the level, with the atlas of
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionChartedSpace`, is a presentation
  of itself
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_equivariant_isSmoothEmbedding_range_eq`).
* **One presentation for all the levels.** For a compact `G` and a proper `μ`, a presentation of
  the level over `c₀` presents every level over a set of regular values star-shaped around `c₀`,
  through the equivariant transport of levels along segments
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`). So the
  reduced spaces over such a set are all the one orbit space `Z ⧸ G`, with varying reduced forms
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_equivariant_isSmoothEmbedding_range_eq_and_isSymplectic`).

## Main results

The results are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`: the reduced symplectic form on
  the orbit space of a presentation of a level.
* `exists_equivariant_isSmoothEmbedding_range_eq`: a free level presents itself.
* `exists_equivariant_isSmoothEmbedding_range_eq_and_isSymplectic`: a presentation of the level
  over `c₀` presents every level over a set of regular values star-shaped around `c₀`, with
  symplectic reduced forms on its orbit space.

## References

* J. Marsden, A. Weinstein, *Reduction of symplectic manifolds with symmetry*, Reports on
  Mathematical Physics 5 (1974), 121–130.
* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function Module Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

namespace SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I'.Boundaryless] in
/-- **The reduced symplectic form of a presentation of a level.** Let `G` act smoothly, freely and
properly on a boundaryless manifold `Z`, and let `i : Z → M` be a `G`-equivariant immersion into
the level `μ⁻¹(c)` whose tangent images are the kernels of `dμ`, such as a smooth embedding onto
it. Then the orbit space `Z ⧸ G`, with the manifold structure of the quotient manifold theorem,
carries a unique symplectic form `τ` with `π^* τ = i^* σ` for the orbit map `π : Z → Z ⧸ G`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) {EZ HZ Z : Type*} [NormedAddCommGroup EZ]
    [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z] [ChartedSpace HZ Z]
    [IsManifold IZ ∞ Z] [MulAction G Z] [ContMDiffSMul I IZ ∞ G Z] [ProperSMul G Z]
    [IsCancelSMul G Z] {i : Z → M} (hi : Manifold.IsImmersion IZ I' ∞ i)
    (hiG : ∀ (g : G) z, i (g • z) = g • i z) {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hμi : ∀ z, μ (i z) = c)
    (hrange : ∀ z, LinearMap.range (mfderiv IZ I' i z).toLinearMap =
      LinearMap.ker (h.differential (i z))) :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G IZ Z
    ∃! τ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E EZ)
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
        ((InfinitesimalAction.fundamental I G I' M).eval (i z))).comap
        (mfderiv IZ I' i z).toLinearMap := by
    rw [ProperSMul.ker_mfderiv_quotientMk, hc, LieSubalgebra.top_toSubmodule, Submodule.map_top]
    have hfund (ξ : GroupLieAlgebra I G) :
        mfderiv IZ I' i z (fundamentalVectorField IZ ξ z) = fundamentalVectorField I' ξ (i z) :=
      mfderiv_fundamentalVectorField_of_map_smul ((hi.contMDiff z).mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (n := 1) z).mdifferentiableAt one_ne_zero) (hiG · z) ξ
    ext v
    simp only [Submodule.mem_comap, LinearMap.mem_range, InfinitesimalAction.mem_orbitTangent_iff,
      InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ ▸ (hfund ξ).symm⟩,
      fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hi.mfderiv_injective (by simp) z ((hfund ξ).trans hξ)⟩⟩
  exact h.toIsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback
    hσ h.mpullback_smul hi.contMDiff hμi hrange
    (ProperSMul.isSubmersion_quotientMk (I := I) (G := G) (I' := IZ) (M := Z))
    Quotient.mk_surjective hker (fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I) g)
    (fun g z ↦ Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit z g)))
    (fun z z' hzz' ↦
      MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hzz'.symm)))
    id hiG

/-- **A free level presents itself.** Let `G` act properly on `M`, with `σ` nondegenerate, and
freely on the level `μ⁻¹(c)`, so that `c` is a regular value. Then the level is a manifold `Z`,
modelled on `ℝᵐ` for `m = dim M - dim 𝔤`, on which `G` acts smoothly, freely and properly, with a
`G`-equivariant smooth embedding onto `μ⁻¹(c)`: the level
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction` with the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionChartedSpace` and its inclusion. -/
theorem exists_equivariant_isSmoothEmbedding_range_eq [T2Space M] [ProperSMul G M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsNondegenerate)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hfree : ∀ x, μ x = c → MulAction.stabilizer G x = ⊥) {m : ℕ}
    (hm : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = m) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : ChartedSpace (Fin m → ℝ) Z)
      (_ : IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ Z) (_ : MulAction G Z)
      (_ : ContMDiffSMul I 𝓘(ℝ, Fin m → ℝ) ∞ G Z) (_ : ProperSMul G Z) (_ : IsCancelSMul G Z)
      (i : Z → M), Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) I' ∞ i ∧
        (∀ (g : G) z, i (g • z) = g • i z) ∧ range i = μ ⁻¹' {c} := by
  have hreg (x : M) (hx : μ x = c) : Surjective (h.differential x) :=
    h.differential_surjective_of_stabilizer_eq_bot (hσ.nondegenerate_bilinFormAt x) (hfree x hx)
  let _ := h.levelSubMulActionChartedSpace c hreg hm
  let _ := h.levelMulAction c h.apply_smul_eq
  exact ⟨h.levelSubMulAction c, inferInstance, inferInstance,
    h.isManifold_levelSubMulAction hreg hm, inferInstance,
    h.contMDiffSMul_levelMulAction c (IL := I) h.apply_smul_eq hreg hm,
    h.properSMul_levelMulAction (c := c) h.apply_smul_eq,
    h.isCancelSMul_levelMulAction h.apply_smul_eq hfree, Subtype.val,
    h.isSmoothEmbedding_coe_levelSubMulAction hreg hm, h.coe_smul_levelMulAction h.apply_smul_eq,
    by rw [Subtype.range_coe, h.coe_levelSubMulAction]⟩

/-- **One presentation of a level presents all the levels over a star-shaped set of regular
values.** Let `G` be compact and `μ` proper, read in a basis `b` of `𝔤`, with `dμ` surjective over
a set `U` of values star-shaped around `c₀`. Let `G` act smoothly, freely and properly on a manifold
`Z`, presented as the level `μ⁻¹(c₀)` by a `G`-equivariant smooth embedding `i₀`. Then for every
`c ∈ U` the equivariant transport of levels along the segment `[c₀, c]` gives a `G`-equivariant
smooth embedding `i : Z → M` onto the level `μ⁻¹(c)`, and the orbit space `Z ⧸ G` carries a
symplectic form `τ` with `π^* τ = i^* σ` for the orbit map `π : Z → Z ⧸ G`: the reduced space
`μ⁻¹(c) / G` is `Z ⧸ G` with the form `τ`. -/
theorem exists_equivariant_isSmoothEmbedding_range_eq_and_isSymplectic [T2Space M]
    [CompactSpace G] (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) {ι : Type*} [Finite ι]
    (b : Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    {c₀ : Module.Dual ℝ (GroupLieAlgebra I G)} {U : Set (Module.Dual ℝ (GroupLieAlgebra I G))}
    (hU : StarConvex ℝ c₀ U) (hreg : ∀ x, μ x ∈ U → Surjective (h.differential x)) {m : ℕ}
    (hm : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = m) {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (Fin m → ℝ) Z] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ Z] [MulAction G Z]
    [ContMDiffSMul I 𝓘(ℝ, Fin m → ℝ) ∞ G Z] [ProperSMul G Z] [IsCancelSMul G Z] {i₀ : Z → M}
    (hi₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) I' ∞ i₀)
    (hi₀G : ∀ (g : G) z, i₀ (g • z) = g • i₀ z) (hi₀μ : range i₀ = μ ⁻¹' {c₀})
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} (hc : c ∈ U) :
    letI := ProperSMul.orbitRelQuotientChartedSpace I G 𝓘(ℝ, Fin m → ℝ) Z
    ∃ (i : Z → M) (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) I' ∞ i),
      (∀ (g : G) z, i (g • z) = g • i z) ∧ range i = μ ⁻¹' {c} ∧
      ∃ τ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E (Fin m → ℝ))
          (MulAction.orbitRel.Quotient G Z),
        τ.IsSymplectic ∧
          SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Z))
              (ProperSMul.contMDiff_quotientMk (I := I) (G := G) (I' := 𝓘(ℝ, Fin m → ℝ)) (M := Z))
              τ =
            SmoothForm.mpullback i hi.contMDiff σ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SigmaCompactSpace M := hμp.sigmaCompactSpace
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G 𝓘(ℝ, Fin m → ℝ) Z
  -- The segment from `c₀` to `c` consists of regular values.
  have hseg (x : M) (hx : μ x ∈ segment ℝ c₀ c) : Surjective (h.differential x) :=
    hreg x (hU.segment_subset hc hx)
  have hreg₁ (x : M) (hx : μ x = c) := hseg x (hx ▸ right_mem_segment ℝ _ _)
  -- Carry `Z` onto the level `μ⁻¹(c)` by an equivariant diffeomorphism.
  let _ := h.levelSubMulActionChartedSpace c hreg₁ hm
  let _ := h.levelMulAction c h.apply_smul_eq
  have := h.isManifold_levelSubMulAction hreg₁ hm
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hm
  obtain ⟨e, -, he, -⟩ := h.toIsMomentMap.exists_equivariant_diffeomorph_and_homotopy
    h.apply_smul_eq b hμp hseg hi₀ hemb hi₀G (h.coe_smul_levelMulAction h.apply_smul_eq) hi₀μ
    (by rw [Subtype.range_coe, h.coe_levelSubMulAction])
  have hi := isSmoothEmbedding_comp_diffeomorph e hemb
  have hiG (g : G) (z : Z) : (Subtype.val ∘ e) (g • z) = g • (Subtype.val ∘ e) z := by
    rw [comp_apply, comp_apply, he, h.coe_smul_levelMulAction]
  obtain ⟨τ, hτ, -⟩ := h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hσ
    hi.isImmersion hiG
    (fun z ↦ h.mem_levelSubMulAction.1 (e z).property) fun z ↦ by
      rw [(e.isLocalDiffeomorph _).range_mfderiv_comp (by simp)]
      exact h.range_mfderiv_coe_levelSubMulAction hreg₁ hm (e z)
  refine ⟨_, hi, hiG, ?_, τ, hτ⟩
  rw [range_comp, EquivLike.range_eq_univ, image_univ, Subtype.range_coe, h.coe_levelSubMulAction]

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
