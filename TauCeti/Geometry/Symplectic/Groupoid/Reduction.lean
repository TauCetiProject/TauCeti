/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Isotropy.Quotient
public import TauCeti.Geometry.Symplectic.Groupoid.Hamiltonian
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Isotropy

import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Groupoid reduction of a Hamiltonian space

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` by
symplectomorphisms, with coadjoint-equivariant moment map `μ : M → 𝔤*`. Then the cotangent groupoid
`T*G ⇉ 𝔤*`, the action groupoid `G ⋉ 𝔤*` of the coadjoint action, acts on `M` along `μ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`), the arrow `(g, μ x)` sending
`x` to `g • x`. Reduction by this groupoid action at `c ∈ 𝔤*` is the orbit space `Z_c / Γ_c` of the
isotropy group `Γ_c` of the groupoid at `c` acting on the fibre `Z_c` of the anchor over `c`
(`TauCeti.GroupoidAction.IsotropyQuotient`), with the form descended from the restriction `i^* σ` of
`σ` to the fibre. This file shows that it recovers the Marsden–Weinstein–Meyer reduced space
`μ⁻¹(c) / G_c` of the coadjoint stabilizer `G_c`
(`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).

* **The isotropy is the stabilizer.** The fibre of the anchor over `c` is the level `μ⁻¹(c)`
  (`TauCeti.CotangentGroupoid.anchor_eq_objOf_iff`), and the isotropy group of `G ⋉ 𝔤*` at `c`
  is the coadjoint stabilizer `G_c`, as a topological group
  (`TauCeti.ActionGroupoid.isotropyContinuousMulEquivStabilizer`), acting through the labels of
  its arrows.
* **Regularity, properness and freeness transfer.** If `c` is a regular value of `μ`, it is a
  regular value of the anchor
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isRegularValue_anchor`); a proper action of `G`
  makes the isotropy action on the fibre proper
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_isotropy`), and the isotropy action
  is free when `G_c` acts freely on the level
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_isotropy`). So `Z_c / Γ_c` is a smooth
  manifold (`TauCeti.IsLieGroupoidAction.isManifold_isotropyQuotient`).
* **The reduced spaces agree.** The identity of points induces a diffeomorphism
  `Z_c / Γ_c ≃ μ⁻¹(c) / G_c`, `[x] ↦ [x]`
  (`isotropyQuotientDiffeomorphOrbitRelQuotient`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). It is the descent of the orbit projection of
  the fibre, read on the level, which is a surjective submersion whose fibres are the orbits of
  `G_c`.
* **The reduced forms agree.** A two-form `η` on `Z_c / Γ_c` descends `i^* σ`, that is
  `q^* η = i^* σ` for the orbit projection `q`, exactly when its transport to `μ⁻¹(c) / G_c`
  descends the restriction of `σ` to the level
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_isotropy_eq_iff`). Hence the
  groupoid reduced space carries a unique symplectic form descending `i^* σ`, the transport of
  the Marsden–Weinstein–Meyer form
  (`existsUnique_isSymplectic_mpullback_quotientMk_isotropy_eq_mpullback`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).

The naive orbit space `μ⁻¹(c) / G` is not defined when `c` is not coadjoint-invariant, since then
`μ⁻¹(c)` is not `G`-invariant; it is the isotropy of the groupoid at `c`, not the whole group, that
acts on the fibre.

## Main definitions

* `TauCeti.CotangentGroupoid.objOf`: a covector `c ∈ 𝔤*` as an object of the cotangent groupoid.

## Main results

* `TauCeti.CotangentGroupoid.anchor_eq_objOf_iff`: the fibre of the anchor over `c` is the level
  `μ⁻¹(c)`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isRegularValue_anchor`: a regular value of `μ`
  is a regular value of the anchor.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_isotropy`,
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_isotropy`: the isotropy group acts
  properly and freely on the fibre.
* `isotropyQuotientDiffeomorphOrbitRelQuotient`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the groupoid reduced space is diffeomorphic to
  the Marsden–Weinstein–Meyer reduced space.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_isotropy_eq_iff`: the
  diffeomorphism matches the descent equations of the two reduced forms.
* `existsUnique_isSymplectic_mpullback_quotientMk_isotropy_eq_mpullback`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the groupoid reduced space carries a unique
  symplectic form descending `i^* σ`.

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140 (reduction by a symplectic groupoid action, and its comparison
  with Marsden–Weinstein reduction for the cotangent groupoid).
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.4 and Example 14.40.
* J. Marsden, A. Weinstein, *Reduction of symplectic manifolds with symmetry*, Reports on
  Mathematical Physics 5 (1974), 121–130.
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace CotangentGroupoid

variable (I G) in
/-- A covector `c ∈ 𝔤*`, as an object of the cotangent groupoid `T*G ⇉ 𝔤*`, the action groupoid
of the coadjoint action on the coadjoint module. -/
abbrev objOf (c : Module.Dual ℝ (GroupLieAlgebra I G)) : ActionCategory G (CoadjointModule I G) :=
  ActionCategory.objEquiv G (CoadjointModule I G)
    (CoadjointModule.of (LinearMap.toContinuousLinearMap c : E →L[ℝ] ℝ))

/-- **The fibres of the anchor are the levels of the moment map.** A point lies over the object
`c` of the cotangent groupoid exactly when its moment is `c`. -/
theorem anchor_eq_objOf_iff {P : Type*} [MulAction G P]
    {μ : P → Module.Dual ℝ (GroupLieAlgebra I G)}
    (hμ : ∀ (g : G) (x : P), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {x : P}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} :
    ActionCategory.objEquiv G (CoadjointModule I G) (momentHom μ hμ x) = objOf I G c ↔ μ x = c := by
  rw [(ActionCategory.objEquiv G (CoadjointModule I G)).injective.eq_iff, momentHom_apply,
    CoadjointModule.of.injective.eq_iff]
  exact ⟨fun h ↦ (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).injective h,
    fun h ↦ h ▸ rfl⟩

end CotangentGroupoid

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The fibre over `c` -/

/-- **A regular value of the moment map is a regular value of the anchor.** If `c` is a regular
value of `μ`, then the object `c` of the cotangent groupoid is a regular value of the anchor
`x ↦ μ x` of its action. -/
theorem isRegularValue_anchor (h : σ.IsEquivariantMomentMap μ)
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x)) :
    IsRegularValue I' 𝓘(ℝ, CoadjointModule I G)
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x))
      (CotangentGroupoid.objOf I G c) := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  have hμx : μ x = c := (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 hx
  -- The anchor is `μ`, read in the continuous dual, followed by the continuous linear equivalence
  -- with the coadjoint module and the diffeomorphism of the coadjoint module with the objects.
  have hcomp : (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
      (CotangentGroupoid.momentHom μ h.apply_smul x)) =
      (ActionGroupoid.objectDiffeomorph 𝓘(ℝ, CoadjointModule I G) ∞ G (CoadjointModule I G)).symm ∘
        (CoadjointModule.of ∘ fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) :=
    funext fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply, ActionGroupoid.objectDiffeomorph_symm_apply,
        CotangentGroupoid.momentHom_apply]
  rw [hcomp]
  refine (((ActionGroupoid.objectDiffeomorph 𝓘(ℝ, CoadjointModule I G) ∞ G
    (CoadjointModule I G)).symm.isLocalDiffeomorph _).isRegularPoint (by simp)).comp
    (CoadjointModule.of.comp_isRegularPoint_iff.2 ?_)
  -- In the continuous dual, the differential of `μ` is `dμ_x`, which is onto.
  refine isRegularPoint_iff.2 fun φ ↦ ?_
  obtain ⟨v, hv⟩ := hreg x hμx
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).symm φ)
  refine ⟨v, ?_⟩
  rw [h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply, hv]
  exact (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).apply_symm_apply φ

/-- An element of `G` carrying a point of the level `μ⁻¹(c)` into the level is the label of an
arrow of the isotropy group of the cotangent groupoid at `c`. -/
private theorem exists_isotropy_label_eq (h : σ.IsEquivariantMomentMap μ) {g : G} {x y : M}
    (hx : μ x = c) (hy : μ y = c) (hgxy : g • x = y) :
    ∃ k : Isotropy (ActionCategory G (CoadjointModule I G)) (CotangentGroupoid.objOf I G c),
      k.arrow.hom.hom = g := by
  -- The label `g` fixes `c` in the coadjoint module, by equivariance of the moment map.
  have hg : g ∈ MulAction.stabilizer G
      (CoadjointModule.of (I := I) (G := G) (LinearMap.toContinuousLinearMap c : E →L[ℝ] ℝ)) := by
    refine (MulAction.mem_stabilizer_iff (G := G) (α := CoadjointModule I G)).2 ?_
    have key := map_smul (CotangentGroupoid.momentHom μ h.apply_smul) g x
    rw [hgxy, CotangentGroupoid.momentHom_apply, CotangentGroupoid.momentHom_apply, hx, hy] at key
    exact key.symm
  exact ⟨(ActionCategory.isotropyMulEquivStabilizer G _).symm ⟨g, hg⟩,
    ActionCategory.hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply _ _⟩

/-- **The isotropy group acts properly on the fibre.** If `G` acts properly on `M`, then the
isotropy group of the cotangent groupoid at `c` acts properly on the fibre of the anchor over `c`,
the level `μ⁻¹(c)`. -/
theorem properSMul_isotropy [ProperSMul G M] (h : σ.IsEquivariantMomentMap μ) :
    ProperSMul (Isotropy (ActionCategory G (CoadjointModule I G)) (CotangentGroupoid.objOf I G c))
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} :=
  Topology.IsEmbedding.subtypeVal.properSMul_of_isEmbedding
    (ActionGroupoid.isEmbedding_isotropy_label G _)
    (GroupoidAction.coe_smul_actionCategory (CotangentGroupoid.momentHom μ h.apply_smul))
    fun _ y y' hyy' ↦ exists_isotropy_label_eq h
      ((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 y.property)
      ((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 y'.property) hyy'

/-- **The isotropy group acts freely on the fibre** when the coadjoint stabilizer `G_c` acts freely
on the level `μ⁻¹(c)`: an isotropy arrow at `c` fixing a point of the fibre has a label in `G_c`
fixing that point. -/
theorem isCancelSMul_isotropy (h : σ.IsEquivariantMomentMap μ)
    [IsCancelSMul ((coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] :
    IsCancelSMul
      (Isotropy (ActionCategory G (CoadjointModule I G)) (CotangentGroupoid.objOf I G c))
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} := by
  refine isCancelSMul_iff_stabilizer_eq_bot.2 fun z ↦ (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have hz : μ z = c := (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 z.property
  have hgz : g.arrow.hom.hom • (z : M) = z :=
    (GroupoidAction.coe_smul_actionCategory (CotangentGroupoid.momentHom μ h.apply_smul) g
      z).symm.trans (congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg))
  -- The label of `g` lies in `G_c` and fixes the point `z` of the level, so it is trivial.
  have hk := h.mem_stabilizer_coadjointRepresentation_of_apply_eq hz (by rw [hgz, hz])
  have h1 : (⟨_, hk⟩ : (coadjointRepresentation ℝ I G).stabilizer c) = 1 :=
    IsCancelSMul.right_cancel _ _ (⟨z, h.mem_levelSubMulAction.2 hz⟩ : h.levelSubMulAction c)
      (Subtype.ext (by simpa using hgz))
  refine (ActionCategory.isotropyMulEquivStabilizer G _).injective (Subtype.ext ?_)
  rw [map_one, ActionCategory.coe_isotropyMulEquivStabilizer_apply]
  exact congrArg Subtype.val h1

/-! ### The groupoid reduced space -/

section Quotient

variable [I.Boundaryless] [SecondCountableTopology G] [I'.Boundaryless]
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  {n : ℕ} (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)

/-- The level `μ⁻¹(c)`, with its regular-level atlas, is diffeomorphic to the fibre of the anchor
over `c`, with the regular-fibre atlas of the groupoid action, by the identity of points. -/
private def levelDiffeomorphFiber :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    h.levelSubMulAction c ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ),
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)⟯
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} :=
  letI := h.levelSubMulActionChartedSpace c hreg hn
  haveI := h.isLieGroupoidAction
  letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  { toFun z := ⟨z, (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
      (h.mem_levelSubMulAction.1 z.property)⟩
    invFun x := ⟨x, h.mem_levelSubMulAction.2
      ((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 x.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    contMDiff_toFun := (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff_iff_comp.2
        (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
    contMDiff_invFun := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff_iff_comp.2
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
          (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff }

private theorem coe_comp_levelDiffeomorphFiber :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    Subtype.val ∘ h.levelDiffeomorphFiber hreg hn = (Subtype.val : h.levelSubMulAction c → M) :=
  (rfl)

variable [ProperSMul G M]
  [IsCancelSMul ((coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : EmbeddedLieSubgroupData I ((coadjointRepresentation ℝ I G).stabilizer c) F)

omit [ProperSMul G M]
  [IsCancelSMul ((coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- Two points of the level lie in one orbit of the isotropy group, read on the fibre, exactly
when they lie in one orbit of the coadjoint stabilizer `G_c`. -/
private theorem quotientMk_levelDiffeomorphFiber_eq_iff (z z' : h.levelSubMulAction c) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    (Quotient.mk'' (h.levelDiffeomorphFiber hreg hn z) :
        GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
          (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
            (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c)) =
        Quotient.mk'' (h.levelDiffeomorphFiber hreg hn z') ↔
      ∃ k : (coadjointRepresentation ℝ I G).stabilizer c, k • z' = z := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isLieGroupoidAction
  let := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have hz := h.mem_levelSubMulAction.1 z.property
  have hz' := h.mem_levelSubMulAction.1 z'.property
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · -- The label of an isotropy arrow carrying `z'` to `z` lies in `G_c`.
    rintro ⟨g, hg⟩
    have hgz : g.arrow.hom.hom • (z' : M) = z :=
      (GroupoidAction.coe_smul_actionCategory (CotangentGroupoid.momentHom μ h.apply_smul) g
        _).symm.trans (congrArg Subtype.val hg)
    exact ⟨⟨_, h.mem_stabilizer_coadjointRepresentation_of_apply_eq hz' (hgz ▸ hz)⟩,
      Subtype.ext hgz⟩
  · -- An element of `G_c` carrying `z'` to `z` is the label of an isotropy arrow.
    rintro ⟨k, hk⟩
    have hkz : (k : G) • (z' : M) = z := congrArg Subtype.val hk
    obtain ⟨g, hg⟩ := exists_isotropy_label_eq h hz' hz hkz
    exact ⟨g, Subtype.ext ((GroupoidAction.coe_smul_actionCategory
      (CotangentGroupoid.momentHom μ h.apply_smul) g _).trans (hg ▸ hkz))⟩

/-- The orbit projection of the groupoid reduced space, read on the level, is a submersion. -/
private theorem isSubmersion_quotientMk_comp_levelDiffeomorphFiber :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
          finrank ℝ (CoadjointModule I G)) → ℝ) -
            IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
              (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
        (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)) ∞
      ((Quotient.mk'' : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} →
        GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
          (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
            (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c)) ∘
        h.levelDiffeomorphFiber hreg hn) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isLieGroupoidAction
  let := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := h.properSMul_isotropy (c := c)
  have := h.isCancelSMul_isotropy (c := c)
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := IsLieGroupoidAction.isManifold_isotropyQuotient 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  exact (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).comp_diffeomorph
      (h.levelDiffeomorphFiber hreg hn) (by simp)

/-- **The groupoid reduced space is the Marsden–Weinstein–Meyer reduced space.** Let `G` act
properly by symplectomorphisms with equivariant moment map `μ`, let `c` be a regular value of `μ`,
and let `G_c` act freely on the level `μ⁻¹(c)`. Then the identity of points induces a
diffeomorphism `[x] ↦ [x]` from the reduced space of the cotangent groupoid action at `c`, the
orbit space `Z_c / Γ_c` of its isotropy group acting on the fibre of the anchor, onto the reduced
space `μ⁻¹(c) / G_c`, with the Lie group structure `d` on `G_c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient_mk`). -/
def isotropyQuotientDiffeomorphOrbitRelQuotient :
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c) ≃ₘ⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
          finrank ℝ (CoadjointModule I G)) → ℝ) -
            IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
              (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
        (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))⟯
      MulAction.orbitRel.Quotient ((coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c) :=
  letI := h.levelSubMulActionChartedSpace c hreg hn
  haveI := h.isLieGroupoidAction
  letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  haveI := h.properSMul_isotropy (c := c)
  haveI := h.isCancelSMul_isotropy (c := c)
  letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  letI := h.orbitRelQuotientChartedSpace c hreg hn d
  (h.diffeomorphOfOrbitSubmersion c hreg hn d _
    (h.isSubmersion_quotientMk_comp_levelDiffeomorphFiber hreg hn)
    (Quotient.mk''_surjective.comp (h.levelDiffeomorphFiber hreg hn).surjective)
    (h.quotientMk_levelDiffeomorphFiber_eq_iff hreg hn)).symm

/-- The diffeomorphism of the groupoid reduced space with the Marsden–Weinstein–Meyer reduced
space sends the orbit of a point of the fibre under the isotropy group to its orbit under the
coadjoint stabilizer. -/
@[simp]
theorem isotropyQuotientDiffeomorphOrbitRelQuotient_mk
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c}) :
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d (Quotient.mk'' x) =
      Quotient.mk _ ⟨x, h.mem_levelSubMulAction.2
        ((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 x.property)⟩ := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isLieGroupoidAction
  let := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := h.properSMul_isotropy (c := c)
  have := h.isCancelSMul_isotropy (c := c)
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  exact h.diffeomorphOfOrbitSubmersion_symm_apply hreg hn d _
    (h.isSubmersion_quotientMk_comp_levelDiffeomorphFiber hreg hn)
    (Quotient.mk''_surjective.comp (h.levelDiffeomorphFiber hreg hn).surjective)
    (h.quotientMk_levelDiffeomorphFiber_eq_iff hreg hn) ⟨x, h.mem_levelSubMulAction.2
      ((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 x.property)⟩

/-- The inverse of the diffeomorphism of the groupoid reduced space with the
Marsden–Weinstein–Meyer reduced space sends the orbit of a point of the level under the coadjoint
stabilizer to its orbit under the isotropy group. -/
@[simp]
theorem isotropyQuotientDiffeomorphOrbitRelQuotient_symm_mk (z : h.levelSubMulAction c) :
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).symm (Quotient.mk _ z) =
      Quotient.mk'' ⟨z, (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
        (h.mem_levelSubMulAction.1 z.property)⟩ := by
  have := h.isLieGroupoidAction
  let := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := h.properSMul_isotropy (c := c)
  have := h.isCancelSMul_isotropy (c := c)
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  exact (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).toEquiv.symm_apply_eq.2
    (h.isotropyQuotientDiffeomorphOrbitRelQuotient_mk hreg hn d ⟨z,
      (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
        (h.mem_levelSubMulAction.1 z.property)⟩).symm

/-- **The descent equations of the two reduced forms correspond.** A two-form `η` on the groupoid
reduced space `Z_c / Γ_c` descends the restriction `i^* σ` of `σ` to the fibre of the anchor,
`q^* η = i^* σ` for the orbit projection `q`, exactly when its transport to `μ⁻¹(c) / G_c` along
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient`
descends the restriction of `σ` to the level `μ⁻¹(c)`. -/
theorem mpullback_quotientMk_isotropy_eq_iff
    (η : haveI := h.isLieGroupoidAction
      letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
        (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
      haveI := h.properSMul_isotropy (c := c)
      haveI := h.isCancelSMul_isotropy (c := c)
      letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
        (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
      haveI := IsLieGroupoidAction.isManifold_isotropyQuotient 𝓘(ℝ, CoadjointModule I G)
        (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
            finrank ℝ (CoadjointModule I G)) → ℝ) -
              IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
                (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
          (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ))
        (GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
          (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
            (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c))) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := IsLieGroupoidAction.isManifold_fiber 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := h.isManifold_levelSubMulAction hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    SmoothForm.mpullback (Quotient.mk'' : {x : M // ActionCategory.objEquiv G
          (CoadjointModule I G) (CotangentGroupoid.momentHom μ h.apply_smul x) =
            CotangentGroupoid.objOf I G c} → GroupoidAction.IsotropyQuotient
              (ActionCategory G (CoadjointModule I G))
              (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
                (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c))
          (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy 𝓘(ℝ, CoadjointModule I G)
            (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff η =
        SmoothForm.mpullback Subtype.val
          (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
            (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff σ ↔
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
          (SmoothForm.mpullback _
            (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).symm.contMDiff η) =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isLieGroupoidAction
  let := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := h.properSMul_isotropy (c := c)
  have := h.isCancelSMul_isotropy (c := c)
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := IsLieGroupoidAction.isManifold_isotropyQuotient 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := IsLieGroupoidAction.isManifold_fiber 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  set φ := h.levelDiffeomorphFiber hreg hn
  -- Read on the level, the transported orbit projection is the orbit projection of the fibre.
  have hcomp : ⇑(h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).symm ∘
      Quotient.mk (MulAction.orbitRel ((coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c)) = (Quotient.mk'' : {x : M // ActionCategory.objEquiv G
          (CoadjointModule I G) (CotangentGroupoid.momentHom μ h.apply_smul x) =
            CotangentGroupoid.objOf I G c} → GroupoidAction.IsotropyQuotient
              (ActionCategory G (CoadjointModule I G))
              (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
                (CotangentGroupoid.momentHom μ h.apply_smul x))
                  (CotangentGroupoid.objOf I G c)) ∘ φ := by
    funext z
    exact h.isotropyQuotientDiffeomorphOrbitRelQuotient_symm_mk hreg hn d z
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ φ.contMDiff
      (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy 𝓘(ℝ, CoadjointModule I G)
        (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff hcomp,
    SmoothForm.mpullback_congr _
      ((IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
        (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff.comp
        φ.contMDiff) (h.coe_comp_levelDiffeomorphFiber hreg hn).symm,
    ← SmoothForm.mpullback_mpullback φ Subtype.val φ.contMDiff
      (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
        (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff σ]
  exact (SmoothForm.mpullback_injective_of_rightInverse φ.contMDiff φ.symm.contMDiff
    φ.apply_symm_apply).eq_iff.symm

/-- **Groupoid reduction recovers Marsden–Weinstein–Meyer reduction.** Let a Lie group `G` act
smoothly and properly by symplectomorphisms on a symplectic manifold `(M, σ)`, with
coadjoint-equivariant moment map `μ`, let `c` be a regular value of `μ`, and let the coadjoint
stabilizer `G_c` act freely on the level `μ⁻¹(c)`. Then the reduced space `Z_c / Γ_c` of the
cotangent groupoid action at `c`, the orbit space of the isotropy group `Γ_c` acting on the fibre
`Z_c` of the anchor, carries a unique symplectic form `η` with `q^* η = i^* σ`, for the orbit
projection `q` and the inclusion `i` of the fibre. It is the transport of the reduced form on
`μ⁻¹(c) / G_c` along the diffeomorphism `isotropyQuotientDiffeomorphOrbitRelQuotient` of the two
reduced spaces, for any embedded Lie subgroup structure on `G_c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_isotropy_eq_iff`). -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_isotropy_eq_mpullback
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI := h.isLieGroupoidAction
    letI := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := IsLieGroupoidAction.isManifold_fiber 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient 𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
    ∃! η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
            finrank ℝ (CoadjointModule I G)) → ℝ) -
              IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
                (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
          (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ))
        (GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
          (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
            (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c)),
      η.IsSymplectic ∧
        SmoothForm.mpullback (Quotient.mk'' : {x : M // ActionCategory.objEquiv G
            (CoadjointModule I G) (CotangentGroupoid.momentHom μ h.apply_smul x) =
              CotangentGroupoid.objOf I G c} → GroupoidAction.IsotropyQuotient
                (ActionCategory G (CoadjointModule I G))
                (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
                  (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c))
            (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy 𝓘(ℝ, CoadjointModule I G)
              (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
              (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff σ := by
  have := h.isLieGroupoidAction
  let := IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := IsLieGroupoidAction.isManifold_fiber 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := h.properSMul_isotropy (c := c)
  have := h.isCancelSMul_isotropy (c := c)
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have := IsLieGroupoidAction.isManifold_isotropyQuotient 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  have hq := IsLieGroupoidAction.isSubmersion_quotientMk_isotropy 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)
  -- Compare with the reduced space `μ⁻¹(c) / G_c`, for some embedded Lie subgroup structure on
  -- the closed subgroup `G_c`.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨d⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I)
    (isClosed_stabilizer_coadjointRepresentation I c)
  let := h.levelSubMulActionChartedSpace c hreg rfl
  have := h.isManifold_levelSubMulAction hreg rfl
  let := h.orbitRelQuotientChartedSpace c hreg rfl d
  have := h.isManifold_orbitRelQuotient hreg rfl d
  set Φ := h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg rfl d
  obtain ⟨η₀, ⟨hη₀, hη₀q⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg rfl d hσ hG
  -- The transport of `η₀` descends `i^* σ`.
  have hdesc : SmoothForm.mpullback _ hq.contMDiff (SmoothForm.mpullback Φ Φ.contMDiff η₀) =
      SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
          (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)).contMDiff σ := by
    have hinv : SmoothForm.mpullback _ Φ.symm.contMDiff (SmoothForm.mpullback Φ Φ.contMDiff η₀) =
        η₀ := by
      rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ contMDiff_id
        (funext Φ.apply_symm_apply : ⇑Φ ∘ ⇑Φ.symm = id), SmoothForm.mpullback_id,
        LinearMap.id_apply]
    refine (h.mpullback_quotientMk_isotropy_eq_iff hreg rfl d _).2 ?_
    rw [hinv, hη₀q]
  refine ⟨SmoothForm.mpullback Φ Φ.contMDiff η₀,
    ⟨(Φ.isLocalDiffeomorph.isSymplectic_mpullback_iff Φ.surjective).2 hη₀, hdesc⟩,
    fun η hη ↦ ?_⟩
  -- Pullback along the surjective submersion `q` is injective.
  exact SmoothForm.mpullback_injective_of_surjective hq.contMDiff Quotient.mk''_surjective
    (hq.surjective_mfderiv (by simp)) (hη.2.trans hdesc.symm)

end Quotient

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
