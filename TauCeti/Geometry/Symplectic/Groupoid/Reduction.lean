/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Isotropy.Quotient
public import TauCeti.Geometry.Symplectic.Groupoid.Hamiltonian
public import TauCeti.Geometry.Symplectic.Groupoid.ReducedForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Isotropy

/-!
# Groupoid reduction of a Hamiltonian space

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` by
symplectomorphisms, with coadjoint-equivariant moment map `μ : M → 𝔤*`. Then the cotangent groupoid
`T*G ⇉ 𝔤*`, the action groupoid `G ⋉ 𝔤*` of the coadjoint action, acts on `M` along `μ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`), the arrow `(g, μ x)` sending
`x` to `g • x`. Reduction by this groupoid action at `c ∈ 𝔤*` is the orbit space `Z_c / Γ_c` of the
isotropy group `Γ_c` of the groupoid at `c` acting on the fibre `Z_c` of the anchor over `c`
(`TauCeti.GroupoidAction.IsotropyQuotient`), with the form descended from the restriction `i^* σ` of
`σ` to the fibre. This file shows that, when `c` is a regular value of `μ` and the coadjoint
stabilizer `G_c` acts freely on the level `μ⁻¹(c)`, it recovers the Marsden–Weinstein–Meyer reduced
space `μ⁻¹(c) / G_c`: the two reduced spaces are diffeomorphic
(`isotropyQuotientDiffeomorphOrbitRelQuotient`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), and the groupoid reduced space carries a unique
symplectic form descending `i^* σ`
(`existsUnique_isSymplectic_mpullback_quotientMk_isotropy_eq_mpullback`, in the same namespace),
obtained from the Marsden–Weinstein–Meyer theorem
(`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`, in the same namespace).

* **The isotropy is the stabilizer.** The fibre of the anchor over `c` is the level `μ⁻¹(c)`
  (`TauCeti.CotangentGroupoid.anchor_eq_objOf_iff`), and the isotropy group of `G ⋉ 𝔤*` at `c`
  is the coadjoint stabilizer `G_c`, as a topological group
  (`TauCeti.ActionGroupoid.isotropyContinuousMulEquivStabilizer`), acting through the labels of
  its arrows, which are exactly the elements of `G_c`
  (`TauCeti.CotangentGroupoid.range_isotropy_label_objOf`).
* **Regularity, properness and freeness transfer.** If `c` is a regular value of `μ`, it is a
  regular value of the anchor
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isRegularValue_anchor`); a proper action of `G`
  makes the isotropy action on the fibre proper
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_isotropy`, from the general
  `TauCeti.ActionGroupoid.properSMul_isotropy`), and the isotropy action is free when `G_c` acts
  freely on the level (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_isotropy`, from
  the general `TauCeti.GroupoidAction.isCancelSMul_isotropy`). So the fibre and `Z_c / Γ_c` are
  smooth manifolds, with the atlases
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.fiberChartedSpace` and
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientChartedSpace` of the general
  groupoid-action results, and the orbit projection is a submersion
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSubmersion_quotientMk_isotropy`).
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
  groupoid reduced space carries a unique symplectic form descending `i^* σ`
  (`existsUnique_isSymplectic_mpullback_quotientMk_isotropy_eq_mpullback`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
* **The groupoid reduced form is the Marsden–Weinstein–Meyer form.** The reduced form of the
  cotangent groupoid action, `TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`, defined
  for any multiplicative action of a Lie groupoid with a multiplicative form, is the pullback
  along `[x] ↦ [x]` of the Marsden–Weinstein–Meyer form: a two-form `η` on `μ⁻¹(c) / G_c`
  satisfies `π^* η = i^* σ` exactly when its pullback to `Z_c / Γ_c` is the groupoid reduced form
  (`mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). So the diffeomorphism of reduced spaces matches
  the two reduced forms.

The naive orbit space `μ⁻¹(c) / G` is not defined when `μ⁻¹(c)` is nonempty and `c` is not
coadjoint-invariant, since then `μ⁻¹(c)` is not `G`-invariant; it is the isotropy of the groupoid at
`c`, not the whole group, that acts on the fibre.

## Main definitions

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.fiberChartedSpace`,
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientChartedSpace`: the atlases of the
  fibre of the anchor over a regular value and of the groupoid reduced space.
* `isotropyQuotientDiffeomorphOrbitRelQuotient`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the groupoid reduced space is diffeomorphic to
  the Marsden–Weinstein–Meyer reduced space.

## Main results

* `TauCeti.CotangentGroupoid.range_isotropy_label_objOf`: the labels of the isotropy arrows of
  the cotangent groupoid at `c` are the elements of the coadjoint stabilizer `G_c`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isRegularValue_anchor`: a regular value of `μ`
  is a regular value of the anchor.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_isotropy`,
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_isotropy`: the isotropy group acts
  properly on the fibre when `G` acts properly on `M`, and freely when `G_c` acts freely on the
  level.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finrank_quotientModelSpace_isotropy_eq`: the
  model spaces of the two reduced spaces have the same dimension when the level `μ⁻¹(c)` is
  nonempty.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_isotropy_eq_iff`: the
  diffeomorphism matches the descent equations of the two reduced forms.
* `existsUnique_isSymplectic_mpullback_quotientMk_isotropy_eq_mpullback`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the groupoid reduced space carries a unique
  symplectic form descending `i^* σ`.
* `mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the groupoid reduced form corresponds to the
  Marsden–Weinstein–Meyer form.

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

/-- **The isotropy of the cotangent groupoid is the coadjoint stabilizer.** The labels of the
arrows of `T*G ⇉ 𝔤*` from a covector `c` to itself are exactly the elements of the coadjoint
stabilizer `G_c`. -/
theorem range_isotropy_label_objOf (c : Module.Dual ℝ (GroupLieAlgebra I G)) :
    Set.range (fun a : Isotropy (ActionCategory G (CoadjointModule I G)) (objOf I G c) ↦
      a.arrow.hom.hom) = (coadjointRepresentation ℝ I G).stabilizer c := by
  rw [ActionCategory.range_isotropy_label,
    CoadjointModule.stabilizer_eq_stabilizer_coadjointRepresentation]
  -- Read in `E →ₗ[ℝ] ℝ`, `c` is an element of the algebraic dual only after unfolding
  -- `Module.Dual`, which `rw` does not do, so the two functionals are compared as terms.
  exact congrArg _ (congrArg _ ((congrArg ContinuousLinearMap.toLinearMap
    (CoadjointModule.of.symm_apply_apply _)).trans (LinearMap.coe_toContinuousLinearMap _)))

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

/-- **The isotropy group acts properly on the fibre.** If `G` acts properly on `M`, then the
isotropy group of the cotangent groupoid at `c` acts properly on the fibre of the anchor over `c`,
the level `μ⁻¹(c)`. This is `TauCeti.ActionGroupoid.properSMul_isotropy` for the moment map. -/
theorem properSMul_isotropy [ProperSMul G M] (h : σ.IsEquivariantMomentMap μ) :
    ProperSMul (Isotropy (ActionCategory G (CoadjointModule I G)) (CotangentGroupoid.objOf I G c))
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} :=
  ActionGroupoid.properSMul_isotropy (CotangentGroupoid.momentHom μ h.apply_smul) _

/-- **The isotropy group acts freely on the fibre** when the coadjoint stabilizer `G_c` acts freely
on the level `μ⁻¹(c)`. -/
theorem isCancelSMul_isotropy (h : σ.IsEquivariantMomentMap μ)
    [IsCancelSMul ((coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] :
    IsCancelSMul
      (Isotropy (ActionCategory G (CoadjointModule I G)) (CotangentGroupoid.objOf I G c))
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} := by
  -- An element of `G` fixing a point of the level lies in `G_c`, so it is trivial.
  refine GroupoidAction.isCancelSMul_isotropy _ _ fun z hz ↦
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have hz : μ z = c := (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1
    (congrArg (ActionCategory.objEquiv G (CoadjointModule I G)) hz)
  have hgz : g • z = z := MulAction.mem_stabilizer_iff.1 hg
  have hk := h.mem_stabilizer_coadjointRepresentation_of_apply_eq hz (by rw [hgz, hz])
  have h1 : (⟨g, hk⟩ : (coadjointRepresentation ℝ I G).stabilizer c) = 1 :=
    IsCancelSMul.right_cancel _ _ (⟨z, h.mem_levelSubMulAction.2 hz⟩ : h.levelSubMulAction c)
      (Subtype.ext (by simpa using hgz))
  exact congrArg Subtype.val h1

/-! ### The groupoid reduced space -/

section Quotient

variable [I.Boundaryless] [SecondCountableTopology G] [I'.Boundaryless]
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  {n : ℕ} (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)

/-- **The atlas of the fibre** of the anchor of the cotangent groupoid action over a regular value
`c` of `μ`: the regular-fibre atlas `TauCeti.IsLieGroupoidAction.fiberChartedSpace` of the
groupoid action, on the level `μ⁻¹(c)`. It is not a global instance. It is exposed so that it
unfolds to that generic atlas, in which `TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`
and its characterization `TauCeti.SmoothTwoForm.IsMultiplicativeAction.eq_reducedForm_iff` are
typed; the comparison theorem
`mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff` below relies on this. -/
@[expose, instance_reducible]
def fiberChartedSpace :
    ChartedSpace (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} :=
  haveI := h.isLieGroupoidAction
  IsLieGroupoidAction.fiberChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)

/-- **The fibre of the anchor over a regular value is a smooth manifold**, for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.fiberChartedSpace`. -/
theorem isManifold_fiber :
    letI := h.fiberChartedSpace hreg
    IsManifold 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ) ∞
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} :=
  haveI := h.isLieGroupoidAction
  IsLieGroupoidAction.isManifold_fiber 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)

/-- **The fibre of the anchor over a regular value is an embedded submanifold**: its inclusion
into `M` is a smooth embedding. -/
theorem isSmoothEmbedding_coe_fiber :
    letI := h.fiberChartedSpace hreg
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ) I' ∞
      (Subtype.val : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} → M) :=
  haveI := h.isLieGroupoidAction
  IsLieGroupoidAction.isSmoothEmbedding_coe_fiber 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)

/-- The level `μ⁻¹(c)`, with its regular-level atlas, is diffeomorphic to the fibre of the anchor
over `c`, with the regular-fibre atlas of the groupoid action, by the identity of points. -/
private def levelDiffeomorphFiber :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.fiberChartedSpace hreg
    h.levelSubMulAction c ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ),
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)⟯
      {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} :=
  letI := h.levelSubMulActionChartedSpace c hreg hn
  letI := h.fiberChartedSpace hreg
  { toFun z := ⟨z, (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
      (h.mem_levelSubMulAction.1 z.property)⟩
    invFun x := ⟨x, h.mem_levelSubMulAction.2
      ((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 x.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    contMDiff_toFun := (h.isSmoothEmbedding_coe_fiber hreg).contMDiff_iff_comp.2
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
    contMDiff_invFun := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff_iff_comp.2
      (h.isSmoothEmbedding_coe_fiber hreg).contMDiff }

private theorem coe_comp_levelDiffeomorphFiber :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.fiberChartedSpace hreg
    Subtype.val ∘ h.levelDiffeomorphFiber hreg hn = (Subtype.val : h.levelSubMulAction c → M) :=
  (rfl)

/-- Two points of the level lie in one orbit of the isotropy group, read on the fibre, exactly
when they lie in one orbit of the coadjoint stabilizer `G_c`. -/
private theorem quotientMk_levelDiffeomorphFiber_eq_iff (z z' : h.levelSubMulAction c) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.fiberChartedSpace hreg
    (Quotient.mk'' (h.levelDiffeomorphFiber hreg hn z) :
        GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
          (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
            (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c)) =
        Quotient.mk'' (h.levelDiffeomorphFiber hreg hn z') ↔
      ∃ k : (coadjointRepresentation ℝ I G).stabilizer c, k • z' = z := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.fiberChartedSpace hreg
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
    obtain ⟨g, hg⟩ := GroupoidAction.exists_isotropy_label_eq
      (CotangentGroupoid.momentHom μ h.apply_smul)
      ((ActionCategory.objEquiv G _).injective ((CotangentGroupoid.anchor_eq_objOf_iff _).2 hz'))
      ((ActionCategory.objEquiv G _).injective ((CotangentGroupoid.anchor_eq_objOf_iff _).2 hz))
      hkz
    exact ⟨g, Subtype.ext ((GroupoidAction.coe_smul_actionCategory
      (CotangentGroupoid.momentHom μ h.apply_smul) g _).trans (hg ▸ hkz))⟩

variable [ProperSMul G M]
  [IsCancelSMul ((coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : EmbeddedLieSubgroupData I ((coadjointRepresentation ℝ I G).stabilizer c) F)

/-- **The atlas of the groupoid reduced space** `Z_c / Γ_c`: the atlas
`TauCeti.IsLieGroupoidAction.isotropyQuotientChartedSpace` of the quotient manifold theorem, for
the free and proper action of the isotropy group of the cotangent groupoid at a regular value `c`
of `μ` on the fibre of the anchor over `c`. It is not a global instance. It is exposed so that it
unfolds to that generic atlas, in which `TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`
is typed; the statement of the comparison theorem
`mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff` below relies on this. -/
@[expose, instance_reducible]
def isotropyQuotientChartedSpace :
    ChartedSpace
      (ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
          finrank ℝ (CoadjointModule I G)) → ℝ) -
            IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
              (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
        (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ))
      (GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c)) :=
  haveI := h.isLieGroupoidAction
  haveI := h.properSMul_isotropy (c := c)
  haveI := h.isCancelSMul_isotropy (c := c)
  IsLieGroupoidAction.isotropyQuotientChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)

/-- **The groupoid reduced space is a smooth manifold** `Z_c / Γ_c`, for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientChartedSpace`. -/
theorem isManifold_isotropyQuotient :
    letI := h.isotropyQuotientChartedSpace hreg
    IsManifold
      𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
            finrank ℝ (CoadjointModule I G)) → ℝ) -
              IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
                (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
          (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)) ∞
      (GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c)) :=
  haveI := h.isLieGroupoidAction
  haveI := h.properSMul_isotropy (c := c)
  haveI := h.isCancelSMul_isotropy (c := c)
  IsLieGroupoidAction.isManifold_isotropyQuotient 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)

/-- **The orbit projection onto the groupoid reduced space is a smooth submersion.** -/
theorem isSubmersion_quotientMk_isotropy :
    letI := h.fiberChartedSpace hreg
    letI := h.isotropyQuotientChartedSpace hreg
    Manifold.IsSubmersion 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
            finrank ℝ (CoadjointModule I G)) → ℝ) -
              IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
                (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
          (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)) ∞
      (Quotient.mk'' : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c} →
        GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
          (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
            (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c)) :=
  haveI := h.isLieGroupoidAction
  haveI := h.properSMul_isotropy (c := c)
  haveI := h.isCancelSMul_isotropy (c := c)
  IsLieGroupoidAction.isSubmersion_quotientMk_isotropy 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) (h.isRegularValue_anchor hreg)

/-- The orbit projection of the groupoid reduced space, read on the level, is a submersion. -/
private theorem isSubmersion_quotientMk_comp_levelDiffeomorphFiber :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.fiberChartedSpace hreg
    letI := h.isotropyQuotientChartedSpace hreg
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
  let := h.fiberChartedSpace hreg
  let := h.isotropyQuotientChartedSpace hreg
  have := h.isManifold_isotropyQuotient hreg
  exact (h.isSubmersion_quotientMk_isotropy hreg).comp_diffeomorph
    (h.levelDiffeomorphFiber hreg hn) (by simp)

/-- **The groupoid reduced space is the Marsden–Weinstein–Meyer reduced space.** Let `G` act
properly with equivariant moment map `μ`, let `c` be a regular value of `μ`, and let `G_c` act
freely on the level `μ⁻¹(c)`. Then the identity of points induces a diffeomorphism `[x] ↦ [x]`
from the reduced space of the cotangent groupoid action at `c`, the orbit space `Z_c / Γ_c` of its
isotropy group acting on the fibre of the anchor, onto the reduced space `μ⁻¹(c) / G_c`, with the
Lie group structure `d` on `G_c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient_mk`). -/
def isotropyQuotientDiffeomorphOrbitRelQuotient :
    letI := h.isotropyQuotientChartedSpace hreg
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
  letI := h.fiberChartedSpace hreg
  letI := h.isotropyQuotientChartedSpace hreg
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
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d (Quotient.mk'' x) =
      Quotient.mk _ ⟨x, h.mem_levelSubMulAction.2
        ((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 x.property)⟩ := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.fiberChartedSpace hreg
  let := h.isotropyQuotientChartedSpace hreg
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
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).symm (Quotient.mk _ z) =
      Quotient.mk'' ⟨z, (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
        (h.mem_levelSubMulAction.1 z.property)⟩ := by
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  exact (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).toEquiv.symm_apply_eq.2
    (h.isotropyQuotientDiffeomorphOrbitRelQuotient_mk hreg hn d ⟨z,
      (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
        (h.mem_levelSubMulAction.1 z.property)⟩).symm

include hreg hn d in
/-- **The two reduced spaces have model spaces of the same dimension.** When the level `μ⁻¹(c)`
contains a point `z`, the model space of the groupoid reduced space `Z_c / Γ_c` has the dimension
of the model space of the Marsden–Weinstein–Meyer reduced space `μ⁻¹(c) / G_c`: the differential
of `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient` at
the orbit of `z` identifies them. -/
theorem finrank_quotientModelSpace_isotropy_eq (z : h.levelSubMulAction c) :
    finrank ℝ (ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
          finrank ℝ (CoadjointModule I G)) → ℝ) -
            IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
              (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
        (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)) =
      finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) := by
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_isotropyQuotient hreg
  have := h.isManifold_orbitRelQuotient hreg hn d
  exact ((h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).symm
    |>.mfderivToContinuousLinearEquiv (by simp) (Quotient.mk _ z)).toLinearEquiv.finrank_eq.symm

/-- **The descent equations of the two reduced forms correspond.** A two-form `η` on the groupoid
reduced space `Z_c / Γ_c` descends the restriction `i^* σ` of `σ` to the fibre of the anchor,
`q^* η = i^* σ` for the orbit projection `q`, exactly when its transport to `μ⁻¹(c) / G_c` along
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient`
descends the restriction of `σ` to the level `μ⁻¹(c)`. -/
theorem mpullback_quotientMk_isotropy_eq_iff
    (η : letI := h.isotropyQuotientChartedSpace hreg
      haveI := h.isManifold_isotropyQuotient hreg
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
    letI := h.fiberChartedSpace hreg
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_fiber hreg
    haveI := h.isManifold_isotropyQuotient hreg
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    SmoothForm.mpullback _ (h.isSubmersion_quotientMk_isotropy hreg).contMDiff η =
        SmoothForm.mpullback Subtype.val (h.isSmoothEmbedding_coe_fiber hreg).contMDiff σ ↔
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
          (SmoothForm.mpullback _
            (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).symm.contMDiff η) =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.fiberChartedSpace hreg
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_fiber hreg
  have := h.isManifold_isotropyQuotient hreg
  have := h.isManifold_orbitRelQuotient hreg hn d
  set φ := h.levelDiffeomorphFiber hreg hn
  -- Read on the level, the transported orbit projection is the orbit projection of the fibre.
  have hcomp : ⇑(h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).symm ∘
      Quotient.mk (MulAction.orbitRel ((coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c)) = Quotient.mk _ ∘ φ := by
    funext z
    exact h.isotropyQuotientDiffeomorphOrbitRelQuotient_symm_mk hreg hn d z
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ φ.contMDiff
      (h.isSubmersion_quotientMk_isotropy hreg).contMDiff hcomp,
    SmoothForm.mpullback_congr _ ((h.isSmoothEmbedding_coe_fiber hreg).contMDiff.comp φ.contMDiff)
      (h.coe_comp_levelDiffeomorphFiber hreg hn).symm,
    ← SmoothForm.mpullback_mpullback φ Subtype.val φ.contMDiff
      (h.isSmoothEmbedding_coe_fiber hreg).contMDiff σ]
  exact (SmoothForm.mpullback_injective_of_rightInverse φ.contMDiff φ.symm.contMDiff
    φ.apply_symm_apply).eq_iff.symm

/-- **Groupoid reduction recovers Marsden–Weinstein–Meyer reduction.** Let a Lie group `G` act
smoothly and properly by symplectomorphisms on a symplectic manifold `(M, σ)`, with
coadjoint-equivariant moment map `μ`, let `c` be a regular value of `μ`, and let the coadjoint
stabilizer `G_c` act freely on the level `μ⁻¹(c)`. Then the reduced space `Z_c / Γ_c` of the
cotangent groupoid action at `c`, the orbit space of the isotropy group `Γ_c` acting on the fibre
`Z_c` of the anchor, carries a unique symplectic form `η` with `q^* η = i^* σ`, for the orbit
projection `q` and the inclusion `i` of the fibre. Through
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_isotropy_eq_iff`, `η`
corresponds to the Marsden–Weinstein–Meyer reduced form on `μ⁻¹(c) / G_c`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_isotropy_eq_mpullback
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.fiberChartedSpace hreg
    letI := h.isotropyQuotientChartedSpace hreg
    haveI := h.isManifold_fiber hreg
    haveI := h.isManifold_isotropyQuotient hreg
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
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_isotropy hreg).contMDiff η =
          SmoothForm.mpullback Subtype.val (h.isSmoothEmbedding_coe_fiber hreg).contMDiff σ := by
  let := h.fiberChartedSpace hreg
  let := h.isotropyQuotientChartedSpace hreg
  have := h.isManifold_fiber hreg
  have := h.isManifold_isotropyQuotient hreg
  have hq := h.isSubmersion_quotientMk_isotropy hreg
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
  -- Transport the Marsden–Weinstein–Meyer reduced form `η₀` along `Φ`.
  obtain ⟨η₀, ⟨hη₀, hη₀q⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg rfl d hσ hG
  have hdesc : SmoothForm.mpullback _ hq.contMDiff (SmoothForm.mpullback Φ Φ.contMDiff η₀) =
      SmoothForm.mpullback Subtype.val (h.isSmoothEmbedding_coe_fiber hreg).contMDiff σ := by
    refine (h.mpullback_quotientMk_isotropy_eq_iff hreg rfl d _).2 ?_
    rw [SmoothForm.mpullback_symm_mpullback, hη₀q]
  refine ⟨SmoothForm.mpullback Φ Φ.contMDiff η₀,
    ⟨(Φ.isLocalDiffeomorph.isSymplectic_mpullback_iff Φ.surjective).2 hη₀, hdesc⟩,
    fun η hη ↦ ?_⟩
  -- Pullback along the surjective submersion `q` is injective.
  exact SmoothForm.mpullback_injective_of_surjective hq.contMDiff Quotient.mk''_surjective
    (hq.surjective_mfderiv (by simp)) (hη.2.trans hdesc.symm)

/-! ### The groupoid reduced form is the Marsden–Weinstein–Meyer form -/

/-- **The groupoid reduced form is the Marsden–Weinstein–Meyer form.** Let `G` act properly, by
maps preserving `σ`, with equivariant moment map `μ`, let `c` be a regular value of `μ`, and let
`G_c` act freely on the level `μ⁻¹(c)`. A two-form `η` on the Marsden–Weinstein–Meyer reduced space
`μ⁻¹(c) / G_c` descends the restriction of `σ` to the level, `π^* η = i^* σ`, exactly when the
diffeomorphism `Φ : Z_c / Γ_c ≃ μ⁻¹(c) / G_c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient`)
pulls it back to the reduced form of the cotangent groupoid action
(`TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`). So `Φ` carries any form descending
`i^* σ` to the groupoid reduced form. -/
theorem mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (η : letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c))) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_isotropyQuotient hreg
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := h.isLieGroupoidAction
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    SmoothForm.mpullback _ (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d).contMDiff η =
        (h.isMultiplicativeAction hG).reducedForm (h.isRegularValue_anchor hreg) ↔
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.fiberChartedSpace hreg
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_fiber hreg
  have := h.isManifold_isotropyQuotient hreg
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := h.isLieGroupoidAction
  have := h.properSMul_isotropy (c := c)
  have := h.isCancelSMul_isotropy (c := c)
  set Φ := h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg hn d
  -- `eq_reducedForm_iff` is typed in the generic groupoid-action atlases; it applies here because
  -- the exposed `fiberChartedSpace` and `isotropyQuotientChartedSpace` unfold to them.
  rw [(h.isMultiplicativeAction hG).eq_reducedForm_iff,
    h.mpullback_quotientMk_isotropy_eq_iff hreg hn d, SmoothForm.mpullback_symm_mpullback]

end Quotient

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
