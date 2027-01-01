/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Faithfulness
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.Generation

/-!
# The Lie functor on continuous homomorphisms

Every continuous homomorphism between finite-dimensional real Lie groups is smooth. This file
uses that automatic smoothness result to expose the Lie functor directly on bundled continuous
homomorphisms. Its identity, composition, exponential, and faithfulness laws are inherited from
the smooth Lie functor.

## Main results

* `ContinuousMonoidHom.lieMap` is the Lie map of a continuous homomorphism.
* `ContinuousMonoidHom.leftInvariantDerivationEquivGroupLieAlgebra_lieMap`: the Lie map, read on
  the tangent spaces at the identity, is the differential at the identity.
* `ContinuousMonoidHom.lieMap_comp` gives its composition law.
* `ContinuousMonoidHom.lieMap_injective` gives faithfulness on preconnected sources.
* `ContinuousMonoidHom.lieMap_apply_eq_of_lieExp`: a real-linear map `φ` with
  `exp ∘ φ = f ∘ exp` is the Lie map of `f`.
* `MonoidHom.groupLieAlgebraMap_apply_eq_of_forall_apply_mulInvariantExp_smul`: if a continuous
  homomorphism `f` maps `exp (t ξ)` to `exp (t η)` for every real `t`, then `df ξ = η`.
* `ContinuousMonoidHom.bijective_lieMap_iff_bijective_groupLieAlgebraMap`: the Lie map of `f` is
  bijective exactly when its differential at the identity is.
* `ContinuousMulEquiv.lieEquiv`: an isomorphism `e : G ≃ₜ* G'` of Lie groups is smooth in both
  directions, so its Lie map is an isomorphism `Lie(G) ≃ₗ⁅ℝ⁆ Lie(G')`, with inverse the Lie map of
  `e.symm`; `ContinuousMulEquiv.map_lieExp` gives `e (exp X) = exp (de X)`, and
  `ContinuousMulEquiv.lieEquiv_involutive` says that the Lie map of an involution is an involution.
-/

public section

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace ContinuousMonoidHom

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [LieGroup I ∞ G] [LieGroup I' ∞ G']

/-- The Lie-algebra homomorphism induced by a continuous homomorphism between finite-dimensional
real Lie groups. -/
public noncomputable def lieMap (f : G →ₜ* G') :
    LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G' :=
  _root_.lieMap (f.toContMDiffMonoidMorphism I I')

/-- The Lie map of a continuous homomorphism is the smooth Lie map obtained by automatic
smoothness. -/
theorem lieMap_def (f : G →ₜ* G') :
    lieMap (I := I) (I' := I') f =
      _root_.lieMap (f.toContMDiffMonoidMorphism I I') :=
  (rfl)

/-- Read on the tangent spaces at the identity, the Lie map of a continuous homomorphism `f` is its
differential `df` at the identity, `MonoidHom.groupLieAlgebraMap`. -/
theorem leftInvariantDerivationEquivGroupLieAlgebra_lieMap [T2Space G] [T2Space G']
    (h₁ : I.IsInteriorPoint (1 : G)) (h₁' : I'.IsInteriorPoint (1 : G')) (f : G →ₜ* G')
    (X : LeftInvariantDerivation I G) :
    leftInvariantDerivationEquivGroupLieAlgebra h₁' (lieMap (I := I) (I' := I') f X) =
      (f : G →* G').groupLieAlgebraMap I I' (leftInvariantDerivationEquivGroupLieAlgebra h₁ X) := by
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap
    (f.toContMDiffMonoidMorphism I I') X
  have hf : (f.toContMDiffMonoidMorphism I I').toMonoidHom = (f : G →* G') :=
    MonoidHom.ext fun x ↦ by simp
  rw [hf, LieEquiv.symm_apply_eq, leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at h
  rw [lieMap_def]
  exact h.symm

/-- The Lie map of the identity continuous homomorphism is the identity. -/
@[simp]
theorem lieMap_id :
    lieMap (I := I) (I' := I) (ContinuousMonoidHom.id G) = 1 := by
  have h : (ContinuousMonoidHom.id G).toContMDiffMonoidMorphism I I =
      ContMDiffMonoidMorphism.id := by
    apply DFunLike.coe_injective
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContMDiffMonoidMorphism.coe_id, ContinuousMonoidHom.coe_id]
  rw [lieMap, h, _root_.lieMap_id]

/-- The Lie map of a composite of continuous homomorphisms is the composite of their Lie maps. -/
theorem lieMap_comp
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G'']
    [FiniteDimensional ℝ E''] [LieGroup I'' ∞ G'']
    (f : G →ₜ* G') (g : G' →ₜ* G'') :
    lieMap (I := I) (I' := I'') (g.comp f) =
      (lieMap (I := I') (I' := I'') g).comp (lieMap (I := I) (I' := I') f) := by
  have h : (g.comp f).toContMDiffMonoidMorphism I I'' =
      (g.toContMDiffMonoidMorphism I' I'').comp
        (f.toContMDiffMonoidMorphism I I') := by
    apply DFunLike.coe_injective
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContMDiffMonoidMorphism.coe_comp,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContinuousMonoidHom.coe_comp]
  rw [lieMap, lieMap, lieMap, h, _root_.lieMap_comp]

/-- A continuous homomorphism intertwines Lie-group exponentials through its Lie map. -/
theorem map_lieExp (f : G →ₜ* G') (X : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : T2Space G' := I'.t2Space_of_lieGroup ∞
    f (_root_.lieExp X) = _root_.lieExp (lieMap (I := I) (I' := I') f X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space G' := I'.t2Space_of_lieGroup ∞
  dsimp only
  rw [lieMap, ← ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
    (I := I) (I' := I') f]
  exact _root_.map_lieExp (f.toContMDiffMonoidMorphism I I') X

/-- Continuous homomorphisms with the same Lie map agree on the identity component. -/
theorem eqOn_connectedComponentOfOne_of_lieMap_eq [IsTopologicalGroup G] {f g : G →ₜ* G'}
    (h : lieMap (I := I) (I' := I') f = lieMap (I := I) (I' := I') g) :
    Set.EqOn f g (Subgroup.connectedComponentOfOne G) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  rw [← TauCeti.closure_range_lieExp_eq_connectedComponentOfOne (I := I)]
  refine MonoidHom.eqOn_closure (f := f.toMonoidHom) (g := g.toMonoidHom) ?_
  rintro _ ⟨X, rfl⟩
  exact (f.map_lieExp (I' := I') X).trans (by rw [h]; exact (g.map_lieExp X).symm)

/-- The Lie map is injective on continuous homomorphisms out of a preconnected Lie group. -/
@[grind inj]
theorem lieMap_injective [PreconnectedSpace G] :
    Function.Injective (lieMap (I := I) (I' := I') :
      (G →ₜ* G') → LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G') := by
  intro f g h
  have hsmooth : f.toContMDiffMonoidMorphism I I' =
      g.toContMDiffMonoidMorphism I I' := by
    apply _root_.lieMap_injective
    exact h
  ext x
  simpa only [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] using
    congrArg (fun k : ContMDiffMonoidMorphism I I' ∞ G G' ↦ k x) hsmooth

/-- **The Lie map is determined by the exponential.** A real-linear map `φ : 𝔤 → 𝔤'` with
`exp(φ X) = f(exp X)` for every `X` is the Lie map of `f`. -/
theorem lieMap_apply_eq_of_lieExp [T2Space G] [BoundarylessManifold I G] [T2Space G']
    [BoundarylessManifold I' G'] (f : G →ₜ* G')
    (φ : LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I' G')
    (h : ∀ X, _root_.lieExp (φ X) = f (_root_.lieExp X)) (X : LeftInvariantDerivation I G) :
    lieMap (I := I) (I' := I') f X = φ X := by
  apply oneParameterSubgroup_injective (I := I') (G := G')
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← map_lieExp, ← map_smul, h]

/-- **The differential is determined by the exponential.** If a continuous homomorphism `f` of Lie
groups maps `exp (t ξ)` to `exp (t η)` for every real `t`, then its differential at the identity
maps `ξ` to `η`. -/
theorem _root_.MonoidHom.groupLieAlgebraMap_apply_eq_of_forall_apply_mulInvariantExp_smul
    [T2Space G] [T2Space G'] {f : G →* G'} (hf : Continuous f) {ξ : GroupLieAlgebra I G}
    {η : GroupLieAlgebra I' G'}
    (h : ∀ t : ℝ, f (mulInvariantExp (I := I) (t • ξ)) = mulInvariantExp (I := I') (t • η)) :
    f.groupLieAlgebraMap I I' ξ = η := by
  have hs : ContMDiff I I' ∞ f := TauCeti.Lie.contMDiff_of_continuous_monoidHom f hf
  -- The one-parameter subgroups generated by `df ξ` and `η` agree, so their velocities at `0` do.
  have hline (t : ℝ) : mulInvariantExp (I := I') (t • f.groupLieAlgebraMap I I' ξ) =
      mulInvariantExp (I := I') (t • η) := by
    rw [← map_smul, ← f.map_mulInvariantExp hs, h]
  have h₁ := hasMFDerivAt_mulInvariantExp_smul_zero (f.groupLieAlgebraMap I I' ξ)
  rw [funext hline] at h₁
  have h₂ := congrArg (fun A : ℝ →L[ℝ] E' ↦ A 1)
    (hasMFDerivAt_unique h₁ (hasMFDerivAt_mulInvariantExp_smul_zero η))
  exact (one_smul ℝ _).symm.trans (h₂.trans (one_smul ℝ _))

section GroupLieAlgebra

variable [T2Space G] [BoundarylessManifold I G] [T2Space G'] [BoundarylessManifold I' G']

/-- **The Lie map is bijective exactly when the differential is.** The Lie map of a continuous
homomorphism of Lie groups without boundary is bijective exactly when its differential at the
identity is. -/
theorem bijective_lieMap_iff_bijective_groupLieAlgebraMap (f : G →ₜ* G') :
    Function.Bijective (lieMap (I := I) (I' := I') f) ↔
      Function.Bijective ((f : G →* G').groupLieAlgebraMap I I') := by
  set ε := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  set ε' := leftInvariantDerivationEquivGroupLieAlgebra (I := I') (G := G')
    BoundarylessManifold.isInteriorPoint
  have hconj : ⇑((f : G →* G').groupLieAlgebraMap I I') =
      ε' ∘ lieMap (I := I) (I' := I') f ∘ ε.symm := by
    ext ξ
    simp only [Function.comp_apply, ε', ε,
      leftInvariantDerivationEquivGroupLieAlgebra_lieMap BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint, LinearEquiv.apply_symm_apply]
  rw [hconj, ε'.bijective.of_comp_iff', ε.symm.bijective.of_comp_iff]

end GroupLieAlgebra

end ContinuousMonoidHom

namespace ContinuousMulEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [LieGroup I ∞ G] [LieGroup I' ∞ G']

/-- The Lie map of `e.symm` undoes the Lie map of `e`. -/
private theorem lieMap_symm_lieMap (e : G ≃ₜ* G') (X : LeftInvariantDerivation I G) :
    ContinuousMonoidHom.lieMap (I := I') (I' := I) (ContinuousMonoidHom.ofClass e.symm)
      (ContinuousMonoidHom.lieMap (I := I) (I' := I') (ContinuousMonoidHom.ofClass e) X) = X := by
  have h : (ContinuousMonoidHom.ofClass e.symm).comp (ContinuousMonoidHom.ofClass e) =
      ContinuousMonoidHom.id G :=
    ContinuousMonoidHom.ext fun g ↦ e.symm_apply_apply g
  have := LieHom.congr_fun (ContinuousMonoidHom.lieMap_comp (I := I) (I' := I') (I'' := I)
    (ContinuousMonoidHom.ofClass e) (ContinuousMonoidHom.ofClass e.symm)) X
  rw [h, ContinuousMonoidHom.lieMap_id] at this
  exact this.symm

variable (I I') in
/-- The isomorphism of Lie algebras induced by an isomorphism of topological groups between
finite-dimensional real Lie groups. -/
def lieEquiv (e : G ≃ₜ* G') : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I' G' where
  __ := ContinuousMonoidHom.lieMap (I := I) (I' := I') (ContinuousMonoidHom.ofClass e)
  invFun := ContinuousMonoidHom.lieMap (I := I') (I' := I) (ContinuousMonoidHom.ofClass e.symm)
  left_inv := lieMap_symm_lieMap e
  right_inv X := by
    have := lieMap_symm_lieMap (I := I') (I' := I) e.symm X
    rw [symm_symm] at this
    exact this

/-- The Lie algebra isomorphism of `e` is its Lie map. -/
theorem lieEquiv_apply (e : G ≃ₜ* G') (X : LeftInvariantDerivation I G) :
    e.lieEquiv I I' X =
      ContinuousMonoidHom.lieMap (I := I) (I' := I') (ContinuousMonoidHom.ofClass e) X :=
  (rfl)

/-- The inverse of the Lie algebra isomorphism of `e` is that of `e.symm`. -/
@[simp]
theorem lieEquiv_symm (e : G ≃ₜ* G') : (e.lieEquiv I I').symm = e.symm.lieEquiv I' I :=
  LieEquiv.ext fun _ ↦ rfl

/-- The Lie algebra isomorphism of an involutive automorphism is an involution. -/
theorem lieEquiv_involutive {e : G ≃ₜ* G} (he : Function.Involutive e) :
    Function.Involutive (e.lieEquiv I I) := fun X ↦ by
  have h : e.symm = e := ContinuousMulEquiv.ext fun g ↦ e.symm_apply_eq.2 (he g).symm
  have hd : (e.lieEquiv I I).symm = e.lieEquiv I I := by rw [e.lieEquiv_symm, h]
  exact (DFunLike.congr_fun hd _).symm.trans (LieEquiv.symm_apply_apply _ X)

/-- The Lie algebra isomorphism of the identity is the identity. -/
@[simp]
theorem lieEquiv_refl : (ContinuousMulEquiv.refl G).lieEquiv I I = LieEquiv.refl := by
  have h : ContinuousMonoidHom.ofClass (ContinuousMulEquiv.refl G) = ContinuousMonoidHom.id G :=
    ContinuousMonoidHom.ext fun _ ↦ rfl
  refine LieEquiv.ext fun X ↦ ?_
  rw [lieEquiv_apply, LieEquiv.refl_apply, h]
  exact LieHom.congr_fun (ContinuousMonoidHom.lieMap_id (I := I)) X

/-- The Lie algebra isomorphism of a composite is the composite of the Lie algebra isomorphisms. -/
theorem lieEquiv_trans
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G'']
    [FiniteDimensional ℝ E''] [LieGroup I'' ∞ G''] (e : G ≃ₜ* G') (e' : G' ≃ₜ* G'') :
    (e.trans e').lieEquiv I I'' = (e.lieEquiv I I').trans (e'.lieEquiv I' I'') :=
  LieEquiv.ext fun X ↦ LieHom.congr_fun (ContinuousMonoidHom.lieMap_comp (I := I) (I' := I')
    (I'' := I'') (ContinuousMonoidHom.ofClass e) (ContinuousMonoidHom.ofClass e')) X

/-- An isomorphism of Lie groups intertwines the exponentials through its Lie algebra
isomorphism. -/
theorem map_lieExp [T2Space G] [BoundarylessManifold I G] [T2Space G']
    [BoundarylessManifold I' G'] (e : G ≃ₜ* G') (X : LeftInvariantDerivation I G) :
    e (lieExp X) = lieExp (e.lieEquiv I I' X) :=
  ContinuousMonoidHom.map_lieExp (I := I) (I' := I') (ContinuousMonoidHom.ofClass e) X

end ContinuousMulEquiv
