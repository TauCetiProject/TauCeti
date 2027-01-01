/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.GroupTheory.FixedPointFree
import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# The differential at the identity of a group homomorphism

A group homomorphism `φ : K →* G` between groups modelled on manifolds has a differential at the
identity `dφ : Lie(K) → Lie(G)`, a continuous linear map between the tangent Lie algebras. This
file names that map and proves its functor laws: the identity homomorphism has identity
differential, and the chain rule holds at the identity for homomorphisms differentiable there.
It also computes the differentials of the projections and inclusions of a product `G × K`, which
identify the tangent Lie algebra of `G × K` with the product of those of `G` and `K`.

## Main definitions

* `MonoidHom.groupLieAlgebraMap`: the differential at the identity of a group homomorphism, as a
  continuous linear map between tangent Lie algebras.
* `MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt`: the differential at the identity of a
  homomorphism that is a local diffeomorphism there, as a continuous linear equivalence.

## Main results

* `MonoidHom.hasMFDerivAt_groupLieAlgebraMap`: the differential is the derivative at the identity as
  a map of manifolds, for a homomorphism differentiable there.
* `MonoidHom.groupLieAlgebraMap_id`: the differential of the identity is the identity.
* `MonoidHom.groupLieAlgebraMap_comp`: the chain rule at the identity.
* `MonoidHom.mvfderiv_comp_one_apply`: the chain rule at the identity for a homomorphism followed by
  a map to a normed space, for instance a representation.
* `MonoidHom.groupLieAlgebraMap_invMonoidHom`: inversion of a commutative Lie group has differential
  `-1`.
* `MonoidHom.hasMFDerivAt_commutatorMap`: the map `g ↦ g / φ g` has differential `1 - dφ`.
* `MonoidHom.groupLieAlgebraMap_comp_groupLieAlgebraMap_eq_zero`: if `ψ ∘ φ = 1`, then
  `dψ ∘ dφ = 0`.
* `MonoidHom.groupLieAlgebraMap_fst`, `MonoidHom.groupLieAlgebraMap_snd`,
  `MonoidHom.groupLieAlgebraMap_inl`, `MonoidHom.groupLieAlgebraMap_inr`: the tangent Lie algebra
  of `G × K` at the identity is the product of those of `G` and `K`, and the projections and
  inclusions of the factors have the linear projections and inclusions as differentials.
* `MonoidHom.prodMk_groupLieAlgebraMap_fst_groupLieAlgebraMap_snd`: an element of the tangent Lie
  algebra of `G × K` is the pair of its two projections.
* `MonoidHom.mdifferentiableAt_inl`, `MonoidHom.mdifferentiableAt_inr`: the inclusions of the
  factors are differentiable.
* `MonoidHom.groupLieAlgebraMap_apply_eq_add_of_prod`: the differential of a homomorphism out of
  `G × K` is the sum of the differentials of its restrictions to the two factors.
* `MonoidHom.groupLieAlgebraMap_prodMap`: the differential of a product of homomorphisms is the
  product of their differentials.
-/

public section

noncomputable section

open scoped Manifold

namespace MonoidHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]

/-- The differential `dφ : Lie(K) → Lie(G)` at the identity of a group homomorphism `φ : K →* G`,
as a continuous linear map between the tangent Lie algebras. It is zero when `φ` is not
differentiable at the identity. -/
def groupLieAlgebraMap (φ : K →* G) (J : ModelWithCorners 𝕜 F HK)
    (I : ModelWithCorners 𝕜 E H) : GroupLieAlgebra J K →L[𝕜] GroupLieAlgebra I G :=
  mfderiv J I φ 1

/-- The differential at the identity of `φ`, applied to `ξ`. -/
theorem groupLieAlgebraMap_apply (φ : K →* G) (J : ModelWithCorners 𝕜 F HK)
    (ξ : GroupLieAlgebra J K) : φ.groupLieAlgebraMap J I ξ = mfderiv J I φ 1 ξ :=
  (rfl)

/-- A homomorphism that is differentiable at the identity has derivative `φ.groupLieAlgebraMap J I`
there, as a map of manifolds. -/
theorem hasMFDerivAt_groupLieAlgebraMap {J : ModelWithCorners 𝕜 F HK} {φ : K →* G}
    (hφ : MDifferentiableAt J I φ 1) : HasMFDerivAt J I φ 1 (φ.groupLieAlgebraMap J I) :=
  -- The tangent space of `G` at `φ 1` is the model space of `G` by definition, as is
  -- `GroupLieAlgebra I G`.
  hφ.hasMFDerivAt

/-- The differential of the identity homomorphism is the identity. -/
@[simp]
theorem groupLieAlgebraMap_id :
    (MonoidHom.id G).groupLieAlgebraMap I I = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  ext ξ
  rw [groupLieAlgebraMap_apply, coe_id, mfderiv_id]

/-- **The chain rule at the identity.** The differential of a composite of homomorphisms that are
differentiable at the identity is the composite of their differentials. -/
theorem groupLieAlgebraMap_comp {F' HK' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] [TopologicalSpace HK'] {J' : ModelWithCorners 𝕜 F' HK'} {K' : Type*}
    [TopologicalSpace K'] [ChartedSpace HK' K'] [Group K'] {J : ModelWithCorners 𝕜 F HK}
    (ψ : K →* G) (φ : K' →* K) (hψ : MDifferentiableAt J I ψ 1)
    (hφ : MDifferentiableAt J' J φ 1) :
    (ψ.comp φ).groupLieAlgebraMap J' I =
      (ψ.groupLieAlgebraMap J I).comp (φ.groupLieAlgebraMap J' J) := by
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, groupLieAlgebraMap_apply, coe_comp]
  exact mfderiv_comp_apply_of_eq 1 hψ hφ (map_one φ) ξ

/-- **The chain rule at the identity for maps to normed spaces.** If `ρ` is a map from `G` to a
normed space, for instance a representation, then `d(ρ ∘ φ) ξ = dρ(dφ ξ)` at the identity. -/
theorem mvfderiv_comp_one_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {J : ModelWithCorners 𝕜 F HK} {ρ : G → V} (hρ : MDifferentiableAt I 𝓘(𝕜, V) ρ 1) {φ : K →* G}
    (hφ : MDifferentiableAt J I φ 1) (ξ : GroupLieAlgebra J K) :
    mvfderiv J (ρ ∘ φ) 1 ξ = mvfderiv I ρ 1 (φ.groupLieAlgebraMap J I ξ) :=
  (mvfderiv_comp_apply_of_eq 1 hρ hφ (map_one φ) ξ).trans
    (congrArg (mvfderiv I ρ 1) (φ.groupLieAlgebraMap_apply J ξ)).symm

/-- The differential at the identity of a homomorphism that is not differentiable there is zero. -/
theorem groupLieAlgebraMap_eq_zero_of_not_mdifferentiableAt {J : ModelWithCorners 𝕜 F HK}
    (φ : K →* G) (h : ¬MDifferentiableAt J I φ 1) : φ.groupLieAlgebraMap J I = 0 :=
  -- `mfderiv` lands in the tangent space of `G` at `φ 1`, which is the model space `E` by
  -- definition, as is `GroupLieAlgebra I G`.
  mfderiv_zero_of_not_mdifferentiableAt h

/-- The trivial homomorphism has zero differential. -/
@[simp]
theorem groupLieAlgebraMap_one {J : ModelWithCorners 𝕜 F HK} :
    (1 : K →* G).groupLieAlgebraMap J I = 0 := by
  ext ξ
  -- `rw` closes the goal by `rfl`: the two zeros lie in the tangent space of `G` at `1` and in
  -- `GroupLieAlgebra I G`, which are the same model space by definition.
  rw [groupLieAlgebraMap_apply, show ⇑(1 : K →* G) = fun _ ↦ 1 from funext one_apply,
    mfderiv_const]

/-- **Inversion of a commutative Lie group has differential `-1`** at the identity. -/
@[simp]
theorem groupLieAlgebraMap_invMonoidHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I 1 G] :
    (invMonoidHom : G →* G).groupLieAlgebraMap I I =
      -ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  ext ξ
  rw [groupLieAlgebraMap_apply, coe_invMonoidHom, GroupLieAlgebra.mfderiv_inv_one_apply,
    _root_.neg_apply, ContinuousLinearMap.id_apply]

/-- **The differential of the commutator map.** If the endomorphism `φ` of a Lie group is
differentiable at `1`, then `g ↦ g / φ g` has differential `1 - dφ` at `1`. -/
theorem hasMFDerivAt_commutatorMap [LieGroup I 1 G] {φ : G →* G} (hφ : MDifferentiableAt I I φ 1) :
    HasMFDerivAt I I (commutatorMap φ) 1
      (ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) - φ.groupLieAlgebraMap I I) := by
  -- The tangent spaces of `G` at `1`, `φ 1` and `(φ 1)⁻¹` are the model space `E` by definition.
  -- The derivatives of inversion and multiplication are needed at `φ 1` and at `(id 1, (φ 1)⁻¹)`.
  -- These points equal `1` and `(1, 1)` only by `map_one`, so the derivatives are stated as linear
  -- maps between model spaces, for which the base point can be substituted.
  have hinv (g : G) (hg : g = 1) : HasMFDerivAt I I (fun g : G ↦ g⁻¹) g
      (mfderiv I I (fun g : G ↦ g⁻¹) 1 : E →L[𝕜] E) := by
    subst hg
    exact ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hmul (p : G × G) (hp : p = (1, 1)) : HasMFDerivAt (I.prod I) I
      (fun p : G × G ↦ p.1 * p.2) p
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1) : E × E →L[𝕜] E) := by
    subst hp
    exact ((contMDiff_mul I 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hφinv := (hinv (φ 1) (map_one φ)).comp 1 (hasMFDerivAt_groupLieAlgebraMap hφ)
  have h := (hmul (_root_.id 1, (φ 1)⁻¹) (by simp)).comp (f := fun g : G ↦ (_root_.id g, (φ g)⁻¹)) 1
    ((hasMFDerivAt_id (I := I) (1 : G)).prodMk hφinv)
  refine (h.congr_of_eventuallyEq (.of_forall fun g ↦ div_eq_mul_inv g (φ g))).congr_mfderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  -- `exact` and `refine` rather than `rw`: the terms live in tangent spaces at different points,
  -- which agree with `GroupLieAlgebra I G` only by definition.
  refine (mfderiv_mul_apply_one v _).trans ?_
  exact (congrArg (v + ·) (GroupLieAlgebra.mfderiv_inv_one_apply (φ.groupLieAlgebraMap I I v))).trans
    (sub_eq_add_neg v _).symm

/-- If `ψ ∘ φ = 1`, then `dψ ∘ dφ = 0`. -/
theorem groupLieAlgebraMap_comp_groupLieAlgebraMap_eq_zero {F' HK' : Type*}
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [TopologicalSpace HK']
    {J' : ModelWithCorners 𝕜 F' HK'} {K' : Type*} [TopologicalSpace K'] [ChartedSpace HK' K']
    [Group K'] {J : ModelWithCorners 𝕜 F HK} (ψ : K →* G) (φ : K' →* K) (h : ψ.comp φ = 1) :
    (ψ.groupLieAlgebraMap J I).comp (φ.groupLieAlgebraMap J' J) = 0 := by
  by_cases hφ : MDifferentiableAt J' J φ 1
  · by_cases hψ : MDifferentiableAt J I ψ 1
    · rw [← groupLieAlgebraMap_comp ψ φ hψ hφ, h, groupLieAlgebraMap_one]
    · rw [groupLieAlgebraMap_eq_zero_of_not_mdifferentiableAt ψ hψ,
        ContinuousLinearMap.zero_comp]
  · rw [groupLieAlgebraMap_eq_zero_of_not_mdifferentiableAt φ hφ, ContinuousLinearMap.comp_zero]

/-- The differential `dφ : Lie(K) ≃ Lie(G)` at the identity of a group homomorphism `φ : K →* G`
that is a `C^n` local diffeomorphism at the identity, for `n ≠ 0`, as a continuous linear
equivalence between the tangent Lie algebras. It does not assert that `dφ` preserves brackets. -/
def groupLieAlgebraEquivOfIsLocalDiffeomorphAt {J : ModelWithCorners 𝕜 F HK} (φ : K →* G)
    {n : WithTop ℕ∞} (hφ : IsLocalDiffeomorphAt J I n φ 1) (hn : n ≠ 0) :
    GroupLieAlgebra J K ≃L[𝕜] GroupLieAlgebra I G :=
  -- The tangent space of `G` at `φ 1` is the model space of `G` by definition, as is
  -- `GroupLieAlgebra I G`.
  hφ.mfderivToContinuousLinearEquiv hn

/-- The equivalence `Lie(K) ≃ Lie(G)` induced by a local diffeomorphism at the identity is the
differential `φ.groupLieAlgebraMap J I`. -/
@[simp]
theorem coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt {J : ModelWithCorners 𝕜 F HK}
    (φ : K →* G) {n : WithTop ℕ∞} (hφ : IsLocalDiffeomorphAt J I n φ 1) (hn : n ≠ 0) :
    (φ.groupLieAlgebraEquivOfIsLocalDiffeomorphAt hφ hn :
        GroupLieAlgebra J K →L[𝕜] GroupLieAlgebra I G) = φ.groupLieAlgebraMap J I :=
  hφ.mfderivToContinuousLinearEquiv_coe hn

/-! ### Products

The tangent space of `G × K` at the identity is the product of the model spaces of `G` and `K`,
so `GroupLieAlgebra (I.prod J) (G × K)` is `GroupLieAlgebra I G × GroupLieAlgebra J K`. -/

variable {J : ModelWithCorners 𝕜 F HK}

/-- The inclusion `G → G × K` of the first factor is differentiable. -/
theorem mdifferentiableAt_inl {g : G} : MDifferentiableAt I (I.prod J) (inl G K) g :=
  mdifferentiableAt_id.prodMk mdifferentiableAt_const

/-- The inclusion `K → G × K` of the second factor is differentiable. -/
theorem mdifferentiableAt_inr {k : K} : MDifferentiableAt J (I.prod J) (inr G K) k :=
  mdifferentiableAt_const.prodMk mdifferentiableAt_id

/-- The differential of the first projection `G × K → G` is the first linear projection. -/
theorem groupLieAlgebraMap_fst :
    (fst G K).groupLieAlgebraMap (I.prod J) I =
      ContinuousLinearMap.fst 𝕜 (GroupLieAlgebra I G) (GroupLieAlgebra J K) := by
  rw [groupLieAlgebraMap, coe_fst, mfderiv_fst]
  rfl

/-- The differential of the second projection `G × K → K` is the second linear projection. -/
theorem groupLieAlgebraMap_snd :
    (snd G K).groupLieAlgebraMap (I.prod J) J =
      ContinuousLinearMap.snd 𝕜 (GroupLieAlgebra I G) (GroupLieAlgebra J K) := by
  rw [groupLieAlgebraMap, coe_snd, mfderiv_snd]
  rfl

/-- The differential of the inclusion `G → G × K` of the first factor is the first linear
inclusion. -/
theorem groupLieAlgebraMap_inl :
    (inl G K).groupLieAlgebraMap I (I.prod J) =
      ContinuousLinearMap.inl 𝕜 (GroupLieAlgebra I G) (GroupLieAlgebra J K) := by
  rw [groupLieAlgebraMap, show ⇑(inl G K) = fun x ↦ (x, 1) from funext inl_apply,
    mfderiv_prod_left]

/-- The differential of the inclusion `K → G × K` of the second factor is the second linear
inclusion. -/
theorem groupLieAlgebraMap_inr :
    (inr G K).groupLieAlgebraMap J (I.prod J) =
      ContinuousLinearMap.inr 𝕜 (GroupLieAlgebra I G) (GroupLieAlgebra J K) := by
  rw [groupLieAlgebraMap, show ⇑(inr G K) = fun y ↦ (1, y) from funext inr_apply,
    mfderiv_prod_right]

/-- The first projection undoes the inclusion of the first factor. -/
@[simp]
theorem groupLieAlgebraMap_fst_groupLieAlgebraMap_inl (ξ : GroupLieAlgebra I G) :
    (fst G K).groupLieAlgebraMap (I.prod J) I ((inl G K).groupLieAlgebraMap I (I.prod J) ξ) =
      ξ := by
  rw [groupLieAlgebraMap_fst, groupLieAlgebraMap_inl]
  rfl

/-- The second projection kills the inclusion of the first factor. -/
@[simp]
theorem groupLieAlgebraMap_snd_groupLieAlgebraMap_inl (ξ : GroupLieAlgebra I G) :
    (snd G K).groupLieAlgebraMap (I.prod J) J ((inl G K).groupLieAlgebraMap I (I.prod J) ξ) =
      0 := by
  rw [groupLieAlgebraMap_snd, groupLieAlgebraMap_inl]
  rfl

/-- The first projection kills the inclusion of the second factor. -/
@[simp]
theorem groupLieAlgebraMap_fst_groupLieAlgebraMap_inr (ξ : GroupLieAlgebra J K) :
    (fst G K).groupLieAlgebraMap (I.prod J) I ((inr G K).groupLieAlgebraMap J (I.prod J) ξ) =
      0 := by
  rw [groupLieAlgebraMap_fst, groupLieAlgebraMap_inr]
  rfl

/-- The second projection undoes the inclusion of the second factor. -/
@[simp]
theorem groupLieAlgebraMap_snd_groupLieAlgebraMap_inr (ξ : GroupLieAlgebra J K) :
    (snd G K).groupLieAlgebraMap (I.prod J) J ((inr G K).groupLieAlgebraMap J (I.prod J) ξ) =
      ξ := by
  rw [groupLieAlgebraMap_snd, groupLieAlgebraMap_inr]
  rfl

/-- An element of the Lie algebra of `G × K` is the pair of its two projections. -/
@[simp]
theorem prodMk_groupLieAlgebraMap_fst_groupLieAlgebraMap_snd
    (ξ : GroupLieAlgebra (I.prod J) (G × K)) :
    ((fst G K).groupLieAlgebraMap (I.prod J) I ξ, (snd G K).groupLieAlgebraMap (I.prod J) J ξ) =
      ξ := by
  rw [groupLieAlgebraMap_fst, groupLieAlgebraMap_snd]
  rfl

/-- An element of the Lie algebra of `G × K` is the sum of the inclusions of its two
projections. -/
@[simp]
theorem
    groupLieAlgebraMap_inl_groupLieAlgebraMap_fst_add_groupLieAlgebraMap_inr_groupLieAlgebraMap_snd
    (ξ : GroupLieAlgebra (I.prod J) (G × K)) :
    (inl G K).groupLieAlgebraMap I (I.prod J) ((fst G K).groupLieAlgebraMap (I.prod J) I ξ) +
      (inr G K).groupLieAlgebraMap J (I.prod J) ((snd G K).groupLieAlgebraMap (I.prod J) J ξ) =
        ξ := by
  rw [groupLieAlgebraMap_fst, groupLieAlgebraMap_snd, groupLieAlgebraMap_inl,
    groupLieAlgebraMap_inr]
  exact Prod.ext (add_zero _) (zero_add _)

/-- **The differential of a homomorphism out of a product.** For `μ : G × K →* G'` differentiable
at the identity, `dμ ζ = d(μ ∘ inl) (d fst ζ) + d(μ ∘ inr) (d snd ζ)`: the differential is the sum
of the differentials of the restrictions of `μ` to the two factors, applied to the two components
of `ζ`. -/
theorem groupLieAlgebraMap_apply_eq_add_of_prod {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {G' : Type*}
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] (μ : G × K →* G')
    (hμ : MDifferentiableAt (I.prod J) I' μ 1) (ζ : GroupLieAlgebra (I.prod J) (G × K)) :
    μ.groupLieAlgebraMap (I.prod J) I' ζ =
      (μ.comp (inl G K)).groupLieAlgebraMap I I' ((fst G K).groupLieAlgebraMap (I.prod J) I ζ) +
        (μ.comp (inr G K)).groupLieAlgebraMap J I'
          ((snd G K).groupLieAlgebraMap (I.prod J) J ζ) := by
  rw [groupLieAlgebraMap_comp μ _ hμ mdifferentiableAt_inl,
    groupLieAlgebraMap_comp μ _ hμ mdifferentiableAt_inr, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_add,
    groupLieAlgebraMap_inl_groupLieAlgebraMap_fst_add_groupLieAlgebraMap_inr_groupLieAlgebraMap_snd]

/-- **The differential of a product of homomorphisms** `φ × ψ : G × K → G' × K'` at the identity is
the product `dφ × dψ` of their differentials, for `φ` and `ψ` differentiable at the identity. -/
theorem groupLieAlgebraMap_prodMap {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {G' : Type*} [TopologicalSpace G']
    [ChartedSpace H' G'] [Group G'] {F' HK' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [TopologicalSpace HK'] {J' : ModelWithCorners 𝕜 F' HK'} {K' : Type*} [TopologicalSpace K']
    [ChartedSpace HK' K'] [Group K'] (φ : G →* G') (ψ : K →* K')
    (hφ : MDifferentiableAt I I' φ 1) (hψ : MDifferentiableAt J J' ψ 1) :
    (φ.prodMap ψ).groupLieAlgebraMap (I.prod J) (I'.prod J') =
      (φ.groupLieAlgebraMap I I').prodMap (ψ.groupLieAlgebraMap J J') := by
  rw [groupLieAlgebraMap, coe_prodMap]
  -- The tangent spaces of `G × K` at `1` and of `G' × K'` at `(φ 1, ψ 1)` are the products of the
  -- tangent Lie algebras of the factors by definition.
  exact mfderiv_prodMap (p := (1, 1)) hφ hψ

end MonoidHom
