/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Prod.BaseChange
public import TauCeti.Geometry.Lie.Tangent.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The tangent Lie algebra of a product of groups and its dual

The tangent Lie algebra of a product `G × K` at the identity is the product of those of `G` and
`K` (`TauCeti.Manifold.tangentSpaceProdEquiv` at `1`), with the differentials of the projections
`pr_G`, `pr_K` and inclusions of `G × K` as the linear projections and inclusions
(`MonoidHom.groupLieAlgebraMap_fst` and its companions). For Lie groups this identification
`Lie(G × K) ≃ 𝔤 × 𝔨` respects brackets, and it stays an isomorphism of Lie algebras after extension
of scalars, for instance from `ℝ` to `ℂ`. Dually, a pair of covectors `ν ∈ 𝔤*`,
`ν' ∈ 𝔨*` gives the covector `ν ∘ d(pr_G) + ν' ∘ d(pr_K)` on the Lie algebra of `G × K`, and
this is a linear equivalence `𝔤* × 𝔨* ≃ Lie(G × K)*` whose inverse restricts a covector along the
inclusions of the two factors.

## Main definitions

* `TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`: the linear equivalence
  `𝔤* × 𝔨* ≃ Lie(G × K)*`.
* `TauCeti.Lie.groupLieAlgebraProdEquiv`: the isomorphism of Lie algebras `Lie(G × K) ≃ 𝔤 × 𝔨`.
* `TauCeti.Lie.baseChangeGroupLieAlgebraProdEquiv`: its extension of scalars
  `A ⊗ Lie(G × K) ≃ (A ⊗ 𝔤) × (A ⊗ 𝔨)`.
-/

public section

noncomputable section

open scoped Manifold TensorProduct

namespace TauCeti.Lie

/-- Extension of scalars is compatible with a composition that is given on elements. -/
private theorem baseChange_baseChange_apply {R A L L' L'' : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] [LieRing L'']
    [LieAlgebra R L''] {g : L' →ₗ⁅R⁆ L''} {f : L →ₗ⁅R⁆ L'} {h : L →ₗ[R] L''}
    (H : ∀ x, g (f x) = h x) (X : A ⊗[R] L) :
    g.baseChange A (f.baseChange A X) = h.baseChange A X := by
  rw [← LieHom.comp_apply, ← LieHom.baseChange_comp, ← LieHom.coe_toLinearMap,
    LieHom.coe_baseChange, show (g.comp f : L →ₗ[R] L'') = h from LinearMap.ext H]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
  {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]

variable (𝕜 I G J K) in
/-- The dual of the tangent Lie algebra of a product of Lie groups is the product of the duals:
the pair `(ν, ν') ∈ 𝔤* × 𝔨*` corresponds to the covector `ν ∘ d(pr_G) + ν' ∘ d(pr_K)` on the
Lie algebra of `G × K`. This is Mathlib's `Module.dualProdDualEquivDual` transported along the
identification `TauCeti.Manifold.tangentSpaceProdEquiv` of the tangent space of `G × K` at the
identity with the product of the tangent spaces of `G` and `K`. -/
def groupLieAlgebraDualProdDualEquivDual :
    (Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) ≃ₗ[𝕜]
      Module.Dual 𝕜 (GroupLieAlgebra (I.prod J) (G × K)) :=
  (Module.dualProdDualEquivDual 𝕜 _ _).trans
    (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (1 : G × K)).toLinearEquiv.dualMap

/-- The covector of `G × K` defined by `(ν, ν')` evaluates as `ν ∘ d(pr_G) + ν' ∘ d(pr_K)`. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_apply
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K))
    (ξ : GroupLieAlgebra (I.prod J) (G × K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ξ =
      ν.1 ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ) +
        ν.2 ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ) := by
  -- `TangentSpace` is not reducible to a product type, so `simp` cannot apply the product
  -- lemmas here; after unfolding, both sides are `ν.1 ξ.1 + ν.2 ξ.2` by definition.
  rw [groupLieAlgebraDualProdDualEquivDual, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, Manifold.tangentSpaceProdEquiv_apply,
    MonoidHom.groupLieAlgebraMap_fst, MonoidHom.groupLieAlgebraMap_snd]
  rfl

/-- The covector of `G × K` defined by `(ν, ν')` restricts to `ν` along the inclusion of `G`. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ∘ₗ
        ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap =
      ν.1 := by
  ext ξ
  simp

/-- The covector of `G × K` defined by `(ν, ν')` restricts to `ν'` along the inclusion of `K`. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inr
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ∘ₗ
        ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap =
      ν.2 := by
  ext ξ
  simp

/-- **Annihilators of a sum of factor subspaces.** For subspaces `S ⊆ 𝔤` and `S' ⊆ 𝔨`, the
covector of `G × K` defined by `(ν, ν')` annihilates the sum of the images of `S` and `S'` under
the inclusions of the two factors exactly when `ν` annihilates `S` and `ν'` annihilates `S'`. -/
theorem groupLieAlgebraDualProdDualEquivDual_mem_dualAnnihilator_sup_map_iff
    {S : Submodule 𝕜 (GroupLieAlgebra I G)} {S' : Submodule 𝕜 (GroupLieAlgebra J K)}
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ∈
        (S.map ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap ⊔
          S'.map ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap
            ).dualAnnihilator ↔
      ν.1 ∈ S.dualAnnihilator ∧ ν.2 ∈ S'.dualAnnihilator := by
  have h₁ := LinearMap.congr_fun
    (groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl (I := I) (J := J) ν)
  have h₂ := LinearMap.congr_fun
    (groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inr (I := I) (J := J) ν)
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h₁ h₂
  simp only [Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
    Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ContinuousLinearMap.coe_coe, h₁, h₂]

/-- A covector of `G × K` is the covector defined by its restrictions along the inclusions of the
two factors. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl_groupLieAlgebraMap_inr
    (ω : Module.Dual 𝕜 (GroupLieAlgebra (I.prod J) (G × K))) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K
        (ω ∘ₗ ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap,
          ω ∘ₗ ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap) =
      ω := by
  ext ξ
  simp [← map_add]

/-- The pair of covectors of `G` and `K` defined by a covector of `G × K` consists of its
restrictions along the inclusions of the two factors. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_symm_apply
    (ω : Module.Dual 𝕜 (GroupLieAlgebra (I.prod J) (G × K))) :
    (groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K).symm ω =
      (ω ∘ₗ ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap,
        ω ∘ₗ ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap) := by
  rw [LinearEquiv.symm_apply_eq,
    groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl_groupLieAlgebraMap_inr]

/-! ### The isomorphism of Lie algebras -/

section LieEquiv

variable [LieGroup I (minSmoothness 𝕜 3) G] [LieGroup J (minSmoothness 𝕜 3) K]
  [CompleteSpace E] [CompleteSpace F]

variable (𝕜 I G J K) in
/-- The identification of tangent spaces at the identity, with values in the product of the two
Lie algebras. -/
private def groupLieAlgebraProdLinearEquiv :
    GroupLieAlgebra (I.prod J) (G × K) ≃ₗ[𝕜] GroupLieAlgebra I G × GroupLieAlgebra J K :=
  (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (1 : G × K)).toLinearEquiv

omit [LieGroup I (minSmoothness 𝕜 3) G] [LieGroup J (minSmoothness 𝕜 3) K]
  [CompleteSpace E] [CompleteSpace F] in
private theorem groupLieAlgebraProdLinearEquiv_apply (X : GroupLieAlgebra (I.prod J) (G × K)) :
    groupLieAlgebraProdLinearEquiv 𝕜 I G J K X =
      ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I X,
        (MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J X) :=
  (Manifold.tangentSpaceProdEquiv_apply _ X).trans
    (MonoidHom.prodMk_groupLieAlgebraMap_fst_groupLieAlgebraMap_snd X).symm

variable (I G J K) in
/-- **The Lie algebra of a product of two Lie groups is the product of the Lie algebras**, in the
coordinates given by the differentials of the two projections. This is the binary case of
`TauCeti.Lie.groupLieAlgebraPiEquiv`, without a family of groups in one universe. -/
def groupLieAlgebraProdEquiv :
    GroupLieAlgebra (I.prod J) (G × K) ≃ₗ⁅𝕜⁆ GroupLieAlgebra I G × GroupLieAlgebra J K where
  __ := groupLieAlgebraProdLinearEquiv 𝕜 I G J K
  map_lie' {X Y} := by
    -- Write the underlying function of the structure as the linear equivalence.
    change groupLieAlgebraProdLinearEquiv 𝕜 I G J K ⁅X, Y⁆ =
      ⁅groupLieAlgebraProdLinearEquiv 𝕜 I G J K X, groupLieAlgebraProdLinearEquiv 𝕜 I G J K Y⁆
    simp only [groupLieAlgebraProdLinearEquiv_apply, LieAlgebra.Prod.bracket_apply,
      (MonoidHom.fst G K).groupLieAlgebraMap_lie contMDiffAt_fst,
      (MonoidHom.snd G K).groupLieAlgebraMap_lie contMDiffAt_snd]

/-- The components of the isomorphism are the differentials of the two projections. This is not a
`simp` lemma, because `simp` identifies the pair of the two projections of `X` with `X`. -/
theorem groupLieAlgebraProdEquiv_apply (X : GroupLieAlgebra (I.prod J) (G × K)) :
    groupLieAlgebraProdEquiv I G J K X =
      ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I X,
        (MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J X) :=
  groupLieAlgebraProdLinearEquiv_apply X

/-- The inverse isomorphism is the sum of the differentials of the two inclusions. -/
theorem groupLieAlgebraProdEquiv_symm_apply (X : GroupLieAlgebra I G) (Y : GroupLieAlgebra J K) :
    (groupLieAlgebraProdEquiv I G J K).symm (X, Y) =
      (MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J) X +
        (MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J) Y := by
  rw [LieEquiv.symm_apply_eq, groupLieAlgebraProdEquiv_apply]
  exact Prod.ext (by simp) (by simp)

/-- The inverse isomorphism on `𝔤` is the differential of the inclusion of `G`. -/
@[simp]
theorem groupLieAlgebraProdEquiv_symm_inl (X : GroupLieAlgebra I G) :
    (groupLieAlgebraProdEquiv I G J K).symm (X, 0) =
      (MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J) X := by
  rw [groupLieAlgebraProdEquiv_symm_apply, map_zero, add_zero]

/-- The inverse isomorphism on `𝔨` is the differential of the inclusion of `K`. -/
@[simp]
theorem groupLieAlgebraProdEquiv_symm_inr (Y : GroupLieAlgebra J K) :
    (groupLieAlgebraProdEquiv I G J K).symm (0, Y) =
      (MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J) Y := by
  rw [groupLieAlgebraProdEquiv_symm_apply, map_zero, zero_add]

variable (A : Type*) [CommRing A] [Algebra 𝕜 A]

variable (I G J K) in
/-- The extension of scalars of `TauCeti.Lie.groupLieAlgebraProdEquiv`: the isomorphism of Lie
algebras `A ⊗ Lie(G × K) ≃ (A ⊗ 𝔤) × (A ⊗ 𝔨)`. For real Lie groups and `A = ℂ` it describes the
complexified Lie algebra of a product. -/
def baseChangeGroupLieAlgebraProdEquiv :
    A ⊗[𝕜] GroupLieAlgebra (I.prod J) (G × K) ≃ₗ⁅A⁆
      (A ⊗[𝕜] GroupLieAlgebra I G) × (A ⊗[𝕜] GroupLieAlgebra J K) :=
  ((groupLieAlgebraProdEquiv I G J K).baseChange A).trans
    (LieAlgebra.Prod.baseChangeEquiv 𝕜 A (GroupLieAlgebra I G) (GroupLieAlgebra J K))

/-- The components of the isomorphism are the extensions of the differentials of the projections. -/
@[simp]
theorem baseChangeGroupLieAlgebraProdEquiv_apply
    (X : A ⊗[𝕜] GroupLieAlgebra (I.prod J) (G × K)) :
    baseChangeGroupLieAlgebraProdEquiv I G J K A X =
      (((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I).toLinearMap.baseChange A X,
        ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J).toLinearMap.baseChange A X) := by
  rw [baseChangeGroupLieAlgebraProdEquiv, LieEquiv.trans_apply,
    LieAlgebra.Prod.baseChangeEquiv_apply, ← LieEquiv.coe_toLieHom, LieEquiv.toLieHom_baseChange]
  exact Prod.ext
    (baseChange_baseChange_apply (fun Y ↦ congrArg Prod.fst (groupLieAlgebraProdEquiv_apply Y)) X)
    (baseChange_baseChange_apply (fun Y ↦ congrArg Prod.snd (groupLieAlgebraProdEquiv_apply Y)) X)

/-- The inverse isomorphism is the sum of the extensions of the differentials of the two
inclusions. -/
theorem baseChangeGroupLieAlgebraProdEquiv_symm_apply (X : A ⊗[𝕜] GroupLieAlgebra I G)
    (Y : A ⊗[𝕜] GroupLieAlgebra J K) :
    (baseChangeGroupLieAlgebraProdEquiv I G J K A).symm (X, Y) =
      ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap.baseChange A X +
        ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap.baseChange A Y := by
  rw [baseChangeGroupLieAlgebraProdEquiv, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieAlgebra.Prod.baseChangeEquiv_symm_apply, LieEquiv.baseChange_symm, map_add,
    ← LieEquiv.coe_toLieHom, LieEquiv.toLieHom_baseChange]
  exact congrArg₂ (· + ·) (baseChange_baseChange_apply groupLieAlgebraProdEquiv_symm_inl X)
    (baseChange_baseChange_apply groupLieAlgebraProdEquiv_symm_inr Y)

/-- The inverse isomorphism on `A ⊗ 𝔤` is the extension of the differential of the inclusion of
`G`. -/
@[simp]
theorem baseChangeGroupLieAlgebraProdEquiv_symm_inl (X : A ⊗[𝕜] GroupLieAlgebra I G) :
    (baseChangeGroupLieAlgebraProdEquiv I G J K A).symm (X, 0) =
      ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap.baseChange A X := by
  rw [baseChangeGroupLieAlgebraProdEquiv_symm_apply, map_zero, add_zero]

/-- The inverse isomorphism on `A ⊗ 𝔨` is the extension of the differential of the inclusion of
`K`. -/
@[simp]
theorem baseChangeGroupLieAlgebraProdEquiv_symm_inr (Y : A ⊗[𝕜] GroupLieAlgebra J K) :
    (baseChangeGroupLieAlgebraProdEquiv I G J K A).symm (0, Y) =
      ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap.baseChange A Y := by
  rw [baseChangeGroupLieAlgebraProdEquiv_symm_apply, map_zero, zero_add]

end LieEquiv

end TauCeti.Lie
