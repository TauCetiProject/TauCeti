/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Isomorphism

import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.ContinuousFunctor

/-!
# Toric orbifolds under an isomorphism of the torus

Let `σ`, `π : G → T` and `μ : P → 𝔱*` present a symplectic toric orbifold `P / K` for the torus `T`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`), and let `κ : T ≃ T'` be an isomorphism of
Lie groups. Then `σ`, `κ ∘ π` and the map `μ' : P → 𝔱'*` with `μ' x ∘ dκ = μ x` present the same
orbifold for the torus `T'`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.comp_continuousMulEquiv`): the kernel `K` does
not change. Two toric orbifolds for `T` are isomorphic if they are isomorphic as toric orbifolds for
`T'` (`TauCeti.SmoothTwoForm.IsToricOrbifoldIso.exists_of_comp`).

So statements about toric orbifolds for the standard tori `V / 2π i(N)`, such as those given by
Delzant's construction, can be transported to every compact connected commutative Lie group.
-/

public section

noncomputable section

open Function Module MulAction Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Presentations -/

section Presentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {ET' HT' : Type*} [NormedAddCommGroup ET'] [NormedSpace ℝ ET'] [FiniteDimensional ℝ ET']
  [TopologicalSpace HT'] {IT' : ModelWithCorners ℝ ET' HT'}
  {T' : Type*} [TopologicalSpace T'] [ChartedSpace HT' T'] [CommGroup T'] [LieGroup IT' ∞ T']
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}
  {μ' : P → Dual ℝ (GroupLieAlgebra IT' T')}

/-- **Toric orbifold presentations under an isomorphism of the torus.** If `σ`, `π : G → T` and `μ`
present a toric orbifold for the torus `T` and `κ : T ≃ T'` is an isomorphism of Lie groups, then
`σ`, `κ ∘ π` and the map `μ'` with `μ' x ∘ dκ = μ x` present a toric orbifold for `T'`. -/
theorem IsToricOrbifoldPresentation.comp_continuousMulEquiv
    (h : σ.IsToricOrbifoldPresentation I π μ) (κ : T ≃ₜ* T')
    (hμ : ∀ x, (μ' x).comp ((κ : T →* T').groupLieAlgebraMap IT IT').toLinearMap = μ x) :
    σ.IsToricOrbifoldPresentation I ((κ : T →* T').comp π) μ' := by
  have hκ : ContMDiff IT IT' ∞ (κ : T →* T') :=
    Lie.contMDiff_of_continuous_monoidHom (κ : T →* T') κ.continuous
  have : T2Space T := IT.t2Space_of_lieGroup ∞
  have : T2Space T' := IT'.t2Space_of_lieGroup ∞
  have hdκ : Bijective ((κ : T →* T').groupLieAlgebraMap IT IT') :=
    (ContinuousMonoidHom.bijective_lieMap_iff_bijective_groupLieAlgebraMap
      (ContinuousMonoidHom.ofClass κ)).1 <|
        funext (κ.lieEquiv_apply (I := IT) (I' := IT')) ▸ (κ.lieEquiv IT IT').bijective
  have hd : ((κ : T →* T').comp π).groupLieAlgebraMap I IT' =
      ((κ : T →* T').groupLieAlgebraMap IT IT').comp (π.groupLieAlgebraMap I IT) :=
    MonoidHom.groupLieAlgebraMap_comp _ _ (hκ.mdifferentiableAt (by simp))
      (h.contMDiff_hom.mdifferentiableAt (by simp))
  have hker : ((κ : T →* T').comp π).ker = π.ker := MonoidHom.ker_comp_of_injective _ _ κ.injective
  exact
    { contMDiff_hom := hκ.comp h.contMDiff_hom
      surjective_hom := κ.surjective.comp h.surjective_hom
      surjective_groupLieAlgebraMap := by
        rw [hd]
        exact hdκ.surjective.comp h.surjective_groupLieAlgebraMap
      isClosed := h.isClosed
      mpullback_smul := h.mpullback_smul
      isEquivariantMomentMap := by
        convert h.isEquivariantMomentMap using 2 with x
        rw [hd, ← hμ x, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
      ker_bilinFormAt_le := fun x ↦ (h.ker_bilinFormAt_le x).trans <| by
        rw [hd]
        exact Submodule.map_mono (LinearMap.ker_le_ker_comp _ _)
      properSMul_ker := by rw [hker]; exact h.properSMul_ker
      finite_stabilizer_ker := by rw [hker]; exact h.finite_stabilizer_ker
      dense_setOf_stabilizer_ker_eq_bot := by rw [hker]; exact h.dense_setOf_stabilizer_ker_eq_bot
      mem_ker_of_forall_exists_smul_eq := by rw [hker]; exact h.mem_ker_of_forall_exists_smul_eq
      finrank_eq := by
        rw [h.finrank_eq]
        congr 1
        exact (LinearEquiv.ofBijective ((κ : T →* T').groupLieAlgebraMap IT IT').toLinearMap
          hdκ).finrank_eq }

end Presentation

/-! ### Isomorphisms -/

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T]
  {ET' HT' : Type*} [NormedAddCommGroup ET'] [NormedSpace ℝ ET']
  [TopologicalSpace HT'] {IT' : ModelWithCorners ℝ ET' HT'}
  {T' : Type*} [TopologicalSpace T'] [ChartedSpace HT' T'] [CommGroup T']
  {G₁ G₂ : Type*} [Group G₁] [Group G₂]
  {E₁ H₁ P₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁]
  {E₂ H₂ P₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₂ : SmoothTwoForm I₂ P₂} {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}
  {μ₁' : P₁ → Dual ℝ (GroupLieAlgebra IT' T')} {μ₂' : P₂ → Dual ℝ (GroupLieAlgebra IT' T')}

/-- **Isomorphisms of toric orbifolds under an injective homomorphism of the torus.** Let
`κ : T → T'` be injective, and suppose that `μ₁ x₁ = μ₂ x₂` whenever `μ₁' x₁ = μ₂' x₂`. If the toric
orbifolds `(σ₁, κ ∘ π₁, μ₁')` and `(σ₂, κ ∘ π₂, μ₂')` for `T'` are isomorphic, then so are the toric
orbifolds `(σ₁, π₁, μ₁)` and `(σ₂, π₂, μ₂)` for `T`. -/
theorem IsToricOrbifoldIso.exists_of_comp {κ : T →* T'} (hκ : Injective κ)
    (hμ : ∀ x₁ x₂, μ₁' x₁ = μ₂' x₂ → μ₁ x₁ = μ₂ x₂)
    {φ : Quotient (orbitRel (κ.comp π₁).ker P₁) ≃ Quotient (orbitRel (κ.comp π₂).ker P₂)}
    (hφ : IsToricOrbifoldIso σ₁ (κ.comp π₁) μ₁' σ₂ (κ.comp π₂) μ₂' φ) :
    ∃ ψ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ ψ := by
  -- The kernels agree, so the orbit spaces do, by bijections which preserve representatives.
  let q₁ : Quotient (orbitRel (κ.comp π₁).ker P₁) ≃ Quotient (orbitRel π₁.ker P₁) :=
    Quotient.congrRight fun x y ↦ by rw [MonoidHom.ker_comp_of_injective _ _ hκ]
  let q₂ : Quotient (orbitRel (κ.comp π₂).ker P₂) ≃ Quotient (orbitRel π₂.ker P₂) :=
    Quotient.congrRight fun x y ↦ by rw [MonoidHom.ker_comp_of_injective _ _ hκ]
  let ψ := q₁.symm.trans (φ.trans q₂)
  have hq₁ (x : P₁) : q₁.symm (Quotient.mk _ x) = Quotient.mk _ x := q₁.symm_apply_eq.2 rfl
  have hq₂ (x : P₂) : q₂ (Quotient.mk _ x) = Quotient.mk _ x := rfl
  have hψ {x₁ : P₁} {x₂ : P₂} :
      ψ (Quotient.mk _ x₁) = Quotient.mk _ x₂ ↔ φ (Quotient.mk _ x₁) = Quotient.mk _ x₂ := by
    rw [← hq₂ x₂, ← hq₁ x₁]
    exact q₂.apply_eq_iff_eq
  refine ⟨ψ, ⟨isOrbitSpaceSymplecticMap_iff.2 fun x ↦ ?_, fun hg _ _ hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · obtain ⟨W, hW, hxW, f, hf, hfσ, hfφ⟩ :=
      isOrbitSpaceSymplecticMap_iff.1 hφ.isOrbitSpaceSymplecticMap x
    exact ⟨W, hW, hxW, f, hf, hfσ, fun y hy ↦ (hψ.2 (hfφ y hy).symm).symm⟩
  · exact hψ.2 (hφ.mk_smul (congrArg κ hg) (hψ.1 hx))
  · exact hμ _ _ (hφ.apply_eq (hψ.1 hx))

end TauCeti.SmoothTwoForm
