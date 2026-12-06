/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Prod

/-!
# Naturality of cross-sections of moment maps

Let `μ : M → 𝔤*` be a moment map of an infinitesimal action of a finite-dimensional Lie algebra `𝔤`
on a finite-dimensional boundaryless manifold `M` with a two-form `σ`, let `S` be a subspace of `𝔤`
and `U` an open subset of `M`. When `v ↦ dμ_x(v)|_S` is surjective at every point of the
cross-section `Y = {x ∈ U | μ(x) ∈ S°}`, the cross-section is an embedded submanifold of `M`
(`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`), and a symplectic one under the
hypotheses of `TauCeti.SmoothTwoForm.IsMomentMap.isSymplecticSubmanifoldEmbedding_coe_crossSection`.
This file shows that these cross-sections are compatible with equivariant diffeomorphisms and with
products of Hamiltonian actions.

* **Transport.** Let `φ : M' → M` be a diffeomorphism and `μ' = μ ∘ φ`, for instance the
  moment map transported along an equivariant symplectomorphism
  (`TauCeti.SmoothTwoForm.IsMomentMap.mpullback`). Then `dμ'_x = dμ_{φ x} ∘ dφ_x`, so the
  regularity hypothesis is transported: `v ↦ dμ'_x(v)|_S` is surjective wherever
  `v ↦ dμ_{φ x}(v)|_S` is (`surjective_dualRestrict_comp_differential_of_surjective_mfderiv`, in
  the namespace `TauCeti.SmoothTwoForm.IsMomentMap`), and the cross-section of `μ'` in `φ⁻¹(U)` is
  regular when that of `μ` in `U` is
  (`forall_surjective_dualRestrict_comp_differential_of_surjective_mfderiv`, in the same
  namespace); this only needs `φ` to be a submersion mapping the first open set into the second.
  The two cross-sections then carry their submanifold structures, `φ` maps the first onto the
  second, and `Diffeomorph.subtypeOfIsSmoothEmbedding` restricts `φ` to a diffeomorphism between
  them, which transports the restricted forms
  (`Diffeomorph.mpullback_subtypeOfIsSmoothEmbedding_mpullback_subtype_val`).
* **Products.** Let `G × K` act factorwise on `M × M'`, with moment map `(x, y) ↦ (μ x, ν y)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.prodMap`), and let `S ⊕ S'` be the sum of the images of
  subspaces `S ⊆ 𝔤` and `S' ⊆ 𝔨` in the Lie algebra of `G × K`. A point of `U × U'` lies in the
  cross-section of the product along `S ⊕ S'` exactly when its two components lie in the
  cross-sections of `μ` along `S` and of `ν` along `S'`
  (`TauCeti.SmoothTwoForm.IsMomentMap.mem_crossSection_prodMap_iff`), and the product
  cross-section is regular when both factors are
  (`TauCeti.SmoothTwoForm.IsMomentMap.forall_surjective_dualRestrict_comp_differential_prodMap`).
  So the product cross-section is diffeomorphic to the product of the cross-sections of the factors
  (`Diffeomorph.subtypeProdOfIsSmoothEmbedding`), compatibly with the restricted product forms.

No closedness or nondegeneracy of the forms, and no compactness, is needed.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
  {S : Submodule ℝ 𝔤} {U : TopologicalSpace.Opens M}
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-! ### Transport of regular cross-sections -/

section Transport

variable {σ' : SmoothTwoForm I' M'} {a' : InfinitesimalAction 𝔤 I' M'} {μ' : M' → Dual ℝ 𝔤}
  {φ : M' → M}

/-- **Transversality is transported.** If `μ' = μ ∘ φ` and the differential of `φ` at `x` is
surjective, then `v ↦ dμ'_x(v)|_S` is surjective as soon as `v ↦ dμ_{φ x}(v)|_S` is. -/
theorem surjective_dualRestrict_comp_differential_of_surjective_mfderiv
    (h : σ.IsMomentMap a μ) (h' : σ'.IsMomentMap a' μ') (hμ : ∀ y, μ' y = μ (φ y)) {x : M'}
    (hdφ : Surjective (mfderiv I' I φ x))
    (hx : Surjective (S.dualRestrict ∘ₗ h.differential (φ x))) :
    Surjective (S.dualRestrict ∘ₗ h'.differential x) := by
  intro f
  obtain ⟨w, rfl⟩ := hx f
  obtain ⟨v, rfl⟩ := hdφ w
  by_cases hφ : MDifferentiableAt I' I φ x
  · -- The chain rule for the components gives `dμ'_x = dμ_{φ x} ∘ dφ_x`.
    refine ⟨v, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    congr 1
    ext Z
    rw [differential_apply, differential_apply, ← ContinuousLinearMap.comp_apply,
      ← mvfderiv_comp x (h.mdifferentiableAt Z (φ x)) hφ]
    simp only [hμ, Function.comp_def]
  · -- Otherwise `dφ_x = 0`, so both sides vanish.
    exact ⟨0, by simp [mfderiv_zero_of_not_mdifferentiableAt hφ]⟩

/-- **Regular cross-sections are transported by submersions.** Let `φ : M' → M` map `U'` into `U`,
with surjective differential at every point of `U'`, such as a diffeomorphism with
`U' = φ⁻¹(U)`, and let `μ' = μ ∘ φ`. If `v ↦ dμ_x(v)|_S` is surjective at every point of the
cross-section `{x ∈ U | μ(x) ∈ S°}`, then `v ↦ dμ'_x(v)|_S` is surjective at every point of the
cross-section `{x ∈ U' | μ'(x) ∈ S°}`. -/
theorem forall_surjective_dualRestrict_comp_differential_of_surjective_mfderiv
    (h : σ.IsMomentMap a μ) (h' : σ'.IsMomentMap a' μ') (hμ : ∀ y, μ' y = μ (φ y))
    {U' : TopologicalSpace.Opens M'} (hU : ∀ x ∈ U', φ x ∈ U)
    (hdφ : ∀ x ∈ U', Surjective (mfderiv I' I φ x))
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x)) :
    ∀ x ∈ U', μ' x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h'.differential x) :=
  fun x hxU hx ↦ h.surjective_dualRestrict_comp_differential_of_surjective_mfderiv h' hμ
    (hdφ x hxU) (hreg (φ x) (hU x hxU) (hμ x ▸ hx))

end Transport

end TauCeti.SmoothTwoForm.IsMomentMap

/-! ### Cross-sections of a product of Hamiltonian actions -/

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG (minSmoothness ℝ 3) G]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
  [LieGroup IK (minSmoothness ℝ 3) K]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul IG I ∞ G M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MulAction K M'] [ContMDiffSMul IK I' ∞ K M']
  {μ : M → Dual ℝ (GroupLieAlgebra IG G)} {ν : M' → Dual ℝ (GroupLieAlgebra IK K)}
  {S : Submodule ℝ (GroupLieAlgebra IG G)} {S' : Submodule ℝ (GroupLieAlgebra IK K)}
  {U : TopologicalSpace.Opens M} {U' : TopologicalSpace.Opens M'}
  {W : TopologicalSpace.Opens (M × M')}

attribute [local instance] lieGroupOne

omit [CompleteSpace EG] [LieGroup IG (minSmoothness ℝ 3) G] [CompleteSpace EK]
  [LieGroup IK (minSmoothness ℝ 3) K] [MulAction G M] [MulAction K M'] in
/-- **Cross-sections of a product action.** Let `G × K` act on `M × M'` factorwise, with moment map
`(x, y) ↦ (μ x, ν y)`, the dual of the Lie algebra of `G × K` being identified with `𝔤* × 𝔨*`
(`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`). For subspaces `S ⊆ 𝔤` and `S' ⊆ 𝔨`, let
`S ⊕ S'` be the sum of their images under the differentials of the inclusions of `G` and `K` in
`G × K`. If `W = U × U'`, then a point `z` lies in the cross-section of the product along
`S ⊕ S'` in `W` exactly when `z.1` lies in the cross-section of `μ` along `S` in `U` and `z.2` in
that of `ν` along `S'` in `U'`. -/
theorem mem_crossSection_prodMap_iff (hW : ∀ z, z ∈ W ↔ z.1 ∈ U ∧ z.2 ∈ U') (z : M × M') :
    z ∈ W ∧ Lie.groupLieAlgebraDualProdDualEquivDual ℝ IG G IK K (μ z.1, ν z.2) ∈
        (S.map ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK)).toLinearMap ⊔
          S'.map ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK)).toLinearMap
            ).dualAnnihilator ↔
      (z.1 ∈ U ∧ μ z.1 ∈ S.dualAnnihilator) ∧ (z.2 ∈ U' ∧ ν z.2 ∈ S'.dualAnnihilator) := by
  -- The covector of `(μ z.1, ν z.2)` restricts to `μ z.1` on `𝔤` and to `ν z.2` on `𝔨`.
  have h₁ (Z : GroupLieAlgebra IG G) :
      Lie.groupLieAlgebraDualProdDualEquivDual ℝ IG G IK K (μ z.1, ν z.2)
        ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK) Z) = μ z.1 Z :=
    LinearMap.congr_fun
      (Lie.groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl (μ z.1, ν z.2)) Z
  have h₂ (Z : GroupLieAlgebra IK K) :
      Lie.groupLieAlgebraDualProdDualEquivDual ℝ IG G IK K (μ z.1, ν z.2)
        ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK) Z) = ν z.2 Z :=
    LinearMap.congr_fun
      (Lie.groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inr (μ z.1, ν z.2)) Z
  simp only [hW, Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf,
    Submodule.mem_dualAnnihilator, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ContinuousLinearMap.coe_coe, h₁, h₂]
  tauto

/-- **Regular cross-sections of a product action.** Let `G × K` act on `M × M'` factorwise, with
moment map `(x, y) ↦ (μ x, ν y)`, and let `W ⊆ U × U'`. If `v ↦ dμ_x(v)|_S` is surjective at every
point of the cross-section of `μ` along `S` in `U`, and `v ↦ dν_y(v)|_{S'}` at every point of the
cross-section of `ν` along `S'` in `U'`, then the differential of the product moment map,
restricted to `S ⊕ S'`, is surjective at every point of the cross-section of the product along
`S ⊕ S'` in `W`. So the product cross-section carries the submanifold structure
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`; for `W = U × U'`,
`TauCeti.SmoothTwoForm.IsMomentMap.mem_crossSection_prodMap_iff` and
`Diffeomorph.subtypeProdOfIsSmoothEmbedding` then make it diffeomorphic to the product of the two
cross-sections. -/
theorem forall_surjective_dualRestrict_comp_differential_prodMap
    [MulAction (G × K) (M × M')] [ContMDiffSMul (IG.prod IK) (I.prod I') ∞ (G × K) (M × M')]
    {σ : SmoothTwoForm I M} {τ : SmoothTwoForm I' M'}
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental IG G I M) μ)
    (hν : τ.IsMomentMap (InfinitesimalAction.fundamental IK K I' M') ν)
    (hsmul : ∀ (g : G × K) (p : M × M'), g • p = (g.1 • p.1, g.2 • p.2))
    (hW : ∀ z ∈ W, z.1 ∈ U ∧ z.2 ∈ U')
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator →
      Surjective (S.dualRestrict ∘ₗ hμ.differential x))
    (hreg' : ∀ y ∈ U', ν y ∈ S'.dualAnnihilator →
      Surjective (S'.dualRestrict ∘ₗ hν.differential y)) :
    ∀ z ∈ W, Lie.groupLieAlgebraDualProdDualEquivDual ℝ IG G IK K (μ z.1, ν z.2) ∈
        (S.map ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK)).toLinearMap ⊔
          S'.map ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK)).toLinearMap
            ).dualAnnihilator →
      Surjective ((S.map ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK)).toLinearMap ⊔
          S'.map ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK)).toLinearMap
            ).dualRestrict ∘ₗ (hμ.prodMap hν hsmul).differential z) := by
  set ι₁ := ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK)).toLinearMap
  set ι₂ := ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK)).toLinearMap
  set S'' := S.map ι₁ ⊔ S'.map ι₂
  intro z hzW hz
  obtain ⟨hz₁, hz₂⟩ := hW z hzW
  -- The membership criterion in the whole of `M × M'` splits the condition on `μ''(z)`.
  obtain ⟨⟨-, hμz⟩, -, hνz⟩ := (mem_crossSection_prodMap_iff (U := ⊤) (U' := ⊤) (W := ⊤)
    (by simp) z).1 ⟨trivial, hz⟩
  intro f
  -- Restrict `f` to `S` and `S'` through the inclusions into `S''`, and solve on each factor.
  let j₁ : S →ₗ[ℝ] S'' := (ι₁.domRestrict S).codRestrict S'' fun Z ↦
    Submodule.mem_sup_left (Submodule.mem_map_of_mem Z.property)
  let j₂ : S' →ₗ[ℝ] S'' := (ι₂.domRestrict S').codRestrict S'' fun Z ↦
    Submodule.mem_sup_right (Submodule.mem_map_of_mem Z.property)
  obtain ⟨v₁, hv₁⟩ := hreg z.1 hz₁ hμz (f ∘ₗ j₁)
  obtain ⟨v₂, hv₂⟩ := hreg' z.2 hz₂ hνz (f ∘ₗ j₂)
  refine ⟨(Manifold.tangentSpaceProdEquiv z).symm (v₁, v₂), LinearMap.ext fun ξ ↦ ?_⟩
  obtain ⟨_, ⟨Z₁, hZ₁, rfl⟩, _, ⟨Z₂, hZ₂, rfl⟩, hξ⟩ := Submodule.mem_sup.1 ξ.property
  have hξ' : ξ = j₁ ⟨Z₁, hZ₁⟩ + j₂ ⟨Z₂, hZ₂⟩ := Subtype.ext hξ.symm
  have h₁ := LinearMap.congr_fun hv₁ ⟨Z₁, hZ₁⟩
  have h₂ := LinearMap.congr_fun hv₂ ⟨Z₂, hZ₂⟩
  simp only [LinearMap.comp_apply, Submodule.dualRestrict_apply] at h₁ h₂
  rw [hξ', map_add, map_add, ← h₁, ← h₂, LinearMap.comp_apply, Submodule.dualRestrict_apply,
    Submodule.dualRestrict_apply, differential_prodMap hμ hν hsmul,
    ContinuousLinearEquiv.apply_symm_apply]
  simp [j₁, j₂, ι₁, ι₂]
  abel

end TauCeti.SmoothTwoForm.IsMomentMap
