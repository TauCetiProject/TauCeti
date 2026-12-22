/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Subtype
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Naturality
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Submanifold

/-!
# Examples: cross-sections of moment maps under diffeomorphisms and products

This file checks that the cross-sections `{x ∈ U | μ(x) ∈ S°}` of moment maps, with their
submanifold structures `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, are natural.

* **Transport.** If a diffeomorphism `φ : M' → M` relates an infinitesimal action on `M'` to the
  one on `M`, then the transported moment map `μ ∘ φ` for `φ^* σ` has a regular cross-section in
  `φ⁻¹(U)` whenever `μ` has one in `U`, and `φ` restricts to a diffeomorphism between the two
  cross-sections which pulls the restriction of `σ` back to the restriction of `φ^* σ`.
* **Products.** For `G × K` acting factorwise on `M × M'`, the cross-section of the product moment
  map along `S ⊕ S'` in `U × U'` is regular when the cross-sections of the factors are, and it is
  diffeomorphic to their product by `z ↦ (z.1, z.2)`.
-/

public section

noncomputable section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti.Examples.CrossSection

open SmoothTwoForm IsMomentMap

/-! ### Transport along a diffeomorphism -/

section Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤}
  {a' : InfinitesimalAction 𝔤 I' M'} {S : Submodule ℝ 𝔤} {U : TopologicalSpace.Opens M}
  {U' : TopologicalSpace.Opens M'} {n : ℕ}

/-- A diffeomorphism relating two infinitesimal actions restricts to a diffeomorphism of regular
cross-sections, which transports the restricted forms. -/
example (h : σ.IsMomentMap a μ) (φ : M' ≃ₘ⟮I', I⟯ M)
    (hφa : ∀ Z x, mfderiv I' I φ x (a' Z x) = a Z (φ x)) (hU : ∀ x, x ∈ U' ↔ φ x ∈ U)
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E - finrank ℝ S = n) (hn' : finrank ℝ E' - finrank ℝ S = n) :
    letI := (h.mpullback φ.contMDiff hφa).crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_of_surjective_mfderiv
        (h.mpullback φ.contMDiff hφa) (fun _ ↦ rfl) (U' := U') (fun x hx ↦ (hU x).1 hx)
        (fun _ _ ↦ (φ.isInvertible_mfderiv (by simp)).surjective) hreg) hn'
    letI := h.crossSectionChartedSpace hreg hn
    letI := (h.mpullback φ.contMDiff hφa).isManifold_crossSection
      (h.forall_surjective_dualRestrict_comp_differential_of_surjective_mfderiv
        (h.mpullback φ.contMDiff hφa) (fun _ ↦ rfl) (U' := U') (fun x hx ↦ (hU x).1 hx)
        (fun _ _ ↦ (φ.isInvertible_mfderiv (by simp)).surjective) hreg) hn'
    letI := h.isManifold_crossSection hreg hn
    ∃ Ψ : {x : M' // x ∈ U' ∧ (μ ∘ φ) x ∈ S.dualAnnihilator} ≃ₘ⟮𝓘(ℝ, Fin n → ℝ),
        𝓘(ℝ, Fin n → ℝ)⟯ {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator},
      (∀ y, (Ψ y : M) = φ y) ∧
        SmoothForm.mpullback Ψ Ψ.contMDiff
            (SmoothForm.mpullback Subtype.val (h.contMDiff_coe_crossSection hreg hn) σ) =
          SmoothForm.mpullback Subtype.val
            ((h.mpullback φ.contMDiff hφa).contMDiff_coe_crossSection
              (h.forall_surjective_dualRestrict_comp_differential_of_surjective_mfderiv
                (h.mpullback φ.contMDiff hφa) (fun _ ↦ rfl) (U' := U')
                (fun x hx ↦ (hU x).1 hx)
                (fun _ _ ↦ (φ.isInvertible_mfderiv (by simp)).surjective) hreg) hn')
            (SmoothForm.mpullback φ φ.contMDiff σ) := by
  have h' := h.mpullback φ.contMDiff hφa
  have hreg' := h.forall_surjective_dualRestrict_comp_differential_of_surjective_mfderiv h'
    (fun _ ↦ rfl) (U' := U') (fun x hx ↦ (hU x).1 hx)
    (fun _ _ ↦ (φ.isInvertible_mfderiv (by simp)).surjective) hreg
  let := h'.crossSectionChartedSpace hreg' hn'
  let := h.crossSectionChartedSpace hreg hn
  have := h'.isManifold_crossSection hreg' hn'
  have := h.isManifold_crossSection hreg hn
  have hp (x : M') : x ∈ U' ∧ (μ ∘ φ) x ∈ S.dualAnnihilator ↔
      φ x ∈ U ∧ μ (φ x) ∈ S.dualAnnihilator := by
    rw [hU, comp_apply]
  have hs := h'.isSmoothEmbedding_coe_crossSection hreg' hn'
  have ht := h.isSmoothEmbedding_coe_crossSection hreg hn
  exact ⟨φ.subtypeOfIsSmoothEmbedding (s := {x | x ∈ U' ∧ (μ ∘ φ) x ∈ S.dualAnnihilator})
      (t := {x | x ∈ U ∧ μ x ∈ S.dualAnnihilator}) hs ht hp,
    Diffeomorph.subtypeOfIsSmoothEmbedding_apply_coe
      (s := {x | x ∈ U' ∧ (μ ∘ φ) x ∈ S.dualAnnihilator})
      (t := {x | x ∈ U ∧ μ x ∈ S.dualAnnihilator}) φ hs ht hp,
    Diffeomorph.mpullback_subtypeOfIsSmoothEmbedding_mpullback_subtype_val
      (s := {x | x ∈ U' ∧ (μ ∘ φ) x ∈ S.dualAnnihilator})
      (t := {x | x ∈ U ∧ μ x ∈ S.dualAnnihilator}) φ hs ht hp rfl⟩

end Transport

/-! ### Products of Hamiltonian actions -/

section Prod

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG (minSmoothness ℝ 3) G]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
  [LieGroup IK (minSmoothness ℝ 3) K]
  [FiniteDimensional ℝ (GroupLieAlgebra IG G)] [FiniteDimensional ℝ (GroupLieAlgebra IK K)]
  [FiniteDimensional ℝ (GroupLieAlgebra (IG.prod IK) (G × K))]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul IG I ∞ G M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [MulAction K M'] [ContMDiffSMul IK I' ∞ K M']
  [MulAction (G × K) (M × M')] [ContMDiffSMul (IG.prod IK) (I.prod I') ∞ (G × K) (M × M')]
  {σ : SmoothTwoForm I M} {τ : SmoothTwoForm I' M'}
  {μ : M → Dual ℝ (GroupLieAlgebra IG G)} {ν : M' → Dual ℝ (GroupLieAlgebra IK K)}
  {S : Submodule ℝ (GroupLieAlgebra IG G)} {S' : Submodule ℝ (GroupLieAlgebra IK K)}
  {U : TopologicalSpace.Opens M} {U' : TopologicalSpace.Opens M'}
  {W : TopologicalSpace.Opens (M × M')} {n n' n'' : ℕ}

attribute [local instance] lieGroupOne

/-- The cross-section of a product of Hamiltonian actions is diffeomorphic to the product of the
cross-sections of the factors. -/
example (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental IG G I M) μ)
    (hν : τ.IsMomentMap (InfinitesimalAction.fundamental IK K I' M') ν)
    (hsmul : ∀ (g : G × K) (p : M × M'), g • p = (g.1 • p.1, g.2 • p.2))
    (hW : ∀ z, z ∈ W ↔ z.1 ∈ U ∧ z.2 ∈ U')
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator →
      Surjective (S.dualRestrict ∘ₗ hμ.differential x))
    (hreg' : ∀ y ∈ U', ν y ∈ S'.dualAnnihilator →
      Surjective (S'.dualRestrict ∘ₗ hν.differential y))
    (hn : finrank ℝ E - finrank ℝ S = n) (hn' : finrank ℝ E' - finrank ℝ S' = n')
    (hn'' : finrank ℝ (E × E') - finrank ℝ
      (S.map ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK)).toLinearMap ⊔
        S'.map ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK)).toLinearMap :
          Submodule ℝ (GroupLieAlgebra (IG.prod IK) (G × K))) = n'') :
    letI := (hμ.prodMap hν hsmul).crossSectionChartedSpace
      (forall_surjective_dualRestrict_comp_differential_prodMap hμ hν hsmul (fun z ↦ (hW z).1) hreg
        hreg') hn''
    letI := hμ.crossSectionChartedSpace hreg hn
    letI := hν.crossSectionChartedSpace hreg' hn'
    Nonempty ({z : M × M' // z ∈ W ∧
        Lie.groupLieAlgebraDualProdDualEquivDual ℝ IG G IK K (μ z.1, ν z.2) ∈
          (S.map ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK)).toLinearMap ⊔
            S'.map ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK)).toLinearMap
              ).dualAnnihilator} ≃ₘ⟮𝓘(ℝ, Fin n'' → ℝ), 𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n' → ℝ)⟯
      {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ×
        {y : M' // y ∈ U' ∧ ν y ∈ S'.dualAnnihilator}) := by
  have hreg'' := forall_surjective_dualRestrict_comp_differential_prodMap hμ hν hsmul
    (fun z ↦ (hW z).1) hreg hreg'
  let := (hμ.prodMap hν hsmul).crossSectionChartedSpace hreg'' hn''
  let := hμ.crossSectionChartedSpace hreg hn
  let := hν.crossSectionChartedSpace hreg' hn'
  exact ⟨Diffeomorph.subtypeProdOfIsSmoothEmbedding
    (u := {z | z ∈ W ∧ Lie.groupLieAlgebraDualProdDualEquivDual ℝ IG G IK K (μ z.1, ν z.2) ∈
      (S.map ((MonoidHom.inl G K).groupLieAlgebraMap IG (IG.prod IK)).toLinearMap ⊔
        S'.map ((MonoidHom.inr G K).groupLieAlgebraMap IK (IG.prod IK)).toLinearMap
          ).dualAnnihilator})
    (s := {x | x ∈ U ∧ μ x ∈ S.dualAnnihilator}) (t := {y | y ∈ U' ∧ ν y ∈ S'.dualAnnihilator})
    ((hμ.prodMap hν hsmul).isSmoothEmbedding_coe_crossSection hreg'' hn'')
    (hμ.isSmoothEmbedding_coe_crossSection hreg hn)
    (hν.isSmoothEmbedding_coe_crossSection hreg' hn') (mem_crossSection_prodMap_iff hW)⟩

end Prod

end TauCeti.Examples.CrossSection
