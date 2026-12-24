/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.LocallyClosed
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Tangent.Bracket

/-!
# Affine slices through a coadjoint orbit

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`, let `ν ∈ 𝔤*` have
coadjoint stabilizer `G_ν` and infinitesimal stabilizer `𝔤_ν = {ξ | ⁅ξ, ν⁆ = 0}`, and let `𝔮 ⊆ 𝔤`
be a subspace with `𝔤_ν + 𝔮 = 𝔤`, for instance a complement of `𝔤_ν`. The tangent space of the
coadjoint orbit `O = G · ν` at `ν` is the annihilator `𝔤_ν⁰`, and `𝔤_ν⁰ ∩ 𝔮⁰ = (𝔤_ν + 𝔮)⁰ = 0`,
so the tangent spaces at `ν` of `O` and of the affine subspace `ν + 𝔮⁰` of the covectors agreeing
with `ν` on `𝔮` meet only in `0`. When `𝔮` is a complement of `𝔤_ν`, their dimensions add up to
`dim 𝔤`, and the slice `ν + 𝔮⁰` is transverse to `O` at `ν`. This file proves the corresponding
statements near `ν`.

* **In the group.** Every `g ∈ G` near `1` with `Ad*_g ν = ν` on `𝔮` lies in `G_ν`
  (`TauCeti.Lie.eventually_coadjointRepresentation_eq_of_forall_apply_eq`).
* **On the orbit.** If `O` is locally closed in `𝔤*` and `G` is σ-compact, every covector of `O`
  near `ν` which agrees with `ν` on `𝔮` is `ν`
  (`Module.Dual.eventually_eq_of_mem_range_orbitMap_of_forall_apply_eq`).

The proofs combine three facts.

* Near `1`, every element of `G` is a product `(exp Y)⁻¹ · h` with `h ∈ G_ν` and `Y` small in a
  complement `𝔠` of `𝔤_ν`, by the local cross-section of the closed subgroup `G_ν`
  (`TauCeti.Lie.exists_tendsto_lieExp_mul_mem_of_isClosed`). Then
  `Ad*_g ν = Ad*_(exp Y)⁻¹ ν`.
* The adjoint-exponential formula `Ad (exp Y) = exp (ad Y)`
  (`TauCeti.Lie.tangentAd_mulInvariantExp_apply`) writes `(Ad*_(exp Y)⁻¹ ν)(η) = ν (exp (ad Y) η)`,
  whose derivative at `Y = 0` is `Y ↦ (η ↦ ν ⁅Y, η⁆)`. Read on `𝔮`, this derivative is injective
  on `𝔠`: if `ν ⁅Y, 𝔮⁆ = 0`, then also `ν ⁅Y, 𝔤_ν⁆ = 0` by antisymmetry, so `Y ∈ 𝔤_ν ∩ 𝔠 = 0`
  (`TauCeti.mem_lieAnnihilator_of_forall_apply_lie_eq_zero`). A map whose derivative at a point
  is injective takes its value at that point nowhere else nearby
  (`HasFDerivAt.eventually_ne`), so `Y = 0`.
* If `O` is locally closed, its orbit map `G ⧸ G_ν → 𝔤*` is a topological embedding
  (`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`), so the covectors of `O` near `ν`
  are the `Ad*_g ν` with `g` near `1`.

Local closedness is used only to know that the covectors of `O` near `ν` are the `Ad*_g ν` with
`g` near `1`. A coadjoint orbit which is not locally closed also accumulates at `ν` through
covectors `Ad*_g ν` with `g` far from `G_ν`, about which the statement in the group says
nothing.

This is the input for the local model of a Hamiltonian action near a point whose moment value is
not fixed by the coadjoint action: there the moment map of the Marle–Guillemin–Sternberg model
takes the values `Ad*_g (ν + λ)` with `λ` small in `𝔮⁰`, and such a value lies on `O` exactly when
`λ = 0` (see `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.OrbitPreimage`).

## Main results

* `TauCeti.Lie.eventually_coadjointRepresentation_eq_of_forall_apply_eq`: near `1`, an element
  fixing `ν` on `𝔮` fixes `ν`.
* `Module.Dual.eventually_eq_of_mem_range_orbitMap_of_forall_apply_eq`: near `ν`, a locally closed
  coadjoint orbit meets `ν + 𝔮⁰` only at `ν`.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit).
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 7.2 (the moment map of the local model).
-/

public section

noncomputable section

open Filter Function GroupLieAlgebra Set Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {𝔮 : Submodule ℝ (GroupLieAlgebra I G)}

/-- **Local injectivity of `Y ↦ ν ∘ exp (ad Y)` on `𝔮`.** For a subspace `𝔠` meeting `𝔤_ν` only
in `0` and `𝔤_ν + 𝔮 = 𝔤`, every small `Y ∈ 𝔠` with `ν (exp (ad Y) η) = ν η` for all `η ∈ 𝔮` is
`0`. -/
private theorem eventually_eq_zero_of_forall_apply_exp_bracketCLM_eq {𝔠 : Submodule ℝ E}
    (h𝔠 : ∀ Y ∈ 𝔠, (show GroupLieAlgebra I G from Y) ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) ν →
      Y = 0)
    (h𝔮 : Codisjoint (lieAnnihilator ℝ (GroupLieAlgebra I G) ν).toSubmodule 𝔮) :
    ∀ᶠ Y in 𝓝 (0 : E), Y ∈ 𝔠 →
      (∀ η ∈ 𝔮, ν (NormedSpace.exp (bracketCLM I G Y) η) = ν η) → Y = 0 := by
  -- A continuous projection `π` of the model space onto `𝔮`.
  obtain ⟨𝔮', h𝔮'⟩ := Submodule.exists_isCompl 𝔮
  let π : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).toLinearMap ∘ₗ
      𝔮.projection 𝔮' h𝔮' ∘ₗ
        (groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).symm.toLinearMap)
  have hπ (η : E) (hη : (η : GroupLieAlgebra I G) ∈ 𝔮) : π η = η :=
    Submodule.projection_apply_of_mem_left h𝔮' hη
  have hπ𝔮 (ξ : E) : (π ξ : GroupLieAlgebra I G) ∈ 𝔮 :=
    Submodule.projection_apply_mem h𝔮' _
  let νL : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (ν : E →ₗ[ℝ] ℝ)
  -- `Λ T = ν ∘ T ∘ π`, and `ψ Y = Λ (exp (ad Y))`, with derivative `L = Λ ∘ ad` at `0`.
  let Λ : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ νL ∘L T ∘L π
      map_add' := fun T T' ↦ by ext; simp
      map_smul' := fun c T ↦ by ext; simp }
  have hΛ (T : E →L[ℝ] E) (ξ : E) : Λ T ξ = ν (T (π ξ)) := rfl
  let L : E →L[ℝ] E →L[ℝ] ℝ := Λ ∘L bracketCLM I G
  have hψ : HasFDerivAt (fun Y ↦ Λ (NormedSpace.exp (bracketCLM I G Y))) L 0 := by
    have hexp : HasFDerivAt (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E)
        (1 : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E) (bracketCLM I G 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero (𝕂 := ℝ)
    exact Λ.hasFDerivAt.comp 0 (hexp.comp 0 (bracketCLM I G).hasFDerivAt)
  -- `L` is injective on `𝔠`, hence antilipschitz there, so `ψ` is locally injective on `𝔠` at `0`.
  have hker : LinearMap.ker ((L ∘L 𝔠.subtypeL : 𝔠 →L[ℝ] E →L[ℝ] ℝ) : 𝔠 →ₗ[ℝ] E →L[ℝ] ℝ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun Y hY ↦ ?_
    refine Subtype.ext (h𝔠 _ Y.property
      (mem_lieAnnihilator_of_forall_apply_lie_eq_zero h𝔮 fun (η : E) hη ↦ ?_))
    -- `L Y = Λ (ad Y)` by the definition of `L`; `η` is read in the model space `E` of `hΛ`.
    have h : Λ (bracketCLM I G Y) η = 0 :=
      congrArg (fun T : E →L[ℝ] ℝ ↦ T η) (LinearMap.mem_ker.1 hY)
    rw [hΛ, hπ η hη] at h
    -- `ad Y η = ⁅Y, η⁆`.
    exact (congrArg ν (bracketCLM_apply I G (Y : E) η)).symm.trans h
  have hψ𝔠 : HasFDerivAt (fun Y : 𝔠 ↦ Λ (NormedSpace.exp (bracketCLM I G Y)))
      (L ∘L 𝔠.subtypeL) 0 := by
    have h := hψ
    rw [← map_zero 𝔠.subtypeL] at h
    exact h.comp 0 𝔠.subtypeL.hasFDerivAt
  have hne := hψ𝔠.eventually_ne (c := Λ (NormedSpace.exp (bracketCLM I G 0)))
    (by obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hker; exact ⟨K, hK⟩)
  rw [eventually_nhdsWithin_iff, nhds_subtype, eventually_comap] at hne
  filter_upwards [hne] with Y hY hY𝔠 hYη
  by_contra hY0
  refine hY ⟨Y, hY𝔠⟩ rfl (fun h ↦ hY0 (congrArg Subtype.val h)) ?_
  ext ξ
  rw [hΛ, hΛ, map_zero, NormedSpace.exp_zero]
  exact hYη (π ξ) (hπ𝔮 ξ)

/-- A left-invariant derivation in a complement of the Lie algebra of `G_ν` whose value at `1`
lies in `𝔤_ν` is `0`. -/
private theorem eq_zero_of_mem_of_mem_lieAnnihilator [T2Space G]
    {𝔠 : Submodule ℝ (LeftInvariantDerivation I G)} (h𝔠 : Disjoint (lieSubalgebraOfSubgroup (I := I)
      ((coadjointRepresentation ℝ I G).stabilizer ν)).toSubmodule 𝔠)
    {X : LeftInvariantDerivation I G} (hX : X ∈ 𝔠)
    (hXν : leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) ν) :
    X = 0 := by
  refine Submodule.disjoint_def.1 h𝔠 X ?_ hX
  rw [lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
    BoundarylessManifold.isInteriorPoint, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_comap,
    LieEquiv.coe_toLieHom, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  exact hXν

/-- **A transverse coordinate to the coadjoint stabilizer near `1`.** Near `1`, every `g ∈ G` is
`exp (-Y) · h` with `h ∈ G_ν`, for a coordinate `Y` tending to `0` in a subspace `𝔠` of `𝔤`
meeting `𝔤_ν` only in `0`: this is the local cross-section of the closed subgroup `G_ν`
(`TauCeti.Lie.exists_tendsto_lieExp_mul_mem_of_isClosed`), read in the model space. -/
private theorem exists_tendsto_mulInvariantExp_mul_mem_stabilizer [T2Space G] :
    ∃ 𝔠 : Submodule ℝ E,
      (∀ Y ∈ 𝔠, (show GroupLieAlgebra I G from Y) ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) ν →
        Y = 0) ∧
      ∃ Y : G → E, Tendsto Y (𝓝 1) (𝓝 0) ∧ (∀ g, Y g ∈ 𝔠) ∧
        ∀ᶠ g in 𝓝 (1 : G), mulInvariantExp (I := I) (show GroupLieAlgebra I G from Y g) * g ∈
          (coadjointRepresentation ℝ I G).stabilizer ν := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨𝔠, h𝔤𝔠, X, hX, hX𝔠, hXν⟩ :=
    exists_tendsto_lieExp_mul_mem_of_isClosed (I := I)
      (isClosed_stabilizer_coadjointRepresentation I ν)
  set e : LeftInvariantDerivation I G ≃ₗ[ℝ] E :=
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).trans (groupLieAlgebraEquivModelVectorSpace (I := I))
  -- The transverse factor `𝔠` maps to a subspace of `𝔤` meeting `𝔤_ν` only in `0`.
  refine ⟨𝔠.map (e : LeftInvariantDerivation I G →ₗ[ℝ] E), ?_, fun g ↦ e (X g), ?_,
    fun g ↦ Submodule.mem_map_of_mem (hX𝔠 g), ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩ hYν
    rw [eq_zero_of_mem_of_mem_lieAnnihilator h𝔤𝔠.disjoint hY hYν, map_zero]
  · have he := (e : LeftInvariantDerivation I G →ₗ[ℝ] E).continuous_of_finiteDimensional
    simpa [Function.comp_def] using (he.tendsto 0).comp hX
  · filter_upwards [hXν] with g hg
    have hexp : mulInvariantExp (I := I) (show GroupLieAlgebra I G from e (X g)) =
        lieExp (I := I) (X g) :=
      (lieExp_eq_mulInvariantExp _).symm
    rwa [hexp]

/-- **Near `1`, the elements fixing `ν` on `𝔮` fix `ν`.** Let `𝔮 ⊆ 𝔤` be a subspace with
`𝔤_ν + 𝔮 = 𝔤`, for instance a complement of the infinitesimal coadjoint stabilizer `𝔤_ν`. Then
every `g ∈ G` near `1` with `(Ad*_g ν)(ξ) = ν(ξ)` for all `ξ ∈ 𝔮` lies in the coadjoint stabilizer
`G_ν`. -/
theorem eventually_coadjointRepresentation_eq_of_forall_apply_eq
    (h𝔮 : Codisjoint (lieAnnihilator ℝ (GroupLieAlgebra I G) ν).toSubmodule 𝔮) :
    ∀ᶠ g in 𝓝 (1 : G), (∀ ξ ∈ 𝔮, coadjointRepresentation ℝ I G g ν ξ = ν ξ) →
      coadjointRepresentation ℝ I G g ν = ν := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨𝔠, h𝔠, Y, hY, hY𝔠, hYν⟩ := exists_tendsto_mulInvariantExp_mul_mem_stabilizer (I := I)
    (ν := ν)
  filter_upwards [hYν, hY.eventually (eventually_eq_zero_of_forall_apply_exp_bracketCLM_eq h𝔠 h𝔮)]
    with g hg hgY hgν
  -- `Ad*_g ν = Ad*_(exp Y)⁻¹ ν`, which reads `ν ∘ exp (ad Y)`.
  have hAd : coadjointRepresentation ℝ I G g ν =
      coadjointRepresentation ℝ I G (mulInvariantExp (I := I) (Y g))⁻¹ ν := by
    conv_rhs => rw [← Representation.mem_stabilizer.1 hg]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]
  have hexp (ξ : GroupLieAlgebra I G) :
      coadjointRepresentation ℝ I G (mulInvariantExp (I := I) (Y g))⁻¹ ν ξ =
        ν (NormedSpace.exp (bracketCLM I G (Y g)) ξ) := by
    rw [coadjointRepresentation_apply, inv_inv, ← tangentAd_apply]
    -- The operator `ad Y` of the adjoint-exponential formula is `bracketCLM I G Y`.
    have had : Module.End.toContinuousLinearMap E
        ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
          (LieAlgebra.ad ℝ (GroupLieAlgebra I G) (Y g))) = bracketCLM I G (Y g) :=
      ContinuousLinearMap.ext fun η ↦ by
        refine Eq.trans ?_ (bracketCLM_apply I G (Y g) η).symm
        -- `Module.End.toContinuousLinearMap` keeps the underlying linear map; Mathlib states no
        -- apply lemma for it, so this step is by definition.
        change (groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).conj
          (LieAlgebra.ad ℝ (GroupLieAlgebra I G) (Y g)) η = _
        rw [LinearEquiv.conj_apply_apply]
        -- `groupLieAlgebraEquivModelVectorSpace` is `LinearEquiv.refl ℝ E`.
        exact LieAlgebra.ad_apply ℝ (GroupLieAlgebra I G) (Y g) η
    rw [← had]
    exact congrArg ν (tangentAd_mulInvariantExp_apply (I := I) (G := G) _ ξ)
  have hzero : Y g = 0 := hgY (hY𝔠 g) fun η hη ↦ by
    rw [← hexp, ← hAd]
    exact hgν η hη
  have h1 : mulInvariantExp (I := I) (G := G) (Y g) = 1 := by
    rw [hzero]
    -- `0 : E` is the zero of `𝔤 = GroupLieAlgebra I G`.
    exact mulInvariantExp_zero
  simp [hAd, h1]

end TauCeti.Lie

namespace Module.Dual

open TauCeti TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {𝔮 : Submodule ℝ (GroupLieAlgebra I G)}

variable (ν) in
/-- **A locally closed coadjoint orbit meets the affine slice `ν + 𝔮⁰` only at `ν`, near `ν`.**
Let `G` be σ-compact, let the coadjoint orbit `O` of `ν` be locally closed in `𝔤*`, and let
`𝔮 ⊆ 𝔤` be a subspace with `𝔤_ν + 𝔮 = 𝔤`. Then every covector `λ ∈ O` near `ν` with
`λ(ξ) = ν(ξ)` for all `ξ ∈ 𝔮` is `ν`. -/
theorem eventually_eq_of_mem_range_orbitMap_of_forall_apply_eq [SigmaCompactSpace G]
    (hO : IsLocallyClosed (range ((coadjointRepresentation ℝ I G).orbitMap ν)))
    (h𝔮 : Codisjoint (lieAnnihilator ℝ (GroupLieAlgebra I G) ν).toSubmodule 𝔮) :
    ∀ᶠ μ in 𝓝 ν, μ ∈ range ((coadjointRepresentation ℝ I G).orbitMap ν) →
      (∀ ξ ∈ 𝔮, μ ξ = ν ξ) → μ = ν := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨t, ht, hto, h1t⟩ :=
    eventually_nhds_iff.1 (eventually_coadjointRepresentation_eq_of_forall_apply_eq (I := I) h𝔮)
  -- The orbits `Ad*_g ν` with `g ∈ t` form a neighbourhood of `ν` in `O`, since the orbit map is
  -- an embedding.
  have hopen : IsOpen ((↑) '' t : Set (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :=
    QuotientGroup.isOpenMap_coe _ hto
  obtain ⟨W, hW, hWt⟩ :=
    ((isEmbedding_orbitMap_coadjointRepresentation_iff ν).2 hO).isInducing.isOpen_iff.1 hopen
  have hνW : ν ∈ W := by
    have : ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) ∈
        (↑) '' t := ⟨1, h1t, rfl⟩
    rw [← hWt, mem_preimage, Representation.orbitMap_mk, map_one] at this
    exact this
  filter_upwards [hW.mem_nhds hνW] with μ hμW ⟨x, hx⟩ hμ
  subst hx
  obtain ⟨g, hg, rfl⟩ : x ∈ ((↑) '' t : Set (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :=
    hWt ▸ hμW
  rw [Representation.orbitMap_mk] at hμ ⊢
  exact ht g hg hμ

end Module.Dual
