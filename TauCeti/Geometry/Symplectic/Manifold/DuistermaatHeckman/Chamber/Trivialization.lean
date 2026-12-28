/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Prod
public import TauCeti.Geometry.Manifold.GroupAction.Restrict
public import TauCeti.Geometry.Manifold.Submersion.EquivariantTrivialization
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Level.Trivialization
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Equivariant trivialization of the levels of a moment map over a contractible chamber

Let a compact Lie group `G` act smoothly on a σ-compact manifold `M` with a `G`-invariant moment map
`μ : M → 𝔤*` for the fundamental vector fields of a two-form `σ`. Let `U ⊆ 𝔤*` be a contractible
open set over which `μ` is proper and every point is a regular point, such as a contractible chamber
of regular values, and let `c₀ ∈ U`. This file identifies all the levels over `U` with the level
`L = μ⁻¹(c₀)` at once: there is a `G`-equivariant diffeomorphism `Ψ : L × U ≃ μ⁻¹(U)` with
`μ (Ψ (z, c)) = c` and `Ψ (z, c₀) = z`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_prod_of_contractibleSpace`).

If moreover `σ` is nondegenerate and the action is free over `U`, all the points over `U` are
regular, and the reduced spaces `μ⁻¹(c) ⧸ G` for `c ∈ U` are the fibres of `μ⁻¹(U) ⧸ G → U`. Then
`Ψ` descends to a diffeomorphism `Θ : (L ⧸ G) × U ≃ μ⁻¹(U) ⧸ G` over `U`, `Θ ([z], c) = [Ψ (z, c)]`:
the family of reduced spaces over `U` is trivial, and `Ψ` is an isomorphism over `Θ` between the
principal `G`-bundles `L × U → (L ⧸ G) × U` and `μ⁻¹(U) → μ⁻¹(U) ⧸ G`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_diffeomorph_orbitRelQuotient_prod_of_contractibleSpace`).
On this trivialization the Duistermaat–Heckman theorem compares the cohomology classes of the
reduced forms at different values of `U`.

The moment map is read in the continuous dual `StrongDual ℝ E` of the Lie algebra, where properness
and regularity make sense, through `LinearMap.toContinuousLinearMap`. The level is presented by any
equivariant smooth embedding `i : L → M` with image `μ⁻¹(c₀)`, and `μ⁻¹(U)` is written as its
invariant core, which is all of it since `μ` is invariant, so that it carries the action of `G`.

For two values joined by a segment of regular values,
`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_levels` gives in addition an
equivariant homotopy between the levels along which `μ` moves linearly.

## Main results

The results are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_equivariant_diffeomorph_prod_of_contractibleSpace`: the levels over a contractible open
  set of regular values are equivariantly and smoothly identified.
* `exists_isLevelTrivialization_of_contractibleSpace`: the same identification for values read in
  the coordinates of a basis, as a level trivialization (`TauCeti.IsLevelTrivialization`).
* `exists_diffeomorph_orbitRelQuotient_prod_of_contractibleSpace`: for a free action over the open
  set, so are the reduced spaces, compatibly with the principal bundles.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.
-/

public section

noncomputable section

open Function Manifold ProperSMul Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContinuousSMul G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [MulAction G L]

/-- **Equivariant identification of the levels of a moment map over a contractible chamber.** Let a
compact Lie group `G` act smoothly on a σ-compact manifold `M`, with a `G`-invariant moment map `μ`
for the fundamental vector fields of a two-form `σ`. Let `U` be a contractible open subset of the
continuous dual `𝔤*` over which `μ` is proper and every point is a regular point of `μ`, and let
`i : L → M` be a `G`-equivariant smooth embedding with image the level `μ⁻¹(c₀)`, `c₀ ∈ U`. Then
there is a `G`-equivariant diffeomorphism `Ψ : L × U ≃ μ⁻¹(U)` with `μ (Ψ (z, c)) = c` and
`Ψ (z, c₀) = i z`. The action on the levels need not be free. -/
theorem exists_equivariant_diffeomorph_prod_of_contractibleSpace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) (U : Opens (StrongDual ℝ E)) [ContractibleSpace U]
    (hμp : IsProperMap ((U : Set (StrongDual ℝ E)).restrictPreimage
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)))
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) x)
    (c₀ : Module.Dual ℝ (GroupLieAlgebra I G))
    (hc₀ : (LinearMap.toContinuousLinearMap c₀ : StrongDual ℝ E) ∈ U) {i : L → M}
    (hi : IsSmoothEmbedding IL J ∞ i) (hrange : range i = μ ⁻¹' {c₀})
    (hiG : ∀ (g : G) z, i (g • z) = g • i z) :
    ∃ Ψ : (L × U) ≃ₘ⟮IL.prod 𝓘(ℝ, StrongDual ℝ E), J⟯
        ((Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G),
      (∀ z c, (LinearMap.toContinuousLinearMap (μ (Ψ (z, c))) : StrongDual ℝ E) = c) ∧
      (∀ z, (Ψ (z, ⟨_, hc₀⟩) : M) = i z) ∧ ∀ (g : G) z c, Ψ (g • z, c) = g • Ψ (z, c) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine Manifold.exists_equivariant_diffeomorph_prod_of_contractibleSpace I G
    h.contMDiff_toContinuousLinearMap (fun g x ↦ by simp only [hμG]) U hμp hreg ⟨_, hc₀⟩ hi ?_ hiG
  ext x
  rw [hrange]
  simp only [mem_preimage, mem_singleton_iff]
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm

/-- **The levels over a contractible chamber have a level trivialization.** Let a compact Lie group
`G` act smoothly on a σ-compact manifold `M`, with a `G`-invariant moment map `μ` for the
fundamental vector fields of a two-form `σ`. Let `U` be a contractible open set of values, in the
coordinates of a basis `b` of `𝔤`, over which `μ` is proper and `dμ_x` is surjective, and let
`i : L → M` be a `G`-equivariant smooth embedding with image the level at `u₀ ∈ U`. Then there is a
level trivialization `Θ : L × U → M` with `Θ (z, u₀) = i z`. The action on the levels need not be
free. -/
theorem exists_isLevelTrivialization_of_contractibleSpace [IL.Boundaryless] [IsManifold IL ∞ L]
    {ι : Type*} [Fintype ι] (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
    {U : Opens (ι → ℝ)} [ContractibleSpace U]
    (hμp : IsProperMap ((U : Set (ι → ℝ)).restrictPreimage fun x i ↦ μ x (b i)))
    (hreg : ∀ x, (fun i ↦ μ x (b i)) ∈ U → Surjective (h.differential x))
    {c₀ : Module.Dual ℝ (GroupLieAlgebra I G)} {u₀ : U} (hu₀ : ∀ i, c₀ (b i) = (u₀ : ι → ℝ) i)
    {i : L → M} (hi : IsSmoothEmbedding IL J ∞ i) (hrange : range i = μ ⁻¹' {c₀})
    (hiG : ∀ (g : G) z, i (g • z) = g • i z) :
    ∃ Θ : L × U → M, IsLevelTrivialization J IL μ b U Θ ∧ ∀ z, Θ (z, u₀) = i z := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hrange' : range i = (fun x j ↦ μ x (b j)) ⁻¹' {(u₀ : ι → ℝ)} := by
    rw [hrange]
    ext x
    exact ⟨fun hx ↦ funext fun j ↦ (congrArg (· (b j)) hx).trans (hu₀ j),
      fun hx ↦ b.ext fun j ↦ (congrFun hx j).trans (hu₀ j).symm⟩
  have hinv (g : G) (x : M) : (fun j ↦ μ (g • x) (b j)) = fun j ↦ μ x (b j) := by rw [hμG]
  obtain ⟨Ψ, hΨμ, hΨ₀, hΨ⟩ := Manifold.exists_equivariant_diffeomorph_prod_of_contractibleSpace I G
    (h.contMDiff_components b) hinv U hμp
    (fun x hx ↦ (h.isRegularPoint_components_iff b).2 (hreg x hx)) u₀ hi hrange' hiG
  refine ⟨fun z ↦ (Ψ z : M), .of_diffeomorph (fun x ↦ ?_) Ψ (fun z c ↦ congrFun (hΨμ z c))
    (fun g z c ↦ congrArg Subtype.val (hΨ g z c)), hΨ₀⟩
  -- As `μ` is invariant, the invariant core of `μ⁻¹(U)` is `μ⁻¹(U)`.
  simp only [Opens.mem_invariantCore, Opens.mem_comap, ContinuousMap.coe_mk, hinv, forall_const]

/-- **The reduced spaces over a contractible chamber form a trivial family.** Let a compact Lie
group `G` act smoothly on a σ-compact manifold `M`, with a `G`-invariant moment map `μ` for the
fundamental vector fields of a two-form `σ`. Let `U` be a contractible open subset of the continuous
dual `𝔤*` over which `μ` is proper, `σ` is nondegenerate and the action is free, and let
`i : L → M` be a `G`-equivariant smooth embedding with image the level `μ⁻¹(c₀)`, `c₀ ∈ U`.

Then the action of `G` on `L` is smooth, the actions of `G` on `L` and on `μ⁻¹(U)` are free and
proper, so that their orbit spaces are manifolds, and there are a `G`-equivariant diffeomorphism
`Ψ : L × U ≃ μ⁻¹(U)` with `μ (Ψ (z, c)) = c` and `Ψ (z, c₀) = i z`, and a diffeomorphism
`Θ : (L ⧸ G) × U ≃ μ⁻¹(U) ⧸ G` of orbit manifolds with `Θ ([z], c) = [Ψ (z, c)]`. So `Θ (·, c)`
identifies the reduced space at `c₀` with the reduced space at `c`, smoothly in `c`, and `Ψ`
identifies the principal `G`-bundles over them. -/
theorem exists_diffeomorph_orbitRelQuotient_prod_of_contractibleSpace [FiniteDimensional ℝ EL]
    [IL.Boundaryless] [IsManifold IL ∞ L]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) (U : Opens (StrongDual ℝ E)) [ContractibleSpace U]
    [IsCancelSMul G
      ((Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G)]
    (hμp : IsProperMap ((U : Set (StrongDual ℝ E)).restrictPreimage
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)))
    (hσ : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      (σ.bilinFormAt x).Nondegenerate)
    (c₀ : Module.Dual ℝ (GroupLieAlgebra I G))
    (hc₀ : (LinearMap.toContinuousLinearMap c₀ : StrongDual ℝ E) ∈ U) {i : L → M}
    (hi : IsSmoothEmbedding IL J ∞ i) (hrange : range i = μ ⁻¹' {c₀})
    (hiG : ∀ (g : G) z, i (g • z) = g • i z) :
    ∃ (_ : ContMDiffSMul I IL ∞ G L) (_ : ProperSMul G L) (_ : IsCancelSMul G L)
      (_ : ProperSMul G
        ((Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G)),
    letI := orbitRelQuotientChartedSpace I G IL L
    letI := orbitRelQuotientChartedSpace I G J
      ((Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G)
    ∃ (Ψ : (L × U) ≃ₘ⟮IL.prod 𝓘(ℝ, StrongDual ℝ E), J⟯
        ((Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G))
      (Θ : (MulAction.orbitRel.Quotient G L × U) ≃ₘ⟮
          𝓘(ℝ, QuotientModelSpace E EL).prod 𝓘(ℝ, StrongDual ℝ E), 𝓘(ℝ, QuotientModelSpace E F)⟯
        MulAction.orbitRel.Quotient G
          ((Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G)),
      (∀ z c, (LinearMap.toContinuousLinearMap (μ (Ψ (z, c))) : StrongDual ℝ E) = c) ∧
      (∀ z, (Ψ (z, ⟨_, hc₀⟩) : M) = i z) ∧ (∀ (g : G) z c, Ψ (g • z, c) = g • Ψ (z, c)) ∧
      ∀ z c, Θ (Quotient.mk _ z, c) = Quotient.mk _ (Ψ (z, c)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- As `μ` is invariant, the invariant core of `μ⁻¹(U)` is `μ⁻¹(U)`.
  have hW {x : M} (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U) :
      x ∈ (Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G :=
    Opens.mem_invariantCore.2 fun g ↦ by
      simpa only [Opens.mem_comap, ContinuousMap.coe_mk, hμG] using hx
  -- Free points of a nondegenerate moment map are regular.
  have hreg (x : M) (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U) :
      IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) x := by
    refine isRegularPoint_iff.2 <| (h.surjective_mfderiv_toContinuousLinearMap_iff (hσ x hx)).2
      (Lie.isotropy_eq_bot_of_stabilizer_eq_bot ?_)
    exact (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦
      IsCancelSMul.eq_one_of_smul (x := (⟨x, hW hx⟩ : (Opens.comap ⟨_,
        h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G))
        (Subtype.ext ((Opens.coe_smul_invariantCore _ g _).trans
          (MulAction.mem_stabilizer_iff.1 hg)))
  obtain ⟨Ψ, hΨμ, hΨ₀, hΨ⟩ := h.exists_equivariant_diffeomorph_prod_of_contractibleSpace hμG U hμp
    hreg c₀ hc₀ hi hrange hiG
  -- The action on `L` is smooth and proper, as `L` is an invariant submanifold of `M` and `G` is
  -- compact, and `L` maps equivariantly to `μ⁻¹(U)`.
  have : ContMDiffSMul I IL ∞ G L := hi.contMDiffSMul contMDiff_id hiG
  have : T2Space L := hi.isEmbedding.t2Space
  have : ContinuousSMul G L := ContMDiffSMul.continuousSMul (I := I) (I' := IL) ∞
  have hiW (z : L) : i z ∈
      (Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G := by
    have hz : i z ∈ μ ⁻¹' {c₀} := hrange ▸ mem_range_self z
    rw [mem_preimage, mem_singleton_iff] at hz
    exact hW (by rwa [hz])
  let j : L →[G] (Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩
      U).invariantCore G :=
    { toFun := fun z ↦ ⟨i z, hiW z⟩
      map_smul' := fun g z ↦ Subtype.ext ((hiG g z).trans
        (Opens.coe_smul_invariantCore (Opens.comap
          ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U) g ⟨i z, hiW z⟩).symm) }
  have : IsCancelSMul G L := j.isCancelSMul injective_id
  have : ProperSMul G L := properSMul_of_compactSpace G L
  have : ProperSMul G
      ((Opens.comap ⟨_, h.contMDiff_toContinuousLinearMap.continuous⟩ U).invariantCore G) :=
    properSMul_of_compactSpace G _
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, Ψ,
    orbitRelQuotientDiffeomorphOfProd I Ψ hΨ, hΨμ, hΨ₀, hΨ,
    orbitRelQuotientDiffeomorphOfProd_mk I Ψ hΨ⟩

end IsMomentMap

end SmoothTwoForm

end TauCeti
