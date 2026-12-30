/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Descent

/-!
# Submanifolds of fixed points in a balanced product

Let a Lie group `G` act smoothly on `N`, freely and properly, and on `M`. The balanced product
`Y = N ×_G M`, the quotient of `N × M` by the diagonal action, fibres over `B = N / G` with fibre
`M`. A submanifold `S` of `M` consisting of fixed points of `G` gives the submanifold `B × S` of
`Y`:
the map `([n], s) ↦ [n, s]` is a smooth embedding
(`Manifold.IsSubmersion.exists_smoothEmbedding_prod_apply_eq`).

The quotients are not constructed here. They enter through surjective submersions `ρ : N → B` and
`π : N × M → Y` whose fibres are the orbits of `G`, such as the quotient manifolds of the quotient
manifold theorem (`TauCeti.BalancedProduct.isSubmersion_quotientMk`,
`ProperSMul.isSubmersion_quotientMk`).

## Main results

* `Manifold.IsSubmersion.exists_smoothEmbedding_prod_apply_eq`: a submanifold `S` of fixed points
  of `G` in `M` gives an embedding `B × S → N ×_G M`, `([n], s) ↦ [n, s]`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
-/

public section

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N]
  [ContMDiffSMul I IN ∞ G N] [ProperSMul G N] [IsCancelSMul G N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {ρ : N → B}
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {K : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {π : N × M → Y}
  {F HS S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HS]
  {JS : ModelWithCorners ℝ F HS} [TopologicalSpace S] [ChartedSpace HS S]

include I in
/-- Along a submanifold `i` of fixed points of `G` in `M`, a tangent vector `(u, v)` of `N × S` with
`dπ (u, di v) = 0` has `dρ u = 0` and `v = 0`: the vector `(u, di v)` is tangent to an orbit, and
the orbit directions at a point of `N × M^G` are tangent to `N`. -/
private theorem mfderiv_eq_zero_and_snd_eq_zero (hρ : IsSubmersion IN IB ∞ ρ)
    (hρfib : ∀ n n', ρ n = ρ n' ↔ ∃ g : G, g • n = n') (hπ : IsSubmersion (IN.prod IM) K ∞ π)
    (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q) (i : SmoothEmbedding JS IM ∞ S M)
    (hfix : ∀ (g : G) s, g • i s = i s) (n : N) (s : S) (u : TangentSpace (IN.prod JS) (n, s))
    (hu : mfderiv (IN.prod IM) K π (Prod.map id i (n, s))
      (mfderiv (IN.prod JS) (IN.prod IM) (Prod.map (id : N → N) i) (n, s) u) = 0) :
    mfderiv IN IB ρ n (Manifold.tangentSpaceProdEquiv (n, s) u).1 = 0 ∧
      (Manifold.tangentSpaceProdEquiv (n, s) u).2 = 0 := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have hu' : mfderiv (IN.prod JS) (IN.prod IM) (Prod.map (id : N → N) i) (n, s) u ∈
      (InfinitesimalAction.fundamental I G (IN.prod IM) (N × M)).orbitTangent
        (Prod.map id i (n, s)) := by
    rw [← ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion I hπ hπfib]
    exact hu
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hu'
  rw [InfinitesimalAction.fundamental_apply, fundamentalVectorField_prod] at hξ
  have hmap := Manifold.mfderiv_prodMap_apply (p := (n, s)) (mdifferentiableAt_id (I := IN))
    (i.contMDiff.mdifferentiableAt (by simp)) (Manifold.tangentSpaceProdEquiv (n, s) u)
  rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id] at hmap
  have hcomp := (Manifold.tangentSpaceProdEquiv_prodVectorField _ _ _).symm.trans <|
    (congrArg _ (hξ.trans hmap)).trans (ContinuousLinearEquiv.apply_symm_apply _ _)
  have h₁ : fundamentalVectorField IN ξ n = (Manifold.tangentSpaceProdEquiv (n, s) u).1 :=
    (congrArg Prod.fst hcomp).trans (ContinuousLinearMap.id_apply _)
  have h₂ : fundamentalVectorField IM ξ (i s) =
      mfderiv JS IM i s (Manifold.tangentSpaceProdEquiv (n, s) u).2 := congrArg Prod.snd hcomp
  constructor
  · rw [← h₁]
    exact mfderiv_fundamentalVectorField_eq_zero_of_smul_invariant
      (hρ.contMDiff.mdifferentiableAt (by simp))
      (ContMDiffSMul.mdifferentiableAt_smul_const (n := ∞) (by simp) n 1)
      (fun g ↦ ((hρfib n (g • n)).2 ⟨g, rfl⟩).symm) ξ
  · refine i.isImmersion.mfderiv_injective (by simp) s ((h₂.symm.trans ?_).trans (map_zero _).symm)
    exact fundamentalVectorField_eq_zero_of_forall_smul_eq (fun g ↦ hfix g s) ξ

omit [TopologicalSpace G] [ChartedSpace H G] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
  [ContMDiffSMul I IN ∞ G N] [ProperSMul G N] [IsCancelSMul G N] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] [T2Space M] [ContMDiffSMul I IM ∞ G M] in
/-- The map `φ : B × S → Y` with `φ (ρ n, s) = π (n, i s)` is inducing: an open `U ⊆ B × S` is
the preimage of `π '' W` for an open `W ⊆ N × M` cutting out the preimage of `U` in `N × S`, since
`π` is open and the fibres of `π` through `N × M^G` meet it in the orbits of `G` on the first
factor. -/
private theorem isInducing_of_apply_eq (hρ : IsSubmersion IN IB ∞ ρ) (hρs : Surjective ρ)
    (hρfib : ∀ n n', ρ n = ρ n' ↔ ∃ g : G, g • n = n') (hπ : IsSubmersion (IN.prod IM) K ∞ π)
    (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q) (i : SmoothEmbedding JS IM ∞ S M)
    (hfix : ∀ (g : G) s, g • i s = i s) {φ : B × S → Y} (hφc : Continuous φ)
    (hφ : ∀ n s, φ (ρ n, s) = π (n, i s)) : IsInducing φ := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1 hφc)
    (TopologicalSpace.le_def.2 fun U hU ↦ isOpen_induced_iff.2 ?_)⟩
  obtain ⟨W, hW, hWU⟩ := (IsInducing.id.prodMap i.isEmbedding.isInducing).isOpen_iff.1
    (hU.preimage (hρ.contMDiff.continuous.prodMap continuous_id))
  refine ⟨π '' W, hπ.isOpenMap W hW, Set.ext fun ⟨b, s⟩ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hρs b
  rw [mem_preimage, hφ]
  constructor
  · rintro ⟨p, hp, hpπ⟩
    obtain ⟨g, rfl⟩ := (hπfib _ _).1 hpπ.symm
    have hmem : (g • n, s) ∈ Prod.map id i ⁻¹' W := by
      rw [mem_preimage, Prod.map_apply, id, ← hfix g s]
      exact hp
    rw [hWU, mem_preimage, Prod.map_apply, id, ← (hρfib n (g • n)).2 ⟨g, rfl⟩] at hmem
    exact hmem
  · intro h
    have : (n, s) ∈ Prod.map id i ⁻¹' W := hWU ▸ h
    exact ⟨(n, i s), this, rfl⟩

end TauCeti

namespace Manifold.IsSubmersion

open TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N]
  [ContMDiffSMul I IN ∞ G N] [ProperSMul G N] [IsCancelSMul G N]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless] {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] [IsManifold IB ∞ B] {ρ : N → B}
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY} [K.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold K ∞ Y] {π : N × M → Y}
  {F HS S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HS]
  {JS : ModelWithCorners ℝ F HS} [JS.Boundaryless] [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold JS ∞ S]

include I in
/-- **Submanifolds of fixed points in a balanced product.** Let `G` act freely and properly on `N`
with orbit projection `ρ : N → B`, and let `π : N × M → Y` be the orbit projection of the diagonal
action. A submanifold `i : S → M` of fixed points of `G` gives an embedding `j : B × S → Y` with
`j (ρ n, s) = π (n, i s)`. -/
theorem exists_smoothEmbedding_prod_apply_eq (hρ : IsSubmersion IN IB ∞ ρ) (hρs : Surjective ρ)
    (hρfib : ∀ n n', ρ n = ρ n' ↔ ∃ g : G, g • n = n') (hπ : IsSubmersion (IN.prod IM) K ∞ π)
    (hπfib : ∀ p q, π p = π q ↔ ∃ g : G, g • p = q) (i : SmoothEmbedding JS IM ∞ S M)
    (hfix : ∀ (g : G) s, g • i s = i s) :
    ∃ j : SmoothEmbedding (IB.prod JS) K ∞ (B × S) Y, ∀ n s, j (ρ n, s) = π (n, i s) := by
  let φ : B × S → Y := fun q ↦ π (surjInv hρs q.1, i q.2)
  have hφ (n : N) (s : S) : φ (ρ n, s) = π (n, i s) := by
    obtain ⟨g, hg⟩ := (hρfib _ _).1 (surjInv_eq hρs (ρ n))
    exact (hπfib _ _).2 ⟨g, Prod.ext hg (hfix g s)⟩
  have hρS : IsSubmersion (IN.prod JS) (IB.prod JS) ∞ (Prod.map ρ (id : S → S)) :=
    hρ.prodMap IsSubmersion.id
  have hρSs : Surjective (Prod.map ρ (id : S → S)) := hρs.prodMap surjective_id
  have hcomp : φ ∘ Prod.map ρ id = π ∘ Prod.map id i := funext fun p ↦ hφ p.1 p.2
  have hidi : ContMDiff (IN.prod JS) (IN.prod IM) ∞ (Prod.map (id : N → N) i) :=
    contMDiff_id.prodMap i.contMDiff
  have hsm : ContMDiff (IB.prod JS) K ∞ φ :=
    (hρS.contMDiff_comp_iff hρSs le_rfl).1 (hcomp ▸ hπ.contMDiff.comp hidi)
  have hinj : Injective φ := by
    rintro ⟨b, s⟩ ⟨b', s'⟩ h
    obtain ⟨n, rfl⟩ := hρs b
    obtain ⟨n', rfl⟩ := hρs b'
    rw [hφ, hφ] at h
    obtain ⟨g, hg⟩ := (hπfib _ _).1 h
    exact Prod.ext ((hρfib _ _).2 ⟨g, congrArg Prod.fst hg⟩)
      (i.isEmbedding.injective ((hfix g s).symm.trans (congrArg Prod.snd hg)))
  have hind : IsInducing φ :=
    isInducing_of_apply_eq hρ hρs hρfib hπ hπfib i hfix hsm.continuous hφ
  have himm : IsImmersion (IB.prod JS) K ∞ φ := by
    refine (hρS.isImmersion_iff_ker_mfderiv_comp hρSs (by simp)).2
      ⟨hcomp ▸ hπ.contMDiff.comp hidi, fun ⟨n, s⟩ ↦ le_antisymm (fun u hu ↦ ?_) ?_⟩
    · -- `d(φ ∘ (ρ × id)) u = dπ (u₁, di u₂)`.
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hcomp, mfderiv_comp_apply (n, s)
        (hπ.contMDiff.mdifferentiableAt (by simp)) (hidi.mdifferentiableAt (by simp))] at hu
      obtain ⟨h₁, h₂⟩ := mfderiv_eq_zero_and_snd_eq_zero (I := I) hρ hρfib hπ hπfib i hfix n s u hu
      have h := TauCeti.Manifold.mfderiv_prodMap_apply (p := (n, s))
        (hρ.contMDiff.mdifferentiableAt (by simp)) (mdifferentiableAt_id (I := JS))
        (TauCeti.Manifold.tangentSpaceProdEquiv (n, s) u)
      rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id] at h
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, h]
      exact (congrArg _ (Prod.ext h₁ h₂)).trans (map_zero _)
    · rw [mfderiv_comp (n, s) (hsm.mdifferentiableAt (by simp))
        (hρS.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.ker_le_ker_comp _ _
  refine ⟨.ofIsSmoothEmbedding φ ⟨himm, ⟨hind, hinj⟩⟩, fun n s ↦ ?_⟩
  rw [SmoothEmbedding.ofIsSmoothEmbedding_apply, hφ]

end Manifold.IsSubmersion
