/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Stratum
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Shifting

import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Algebra.Group.SigmaCompact
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# The orbit-type strata of the singular reduced space at a coadjoint orbit

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` by
symplectomorphisms, with coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `O = G ⧸ G_c` be
the coadjoint orbit of `c ∈ 𝔤*`, with its Kirillov–Kostant–Souriau form `ω_KKS` and its injective
orbit map `ι_O [g] = Ad*_g c`. The singular reduced space at `c` is `μ⁻¹(O) / G`; it is not a
manifold, but it is stratified by orbit type, and each stratum is a symplectic manifold whose form
pulls back to `μ⁻¹(O)` as `σ - μ^* ω_KKS` (Bates–Lerman, Proposition 11 and Theorem 15). For a value
`c` fixed by the coadjoint action, `O = {c}` and the strata are those of the level `μ⁻¹(c)`
(`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Stratum`). This file constructs the
strata for an arbitrary value through the **shifting construction**: the diagonal action of `G` on
`M × O⁻`, where `O⁻` carries `-ω_KKS`, has the momentum map `Ψ(x, o) = μ(x) - ι_O(o)`
(`prod_neg_coadjointOrbitForm`), whose zero level is
`Ψ⁻¹(0) = {(x, o) | μ(x) = ι_O(o)}`, a copy of `μ⁻¹(O)`. The strata of `μ⁻¹(O) / G` are the strata
of `Ψ⁻¹(0) / G`, and the value `0` is fixed by the coadjoint action, so the results for a single
level apply to `Ψ`.

Unless stated otherwise, the declarations named below are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

**The orbit-type pieces.** On the zero level the stabilizer of `(x, o)` is that of `x`
(`stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap`): an element fixing `x` fixes
`μ(x) = ι_O(o)`, hence `o`. So the orbit-type piece of `Ψ⁻¹(0)` of type `K`, the points with
stabilizer `K` and `K`-fixed tangent spaces of dimension `d`
(`orbitTypeLevelSubMulAction`), consists of the pairs `(x, o)` with `μ(x) = ι_O(o)` and
`G_x = K` (`mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm`). Since `ι_O` is
injective, `o` is determined by `x`, and the projection `(x, o) ↦ x` carries the piece bijectively
onto a set of points of `μ⁻¹(O)` with stabilizer `K`, equivariantly
(`smul_eq_of_smul_fst_eq_of_apply_eq_orbitMap`). For σ-compact `M` and `G`, and `σ` nondegenerate
and preserved by `K`, the piece is an embedded submanifold of `M × O` with tangent spaces
`ker dΨ ∩ (T (M × O))^K`
(`exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm`). This is
the single-level theorem `exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction` for `Ψ`, with
the `K`-invariant Riemannian metric it asks for obtained by averaging over the compact group `K`
(`TauCeti.of_forall_riemannianBundle_inner_mfderiv`).

**The strata and their symplectic forms.** The stratum is the orbit space of the piece for the
free and proper action of `N_G(K) / K`, a smooth manifold by
`isManifold_orbitTypeStratum` applied to `Ψ`. Its symplectic form is the reduced form of the
shifted form `σ ⊞ (-ω_KKS)`, which is symplectic and preserved by `G`
(`TauCeti.SmoothTwoForm.mpullback_smul_prod_neg_coadjointOrbitForm`): there is a unique symplectic
form `ω_K` on the stratum with

`π^* ω_K = pr_M^* σ - pr_O^* ω_KKS`

on the piece, for the orbit projection `π`
(`existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum_prod_neg_coadjointOrbitForm`).
Read on `μ⁻¹(O)` through `x ↦ (x, ι_O⁻¹(μ(x)))`, this is the form `σ - μ^* ω_KKS` of
Bates–Lerman.

**The stratum in the reduced space.** Sending the class of `(x, o)` to the `G`-orbit of `x` is a
continuous injective map from the stratum to `μ⁻¹(O) / G`
(`orbitTypeStratumToOrbitPreimageQuotient`, `injective_orbitTypeStratumToOrbitPreimageQuotient`,
`continuous_orbitTypeStratumToOrbitPreimageQuotient`): if `g • x = x'` for two points of the
piece, then `g` normalizes `K`, and `g • (x, o) = (x', o')`.

## Main results

* `stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap`: stabilizers on the zero level of `Ψ`.
* `mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm`: the orbit-type pieces of the zero
  level of `Ψ`.
* `exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm`: they are
  embedded submanifolds.
* `existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum_prod_neg_coadjointOrbitForm`:
  the reduced symplectic form on the strata of `μ⁻¹(O) / G`.
* `injective_orbitTypeStratumToOrbitPreimageQuotient`: the strata are subsets of `μ⁻¹(O) / G`.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit), Proposition 11
  and the remark after it (the form `ω - μ^* ω_KKS` on `μ⁻¹(O)`), and Theorem 15.
* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2.
* E. Meinrenken, *Symplectic geometry*, lecture notes, University of Toronto, 2000,
  Proposition 8.6 (the shifting trick).
-/

public section

noncomputable section

open Function Module Manifold MulAction
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The shifted form -/

namespace SmoothTwoForm

variable {c : Module.Dual ℝ (GroupLieAlgebra I G)}

omit [FiniteDimensional ℝ E'] in
/-- **The diagonal action preserves the shifted form.** If `g ∈ G` preserves `σ`, then its
diagonal action on `M × O` preserves `σ ⊞ (-ω_KKS)`, since `G` acts on the coadjoint orbit `O` by
symplectomorphisms of the Kirillov–Kostant–Souriau form. -/
theorem mpullback_smul_prod_neg_coadjointOrbitForm {g : G}
    (hg : SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    SmoothForm.mpullback (fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦ g • p)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) (σ.prod (-c.coadjointOrbitForm)) =
      σ.prod (-c.coadjointOrbitForm) := by
  -- The diagonal action of `g` is the product of its actions on the two factors.
  have hprod : (fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦ g • p) =
      Prod.map (g • ·) (g • ·) := rfl
  rw [SmoothForm.mpullback_congr _ ((ContMDiffSMul.contMDiff_const_smul (I := I) g).prodMap
      (ContMDiffSMul.contMDiff_const_smul (I := I) g)) hprod,
    mpullback_prodMap_prod (ContMDiffSMul.contMDiff_const_smul (I := I) g)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g), hg, map_neg,
    c.mpullback_smul_coadjointOrbitForm]

end SmoothTwoForm

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {K : Subgroup G} {d : ℕ} {c : Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ)

/-! ### The orbit-type pieces of the zero level of the shifting momentum map -/

section Piece

include h

omit [I.Boundaryless] in
/-- **Stabilizers on the zero level of the shifting momentum map.** A point `(x, o)` of `M × O`
with `μ(x) = ι_O(o)` has the stabilizer of `x`: an element fixing `x` fixes `μ(x) = ι_O(o)`, hence
`o`, since the orbit map `ι_O` is injective and equivariant. -/
theorem stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    (hp : μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2) :
    stabilizer G p = stabilizer G p.1 := by
  obtain ⟨x, o⟩ := p
  rw [TauCeti.MulAction.stabilizer_prod, inf_eq_left]
  intro g hg
  rw [mem_stabilizer_iff] at hg ⊢
  refine (Lie.coadjointRepresentation ℝ I G).orbitMap_injective c ?_
  rw [Representation.orbitMap_smul, ← hp, ← h.apply_smul, hg]

omit [I.Boundaryless] in
/-- **The projection of the zero level of the shifting momentum map to `μ⁻¹(O)` is injective and
equivariant.** If `g • x = x'` for points `(x, o)` and `(x', o')` of `M × O` with `μ(x) = ι_O(o)`
and `μ(x') = ι_O(o')`, then `g • (x, o) = (x', o')`. For `g = 1` this says that a point of the
zero level is determined by its projection to `M`. -/
theorem smul_eq_of_smul_fst_eq_of_apply_eq_orbitMap
    {p p' : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    (hp : μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2)
    (hp' : μ p'.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p'.2) {g : G}
    (hg : g • p.1 = p'.1) : g • p = p' := by
  refine Prod.ext hg ((Lie.coadjointRepresentation ℝ I G).orbitMap_injective c ?_)
  rw [Prod.smul_snd, Representation.orbitMap_smul, ← hp, ← hp', ← h.apply_smul, hg]

/-- **The orbit-type pieces of the zero level of the shifting momentum map.** A point `(x, o)` of
`M × O` lies in the orbit-type piece of type `K` and dimension `d` of `Ψ⁻¹(0)` exactly when
`μ(x) = ι_O(o)`, the stabilizer of `x` is `K`, and the tangent vectors of `M × O` at `(x, o)`
fixed by `K` form a space of dimension `d`. -/
theorem mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0 ↔
      stabilizer G p.1 = K ∧
        p ∈ fixedPointsOfFinrank (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c))) K
          (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) d ∧
        μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 := by
  rw [mem_orbitTypeLevelSubMulAction, sub_eq_zero]
  refine ⟨fun ⟨hK, hd, hp⟩ ↦ ⟨?_, hd, hp⟩, fun ⟨hK, hd, hp⟩ ↦ ⟨?_, hd, hp⟩⟩
  · rwa [← h.stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap hp]
  · rwa [h.stabilizer_eq_stabilizer_fst_of_apply_eq_orbitMap hp]

end Piece

/-! ### The orbit-type pieces as embedded submanifolds -/

/-- **The orbit-type pieces of `μ⁻¹(O)` are embedded submanifolds.** Let `G` act properly on `M`,
with boundaryless models, let `M` and `G` be σ-compact, let `σ` be nondegenerate, and let `K` be a
subgroup of `G` preserving `σ`. Then the orbit-type piece of type `K` and dimension `d` of the
zero level `Ψ⁻¹(0)` of the shifting momentum map carries a manifold structure for which its
inclusion into `M × O` is a smooth embedding whose tangent space at `z` is
`ker dΨ_z ∩ (T_z (M × O))^K`. No regularity of the value `c` is assumed. -/
theorem exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm
    [I'.Boundaryless] [ProperSMul G M] [SigmaCompactSpace G] [SigmaCompactSpace M]
    (hσ : σ.IsNondegenerate)
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ) :
    ∃ (n : ℕ) (_ : ChartedSpace (Fin n → ℝ)
        ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)),
      IsManifold 𝓘(ℝ, Fin n → ℝ) ∞
        ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ)
        (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c))) ∞
        (Subtype.val : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0 →
          M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ∧
      ∀ z : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0,
        LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ)
            (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
              ((Lie.coadjointRepresentation ℝ I G).stabilizer c)))
            (Subtype.val : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0 →
              M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) z).toLinearMap =
          LinearMap.ker ((h.prod_neg_coadjointOrbitForm c).differential z) ⊓
            fixedTangentSubspace (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
              ((Lie.coadjointRepresentation ℝ I G).stabilizer c))) K
              (z : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  rcases isEmpty_or_nonempty ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)
    with _ | _
  · -- An empty piece is a manifold of dimension `0`.
    let _ : ChartedSpace (Fin 0 → ℝ)
        ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0) :=
      ChartedSpace.empty _ _
    exact ⟨0, inferInstance, inferInstance,
      ⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun z ↦ isEmptyElim z, .subtypeVal⟩,
      fun z ↦ isEmptyElim z⟩
  obtain ⟨z⟩ := ‹Nonempty ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)›
  -- `K` is the stabilizer of a point of `M`, hence compact, and `d` is the dimension of the
  -- `K`-fixed tangent vectors at a point.
  obtain ⟨hzK, hzd, -⟩ := h.mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm.1 z.property
  have hKc : IsCompact (K : Set G) := hzK ▸ ProperSMul.isCompact_stabilizer _
  -- `K` is a compact Lie group acting smoothly on `M × O`, so it preserves some smooth metric.
  let D := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hKc.isClosed
  let _ := D.chartedSpace
  have := D.lieGroup
  have := D.contMDiffSMul (I'' := I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
    ((Lie.coadjointRepresentation ℝ I G).stabilizer c)))
    (M := M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  refine of_forall_riemannianBundle_inner_mfderiv (I := I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c)))
    (M := M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) K fun hK ↦ ?_
  exact (h.prod_neg_coadjointOrbitForm c).exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction
    (hσ.prod (isNondegenerate_neg_iff.2 c.isSymplectic_coadjointOrbitForm.isNondegenerate))
    (fun k hk ↦ hK ⟨k, hk⟩)
    (fun k hk ↦ mpullback_smul_prod_neg_coadjointOrbitForm (hσK k hk))
    (mem_fixedPointsOfFinrank.1 hzd).2

/-! ### The strata and their symplectic forms -/

section Stratum

variable [ProperSMul G M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (D : Lie.EmbeddedLieSubgroupData I
    (Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer 0) F)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)]
  [IsManifold 𝓘(ℝ, EP) ∞ ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)]
  (hP : Manifold.IsSmoothEmbedding 𝓘(ℝ, EP)
    (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c))) ∞
    (Subtype.val : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0 →
      M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c))

/-- **The reduced symplectic form on an orbit-type stratum of `μ⁻¹(O) / G`.** Let `G` act smoothly
and properly on a symplectic manifold `(M, σ)` by symplectomorphisms, with coadjoint-equivariant
momentum map `μ`, let `O` be the coadjoint orbit of `c`, and let `K` be a subgroup of `G`. Give
the orbit-type piece `P` of type `K` of the zero level of the shifting momentum map on `M × O⁻` a
manifold structure for which its inclusion into `M × O` is a smooth embedding with tangent spaces
`ker dΨ ∩ (T (M × O))^K`, such as the one of
`exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm`, and give
the normalizer `N_G(K)` an embedded Lie subgroup structure `D` (it is written `N_G(K) ⊓ G_0`, the
coadjoint stabilizer `G_0` of `0` being all of `G`). Then the stratum `P / W`, for the Weyl group
`W = N_G(K) ⧸ K`, carries a unique symplectic form `ω_K` with
`π^* ω_K = pr_M^* σ - pr_O^* ω_KKS` on `P`, for the orbit projection `π : P → P / W` and the two
projections `pr_M` and `pr_O` of `P ⊆ M × O`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum_prod_neg_coadjointOrbitForm
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hrange : ∀ z : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0,
      LinearMap.range (mfderiv 𝓘(ℝ, EP)
          (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
            ((Lie.coadjointRepresentation ℝ I G).stabilizer c)))
          (Subtype.val : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0 →
            M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) z).toLinearMap =
        LinearMap.ker ((h.prod_neg_coadjointOrbitForm c).differential z) ⊓
          fixedTangentSubspace (I'.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I
            ((Lie.coadjointRepresentation ℝ I G).stabilizer c))) K
            (z : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    haveI := D.finiteDimensional
    letI := (h.prod_neg_coadjointOrbitForm c).orbitTypeStratumChartedSpace K d 0 D hP
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitTypeStratum D hP
    ∃! η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer 0)
            ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)).ker) EP)
        (orbitRel.Quotient
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer 0) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer 0)
              ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)).ker)
          ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)),
      η.IsSymplectic ∧
        SmoothForm.mpullback _
            ((h.prod_neg_coadjointOrbitForm c).isSubmersion_quotientMk_orbitTypeStratum D
              hP).contMDiff η =
          SmoothForm.mpullback (Prod.fst ∘ Subtype.val) (contMDiff_fst.comp hP.contMDiff) σ -
            SmoothForm.mpullback (Prod.snd ∘ Subtype.val) (contMDiff_snd.comp hP.contMDiff)
              c.coadjointOrbitForm := by
  let _ := D.chartedSpace
  have := D.lieGroup
  have := D.finiteDimensional
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitTypeStratumChartedSpace K d 0 D hP
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitTypeStratum D hP
  rcases isEmpty_or_nonempty ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)
    with _ | _
  · -- Over an empty piece the stratum is empty, and its only two-form is `0`.
    refine ⟨0, ⟨⟨SmoothForm.isClosed_zero,
      SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x ↦ isEmptyElim x⟩, ?_⟩,
      fun η _ ↦ ?_⟩ <;> ext x <;> exact isEmptyElim x
  obtain ⟨z⟩ := ‹Nonempty ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)›
  -- `K` is the stabilizer of a point of `M`, hence compact.
  have hKc : IsCompact (K : Set G) :=
    (h.mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm.1 z.property).1 ▸
      ProperSMul.isCompact_stabilizer _
  -- The restriction of the shifted form `σ ⊞ (-ω_KKS)` to the piece is `pr_M^* σ - pr_O^* ω_KKS`.
  have key := (SmoothTwoForm.mpullback_prod hP.contMDiff σ (-c.coadjointOrbitForm)).trans
    (by rw [map_neg, ← sub_eq_add_neg])
  obtain ⟨η, ⟨hη, hπ⟩, huniq⟩ := existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum
    (h.prod_neg_coadjointOrbitForm c) D hP
    (hσ.prod (SmoothTwoForm.isSymplectic_neg_iff.2 c.isSymplectic_coadjointOrbitForm))
    (fun g ↦ SmoothTwoForm.mpullback_smul_prod_neg_coadjointOrbitForm (hG g)) hKc hrange
  exact ⟨η, ⟨hη, hπ.trans key⟩, fun η' hη' ↦ huniq η' ⟨hη'.1, hη'.2.trans key.symm⟩⟩

end Stratum

/-! ### The strata as subsets of the singular reduced space -/

section ReducedSpace

include h in
omit [I.Boundaryless] in
/-- The first component of a point `(x, o)` of `M × O` with `μ(x) = ι_O(o)` lies in the preimage
`μ⁻¹(O)` of the coadjoint orbit. -/
theorem fst_mem_orbitPreimageSubMulAction_of_apply_eq_orbitMap
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    (hp : μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2) :
    p.1 ∈ h.orbitPreimageSubMulAction c := by
  rw [← SetLike.mem_coe, h.coe_orbitPreimageSubMulAction]
  exact ⟨p.2, hp.symm⟩

variable (K d c) in
/-- **The stratum of orbit type `(K)` in the singular reduced space `μ⁻¹(O) / G`.** The map from
the stratum, the orbit space of the orbit-type piece of type `K` of the zero level of the shifting
momentum map for its Weyl group `N_G(K) ⧸ ker`, to `μ⁻¹(O) / G`, sending the class of `(x, o)` to
the `G`-orbit of `x`. It is injective (`injective_orbitTypeStratumToOrbitPreimageQuotient`) and
continuous (`continuous_orbitTypeStratumToOrbitPreimageQuotient`). -/
def orbitTypeStratumToOrbitPreimageQuotient :
    orbitRel.Quotient
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer 0) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer 0)
            ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0)).ker)
        ((h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0) →
      orbitRel.Quotient G (h.orbitPreimageSubMulAction c) :=
  Quotient.map' (fun z ↦ ⟨(z : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c).1,
      h.fst_mem_orbitPreimageSubMulAction_of_apply_eq_orbitMap
        (h.mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm.1 z.property).2.2⟩)
    fun z z' hzz' ↦ by
      obtain ⟨w, hw⟩ := hzz'
      induction w using QuotientGroup.induction_on with | H n =>
      exact ⟨(n : G), Subtype.ext (congrArg
        (fun q : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0 ↦
          (q : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c).1) hw)⟩

/-- The map from the stratum of type `(K)` to `μ⁻¹(O) / G` sends the class of `(x, o)` to the
`G`-orbit of `x`. -/
@[simp]
theorem orbitTypeStratumToOrbitPreimageQuotient_mk
    (z : (h.prod_neg_coadjointOrbitForm c).orbitTypeLevelSubMulAction K d 0) :
    h.orbitTypeStratumToOrbitPreimageQuotient K d c (Quotient.mk _ z) =
      Quotient.mk _ ⟨(z : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c).1,
        h.fst_mem_orbitPreimageSubMulAction_of_apply_eq_orbitMap
          (h.mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm.1 z.property).2.2⟩ :=
  (rfl)

/-- **An orbit-type stratum injects into the singular reduced space `μ⁻¹(O) / G`.** Two points
`(x, o)` and `(x', o')` of the orbit-type piece of type `K` of the zero level of the shifting
momentum map with `x` and `x'` in the same `G`-orbit lie in the same orbit of the Weyl group: if
`g • x' = x`, then `g` normalizes the common stabilizer `K` of `x` and `x'`, and
`g • (x', o') = (x, o)`. -/
theorem injective_orbitTypeStratumToOrbitPreimageQuotient :
    Injective (h.orbitTypeStratumToOrbitPreimageQuotient K d c) := by
  intro q q' hqq'
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨z', rfl⟩ := Quotient.mk_surjective q'
  rw [orbitTypeStratumToOrbitPreimageQuotient_mk, orbitTypeStratumToOrbitPreimageQuotient_mk]
    at hqq'
  obtain ⟨g, hg⟩ := Quotient.exact hqq'
  have hg' : g • (z' : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c).1 =
      (z : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c).1 :=
    congrArg Subtype.val hg
  obtain ⟨hzK, -, hz⟩ := h.mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm.1 z.property
  obtain ⟨hz'K, -, hz'⟩ :=
    h.mem_orbitTypeLevelSubMulAction_prod_neg_coadjointOrbitForm.1 z'.property
  -- `g` carries a point with stabilizer `K` to a point with stabilizer `K`, so it normalizes `K`.
  have hN : g ∈ Subgroup.normalizer (K : Set G) :=
    (stabilizer_smul_eq_iff_mem_normalizer hz'K).1 (hg' ▸ hzK)
  have h0 : g ∈ (Lie.coadjointRepresentation ℝ I G).stabilizer 0 := by
    rw [Representation.mem_stabilizer, map_zero]
  exact Quotient.sound ⟨QuotientGroup.mk ⟨g, Subgroup.mem_inf.2 ⟨hN, h0⟩⟩,
    Subtype.ext (h.smul_eq_of_smul_fst_eq_of_apply_eq_orbitMap hz' hz hg')⟩

/-- The map from the stratum of type `(K)` to the singular reduced space `μ⁻¹(O) / G` is continuous
for the quotient topologies. -/
theorem continuous_orbitTypeStratumToOrbitPreimageQuotient :
    Continuous (h.orbitTypeStratumToOrbitPreimageQuotient K d c) :=
  Continuous.quotient_map' ((continuous_fst.comp continuous_subtypeVal).subtype_mk _) _

end ReducedSpace

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
