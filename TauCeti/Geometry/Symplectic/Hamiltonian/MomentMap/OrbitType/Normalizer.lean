/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Level
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.SubMulAction

/-!
# Null directions on orbit-type pieces of a level are normalizer orbit directions

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `x ∈ M` have compact stabilizer `K = G_x`
preserving `σ`. Write `c = μ(x)`, `G_c` for the coadjoint stabilizer of `c` and `𝔤_c` for its Lie
algebra. The points of the level `μ⁻¹(c)` with stabilizer `K` form a piece with tangent space
`S_K = ker dμ_x ∩ (T_x M)^K`, on which `σ` has the null directions `𝔤_c · x ∩ (T_x M)^K`
(`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_inf_invariants_inf_orthogonal`). The group
that preserves this piece is `N_{G_c}(K) = N_G(K) ∩ G_c`: it preserves the level and carries points
with stabilizer `K` to points with stabilizer `K`. This file shows that the null directions are
exactly its orbit directions:

`S_K ∩ S_K^σ = {ξ_M(x) | exp (t ξ) ∈ N_G(K) ∩ G_c for all t}`

(`mem_ker_differential_inf_invariants_inf_orthogonal_iff`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). Equivalently, they are the orbit directions of the
part of `𝔤_c` fixed by the adjoint action of `K`, `S_K ∩ S_K^σ = (𝔤_c ∩ 𝔤^K) · x`
(`ker_differential_inf_invariants_inf_orthogonal_eq_map`, in the same namespace), and
`𝔤_c ∩ 𝔤^K` is the Lie algebra of the centralizer of `K` in `G_c`
(`TauCeti.Lie.mem_invariants_adjointRepresentation_comp_subtype_iff`). For an embedded piece
`j : N → M` of the level, the kernel of the pulled-back form `j^* σ` therefore consists of the
tangent vectors that `dj` sends to orbit directions of `N_G(K) ∩ G_c`
(`mem_ker_bilinFormAt_mpullback_iff_of_range_eq_inf_fixedTangentSubspace`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). This is the infinitesimal statement behind the
singular reduction of Lerman, Sjamaar and Bates: the reduced form on the stratum
`(μ⁻¹(c) ∩ M_K) / N_{G_c}(K)` is nondegenerate because the quotient divides out exactly the null
directions.

The proof applies the general computation of fixed orbit directions of a compact group
(`TauCeti.mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff`) to the subspace `𝔤_c`, which `K`
preserves under the adjoint action because `μ` is equivariant.

**The symmetry of the piece.** The orbit-type piece `{y | G_y = K} ∩ M^K_d ∩ μ⁻¹(c)` of the level
is preserved by `N_{G_c}(K)`: an element normalizing `K` conjugates the stabilizer `K` of `y` to
itself and preserves the parts `M^K_d` of the fixed set
(`TauCeti.smul_mem_fixedPointsOfFinrank_iff`), and an element of `G_c` preserves the level
(`orbitTypeLevelSubMulAction`, in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
In `N_{G_c}(K)` every point of the piece has stabilizer exactly `K`
(`stabilizer_orbitTypeLevelSubMulAction`, in the same namespace), so `N_{G_c}(K) / K` acts freely
on the piece: this is the free action whose quotient is the stratum. Conversely, an element of `G`
carrying a point of the piece into the piece lies in `N_{G_c}(K)`
(`mem_normalizer_inf_stabilizer_of_smul_mem_orbitTypeLevelSubMulAction`, in the same namespace).
For a `G`-invariant subset,
the points with stabilizer `K` form the `N(K)`-space `SubMulAction.stabilizerEq`; the level is
only `G_c`-invariant, and the smooth structure of the piece needs the condition `M^K_d` as well,
so the piece here is an `N_{G_c}(K)`-space of its own.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Proposition 11 and Corollary 12.
-/

public section

open MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

namespace SmoothTwoForm.IsEquivariantMomentMap

variable (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate) {x : M}
  (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (hx : IsCompact (stabilizer G x : Set G))
  (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
include h hσ hσG hx

/-- **The null directions on the fixed orbit-type piece of a level.** At a point `x` with compact
stabilizer `K` preserving a nondegenerate `σ`, the kernel of `σ_x` on
`S_K = ker dμ_x ∩ (T_x M)^K` consists of the orbit directions of the elements of `𝔤_{μ(x)}`
fixed by the adjoint action of `K`: `S_K ∩ S_K^σ = (𝔤_{μ(x)} ∩ 𝔤^K) · x`. -/
theorem ker_differential_inf_invariants_inf_orthogonal_eq_map :
    LinearMap.ker (h.differential x) ⊓ (tangentRepresentation hd).toRepresentation.invariants ⊓
      (hσ.symplecticFormAt x).orthogonal (LinearMap.ker (h.differential x) ⊓
        (tangentRepresentation hd).toRepresentation.invariants) =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) (μ x)).toSubmodule ⊓ Representation.invariants
          ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G x).subtype)).map
        ((InfinitesimalAction.fundamental I G I' M).eval x) := by
  rw [h.toIsMomentMap.ker_differential_inf_invariants_inf_orthogonal hσ hσG hx hd
      (h.momentCocycle_eq_zero x),
    invariants_tangentRepresentation_eq_fixedTangentSubspace_of_stabilizer_eq rfl hd,
    ← Lie.toSubmodule_lieAnnihilatorSubrepresentation (μ x)
      (h.stabilizer_le_stabilizer_coadjointRepresentation x)]
  exact map_eval_inf_fixedTangentSubspace_eq hx (fun g ↦ g.property) _

/-- **The null directions on the fixed orbit-type piece of a level are orbit directions of the
normalizer.** At a point `x` with compact stabilizer `K` preserving a nondegenerate `σ`, a tangent
vector lies in the kernel of `σ_x` on `S_K = ker dμ_x ∩ (T_x M)^K` exactly when it is `ξ_M(x)` for
some `ξ` whose one-parameter subgroup lies in `N_G(K) ∩ G_{μ(x)}`, the group preserving the
points of the level `μ⁻¹(μ(x))` with stabilizer `K`. -/
theorem mem_ker_differential_inf_invariants_inf_orthogonal_iff [T2Space G] {v : TangentSpace I' x} :
    v ∈ LinearMap.ker (h.differential x) ⊓ (tangentRepresentation hd).toRepresentation.invariants ⊓
      (hσ.symplecticFormAt x).orthogonal (LinearMap.ker (h.differential x) ⊓
        (tangentRepresentation hd).toRepresentation.invariants) ↔
      ∃ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈
          Subgroup.normalizer (stabilizer G x : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer (μ x)) ∧
        fundamentalVectorField I' ξ x = v := by
  rw [h.toIsMomentMap.ker_differential_inf_invariants_inf_orthogonal hσ hσG hx hd
      (h.momentCocycle_eq_zero x),
    invariants_tangentRepresentation_eq_fixedTangentSubspace_of_stabilizer_eq rfl hd]
  exact mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff hx (fun g ↦ g.property)
    (h.stabilizer_le_stabilizer_coadjointRepresentation x)

omit hσG hx

variable {F H'' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H''] {J : ModelWithCorners ℝ F H''}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold J ∞ N]

/-- **The null directions of the form on an orbit-type piece of a level are orbit directions of
the normalizer.** Let `K` be a compact subgroup of `G` preserving a nondegenerate `σ`, and let
`j : N → M` be a smooth map whose tangent image at `z` is `ker dμ ∩ (T M)^K` at a point `j z` with
stabilizer `K`, such as the inclusion of a level of `μ` along an orbit-type piece. Then a tangent
vector `w` at `z` lies in the kernel of the pulled-back form `j^* σ` exactly when
`dj_z w = ξ_M(j z)` for some `ξ` whose one-parameter subgroup lies in `N_G(K) ∩ G_c`,
`c = μ(j z)`. -/
theorem mem_ker_bilinFormAt_mpullback_iff_of_range_eq_inf_fixedTangentSubspace
    [T2Space G] {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    {j : N → M} (hj : ContMDiff J I' ∞ j) {z : N} (hK : stabilizer G (j z) = K)
    (hrange : LinearMap.range (mfderiv J I' j z).toLinearMap =
      LinearMap.ker (h.differential (j z)) ⊓ fixedTangentSubspace I' K (j z))
    {w : TangentSpace J z} :
    w ∈ LinearMap.ker ((SmoothForm.mpullback j hj σ).bilinFormAt z) ↔
      ∃ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈
          Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer (μ (j z))) ∧
        fundamentalVectorField I' ξ (j z) = mfderiv J I' j z w := by
  rw [h.toIsMomentMap.ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace hσ hKc hσK hj
    hK (h.momentCocycle_eq_zero (j z)) hrange, Submodule.mem_comap]
  subst hK
  exact mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff hKc (fun g ↦ g.property)
    (h.stabilizer_le_stabilizer_coadjointRepresentation (j z))

end SmoothTwoForm.IsEquivariantMomentMap

namespace SmoothTwoForm.IsEquivariantMomentMap

/-! ### The symmetry of an orbit-type piece of a level -/

variable (h : σ.IsEquivariantMomentMap μ)

variable (K : Subgroup G) (d : ℕ) (c : Dual ℝ (GroupLieAlgebra I G)) in
/-- **The orbit-type piece of a level as an `N_{G_c}(K)`-space.** The points of the level
`μ⁻¹(c)` with stabilizer exactly `K` and with `K`-fixed tangent spaces of dimension `d`, as a
`SubMulAction` of `N_{G_c}(K) = N_G(K) ∩ G_c`, which acts on it by restricting the action on `M`.
Its points are characterized by
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_orbitTypeLevelSubMulAction`. -/
def orbitTypeLevelSubMulAction :
    SubMulAction ↥(Subgroup.normalizer (K : Set G) ⊓
      (Lie.coadjointRepresentation ℝ I G).stabilizer c) M where
  carrier := {y | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d ∩ μ ⁻¹' {c}
  smul_mem' g y hy := by
    obtain ⟨⟨hyK, hyd⟩, hyc⟩ := hy
    obtain ⟨hgN, hgc⟩ := Subgroup.mem_inf.1 g.property
    refine ⟨⟨?_, ?_⟩, h.apply_smul_eq_of_mem_stabilizer hgc hyc⟩
    · exact (stabilizer_smul_eq_iff_mem_normalizer hyK).2 hgN
    · -- `ContMDiffConstSMul` is not an instance from `ContMDiffSMul`, which depends on `I`.
      have := ContMDiffSMul.contMDiffConstSMul I (I' := I') (n := ∞) (G := G) (M := M)
      exact (smul_mem_fixedPointsOfFinrank_iff (n := ∞) (by simp) hgN).2 hyd

variable {K : Subgroup G} {d : ℕ} {c : Dual ℝ (GroupLieAlgebra I G)}

/-- A point lies in the orbit-type piece of the level `μ⁻¹(c)` exactly when its stabilizer is
`K`, it lies in the part `M^K_d` of the fixed set of `K`, and `μ` takes the value `c` there. -/
@[simp]
theorem mem_orbitTypeLevelSubMulAction {y : M} :
    y ∈ h.orbitTypeLevelSubMulAction K d c ↔
      stabilizer G y = K ∧ y ∈ fixedPointsOfFinrank I' K M d ∧ μ y = c :=
  and_assoc

/-- The underlying set of the orbit-type piece of the level `μ⁻¹(c)`. -/
@[simp]
theorem coe_orbitTypeLevelSubMulAction :
    (h.orbitTypeLevelSubMulAction K d c : Set M) =
      {y | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d ∩ μ ⁻¹' {c} :=
  (rfl)

/-- **`N_{G_c}(K) / K` acts freely on the orbit-type piece of a level.** The stabilizer in
`N_{G_c}(K)` of every point of the orbit-type piece of the level `μ⁻¹(c)` is `K`. -/
theorem stabilizer_orbitTypeLevelSubMulAction (y : h.orbitTypeLevelSubMulAction K d c) :
    stabilizer ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) y =
      K.subgroupOf (Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) := by
  rw [SubMulAction.stabilizer_eq_subgroupOf, ((h.mem_orbitTypeLevelSubMulAction).1 y.property).1]

/-- **Only `N_{G_c}(K)` carries the orbit-type piece of a level into itself.** If an element `g`
of `G` carries a point of the orbit-type piece of the level `μ⁻¹(c)` into the piece, then `g`
normalizes the common stabilizer `K` and fixes `c` under the coadjoint action. -/
theorem mem_normalizer_inf_stabilizer_of_smul_mem_orbitTypeLevelSubMulAction {g : G} {y : M}
    (hy : y ∈ h.orbitTypeLevelSubMulAction K d c)
    (hgy : g • y ∈ h.orbitTypeLevelSubMulAction K d c) :
    g ∈ Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c := by
  obtain ⟨hyK, -, hyc⟩ := h.mem_orbitTypeLevelSubMulAction.1 hy
  obtain ⟨hgyK, -, hgyc⟩ := h.mem_orbitTypeLevelSubMulAction.1 hgy
  exact Subgroup.mem_inf.2 ⟨(stabilizer_smul_eq_iff_mem_normalizer hyK).1 hgyK,
    h.mem_stabilizer_coadjointRepresentation_of_apply_eq hyc hgyc⟩

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
