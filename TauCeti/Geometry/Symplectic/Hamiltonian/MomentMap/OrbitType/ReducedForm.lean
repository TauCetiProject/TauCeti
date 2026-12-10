/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
public import TauCeti.Geometry.Symplectic.Manifold.Descent

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Level
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm

/-!
# The reduced symplectic form on an orbit-type stratum

Let a Lie group `G` act smoothly on a manifold `M` with a symplectic form `σ` and a moment map
`μ : M → 𝔤*`, and let `K` be a compact subgroup of `G` preserving `σ`. At a singular value `c`
the level `μ⁻¹(c)` is not a manifold, and neither is the singular reduced space `μ⁻¹(c) / G_c`.
Following Lerman–Sjamaar and Bates–Lerman, it is stratified by orbit types: the points of the
level with stabilizer `K` (and fixed tangent spaces of a given dimension) form a smooth piece
`μ⁻¹(c) ∩ M_K` with tangent spaces `ker dμ ∩ (T M)^K`
(`exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). The group `N_{G_c}(K) = N_G(K) ∩ G_c` acts on
that piece, and the stratum of type `K` of the reduced space is its quotient by `N_{G_c}(K) / K`.
This file proves that every such stratum carries a reduced symplectic form, and supplies the
action of `N_{G_c}(K)` on the piece.

**The reduced form.** As for the regular reduced space
(`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback`), the
descent is proved for **stratum data** supplied as maps:

* a manifold `N` with a smooth map `j : N → M` whose values all have stabilizer `K`, along which
  the cocycle of `μ` vanishes, and whose tangent images are `ker dμ ∩ (T M)^K`;
* a surjective smooth submersion `p : N → Q` whose vertical tangent vectors are exactly those sent
  by `dj` into `𝔤_c · x ∩ (T_x M)^K`, `x = j z`, `c = μ x`;
* an action of some `L` on `N` by smooth maps over `p`, transitive on the fibres of `p` and
  preserving `j^* σ`.

The null directions of `j^* σ` are the vectors sent into `𝔤_c · x ∩ (T_x M)^K`
(`ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`), so they are the vertical vectors of `p`, and `j^* σ`
descends to a unique symplectic form `ω_K` on `Q` with `p^* ω_K = j^* σ`
(`IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`). For a
coadjoint-equivariant moment map of an action by symplectomorphisms, the cocycle vanishes, `L`
may act through any map `φ : L → G` compatible with `j`, and the vertical directions are the
orbit directions `(𝔤_c ∩ 𝔤^K) · x` of the part of `𝔤_c` fixed by the adjoint action of `K`
(`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`).
These are the orbit directions at `x` of `N_{G_c}(K)`
(`IsEquivariantMomentMap.mem_ker_differential_inf_invariants_inf_orthogonal_iff`).

**The symmetry of the piece.** The orbit-type piece `{y | G_y = K} ∩ M^K_d ∩ μ⁻¹(c)` of the level
is preserved by `N_{G_c}(K)`: an element normalizing `K` conjugates the stabilizer `K` of `y` to
itself and preserves the parts `M^K_d` of the fixed set
(`TauCeti.smul_mem_fixedPointsOfFinrank_iff`), and an element of `G_c` preserves the level
(`IsEquivariantMomentMap.orbitTypeLevelSubMulAction`). In `N_{G_c}(K)` every point of the piece
has stabilizer exactly `K` (`IsEquivariantMomentMap.stabilizer_orbitTypeLevelSubMulAction`), so
`N_{G_c}(K) / K` acts freely on the piece: this is the free action whose quotient is the stratum.
For a `G`-invariant subset, the points with stabilizer `K` form the `N(K)`-space
`SubMulAction.stabilizerEq`; the level is only `G_c`-invariant, and the smooth structure of the
piece needs the condition `M^K_d` as well, so the piece here is an `N_{G_c}(K)`-space of its own.

Unless stated otherwise, the names above are in the namespace `TauCeti.SmoothTwoForm`.

## Main results

* `IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`: the
  reduced symplectic form on a stratum, for stratum data of a moment map.
* `IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`:
  the reduced symplectic form on a stratum of a group-level moment map.
* `IsEquivariantMomentMap.orbitTypeLevelSubMulAction`: the orbit-type piece of a level as an
  `N_{G_c}(K)`-space.
* `IsEquivariantMomentMap.stabilizer_orbitTypeLevelSubMulAction`: its stabilizers in
  `N_{G_c}(K)` are `K`.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Theorem 2.1.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Corollary 12 and Theorem 15.
-/

public section

noncomputable section

open Function Manifold MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {F H'' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'']
  {J : ModelWithCorners ℝ F H''} [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold J ∞ N]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold JQ ∞ Q]
  {j : N → M} {p : N → Q}

/-! ### The reduced form on a stratum -/

namespace SmoothTwoForm.IsMomentMap

/-- **The reduced symplectic form on an orbit-type stratum.** Let `σ` be a symplectic form on `M`
with a moment map `μ` of the action of `G`, and let `K` be a compact subgroup of `G` preserving
`σ`. Let `j : N → M` be a smooth map whose values have stabilizer `K`, along which the cocycle of
`μ` vanishes, and whose tangent images are `ker dμ ∩ (T M)^K`, such as the inclusion of an
orbit-type piece of a level. Let `p : N → Q` be a surjective smooth submersion out of a
boundaryless manifold whose vertical tangent vectors at `z` are exactly those sent by `dj` into
`𝔤_c · x ∩ (T_x M)^K`, where `x = j z` and `c = μ x`. If `L` acts on `N` by smooth maps over `p`,
transitively on the fibres of `p` and preserving `j^* σ`, then there is a unique symplectic form
`ω_K` on `Q` with `p^* ω_K = j^* σ`. -/
theorem existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
    [J.Boundaryless] {L : Type*} [SMul L N]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    (hj : ContMDiff J I' ∞ j) (hK : ∀ z, stabilizer G (j z) = K)
    (hc : ∀ z, σ.momentCocycle (InfinitesimalAction.fundamental I G I' M) μ (j z) = 0)
    (hrange : ∀ z, LinearMap.range (mfderiv J I' j z).toLinearMap =
      LinearMap.ker (h.differential (j z)) ⊓ fixedTangentSubspace I' K (j z))
    (hp : IsSubmersion J JQ ∞ p) (hsurj : Surjective p)
    (hker : ∀ z, (mfderiv J JQ p z).ker =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) (μ (j z))).toSubmodule.map
          ((InfinitesimalAction.fundamental I G I' M).eval (j z)) ⊓
        fixedTangentSubspace I' K (j z)).comap (mfderiv J I' j z).toLinearMap)
    (hL : ∀ l : L, ContMDiff J J ∞ fun z : N ↦ l • z) (hpL : ∀ (l : L) z, p (l • z) = p z)
    (hfib : ∀ z z', p z = p z' → ∃ l : L, l • z = z')
    (hinv : ∀ l : L, SmoothForm.mpullback (fun z : N ↦ l • z) (hL l)
      (SmoothForm.mpullback j hj σ) = SmoothForm.mpullback j hj σ) :
    ∃! η : SmoothTwoForm JQ Q,
      η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = SmoothForm.mpullback j hj σ := by
  -- The vertical vectors of `p` are sent into orbit directions, and the tangent images of `j` lie
  -- in `ker dμ`, so `j^* σ` is basic; its null directions are the vertical vectors of `p`.
  refine existsUnique_isSymplectic_mpullback_eq hp hsurj (hσ.isClosed.mpullback j hj)
    (h.isBasic_mpullback hj (fun z ↦ (hrange z).trans_le inf_le_left)
      (hp.contMDiff.mdifferentiable (by simp))
      (fun z ↦ (hker z).trans_le (Submodule.comap_mono (inf_le_left.trans
        (LinearMap.map_le_range.trans_eq (InfinitesimalAction.orbitTangent_eq_range _ _).symm))))
      hL hpL hfib hinv) fun z ↦ ?_
  rw [h.ker_bilinFormAt_mpullback_of_range_eq_inf_fixedTangentSubspace hσ.isNondegenerate hKc hσK
    hj (hK z) (hc z) (hrange z), hker z]

end SmoothTwoForm.IsMomentMap

namespace SmoothTwoForm.IsEquivariantMomentMap

/-- **The reduced symplectic form on an orbit-type stratum of a group-level moment map.** Let `G`
act on `M` by symplectomorphisms of `σ`, with coadjoint-equivariant moment map `μ`, and let `K` be
a compact subgroup of `G`. Let `j : N → M` be a smooth map whose values have stabilizer `K` and
whose tangent images are `ker dμ ∩ (T M)^K`, and let `p : N → Q` be a surjective smooth submersion
out of a boundaryless manifold whose vertical tangent vectors at `z` are exactly those sent by `dj`
into the orbit directions `(𝔤_c ∩ 𝔤^K) · x` of the part of `𝔤_c` fixed by the adjoint action of
`K`, where `x = j z` and `c = μ x`. Let `L` act on `N` by smooth maps over `p`, transitively on the
fibres of `p`, through a map `φ : L → G` with `j (l • z) = φ l • j z`; for the orbit-type piece of
a level, take `L = N_{G_c}(K)` and `φ` the inclusion. Then there is a unique symplectic form `ω_K`
on `Q` with `p^* ω_K = j^* σ`. -/
theorem existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
    [J.Boundaryless] {L : Type*} [SMul L N]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hj : ContMDiff J I' ∞ j) (hK : ∀ z, stabilizer G (j z) = K)
    (hrange : ∀ z, LinearMap.range (mfderiv J I' j z).toLinearMap =
      LinearMap.ker (h.differential (j z)) ⊓ fixedTangentSubspace I' K (j z))
    (hp : IsSubmersion J JQ ∞ p) (hsurj : Surjective p)
    (hker : ∀ z, (mfderiv J JQ p z).ker =
      (((lieAnnihilator ℝ (GroupLieAlgebra I G) (μ (j z))).toSubmodule ⊓
          Representation.invariants ((Lie.adjointRepresentation ℝ I G).comp K.subtype)).map
        ((InfinitesimalAction.fundamental I G I' M).eval (j z))).comap
        (mfderiv J I' j z).toLinearMap)
    (hL : ∀ l : L, ContMDiff J J ∞ fun z : N ↦ l • z) (hpL : ∀ (l : L) z, p (l • z) = p z)
    (hfib : ∀ z z', p z = p z' → ∃ l : L, l • z = z') (φ : L → G)
    (hφ : ∀ (l : L) z, j (l • z) = φ l • j z) :
    ∃! η : SmoothTwoForm JQ Q,
      η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = SmoothForm.mpullback j hj σ := by
  refine
    h.toIsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
      hσ hKc (fun k _ ↦ hG k) hj hK (fun z ↦ h.momentCocycle_eq_zero (j z)) hrange hp hsurj
    (fun z ↦ ?_) hL hpL hfib fun l ↦ ?_
  · -- `K` fixes `j z` and the value `μ (j z)`, so the orbit directions of `𝔤_c` fixed by `K` are
    -- those of the part of `𝔤_c` fixed by the adjoint action of `K`.
    have hKν : K ≤ (Lie.coadjointRepresentation ℝ I G).stabilizer (μ (j z)) :=
      hK z ▸ h.stabilizer_le_stabilizer_coadjointRepresentation (j z)
    rw [hker z, ← Lie.toSubmodule_lieAnnihilatorSubrepresentation (μ (j z)) hKν,
      map_eval_inf_fixedTangentSubspace_eq hKc
        (fun k ↦ mem_stabilizer_iff.1 (hK z ▸ k.property : (k : G) ∈ stabilizer G (j z)))]
  · -- `j ∘ (l • ·) = (φ l • ·) ∘ j`, and `φ l` preserves `σ`.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq (hL l) hj hj
      (ContMDiffSMul.contMDiff_const_smul (I := I) (φ l)) (funext (hφ l)), hG]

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

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
