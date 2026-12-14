/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice

import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Symplectic.LinearReduction.OrbitType
import TauCeti.Geometry.Symplectic.Manifold.Invariants

/-!
# The symplectic form on orbit-type pieces of a moment level

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ`, with moment
map `μ : M → 𝔤*`, and let `x ∈ M` be a point whose stabilizer `H = G_x` is compact and preserves
`σ`, and at which the cocycle of `μ` vanishes. Write `c = μ(x)`, `W = 𝔤 · x` for the tangent space
of the orbit, and `(T_x M)^H` for the tangent vectors fixed by the tangent representation
`h ↦ dh_x` of `H`. The level `μ⁻¹(c)` is in general singular at `x`; it is stratified by orbit
type, and in the local normal form of the action near the orbit of `x` its pieces have the tangent
spaces

* `S = ker dμ_x ∩ (𝔤 · x + (T_x M)^H)`, for the points of the level whose stabilizer is conjugate
  to `H`;
* `S_H = ker dμ_x ∩ (T_x M)^H`, for the points of the level whose stabilizer is `H` itself.

This file computes the null directions of `σ_x` on these subspaces. On both pieces they are the
orbit directions of the coadjoint stabilizer `𝔤_c`, exactly as on a regular level
(`SmoothTwoForm.IsMomentMap.ker_differential_inf_orthogonal`):

* `S ∩ S^σ = 𝔤_c · x`
  (`SmoothTwoForm.IsMomentMap.ker_differential_inf_orbitTangent_sup_invariants_inf_orthogonal`);
* `S_H ∩ S_H^σ = 𝔤_c · x ∩ (T_x M)^H`
  (`SmoothTwoForm.IsMomentMap.ker_differential_inf_invariants_inf_orthogonal`).

Moreover `S = 𝔤_c · x + S_H`
(`SmoothTwoForm.IsMomentMap.ker_differential_inf_orbitTangent_sup_invariants_eq`), and the
reduced space `S ⧸ (S ∩ S^σ)`, the tangent space of the reduced orbit-type piece, has the dimension
of the part of the symplectic slice `W^σ ⧸ (W ∩ W^σ)` fixed by `H`
(`SmoothTwoForm.IsMomentMap.finrank_reducedSpace_ker_differential_inf_orbitTangent_sup_invariants`).

The proofs read `ker dμ_x = W^σ` and `W ∩ ker dμ_x = 𝔤_c · x` off the moment map and apply the
linear algebra of `TauCeti.Geometry.Symplectic.LinearReduction.OrbitType` to the tangent
representation of `H`, which is semisimple because `H` is compact, and which preserves both `σ_x`
and `W`.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Proposition 11 and Corollary 12.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134
  (1991), 375–422, Section 2.
-/

public section

open MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {x : M}

namespace SmoothTwoForm.IsMomentMap

variable (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
  (hσ : σ.IsNondegenerate)
  (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (hx : IsCompact (stabilizer G x : Set G))
  (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
include h hσ hσG hx

omit h in
/-- The tangent representation of a compact stabilizer preserving `σ` is a semisimple
representation by linear symplectic maps of `σ_x` preserving the orbit tangent space. -/
private theorem tangentRepresentation_props :
    (tangentRepresentation hd).toRepresentation.IsSemisimpleRepresentation ∧
      (∀ g u v, hσ.symplecticFormAt x (tangentRepresentation hd g u)
        (tangentRepresentation hd g v) = hσ.symplecticFormAt x u v) ∧
      ∀ g, ∀ w ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x,
        tangentRepresentation hd g w ∈
          (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  exact ⟨isSemisimpleRepresentation_tangentRepresentation_of_isCompact_stabilizer I hx hd,
    hσ.symplecticFormAt_tangentRepresentation hσG hd,
    fun g _ hw ↦ tangentRepresentation_mem_orbitTangent_fundamental hd g hw⟩

variable (hc : σ.momentCocycle (InfinitesimalAction.fundamental I G I' M) μ x = 0)
include hc

/-- **The tangent space of an orbit-type piece of a level splits.** At a point `x` with compact
stabilizer `H` preserving a nondegenerate `σ`, where the cocycle of `μ` vanishes,
`ker dμ_x ∩ (𝔤 · x + (T_x M)^H) = 𝔤_{μ(x)} · x + ker dμ_x ∩ (T_x M)^H`. -/
theorem ker_differential_inf_orbitTangent_sup_invariants_eq :
    LinearMap.ker (h.differential x) ⊓ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x ⊔
        (tangentRepresentation hd).toRepresentation.invariants) =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ x)).toSubmodule.map
          ((InfinitesimalAction.fundamental I G I' M).eval x) ⊔
        LinearMap.ker (h.differential x) ⊓
          (tangentRepresentation hd).toRepresentation.invariants := by
  -- `_inst` is the semisimplicity instance needed by the `SymplecticForm` lemmas below.
  obtain ⟨_inst, hπ, hW⟩ := tangentRepresentation_props (I := I) hσ hσG hx hd
  rw [← h.orbitTangent_inf_ker_differential hc, ← h.symplecticFormAt_orthogonal_orbitTangent hσ]
  exact SymplecticForm.orthogonal_inf_sup_invariants_eq hπ hW

/-- **The null directions of the form on an orbit-type piece of a level.** At a point `x` with
compact stabilizer `H` preserving a nondegenerate `σ`, where the cocycle of `μ` vanishes, the
kernel of `σ_x` on `S = ker dμ_x ∩ (𝔤 · x + (T_x M)^H)` is `𝔤_{μ(x)} · x`, as on a regular
level. -/
theorem ker_differential_inf_orbitTangent_sup_invariants_inf_orthogonal :
    LinearMap.ker (h.differential x) ⊓ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x ⊔
        (tangentRepresentation hd).toRepresentation.invariants) ⊓
      (hσ.symplecticFormAt x).orthogonal (LinearMap.ker (h.differential x) ⊓
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent x ⊔
          (tangentRepresentation hd).toRepresentation.invariants)) =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ x)).toSubmodule.map
        ((InfinitesimalAction.fundamental I G I' M).eval x) := by
  -- `_inst` is the semisimplicity instance needed by the `SymplecticForm` lemmas below.
  obtain ⟨_inst, hπ, hW⟩ := tangentRepresentation_props (I := I) hσ hσG hx hd
  rw [← h.orbitTangent_inf_ker_differential hc, ← h.symplecticFormAt_orthogonal_orbitTangent hσ]
  exact SymplecticForm.orthogonal_inf_sup_invariants_inf_orthogonal hπ hW

/-- **The null directions of the form on the fixed orbit-type piece of a level.** At a point `x`
with compact stabilizer `H` preserving a nondegenerate `σ`, where the cocycle of `μ` vanishes, the
kernel of `σ_x` on `S_H = ker dμ_x ∩ (T_x M)^H` is `𝔤_{μ(x)} · x ∩ (T_x M)^H`. -/
theorem ker_differential_inf_invariants_inf_orthogonal :
    LinearMap.ker (h.differential x) ⊓ (tangentRepresentation hd).toRepresentation.invariants ⊓
      (hσ.symplecticFormAt x).orthogonal (LinearMap.ker (h.differential x) ⊓
        (tangentRepresentation hd).toRepresentation.invariants) =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ x)).toSubmodule.map
          ((InfinitesimalAction.fundamental I G I' M).eval x) ⊓
        (tangentRepresentation hd).toRepresentation.invariants := by
  -- `_inst` is the semisimplicity instance needed by the `SymplecticForm` lemmas below.
  obtain ⟨_inst, hπ, hW⟩ := tangentRepresentation_props (I := I) hσ hσG hx hd
  rw [← h.orbitTangent_inf_ker_differential hc, ← h.symplecticFormAt_orthogonal_orbitTangent hσ]
  exact SymplecticForm.orthogonal_inf_invariants_inf_orthogonal hπ hW

omit hc in
/-- **The dimension of a reduced orbit-type piece.** At a point `x` with compact stabilizer `H`
preserving a nondegenerate `σ`, the reduced space of `S = ker dμ_x ∩ (𝔤 · x + (T_x M)^H)` has the
dimension of the subspace of the symplectic slice fixed by `H`. -/
theorem finrank_reducedSpace_ker_differential_inf_orbitTangent_sup_invariants :
    finrank ℝ ((hσ.symplecticFormAt x).ReducedSpace (LinearMap.ker (h.differential x) ⊓
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent x ⊔
          (tangentRepresentation hd).toRepresentation.invariants))) =
      finrank ℝ (Representation.invariants
        (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
          (hσ.symplecticSliceRepresentation hσG) :
            Representation ℝ (stabilizer G x)
              (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x))) := by
  -- `_inst` is the semisimplicity instance needed by the `SymplecticForm` lemmas below.
  obtain ⟨_inst, hπ, hW⟩ := tangentRepresentation_props (I := I) hσ hσG hx hd
  rw [← h.symplecticFormAt_orthogonal_orbitTangent hσ]
  refine SymplecticForm.finrank_reducedSpace_orthogonal_inf_sup_invariants
    (π := (tangentRepresentation hd).toRepresentation) hπ hW fun g u u' hu ↦ ?_
  simp only [MonoidHom.comp_apply, LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply,
    LinearEquiv.coe_toLinearMap, IsNondegenerate.symplecticSliceRepresentation_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hu.symm)

end SmoothTwoForm.IsMomentMap

end TauCeti
