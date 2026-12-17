/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.InvariantForm

/-!
# Morse indices of heights on coadjoint orbits at torus points

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`, let `O = G ⧸ G_ν` be the
coadjoint orbit of `ν ∈ 𝔤*` with orbit map `μ : O → 𝔤*`, and let `f_X = ⟨μ, X⟩` be the height of
`X ∈ 𝔤`. For an invariant bilinear form `B` on `𝔤` and `μ x = B q`, the Morse index of `f_X` at a
critical point `x` is the negative index of the height Hessian
`h_(q,X)(A, C) = -B(⁅A, q⁆, ⁅C, X⁆)` (`LinearMap.BilinForm.heightHessian`) and, for a
possibly degenerate `B`, `x` is nondegenerate exactly when the kernel of `h_(q,X)` is the
infinitesimal stabilizer of `B q`
(`TauCeti.Geometry.Symplectic.Coadjoint.Height.InvariantForm`). This file evaluates these
statements in a root-plane decomposition.

Now let `𝔤` carry a root-plane decomposition `𝔤 = t + Σ E_i` (`TauCeti.IsRootPlaneDecomposition`),
as the Lie algebra of a compact group does for the Lie algebra `t` of a maximal torus, and let
`q, X ∈ t`. The height Hessian is diagonal in the planes, so on the orbit manifold, in the
namespace `TauCeti.IsRootPlaneDecomposition`:

* the Morse index of `f_X` at `x` is `Σ dim E_i` over the planes with `α_i(q) α_i(X) > 0`
  (`manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_sum`), that is
  **`index_x(f_X) = 2 #{i | α_i(q) α_i(X) > 0}`** for planes of dimension two
  (`manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_two_mul_card`);
* `x` is a nondegenerate critical point exactly when `α_i(X) ≠ 0` for every nonzero plane
  with `α_i(q) ≠ 0`
  (`isManifoldNondegenerateCriticalPoint_orbitMap_coadjointRepresentation_apply_iff`);
* for planes of dimension two and a separating `B`, the orbit through `B q` has dimension
  `2 #{i | α_i(q) ≠ 0}`
  (`finrank_quotientModelSpace_stabilizer_coadjointRepresentation_eq_two_mul_card`).

For a **regular** `X ∈ t`, meaning `α_i(X) ≠ 0` whenever `E_i ≠ ⊥`, the critical points of
`f_X` are exactly the points whose covectors vanish on the sum of the planes
(`criticalPoints_eq_preimage_dualAnnihilator`). Such a covector has no nonzero infinitesimal
orbit direction fixed by `X`, so `f_X` is Morse on every coadjoint orbit, with no invariance or
separation assumption on `B` (`isMorse_orbitMap_coadjointRepresentation_apply`).

For invariant `B`, a point with covector `B q` is critical exactly when `q ∈ t`
(`mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff_mem`). When `B` is also
separating, every covector has this form
(`criticalPoints_eq_preimage_orbitMap_coadjointRepresentation`). This gives the index
formula behind Bott's computation of the homology of flag manifolds and, more generally, of the
coadjoint orbits of compact Lie groups.

## Main results

* `manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_two_mul_card`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`: the Morse index at a torus point counts the root planes
  with `α_i(q) α_i(X) > 0`.
* `criticalPoints_eq_preimage_dualAnnihilator`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`: the critical covectors of a regular height vanish on
  the root planes.
* `isMorse_orbitMap_coadjointRepresentation_apply`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`: the height of a regular element of `t` is a Morse function
  on every coadjoint orbit.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, *Torus Actions on Symplectic Manifolds*, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits and their height functions).
* J. J. Duistermaat, J. A. C. Kolk and V. S. Varadarajan, *Functions, flows and oscillatory
  integrals on flag manifolds and conjugacy classes in real semisimple Lie groups*, Compositio
  Math. 49 (1983), 309–398.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie QuadraticMap
open scoped Manifold ContDiff Finset

/-! ### Heights at torus points -/

namespace TauCeti.IsRootPlaneDecomposition

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν}
  {ι : Type*} {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)} {X : t}

/-- **The Morse index of a height at a torus point.** In a root-plane decomposition of `𝔤` for an
invariant form `B`, if `μ x = B q` with `q ∈ t`, then for `X ∈ t` the Morse index of the height
`f_X` at `x` is the sum of the dimensions of the root planes with `α_i(q) α_i(X) > 0`. -/
theorem manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_sum [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    {q : t} (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x =
      ∑ i with 0 < α i q * α i X, finrank ℝ (F i) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [Module.Dual.manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_sigNeg hB hq
      (hD.lie_eq_zero X.property q.property),
    hD.sigNeg_toQuadraticMap_heightHessian]

/-- **The Morse index of a height at a torus point, for planes of dimension two.** In a root-plane
decomposition of `𝔤` for an invariant form `B` whose planes have dimension two, as for the Lie
algebra of a compact group, if `μ x = B q` with `q ∈ t`, then for `X ∈ t` the Morse index of the
height `f_X` at `x` is `2 #{i | α_i(q) α_i(X) > 0}`. -/
theorem manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_two_mul_card [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    (hF : ∀ i, finrank ℝ (F i) = 2) {q : t}
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x =
      2 * #{i | 0 < α i q * α i X} := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [Dual.manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_sigNeg hB hq
      (hD.lie_eq_zero X.property q.property),
    hD.sigNeg_toQuadraticMap_heightHessian_eq_two_mul_card hF]

/-- **The dimension of a coadjoint orbit through a torus point.** In a root-plane decomposition of
`𝔤` with planes of dimension two, for a separating invariant form `B` and `q ∈ t`, the coadjoint
orbit of `B q` has dimension `2 #{i | α_i(q) ≠ 0}`: the planes with `α_i(q) = 0` lie in the
infinitesimal stabilizer. -/
theorem finrank_quotientModelSpace_stabilizer_coadjointRepresentation_eq_two_mul_card [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2) (q : t) :
    finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (B q))) =
      2 * #{i | α i q ≠ 0} := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [Dual.finrank_quotientModelSpace_eq_finrank_quotient_lieAnnihilator,
    hD.finrank_quotient_lieAnnihilator hB hsep q, Finset.sum_congr rfl fun i _ ↦ hF i,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Nondegenerate critical points of a height at a torus point.** In a root-plane decomposition
of `𝔤` for an invariant form `B`, if `μ x = B q` with `q ∈ t`, then for `X ∈ t` the point
`x` is a nondegenerate critical point of the height `f_X` exactly when `α_i(X) ≠ 0` for every
nonzero plane with `α_i(q) ≠ 0`. -/
theorem isManifoldNondegenerateCriticalPoint_orbitMap_coadjointRepresentation_apply_iff
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    {q : t} (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) :
    IsManifoldNondegenerateCriticalPoint
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x ↔
      ∀ i, F i ≠ ⊥ → α i q ≠ 0 → α i X ≠ 0 := by
  have hker : (lieAnnihilator ℝ (GroupLieAlgebra I G) (B q)).toSubmodule =
      LinearMap.ker (LieAlgebra.ad ℝ (GroupLieAlgebra I G) q) := by
    ext ξ
    rw [LieSubalgebra.mem_toSubmodule, hB.mem_lieAnnihilator_iff, hD.apply_lie_eq_zero_iff,
      LinearMap.mem_ker, LieAlgebra.ad_apply, ← lie_skew, neg_eq_zero]
  rw [Dual.isManifoldNondegenerateCriticalPoint_orbitMap_coadjointRepresentation_apply_iff_ker
      hB hq (by rw [hB.lie_apply_eq, hD.lie_eq_zero X.property q.property, map_zero]),
    hker, hD.ker_heightHessian_eq_ker_ad_iff]

/-- **The common critical set of regular heights.** A point of the orbit is critical precisely
when its covector vanishes on all root planes. -/
theorem criticalPoints_eq_preimage_dualAnnihilator
    (hD : IsRootPlaneDecomposition B t α F J) (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) =
      (coadjointRepresentation ℝ I G).orbitMap ν ⁻¹' (⨆ i, F i).dualAnnihilator := by
  ext x
  rw [Set.mem_preimage, SetLike.mem_coe,
    ν.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff,
    hD.lie_eq_zero_iff_mem_dualAnnihilator_iSup hX]

/-- **The critical points of a regular height.** Let `B` be invariant, possibly degenerate, and
let `α_i(X) ≠ 0` for every nonzero plane. If `μ x = B q`, then `x` is a critical point of the
height `f_X` exactly when `q ∈ t`. -/
theorem mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff_mem
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) {q : GroupLieAlgebra I G}
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) :
    x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) ↔
      q ∈ t := by
  rw [ν.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff, hq, hB.lie_apply_eq,
    ← lie_skew, map_neg, neg_eq_zero, hD.apply_lie_eq_zero_iff, ← lie_skew, neg_eq_zero]
  exact ⟨hD.mem_of_lie_eq_zero hX, hD.lie_eq_zero X.property⟩

/-- **The critical set of a regular height.** In a root-plane decomposition of `𝔤` for a
separating invariant form `B`, let `α_i(X) ≠ 0` for every nonzero plane. Then the
critical points of the height `f_X` on the coadjoint orbit of `ν` are the points `x` with
`μ x ∈ B t`. In particular the critical set is the same for every regular `X`. -/
theorem criticalPoints_eq_preimage_orbitMap_coadjointRepresentation
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    (hsep : B.SeparatingLeft) (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) =
      (coadjointRepresentation ℝ I G).orbitMap ν ⁻¹' (B '' (t : Set (GroupLieAlgebra I G))) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  ext x
  let q := (B.toDual (.ofSeparatingLeft hsep)).symm
    ((coadjointRepresentation ℝ I G).orbitMap ν x)
  have hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q := by
    ext η
    simp [q]
  rw [hD.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff_mem hB hX hq,
    Set.mem_preimage, hq, hsep.injective.mem_set_image, SetLike.mem_coe]

/-- **Nondegeneracy at a critical point of a regular height.** In a root-plane decomposition of
`𝔤`, let `α_i(X) ≠ 0` for every nonzero plane. Then every critical point of the height `f_X`
on every coadjoint orbit is nondegenerate. -/
theorem isManifoldNondegenerateCriticalPoint_orbitMap_coadjointRepresentation_apply
    (hD : IsRootPlaneDecomposition B t α F J) (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0)
    (hx : x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)) :
    IsManifoldNondegenerateCriticalPoint
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x := by
  rw [ν.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff] at hx
  refine (Dual.isManifoldNondegenerateCriticalPoint_orbitMap_coadjointRepresentation_apply_iff
    hx).mpr fun ξ hξ ↦ (hD.lie_lie_dual_eq_zero_iff hX hx ξ).mp ?_
  ext η
  rw [Dual.lie_apply, Dual.lie_apply, ← lie_skew ξ, map_neg, hξ]
  simp

/-- **The height of a regular element of `t` is a Morse function.** In a root-plane decomposition of
`𝔤`, if no root of a nonzero plane vanishes at `X ∈ t`, the height `f_X` is a Morse function
on every coadjoint orbit. -/
theorem isMorse_orbitMap_coadjointRepresentation_apply
    (hD : IsRootPlaneDecomposition B t α F J) (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X :=
  isMorseOn_univ.1 <| isMorseOn_iff_criticalPoints.2
    ⟨(ν.isEquivariantMomentMap_coadjointOrbitForm.contMDiff X).contMDiffOn, fun _ _ hx ↦
      hD.isManifoldNondegenerateCriticalPoint_orbitMap_coadjointRepresentation_apply hX hx⟩

end TauCeti.IsRootPlaneDecomposition
