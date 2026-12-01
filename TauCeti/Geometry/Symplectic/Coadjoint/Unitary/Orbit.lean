/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit
public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary

/-!
# The coadjoint orbits of the Lie group `U(n)`

A coadjoint orbit of a Lie group `G` is the homogeneous manifold `G ⧸ G_ν` of
`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit`, modelled on a space of dimension
`dim 𝔤 - dim 𝔤_ν`. For the unitary group `U(n) = unitary (Matrix ι ι ℂ)`, with its native
Lie-group structure, this file computes these orbits in the matrix model `𝔲(n)` of
`TauCeti.Algebra.Lie.Unitary` and `TauCeti.Geometry.Symplectic.Coadjoint.Unitary`, through the
identification `TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of `U(n)` with `𝔲(n)`.

Every functional on the Lie algebra of `U(n)` is `ν ∘ e` for a functional `ν` on `𝔲(n)`, where `e`
is that identification, and the coadjoint action of the Lie group is the matrix coadjoint
representation (`TauCeti.coadjointRepresentation_comp_unitaryLieAlgebraEquiv`). Hence:

* the coadjoint stabilizer of `⟨H, ·⟩ ∘ e`, for the trace pairing `⟨H, X⟩ = -i tr(H X)` with a
  Hermitian matrix `H`, is the commutant of `H` in `U(n)`
  (`TauCeti.mem_stabilizer_coadjointRepresentation_unitaryTracePairing_comp_iff`);
* the orbit manifold `U(n) ⧸ U(n)_(ν ∘ e)` has the dimension of the tangent model
  `𝔲(n) ⧸ 𝔲(n)_ν` of the matrix model
  (`TauCeti.finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv`).

For the diagonal covector `⟨diag(s), ·⟩` (`TauCeti.unitaryTorusDualInclusion`) the orbit manifold
therefore has dimension the number of ordered pairs `(j, k)` with `s_j ≠ s_k`
(`TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp`). Through a
rank-one diagonal covector, the orbit of a rank-one projector, it has dimension `2 (n - 1)`, that
of `ℂP^(n-1)`, and through a covector with pairwise distinct entries it has dimension `n (n - 1)`:
for `U(3)`, the orbits through `diag(1, 0, 0)` and `diag(1, 0, -1)` are four- and
six-dimensional.

## Main results

* `TauCeti.mem_stabilizer_coadjointRepresentation_unitaryTracePairing_comp_iff`: the coadjoint
  stabilizer of `⟨H, ·⟩` in the Lie group `U(n)` is the commutant of `H`.
* `TauCeti.finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv`: the orbit manifold
  of the Lie group has the dimension of the matrix tangent model.
* `TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp`,
  `TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_single_comp`,
  `TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp_of_injective`:
  the dimensions of the orbits through diagonal covectors, rank-one covectors and regular
  covectors.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Chapter 1 (coadjoint orbits of `U(n)`).
-/

public section

noncomputable section

open Manifold Module
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The coadjoint stabilizers of the Lie group `U(n)` are commutants.** Reading the trace pairing
`⟨H, X⟩ = -i tr(H X)` with a Hermitian matrix `H` on the Lie algebra of `U(n)` through
`TauCeti.unitaryLieAlgebraEquiv`, a unitary matrix `U` fixes it under the coadjoint action of the
Lie group `U(n)` exactly when `U` commutes with `H`. -/
theorem mem_stabilizer_coadjointRepresentation_unitaryTracePairing_comp_iff
    {U : unitary (Matrix ι ι ℂ)} {H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)} :
    U ∈ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        (unitaryTracePairing ι H ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) ↔
      (U : Matrix ι ι ℂ) * H = H * U := by
  rw [Representation.mem_stabilizer, coadjointRepresentation_comp_unitaryLieAlgebraEquiv,
    LinearMap.cancel_right (unitaryLieAlgebraEquiv ι).toLinearEquiv.surjective,
    ← Representation.mem_stabilizer]
  exact mem_stabilizer_unitaryCoadjointRepresentation_unitaryTracePairing_iff

/-- **The coadjoint orbits of `U(n)` have the dimension of the matrix tangent model.** For a
functional `ν` on `𝔲(n)`, the orbit manifold `U(n) ⧸ U(n)_(ν ∘ e)` of the Lie group `U(n)`, where
`e` is the identification `TauCeti.unitaryLieAlgebraEquiv` of its Lie algebra with `𝔲(n)`, is
modelled on a space of the dimension of `𝔲(n) ⧸ 𝔲(n)_ν`. -/
theorem finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv
    (ν : Dual ℝ (unitaryLieAlgebra ι)) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (ν ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      finrank ℝ (unitaryLieAlgebra ι ⧸
        (lieAnnihilator ℝ (unitaryLieAlgebra ι) ν).toSubmodule) := by
  set e := unitaryLieAlgebraEquiv ι
  -- The infinitesimal stabilizer of `ν ∘ e` is the preimage of that of `ν`, so `e` carries the
  -- tangent model of the orbit onto `𝔲(n) ⧸ 𝔲(n)_ν`.
  have ha : lieAnnihilator ℝ _ (ν ∘ₗ e.toLinearEquiv.toLinearMap) =
      (lieAnnihilator ℝ (unitaryLieAlgebra ι) ν).comap e.toLieHom :=
    Module.Dual.lieAnnihilator_eq_comap e.surjective rfl
  have hmap : (lieAnnihilator ℝ _ (ν ∘ₗ e.toLinearEquiv.toLinearMap)).toSubmodule.map
      (e.toLinearEquiv : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))
        →ₗ[ℝ] unitaryLieAlgebra ι) =
        (lieAnnihilator ℝ (unitaryLieAlgebra ι) ν).toSubmodule := by
    ext X
    rw [Submodule.mem_map_equiv, LieSubalgebra.mem_toSubmodule, ha, LieSubalgebra.mem_comap,
      LieEquiv.coe_toLieHom, ← LieEquiv.coe_toLinearEquiv, LinearEquiv.apply_symm_apply,
      LieSubalgebra.mem_toSubmodule]
  rw [Module.Dual.finrank_quotientModelSpace_eq_finrank_quotient_lieAnnihilator
    (ν ∘ₗ e.toLinearEquiv.toLinearMap)]
  exact (Submodule.Quotient.equiv _ _ e.toLinearEquiv hmap).finrank_eq

variable (s : ι → ℝ)

/-- **The dimension of a coadjoint orbit of the Lie group `U(n)`.** The orbit manifold of `U(n)`
through the diagonal covector `⟨diag(s), ·⟩`, read on the Lie algebra of `U(n)` through
`TauCeti.unitaryLieAlgebraEquiv`, has dimension the number of ordered pairs `(j, k)` with
`s_j ≠ s_k`. If the distinct values of `s` have multiplicities `m₁, …, m_r`, this is
`n² - ∑ mᵢ²`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι s ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      Fintype.card {p : ι × ι // s p.1 ≠ s p.2} := by
  rw [finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion]

/-- **The orbit of a rank-one projector is `2 (n - 1)`-dimensional.** For `a ≠ 0`, the orbit
manifold of the Lie group `U(n)` through `⟨diag(0, …, a, …, 0), ·⟩` has dimension `2 (n - 1)`, the
dimension of `ℂP^(n-1)`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_single_comp (i : ι)
    {a : ℝ} (ha : a ≠ 0) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι (Pi.single i a) ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      2 * (Fintype.card ι - 1) := by
  rw [finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_single i ha]

/-- **The regular coadjoint orbits of the Lie group `U(n)` have dimension `n (n - 1)`.** For
pairwise distinct `s₁, …, sₙ`, the orbit manifold of `U(n)` through `⟨diag(s), ·⟩` has dimension
`n (n - 1)`, twice the number of positive roots; for `U(3)` and `s = (1, 0, -1)` this is `6`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp_of_injective
    (hs : Function.Injective s) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι s ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      Fintype.card ι * (Fintype.card ι - 1) := by
  rw [finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_of_injective s hs]

end TauCeti
