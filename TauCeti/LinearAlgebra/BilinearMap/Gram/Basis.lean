/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.LinearAlgebra.Determinant.Dual

/-!
# Bases detected by a matrix of pairings of unit determinant

Let `B : M →ₗ[R] N →ₗ[R] R` be a pairing over a commutative ring `R`, and let `v : ι → M` and
`w : ι → N` be finite families with the same index type. If the matrix of pairings
`G i j = B (v i) (w j)` has unit determinant and `M` is free of rank `card ι`, then `v` is a basis
of `M`. No hypothesis on `N` is needed. Over `ℤ` this is stronger than linear independence: for
the standard symplectic form on `ℤ²` with basis `a, b`, the family `2a, b` is linearly independent
of the right size but spans a sublattice of index two, and its matrix of pairings against itself
has determinant `4`.

For the proof, let `b` be any basis of `M` indexed by `ι`. The determinant of `G` is `b.det v` times
the determinant of the functionals `B · (w j)` in the dual basis of `b`
(`Module.Basis.dualBasis_det_mul_det`), so `b.det v` is a unit, and Mathlib's criterion
`Module.Basis.is_basis_iff_det` makes `v` a basis.

This is the integrality test for a marking of an integral lattice by explicit classes: `2m`
classes `aᵢ, bᵢ` in the first homology of a closed oriented surface of genus `m` with
`⟨aᵢ, bⱼ⟩ = δᵢⱼ` and `⟨aᵢ, aⱼ⟩ = ⟨bᵢ, bⱼ⟩ = 0` form an integral basis, not merely a rational one.
With the `a`s first, their intersection matrix is `-Matrix.J`. A sublattice of index `d` spanned by
them would have intersection determinant divisible by `d²`.

If moreover a group `G` acts on `M` and permutes the family `v` freely, then the basis given here
makes `M` a free representation, by `Representation.freeEquivOfBasis`. For the surface above with an
action of a cyclic group of order `m` that translates the index of the classes `aᵢ, bᵢ`, the first
homology is therefore free of rank two over the integral group ring, with no inversion of `m`. Only
the classes need to be freely permuted: the action on the surface may have fixed points, as for the
deck group of an `m`-sheeted cyclic cover of a torus totally ramified over two points.

## Main results

* `LinearMap.isUnit_basis_det_of_isUnit_det`: a unit determinant of pairings makes `b.det v` a
  unit.
* `LinearMap.basisOfIsUnitDet`: the basis of a free module of rank `card ι` given by a family
  whose matrix of pairings against some family has unit determinant, with
  `LinearMap.coe_basisOfIsUnitDet`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 4.1 and Proposition 4.2, pp. 8–9, for the marking of the homology of a cyclic cover by
  freely permuted classes with unimodular intersection matrix.
-/

public section

open Matrix Module

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid N]
  [Module R N] [Fintype ι] [DecidableEq ι] {B : M →ₗ[R] N →ₗ[R] R}
  {v : ι → M} {w : ι → N} {G : Matrix ι ι R}

/-- **A matrix of pairings of unit determinant makes the basis determinant a unit.** If the
pairings `B (v i) (w j)` form a matrix `G` of unit determinant, then `b.det v` is a unit for every
basis `b` of `M` indexed by `ι`. -/
theorem isUnit_basis_det_of_isUnit_det (hG : ∀ i j, B (v i) (w j) = G i j) (hdet : IsUnit G.det)
    (b : Basis ι R M) : IsUnit (b.det v) := by
  have h : (Matrix.of fun i j ↦ B.flip (w i) (v j)) = Gᵀ := by
    ext i j
    exact hG j i
  rw [← det_transpose, ← h, ← b.dualBasis_det_mul_det (fun i ↦ B.flip (w i)) v] at hdet
  exact isUnit_of_mul_isUnit_right hdet

variable [Module.Free R M] [Module.Finite R M]

/-- **A family with a unit determinant of pairings is a basis.** If `M` is free of rank `card ι`
and the pairings `B (v i) (w j)` form a matrix of unit determinant, then `v` is a basis of `M`. -/
noncomputable def basisOfIsUnitDet (hG : ∀ i j, B (v i) (w j) = G i j) (hdet : IsUnit G.det)
    (hM : finrank R M = Fintype.card ι) : Basis ι R M :=
  have b : Basis ι R M := Classical.choice <| by
    -- Over the zero ring every family is a basis; otherwise `R` has the strong rank condition.
    cases subsingleton_or_nontrivial R
    · exact ⟨default⟩
    · exact ⟨(finBasisOfFinrankEq R M hM).reindex (Fintype.equivFin ι).symm⟩
  have h := (b.is_basis_iff_det (v := v)).mpr (isUnit_basis_det_of_isUnit_det hG hdet b)
  .mk h.1 h.2.ge

/-- The basis `LinearMap.basisOfIsUnitDet` is the family `v`. -/
@[simp]
theorem coe_basisOfIsUnitDet (hG : ∀ i j, B (v i) (w j) = G i j) (hdet : IsUnit G.det)
    (hM : finrank R M = Fintype.card ι) : ⇑(basisOfIsUnitDet hG hdet hM) = v := by
  rw [basisOfIsUnitDet, Basis.coe_mk]

end LinearMap
