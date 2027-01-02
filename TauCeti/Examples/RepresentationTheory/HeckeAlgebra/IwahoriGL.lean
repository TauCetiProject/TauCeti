/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Index
public import TauCeti.RepresentationTheory.HeckeAlgebra.TitsSystem.Presentation

/-!
# Example: the Iwahori–Hecke algebra of the matrices with determinant of order zero

Let `K` be a field with a surjective valuation `v : K → ℤᵐ⁰` and finite residue field, of order `q`.
Let `I` be the Iwahori subgroup of `GL_(n+1)(K)`, and let `G₁` be the group of the matrices whose
determinant has order zero. The pair `(I, N)`, with `N` the monomial matrices in `G₁`, is the affine
Tits system `Valuation.glAffineTitsSystem`, and its Weyl group is the affine Weyl group.

Since `G₁` commensurates `I` (`Valuation.isHeckeTriple_glAffineTitsSystem`), the results on the
Hecke algebra of a Tits system describe the Hecke algebra of `(G₁, I)`: it has the basis `T_w`, for
`w` in the affine Weyl group, and it is presented by the relations `T_s * T_s = (q - 1) T_s + q` and
the braid relations. All parameters are `q` by
`Valuation.cellIndex_glAffineTitsSystem_of_mem_simple`.

This is not the Hecke algebra of `(GL_(n+1)(K), I)`, which contains in addition the invertible
elements given by the monomial matrices of length zero. The index formula
`Valuation.relIndex_toConjAct_smul_map_iwahori` does hold for the monomial matrices of every
determinant. Completeness of `K` is not assumed.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §§2--3.
-/

public section

open scoped WithZero

namespace TauCeti.Examples.IwahoriHeckeGL

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v) {n : ℕ}
  [Finite (IsLocalRing.ResidueField v.valuationSubring)]

/-- The Hecke algebra of `(G₁, I)`, if the residue field has order `u ^ 2` for a unit `u`. -/
noncomputable example {A : Type*} [CommRing A] (u : Aˣ)
    (hu : (Nat.card (IsLocalRing.ResidueField v.valuationSubring) : A) = (u : A) ^ 2) :
    (v.glAffineTitsSystem hv n).coxeterMatrix.HeckeAlgebra ((u : A) - ↑u⁻¹) ≃ₐ[A]
      (v.glAffineTitsSystem hv n).subgroupB.HeckeFunctionAlgebra A :=
  (v.glAffineTitsSystem hv n).heckeAlgebraEquiv u fun _ hs ↦ by
    rw [v.cellIndex_glAffineTitsSystem_of_mem_simple hv hs, hu]

end TauCeti.Examples.IwahoriHeckeGL
