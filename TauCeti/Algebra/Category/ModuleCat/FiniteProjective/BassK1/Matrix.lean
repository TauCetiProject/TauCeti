/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Free.Matrix

/-!
# The Morita isomorphism of `K₁` comes from the Morita equivalence

For a ring `R` and a nonempty finite type `ι`, two Morita isomorphisms relate `R` with the matrix
ring `Matrix ι ι R`. On `K₀`, `TauCeti.KZero.matrixEquiv` is induced by the matrix Morita
equivalence `TauCeti.FiniteProjectiveRight.matrixEquivalence`, which sends a finitely generated
projective right `R`-module `P` to the module `P^ι` of rows. On `K₁`,
`TauCeti.AlgebraicK1.matrixEquiv` flattens invertible block matrices. This file shows that the
second is induced by the same equivalence of categories: through the identification
`TauCeti.FiniteProjectiveRight.bassK1Equiv` of Bass's `K₁` of finitely generated projective right
modules with algebraic `K₁`, the map that the equivalence induces on Bass's `K₁` is the inverse of
`TauCeti.AlgebraicK1.matrixEquiv`.

The key computation is on free modules: under the identification
`TauCeti.FiniteProjectiveRight.matrixEquivalenceFreeIso` of the image of `R^(κ × ι)` with
`(Matrix ι ι R)^κ`, the equivalence sends the action of an invertible matrix `w` over `R` to the
action of the block matrix whose flattening is `w`
(`TauCeti.FiniteProjectiveRight.autFreeEquiv_compGL_symm`).

## Main results

* `TauCeti.FiniteProjectiveRight.bassK1Equiv_bassK1MapEquiv_matrixEquivalence` and
  `TauCeti.FiniteProjectiveRight.bassK1MapEquiv_matrixEquivalence_bassK1Equiv_symm_ofMul`: Bass's
  `K₁` of the matrix Morita equivalence is the inverse of the Morita isomorphism
  `TauCeti.AlgebraicK1.matrixEquiv` of algebraic `K₁`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, Lemma 1.6,
  Corollary 1.6.3 and §1, for Morita invariance of `K₁`, and Chapter II, Example 2.1.2, for the
  Morita equivalence of finitely generated projective modules over `R` and `Mₙ(R)`.
-/

public noncomputable section

open CategoryTheory Matrix MulOpposite

namespace TauCeti

universe u

variable {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace FiniteProjectiveRight

/-- **The Morita isomorphism of `K₁` is induced by the Morita equivalence.** Under the
identifications `TauCeti.FiniteProjectiveRight.bassK1Equiv` of Bass's `K₁` of finitely generated
projective right modules with algebraic `K₁`, the isomorphism of Bass groups induced by the matrix
Morita equivalence `TauCeti.FiniteProjectiveRight.matrixEquivalence` is the inverse of the Morita
isomorphism `TauCeti.AlgebraicK1.matrixEquiv`, which flattens invertible block matrices. -/
theorem bassK1Equiv_bassK1MapEquiv_matrixEquivalence (x : BassK1 (FiniteProjectiveRight R)) :
    bassK1Equiv (Matrix ι ι R) (BassK1.mapEquiv (matrixEquivalence R ι) x) =
      .ofMul ((AlgebraicK1.matrixEquiv R ι).symm (bassK1Equiv R x).toMul) := by
  -- Represent `x` by the action on `R^(Fin n × ι)` of the flattening of a block matrix `v`.
  obtain ⟨n, v, hv⟩ :=
    AlgebraicK1.exists_mk ((AlgebraicK1.matrixEquiv R ι).symm (bassK1Equiv R x).toMul)
  obtain rfl : x = BassK1.of (autFreeEquiv R (Fin n × ι) (compGL (Fin n) ι R v)).asIso := by
    rw [← bassK1Equiv_symm_ofMul_mkOfFintype, ← AlgebraicK1.matrixEquiv_mkOfFintype,
      AlgebraicK1.mkOfFintype_fin, hv, MulEquiv.apply_symm_apply, ofMul_toMul,
      AddEquiv.symm_apply_apply]
  rw [← hv, BassK1.mapEquiv_of, ← BassK1.of_conjugate (matrixEquivalenceFreeIso R ι (Fin n)),
    ← autFreeEquiv_compGL_symm, MulEquiv.symm_apply_apply, bassK1Equiv_of_autFreeEquiv,
    AlgebraicK1.mkOfFintype_fin]

/-- `TauCeti.FiniteProjectiveRight.bassK1Equiv_bassK1MapEquiv_matrixEquivalence` for the inverse
isomorphism, on the class of `x ∈ K₁(R)`: the matrix Morita equivalence sends the Bass class of `x`
to the Bass class of `(TauCeti.AlgebraicK1.matrixEquiv R ι).symm x ∈ K₁(Matrix ι ι R)`. -/
@[simp]
theorem bassK1MapEquiv_matrixEquivalence_bassK1Equiv_symm_ofMul (x : AlgebraicK1 R) :
    BassK1.mapEquiv (matrixEquivalence R ι) ((bassK1Equiv R).symm (.ofMul x)) =
      (bassK1Equiv (Matrix ι ι R)).symm (.ofMul ((AlgebraicK1.matrixEquiv R ι).symm x)) := by
  rw [AddEquiv.eq_symm_apply, bassK1Equiv_bassK1MapEquiv_matrixEquivalence,
    AddEquiv.apply_symm_apply, toMul_ofMul]

end FiniteProjectiveRight

end TauCeti
