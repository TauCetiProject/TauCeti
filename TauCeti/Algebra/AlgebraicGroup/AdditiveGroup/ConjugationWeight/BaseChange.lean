/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality

/-!
# Base change of additive groups normalized by a diagonalizable monoid scheme

Let `G` be an affine monoid scheme over `k` with coordinate bialgebra `H`, and let `D(X)` be the
diagonalizable monoid scheme with character monoid `X`. Let `x : 𝔾ₐ → G` and `π : D(X) → G` be
homomorphisms such that `D(X)` normalizes `x` through the character `α : X`, that is,
`t · x(a) = x(α(t) a) · t`. When `X` is a group, this reads `t x(a) t⁻¹ = x(α(t) a)`. Along `k → K`
they give homomorphisms from `𝔾ₐ` and `D(X)` over `K` to the base change of `G`, and the same
relation holds for these. For example, a root homomorphism over `ℤ` with root `α` is still
normalized through `α` over every commutative ring.

## Main results

* `BialgHom.HasConjugationWeight.baseChange`: if `D(X)` normalizes `x` through `α`, then this holds
  after base change.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, 1.1 (i)
  (homomorphisms `𝔾ₐ → G` normalized by a torus with a given character).
-/

public section

open TauCeti TauCeti.AdditiveGroup
open scoped TensorProduct

namespace BialgHom

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- **Base change of the conjugation weight.** If the diagonalizable monoid scheme `D(X)`
normalizes `x : 𝔾ₐ → G` through the character `α`, that is, `t · x(a) = x(α(t) a) · t`, then `D(X)`
over `K` normalizes the base change of `x` through `α`. -/
theorem HasConjugationWeight.baseChange {X : Type*} [CommMonoid X]
    {x : H →ₐc[k] SymmetricAlgebra k k} {π : H →ₐc[k] MonoidAlgebra k X} {α : X}
    (h : x.HasConjugationWeight π α) (K : Type*) [CommSemiring K] [Algebra k K] :
    ((gaScalarTensorBialgEquiv (k := k) (K := K)).toBialgHom.comp
      (Bialgebra.TensorProduct.map (BialgHom.id K K) x)).HasConjugationWeight
        (π.monoidAlgebraBaseChange K) α := by
  refine hasConjugationWeight_iff_forall.2 fun A _ _ t a ↦ ?_
  let : Algebra k A := Algebra.compHom A (algebraMap k K)
  have : IsScalarTower k K A := .of_algebraMap_eq fun _ ↦ rfl
  -- the restriction of the point `t` of `D(X)` over `K` to a point over `k`
  let t₀ := (AlgHom.baseChangePointsMulEquiv (k := k) (K := K)).symm
    ((MonoidAlgebra.scalarTensorBialgEquiv (G := X) k K).toBialgHom.mapDomain t)
  have hπ : (π.monoidAlgebraBaseChange K).mapDomain t =
      AlgHom.baseChangePointsMulEquiv (π.mapDomain t₀) := by
    rw [monoidAlgebraBaseChange_def, mapDomain_comp, MonoidHom.comp_apply,
      baseChangePointsMulEquiv_mapDomain, MulEquiv.apply_symm_apply]
  have hα : t₀.ofConv (MonoidAlgebra.single α 1) = t.ofConv (MonoidAlgebra.single α 1) := by
    simp [t₀]
  simp only [hπ, mapDomain_gaPointsMulEquiv_symm_baseChange]
  rw [← map_mul, ← map_mul, h.mapDomain_mul_mapDomain, hα]

end BialgHom
