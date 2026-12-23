/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.PoissonBracket.Basic
public import TauCeti.RingTheory.Poisson.Cotangent
import Mathlib.Tactic.LinearCombination

/-!
# The Lie–Poisson bracket and its cotangent Lie–Rinehart algebra

The symmetric algebra of a Lie algebra `L` that is free as an `R`-module carries the Lie–Poisson
bracket, with `{ι x, ι y} = ι ⁅x, y⁆`. We bundle the zero-fibre bracket of the PBW Rees algebra as
the Poisson bracket `TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberPoissonBracket R L`. A
homomorphism of Lie algebras induces a Poisson homomorphism, and `x ↦ d(ι x)` is a homomorphism of
Lie algebras from `L` to the cotangent Lie–Rinehart algebra of `SymmetricAlgebra R L`.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberPoissonBracket`: the bundled Lie–Poisson bracket.
* `TauCeti.UniversalEnvelopingAlgebra.toReesZeroFiberCotangent`: the homomorphism `x ↦ d(ι x)`.

## References

* J. Huebschmann, *Poisson cohomology and quantization*, J. Reine Angew. Math. 408 (1990), 57–113.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]

/-- The **Lie–Poisson bracket** on `SymmetricAlgebra R L`, bundled as a Poisson bracket. -/
noncomputable def reesZeroFiberPoissonBracket : PoissonBracket R (SymmetricAlgebra R L) :=
  .ofBilinear (reesZeroFiberBracket R L) (reesZeroFiberBracket_self R L)
    (fun p q r ↦ by rw [reesZeroFiberBracket_mul_right, mul_comm _ r])
    (fun p q r ↦ by
      have h := reesZeroFiberBracket_swap R L
      rw [h p (reesZeroFiberBracket R L q r), h q (reesZeroFiberBracket R L r p),
        h r (reesZeroFiberBracket R L p q)]
      linear_combination -reesZeroFiberBracket_jacobi R L p q r)

@[simp]
theorem reesZeroFiberPoissonBracket_apply (p q : SymmetricAlgebra R L) :
    reesZeroFiberPoissonBracket R L p q = reesZeroFiberBracket R L p q :=
  PoissonBracket.ofBilinear_apply ..

variable {R L} in
/-- A homomorphism of Lie algebras induces a Poisson homomorphism of symmetric algebras. -/
theorem isPoissonHom_map {M : Type*} [LieRing M] [LieAlgebra R M] [Module.Free R M]
    (f : L →ₗ⁅R⁆ M) : (reesZeroFiberPoissonBracket R L).IsPoissonHom
      (reesZeroFiberPoissonBracket R M) (SymmetricAlgebra.map R f.toLinearMap) :=
  PoissonBracket.isPoissonHom_iff.mpr fun p q ↦ by simp

/-- The homomorphism `x ↦ d(ι x)` from a Lie algebra to the cotangent Lie–Rinehart algebra of the
Lie–Poisson bracket. -/
noncomputable def toReesZeroFiberCotangent :
    L →ₗ⁅R⁆ (reesZeroFiberPoissonBracket R L).Cotangent where
  toLinearMap := (reesZeroFiberPoissonBracket R L).d.toLinearMap ∘ₗ SymmetricAlgebra.ι R L
  map_lie' {x y} := by simp

@[simp]
theorem toReesZeroFiberCotangent_apply (x : L) :
    toReesZeroFiberCotangent R L x =
      (reesZeroFiberPoissonBracket R L).d (SymmetricAlgebra.ι R L x) := (rfl)

end TauCeti.UniversalEnvelopingAlgebra
