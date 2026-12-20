/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import TauCeti.RingTheory.Derivation.Flow

/-!
# Exponential actions of finite positive Fock currents

Over a commutative ring, a finite positive current acts by an algebra
automorphism of the actual Fock carrier. It translates each creation generator
by its scalar contraction with the current. Current addition composes these
actual all-state automorphisms. Over a rational algebra its action is the finite
Taylor exponential of the combined annihilation derivation. No basis, finite rank, symmetry or
nondegeneracy
is assumed.

This supplies the finite-current algebraic action underlying the positive
exponential in the lattice charge field of E. Frenkel, arXiv:math/0007054v4,
§3.3, printed page 875-13. Over a rational algebra the action is exp(+rD),
where D is the sum of c(j) acting by the positive mode j+1. The source uses
the coefficient −λ/n for its mode n>0; set n=j+1 to match that normalization.
The charged carrier, cocycle, Laurent coefficient action and locality remain
separate.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The finite positive-current action, translating the actual creation generators. -/
def positiveCurrentFlow (B : LinearMap.BilinForm R H) (c : ℕ →₀ H) (r : R) :
    HeisenbergFockSpace R H ≃ₐ[R] HeisenbergFockSpace R H := by
  let C : (ℕ →₀ H) →ₗ[R] R :=
    c.sum fun j h => ((j : R) + 1) • (B h).comp (FunLike.evalLinearMap R (ℕ →₀ H) j)
  let f (t : R) : HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H :=
    SymmetricAlgebra.lift
      (SymmetricAlgebra.ι R (ℕ →₀ H) + t • (Algebra.linearMap R _).comp C)
  have hf (t : R) (v : ℕ →₀ H) :
      f t (SymmetricAlgebra.ι R (ℕ →₀ H) v) =
        SymmetricAlgebra.ι R (ℕ →₀ H) v + algebraMap R _ (t * C v) := by
    simp [f, Algebra.smul_def]
  have hinv (t : R) : (f t).comp (f (-t)) = AlgHom.id R _ := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    change f t (f (-t) (SymmetricAlgebra.ι R (ℕ →₀ H) v)) =
      SymmetricAlgebra.ι R (ℕ →₀ H) v
    rw [hf, map_add, AlgHom.commutes, hf]
    simp [map_mul, add_assoc]
  exact AlgEquiv.ofAlgHom (f r) (f (-r)) (hinv r) (by simpa using hinv (-r))

/-- A finite positive-current action translates a creation generator by its contraction. -/
@[simp]
theorem positiveCurrentFlow_ι (B : LinearMap.BilinForm R H) (c : ℕ →₀ H)
    (r : R) (v : ℕ →₀ H) :
    positiveCurrentFlow B c r (SymmetricAlgebra.ι R (ℕ →₀ H) v) =
      SymmetricAlgebra.ι R (ℕ →₀ H) v +
        algebraMap R (HeisenbergFockSpace R H)
          (r * c.sum (fun j h => ((j : R) + 1) * B h (v j))) := by
  simp [positiveCurrentFlow, Finsupp.sum, Algebra.smul_def, Finset.mul_sum]

/-- Adding finite positive currents composes their exponential actions on all Fock states. -/
theorem positiveCurrentFlow_add (B : LinearMap.BilinForm R H) (c d : ℕ →₀ H) (r : R) :
    positiveCurrentFlow B (c + d) r =
      (positiveCurrentFlow B c r).trans (positiveCurrentFlow B d r) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro v
  change positiveCurrentFlow B (c + d) r (SymmetricAlgebra.ι R (ℕ →₀ H) v) =
    positiveCurrentFlow B d r
      (positiveCurrentFlow B c r (SymmetricAlgebra.ι R (ℕ →₀ H) v))
  simp only [positiveCurrentFlow_ι, map_add, AlgEquiv.commutes]
  rw [Finsupp.sum_add_index] <;> simp [mul_add, add_assoc, add_comm]

section Rational

variable [Algebra ℚ R]

/-- The rational scalar action on the Fock algebra is induced by the scalar tower. -/
local instance : Algebra ℚ (HeisenbergFockSpace R H) :=
  ((algebraMap R (HeisenbergFockSpace R H)).comp (algebraMap ℚ R)).toAlgebra

/-- Over a rational algebra, any killing iterate gives the finite Taylor formula for the
positive-current action on the state. -/
theorem positiveCurrentFlow_apply_eq_sum (B : LinearMap.BilinForm R H) (c : ℕ →₀ H)
    (r : R) {p : HeisenbergFockSpace R H} {n : ℕ}
    (hn : (c.sum (fun j h => annihilation B j h) :
      Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H))^[n] p = 0) :
    positiveCurrentFlow B c r p =
      ∑ i ∈ Finset.range n, (i.factorial : ℚ)⁻¹ •
        (r ^ i • (c.sum (fun j h => annihilation B j h) :
          Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H))^[i] p) := by
  let D : Derivation R (HeisenbergFockSpace R H) (HeisenbergFockSpace R H) :=
    c.sum fun j h => annihilation B j h
  have hD : ∀ a, ∃ k, D^[k] a = 0 :=
    D.exists_iterate_eq_zero_of_adjoin_eq_top
      (SymmetricAlgebra.adjoin_range_ι R (ℕ →₀ H)) (by
        rintro _ ⟨v, rfl⟩
        refine ⟨2, ?_⟩
        simp [Function.iterate_succ_apply, D, Finsupp.sum, annihilation_ι])
  have heq : (positiveCurrentFlow B c r : _ →ₐ[R] _) = D.taylorExpAt hD r := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    change positiveCurrentFlow B c r (SymmetricAlgebra.ι R (ℕ →₀ H) v) =
      D.taylorExpAt hD r (SymmetricAlgebra.ι R (ℕ →₀ H) v)
    rw [positiveCurrentFlow_ι, D.taylorExpAt_apply_eq_sum hD r (n := 2) (by
      simp [Function.iterate_succ_apply, D, Finsupp.sum, annihilation_ι])]
    simp [D, Finset.sum_range_succ, Finsupp.sum, annihilation_ι, Algebra.smul_def,
      map_mul, Finset.mul_sum]
  change (positiveCurrentFlow B c r :
    HeisenbergFockSpace R H →ₐ[R] HeisenbergFockSpace R H) p = _
  rw [heq]
  exact D.taylorExpAt_apply_eq_sum hD r hn

end Rational

end TauCeti.HeisenbergFockSpace
