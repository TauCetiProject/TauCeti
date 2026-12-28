/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RingTheory.MvPolynomial.Prime
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Nonzerodivisors of degree one in a symmetric algebra

A vector `ℓ` of a module `M` on which some linear form takes the value `1` gives a nonzerodivisor
`ℓ` of the symmetric algebra `Sym M`, over any commutative ring. Such a linear form `f` splits `M`
as `R ℓ ⊕ ker f`, which makes `Sym M` a polynomial ring in `ℓ`; concretely, the algebra map
`Sym M → (Sym M)[T]`, `m ↦ (m - f(m) ℓ) + f(m) T`, sends `ℓ` to the variable `T` and is split by
evaluation at `ℓ`. The roots of a realization of a Coxeter matrix satisfying Demazure surjectivity
are of this kind, and this is what makes the Demazure operators well defined.

The difference of two distinct basis vectors gives a nonzerodivisor in the symmetric algebra
over any commutative ring. The polynomial presentation sends it to the difference of two
variables, whose regularity follows by viewing it as a monic polynomial in one variable.
This supplies regular denominators for divided-difference operators without a domain assumption.

## Main results

* `SymmetricAlgebra.isRegular_ι_of_apply_eq_one`: a vector on which a linear form is `1` is a
  nonzerodivisor of the symmetric algebra.
* `Module.Basis.isRegular_ι_sub`: the difference of two distinct basis vectors is a nonzerodivisor
  of the symmetric algebra.
-/

public section

namespace SymmetricAlgebra

open Polynomial

/-- A vector `ℓ` on which some linear form takes the value `1` is a nonzerodivisor in the
symmetric algebra, over any commutative ring. -/
theorem isRegular_ι_of_apply_eq_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.Dual R M} {ℓ : M} (hf : f ℓ = 1) :
    IsRegular (ι R M ℓ) := by
  -- The algebra map `Sym M → (Sym M)[T]` with `m ↦ (m - f(m) ℓ) + f(m) T` sends `ℓ` to `T` and has
  -- the evaluation at `ℓ` as a left inverse.
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SymmetricAlgebra R M →ₐ[R] (SymmetricAlgebra R M)[X],
      ∀ m, Φ (ι R M m) = C (ι R M m - f m • ι R M ℓ) + f m • X :=
    ⟨lift ((CAlgHom (R := R)).toLinearMap ∘ₗ ι R M ∘ₗ (LinearMap.id - f.smulRight ℓ) +
      f.smulRight X), fun m ↦ by simp [lift_ι_apply]⟩
  have hev (p : SymmetricAlgebra R M) : aeval (ι R M ℓ) (Φ p) = p := by
    have : ((aeval (ι R M ℓ)).restrictScalars R).comp Φ = AlgHom.id R _ :=
      algHom_ext <| LinearMap.ext fun m ↦ by simp [hΦ, Algebra.smul_def]
    exact AlgHom.congr_fun this p
  refine (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr fun p q hpq ↦ ?_
  have h := congrArg Φ hpq
  simp only [map_mul, hΦ, hf, one_smul, sub_self, map_zero, zero_add] at h
  have h' : Φ p = Φ q := isRegular_X.left h
  rw [← hev p, ← hev q, h']

end SymmetricAlgebra

namespace Module.Basis

/-- The difference of two distinct basis vectors is regular in the symmetric algebra over any
commutative coefficient ring. -/
theorem isRegular_ι_sub {R M σ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis σ R M) {i j : σ} (h : i ≠ j) :
    IsRegular (SymmetricAlgebra.ι R M (b i - b j)) := by
  suffices hreg : IsLeftRegular (SymmetricAlgebra.ι R M (b i - b j)) from
    ⟨hreg, hreg.right_of_commute (Commute.all _)⟩
  let e := SymmetricAlgebra.equivMvPolynomial b
  intro p q hpq
  apply e.injective
  apply (TauCeti.isRegular_X_sub_X (R := R) h).left
  simpa only [map_mul, map_sub, SymmetricAlgebra.equivMvPolynomial_ι_apply, e] using
    congrArg e hpq

end Module.Basis
