/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.GrothendieckGroup
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# Split `K₀` of a category with the Clebsch–Gordan rule of `SL₂`

Let `C` be a monoidal category with a split simple family `S 0, S 1, S 2, …`
(`TauCeti.IsSplitSimpleFamily`), where `S 0` is isomorphic to the unit object and
`S (n + 1) ⊗ S 1 ≅ S n ⊞ S (n + 2)` for all `n`. Then the ring `TauCeti.SplitK0 C` is the polynomial
ring `ℤ[X]`, where `X` is the class of `S 1`, and the class of `S n` is the rescaled Chebyshev
polynomial of the second kind `Polynomial.Chebyshev.S ℤ n`. The category does not have to be braided
or abelian, and the tensor product does not have to be linear over the coefficients.

The representations of `SL₂` over a field of characteristic zero are an example, with `S n` the
binary forms of degree `n`.

## Main definitions

* `TauCeti.IsSplitSimpleFamily.splitK0EquivPolynomial`: the ring isomorphism.

## Main results

* `TauCeti.IsSplitSimpleFamily.splitK0EquivPolynomial_of`: it sends the class of `S n` to
  `Polynomial.Chebyshev.S ℤ n`.
* `TauCeti.IsSplitSimpleFamily.splitK0EquivPolynomial_symm_apply`: its inverse evaluates a
  polynomial at the class of `S 1`.
-/

public section

open CategoryTheory Limits MonoidalCategory Polynomial

namespace TauCeti.IsSplitSimpleFamily

universe w v u t

variable {R : Type w} [CommSemiring R] [StrongRankCondition R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable [HasBinaryBiproducts C] [EssentiallySmall.{t} C]
variable [MonoidalCategory C] [MonoidalPreadditive C] {S : ℕ → C}

section Relations

variable (hS : IsSplitSimpleFamily R S)

omit [MonoidalPreadditive C] in
private theorem splitK0Basis_zero (h0 : Nonempty (S 0 ≅ 𝟙_ C)) :
    (hS.splitK0Basis 0 : SplitK0.{t} C) = 1 := by
  obtain ⟨e⟩ := h0
  rw [splitK0Basis_apply, SplitK0.one_def, SplitK0.of_congr e]

private theorem splitK0Basis_succ_mul_one
    (h : ∀ n, Nonempty (S (n + 1) ⊗ S 1 ≅ S n ⊞ S (n + 2))) (n : ℕ) :
    (hS.splitK0Basis (n + 1) * hS.splitK0Basis 1 : SplitK0.{t} C) =
      hS.splitK0Basis n + hS.splitK0Basis (n + 2) := by
  obtain ⟨e⟩ := h n
  simp only [splitK0Basis_apply]
  rw [SplitK0.of_mul_of, SplitK0.of_congr e, SplitK0.of_biprod]

end Relations

variable (hS : IsSplitSimpleFamily R S) (h0 : Nonempty (S 0 ≅ 𝟙_ C))
  (h : ∀ n, Nonempty (S (n + 1) ⊗ S 1 ≅ S n ⊞ S (n + 2)))

/-- **Split `K₀` of a category with the Clebsch–Gordan rule of `SL₂` is `ℤ[X]`.** Here `S` is a
split simple family with `S 0` isomorphic to the unit object and `S (n + 1) ⊗ S 1 ≅ S n ⊞ S (n + 2)`
for all `n`. The class of `S n` corresponds to the rescaled Chebyshev polynomial `S_n`. -/
noncomputable def splitK0EquivPolynomial : SplitK0.{t} C ≃+* ℤ[X] :=
  (Chebyshev.algEquivOfBasis hS.splitK0Basis (hS.splitK0Basis_zero h0)
    (hS.splitK0Basis_succ_mul_one h)).symm.toRingEquiv

/-- The class of `S n` corresponds to the rescaled Chebyshev polynomial `S_n`. -/
@[simp]
theorem splitK0EquivPolynomial_of (n : ℕ) :
    hS.splitK0EquivPolynomial h0 h (SplitK0.of (S n) : SplitK0.{t} C) = Chebyshev.S ℤ n := by
  rw [splitK0EquivPolynomial, AlgEquiv.coe_toRingEquiv, ← hS.splitK0Basis_apply,
    Chebyshev.algEquivOfBasis_symm_apply_basis]

/-- The inverse isomorphism evaluates a polynomial at the class of `S 1`. -/
@[simp]
theorem splitK0EquivPolynomial_symm_apply (p : ℤ[X]) :
    (hS.splitK0EquivPolynomial h0 h).symm p = aeval (SplitK0.of (S 1) : SplitK0.{t} C) p := by
  rw [RingEquiv.symm_apply_eq, splitK0EquivPolynomial, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.eq_symm_apply, Chebyshev.algEquivOfBasis_apply, splitK0Basis_apply]

end TauCeti.IsSplitSimpleFamily
