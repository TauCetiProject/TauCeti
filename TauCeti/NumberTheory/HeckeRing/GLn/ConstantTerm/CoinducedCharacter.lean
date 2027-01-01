/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.HeckeFunction
import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Summation

/-!
# Spherical characters and spherical functions of `GL_m` in terms of constant terms

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, let `U` be the
image of `GL_m(R)` in `GL_m(K)`, and let `σ` be a representation of the upper triangular group on
its coefficient ring `A` which is trivial on the matrices in `U`. The algebra of Hecke functions
acts on the `U`-fixed line of the coinduction of `σ` by a character
(`Representation.coindHeckeCharacter`), given by a sum over `GL_m(K) ⧸ U`. By the Iwasawa
decomposition every coset is `ϖ ^ a * u * U` for a unique `a : m → ℤ` and `u` in `N(K) ⧸ N(R)`, with
`N` the upper unitriangular group. As `σ` is trivial on `N(K)`, the character is

`f ↦ ∑ S_f(a) * σ (ϖ ^ a)`, over `a : m → ℤ`,

where `S_f(a)` are the constant terms of `f` (`HeckeRing.GLn.constantTerm`).

The constant terms themselves are not invariant under permutations of `a`, but their products with a
twist are. Let `q` be the residue cardinality. If `q` is a unit of `A`, the twist is
`δ(a) = q ^ (-∑_{i < j} a_i)`. If `q = s ^ 2` for a unit `s` of `A`, another one is the square root
`δ(a) = s ^ (-∑_{i < j} (a_i - a_j))` of the modulus character. Define the parameters `t_i` of `σ`
after dividing by the twist, by `σ (ϖ ^ a) = δ(a) * ∏ t_i ^ a_i`. Then the character does not change
when the `t_i` are permuted, and neither does the spherical function of the coinduction. The values
`σ (ϖ ^ a)` themselves cannot be permuted in this way.

The value of the spherical function at `g` is the sum of `S(a) * σ (ϖ ^ a)` multiplied by the
inverse of the sum of the `S(a)`, for the constant terms `S(a)` of the indicator function of
`U g U`. If the sum of the `S(a)` is nonzero in `A`, this is the mean of the values `σ (ϖ ^ a)` with
weights `S(a)`. If it is zero, then the value is `0`, as `0⁻¹ = 0`.

Representations `σ` with any prescribed parameters exist
(`Representation.exists_apply_diagonalHom_zpow_eq`, in
`TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.UnramifiedCharacter`).

## Main results

* `Representation.coindHeckeCharacter_eq_finsum_constantTerm`: the formula for the character.
* `Representation.coindHeckeCharacter_eq_of_comp_perm` and
  `Representation.coindHeckeCharacter_eq_of_comp_perm_of_sq`: it does not change when the parameters
  `t_i` are permuted, for each of the two twists above.
* `Representation.sphericalFunction_coindHeckeCharacter`: the formula for the spherical function.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963).
* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.
-/

public section

open Matrix TauCeti Subgroup.HeckeFunctionAlgebra HeckeRing.GLn IsLocalRing

variable {R K m A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Fintype m] [LinearOrder m] {ϖ : R} {π : Kˣ}

namespace Representation

section CommSemiring

variable [CommSemiring A] (σ : Representation A (upperTriangularGroup m K) A)
  (hσ : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ b = 1)

/-- **The spherical character of a principal series of `GL_m` in terms of constant terms.** A Hecke
function `f` with constant terms `S_f(a)` acts on the spherical line of the coinduction of `σ` by
the scalar `∑ S_f(a) * σ (ϖ ^ a)`, summed over `a : m → ℤ`. -/
theorem coindHeckeCharacter_eq_finsum_constantTerm (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (f : (integralGL R K m).HeckeFunctionAlgebra A) :
    σ.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ f = ∑ᶠ a : m → ℤ,
      constantTerm π f a * σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 := by
  rw [coindHeckeCharacter_eq_finsum]
  refine finsum_mul_eq_finsum_constantTerm_mul hϖ hπ f fun a u hu k hk ↦ ?_
  let b : upperTriangularGroup m K := UpperTriangularGroup.diagonalHom (fun i ↦ π ^ a i) *
    ⟨u, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu⟩
  have hb := σ.coindSphericalEquiv_symm_apply_mul (exists_eq_upperTriangular_mul R) hσ 1 b hk
  rw [map_mul, map_eq_one_of_mem_upperUnitriangularGroup (nonZeroDivisors R) hσ (b := ⟨u, _⟩) hu,
    mul_one] at hb
  rw [← hb]
  simp [b]

variable {σ} {σ' : Representation A (upperTriangularGroup m K) A}
  {hσ' : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ' b = 1}

/-- The invariance for an arbitrary twist `δ` for which the constant terms are invariant. -/
private theorem coindHeckeCharacter_eq_of_twist (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (τ : Equiv.Perm m) (t : m → Aˣ) (δ : (m → ℤ) → Aˣ)
    (hδ : ∀ (f : (integralGL R K m).HeckeFunctionAlgebra A) (a : m → ℤ),
      (δ (fun i ↦ a (τ.symm i)) : A) * constantTerm π f (fun i ↦ a (τ.symm i)) =
        δ a * constantTerm π f a)
    (h : ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (δ a * ∏ i, t i ^ a i : Aˣ))
    (h' : ∀ a : m → ℤ, σ' (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (δ a * ∏ i, t (τ i) ^ a i : Aˣ)) :
    σ.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ =
      σ'.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ' := by
  refine AlgHom.ext fun f ↦ ?_
  rw [σ.coindHeckeCharacter_eq_finsum_constantTerm hσ hϖ hπ,
    σ'.coindHeckeCharacter_eq_finsum_constantTerm hσ' hϖ hπ,
    ← finsum_comp_equiv (τ.arrowCongr (_root_.Equiv.refl ℤ))]
  refine finsum_congr fun a ↦ ?_
  have ha : τ.arrowCongr (_root_.Equiv.refl ℤ) a = fun i ↦ a (τ.symm i) := by ext; simp
  have ht : ∏ i, t (τ i) ^ a i = ∏ i, t i ^ a (τ.symm i) := by
    simpa using Equiv.prod_comp τ fun i ↦ t i ^ a (τ.symm i)
  rw [ha, h, h', ht, Units.val_mul, Units.val_mul]
  calc _ = ((δ fun i ↦ a (τ.symm i) : Aˣ) : A) * constantTerm π f (fun i ↦ a (τ.symm i)) *
        (∏ i, t i ^ a (τ.symm i) : Aˣ) := by ring
    _ = _ := by rw [hδ]; ring

/-- **Weyl invariance of the spherical characters of `GL_m`.** Let the residue cardinality `q` be
a unit of the coefficients, let `σ` have the value `q ^ (-∑_{i < j} a_i) * ∏ t_i ^ a_i` at `ϖ ^ a`,
and let `σ'` have the value obtained from the permuted parameters `t ∘ τ`. Then the spherical Hecke
algebra acts by the same character on the spherical lines of the coinductions of `σ` and `σ'`. -/
theorem coindHeckeCharacter_eq_of_comp_perm (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {u : Aˣ} (hu : (u : A) = Nat.card (ResidueField R)) (τ : Equiv.Perm m) (t : m → Aˣ)
    (h : ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (u ^ (-∑ p : m × m with p.1 < p.2, a p.1) * ∏ i, t i ^ a i : Aˣ))
    (h' : ∀ a : m → ℤ, σ' (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (u ^ (-∑ p : m × m with p.1 < p.2, a p.1) * ∏ i, t (τ i) ^ a i : Aˣ)) :
    σ.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ =
      σ'.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ' :=
  coindHeckeCharacter_eq_of_twist hσ hϖ hπ τ t
    (fun a ↦ u ^ (-∑ p : m × m with p.1 < p.2, a p.1))
    (fun f a ↦ by simpa only [HeckeRing.GLn.constantTerm_apply] using
      zpow_mul_finsum_apply_diagonal_comp_perm f hϖ hπ hu a τ.symm) h h'

/-- **Weyl invariance of the spherical characters of `GL_m`, in the normalized form.** Let `s` be a
unit of the coefficients whose square is the residue cardinality. Let `σ` have the value
`s ^ (-∑_{i < j} (a_i - a_j)) * ∏ t_i ^ a_i` at `ϖ ^ a`, the first factor being the square root of
the modulus character, and let `σ'` have the value obtained from the permuted parameters `t ∘ τ`.
Then the spherical Hecke algebra acts by the same character on the spherical lines of the
coinductions of `σ` and `σ'`. -/
theorem coindHeckeCharacter_eq_of_comp_perm_of_sq (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {s : Aˣ} (hs : (s : A) ^ 2 = Nat.card (ResidueField R))
    (τ : Equiv.Perm m) (t : m → Aˣ)
    (h : ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) * ∏ i, t i ^ a i : Aˣ))
    (h' : ∀ a : m → ℤ, σ' (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 =
      (s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) * ∏ i, t (τ i) ^ a i : Aˣ)) :
    σ.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ =
      σ'.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ' :=
  coindHeckeCharacter_eq_of_twist hσ hϖ hπ τ t
    (fun a ↦ s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)))
    (fun f a ↦ by simpa only [HeckeRing.GLn.constantTerm_apply] using
      zpow_mul_finsum_apply_diagonal_comp_perm_of_sq f hϖ hπ hs a τ.symm) h h'

end CommSemiring

/-- **The spherical function of a principal series of `GL_m` in terms of constant terms.** Write
`S(a)` for the constant terms of the indicator function of `U g U`, where `U = GL_m(R)`. The value
at `g` of the spherical function of the coinduction of `σ` is the sum of `S(a) * σ (ϖ ^ a)`
multiplied by the inverse of the sum of the `S(a)`. If the sum of the `S(a)` is nonzero in `A`, this
is the mean of the values `σ (ϖ ^ a)` with weights `S(a)`. If it is zero, both sides are `0`. -/
theorem sphericalFunction_coindHeckeCharacter [Semifield A]
    [FiniteStabilizerOrbits (GL m K) (GL m K ⧸ integralGL R K m)]
    (σ : Representation A (upperTriangularGroup m K) A)
    (hσ : ∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ b = 1)
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (g : GL m K) :
    (σ.coindHeckeCharacter (exists_eq_upperTriangular_mul R) hσ).sphericalFunction g =
      (∑ᶠ a, constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a)⁻¹ *
        ∑ᶠ a, constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a *
          σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 := by
  rw [AlgHom.sphericalFunction_apply, natCast_relIndex_eq_finsum_constantTerm hϖ hπ,
    σ.coindHeckeCharacter_eq_finsum_constantTerm hσ hϖ hπ]

end Representation
