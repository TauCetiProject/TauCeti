/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The quadratic norm-residue symbol and the Hilbert homomorphism on `K₂`

Let `K` be a nonarchimedean local field with `2 ≠ 0`. The square roots of unity of `K` are `±1`,
and the isomorphism `intUnitsMulEquivRootsOfUnityTwo K : ℤˣ ≃* μ₂(K)` reads a value of the
degree-two norm-residue symbol `(a, b)_{K, 2}` as a sign. This sign is the norm-equation Hilbert
symbol `hilbertSymbol a b`, which is `1` exactly when `b = x² - a y²` is solvable
(`normResidueSymbol_two_eq`): by local class field theory `(a, b)_{K, 2} = 1` exactly when `b` is
a norm from `K(√a)`, and the norms from `K(√a)` are the values of `x² - a y²`.

Transporting the degree-two norm-residue map `K₂(K) → μ₂(K)` along this isomorphism gives the
**Hilbert homomorphism** `SymbolGroup.hilbertHom K : K₂(K) → ℤˣ`, written additively on `K₂(K)` and
multiplicatively on `ℤˣ`. On a symbol `{a, b}` it is the Hilbert symbol `(a, b)_K`, which is also
the conic sign `conicSymbol K a b`: `1` exactly when `a x² + b y² = 1` has a solution in `K`. It is
the only homomorphism with these values on symbols.

## Main definitions

* `TauCeti.SymbolGroup.hilbertHom K`: the Hilbert homomorphism `K₂(K) → ℤˣ`.

## Main results

* `TauCeti.normResidueSymbol_two_eq_one_iff`: `(a, b)_{K, 2} = 1` if and only if
  `hilbertSymbol a b = 1`.
* `TauCeti.normResidueSymbol_two_eq`: the degree-two norm-residue symbol is the Hilbert symbol
  read in `μ₂(K)`.
* `TauCeti.SymbolGroup.intUnitsMulEquivRootsOfUnityTwo_hilbertHom`: the Hilbert homomorphism is the
  degree-two norm-residue map read in `ℤˣ`.
* `TauCeti.SymbolGroup.hilbertHom_symbol`, `TauCeti.SymbolGroup.hilbertHom_symbol_eq_conicSymbol`:
  the values `{a, b} ↦ (a, b)_K = conicSymbol K a b` on symbols.
* `TauCeti.SymbolGroup.eq_hilbertHom`: uniqueness from the values on symbols.
* `TauCeti.SymbolGroup.hilbertHom_surjective`: the Hilbert homomorphism is onto `ℤˣ`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Examples 6.2.1, 6.2.2 and
  6.2.5, pp. 232–234.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

namespace TauCeti

open ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [NeZero (2 : K)]

/-- **The quadratic norm criterion.** The degree-two norm-residue symbol `(a, b)_{K, 2}` is trivial
if and only if the Hilbert symbol `(a, b)_K` is, that is, if and only if `b = x² - a y²` is
solvable in `K`. -/
theorem normResidueSymbol_two_eq_one_iff (a b : Kˣ) :
    normResidueSymbol K 2 a b = 1 ↔ hilbertSymbol a b = 1 := by
  by_cases ha : IsSquare a
  · have := invertibleOfNonzero (NeZero.ne (2 : K))
    obtain ⟨c, rfl⟩ := ha
    rw [hilbertSymbol_eq_one_of_isSquare_left ⟨c, rfl⟩, ← sq, normResidueSymbol_pow_left_eq_one]
    simp
  -- Otherwise `L = K(√a)` is the quadratic field `K[ω]` with `ω² = a`, and `(a, b)_{K, 2} = 1`
  -- exactly when `b` is a norm from `L`.
  have : Fact (¬IsSquare (a : K)) := ⟨by rwa [Units.isSquare_coe_iff]⟩
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra K (a : K) 0) ^ 2 = algebraMap K _ a := by
    ext <;> simp [sq]
  have hωK : (QuadraticAlgebra.omega : QuadraticAlgebra K (a : K) 0) ∉
      Set.range (algebraMap K _) :=
    QuadraticAlgebra.omega_notMem_range_algebraMap _ _
  have hgen : IntermediateField.adjoin K {(QuadraticAlgebra.omega : QuadraticAlgebra K (a : K) 0)}
      = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra K _ QuadraticAlgebra.adjoin_omega_eq_top
  rw [normResidueSymbol_eq_one_iff_mem_normGroup_of_pow_eq_left a b hω hgen,
    mem_normGroup_iff_exists_sq_sub_mul_sq _ hωK hω, hilbertSymbol_eq_one_iff]

/-- **The quadratic norm-residue symbol is the Hilbert symbol.** Under the isomorphism
`ℤˣ ≃* μ₂(K)` sending `-1` to `-1`, the degree-two norm-residue symbol `(a, b)_{K, 2}` is the
Hilbert symbol `(a, b)_K`. -/
theorem normResidueSymbol_two_eq (a b : Kˣ) :
    normResidueSymbol K 2 a b = intUnitsMulEquivRootsOfUnityTwo K (hilbertSymbol a b) := by
  rw [← MulEquiv.symm_apply_eq]
  have h := normResidueSymbol_two_eq_one_iff a b
  rw [← (intUnitsMulEquivRootsOfUnityTwo K).symm.map_eq_one_iff] at h
  -- Both sides are signs, and they are `1` together.
  rcases Int.units_eq_one_or ((intUnitsMulEquivRootsOfUnityTwo K).symm (normResidueSymbol K 2 a b))
      with h₁ | h₁ <;> rcases Int.units_eq_one_or (hilbertSymbol a b) with h₂ | h₂ <;>
    simp_all

namespace SymbolGroup

variable (K) in
/-- The **Hilbert homomorphism** `K₂(K) → ℤˣ` of a nonarchimedean local field `K` with `2 ≠ 0`: the
degree-two norm-residue map `K₂(K) → μ₂(K)` read in `ℤˣ` through `μ₂(K) = {±1}`. It sends the
symbol `{a, b}` to the Hilbert symbol `(a, b)_K`. -/
def hilbertHom : SymbolGroup K →+ Additive ℤˣ :=
  (intUnitsMulEquivRootsOfUnityTwo K).symm.toAdditive.toAddMonoidHom.comp (normResidueHom K 2)

/-- **The quadratic norm-residue equality.** Read in `μ₂(K)`, the Hilbert homomorphism is the
degree-two norm-residue map. -/
theorem intUnitsMulEquivRootsOfUnityTwo_hilbertHom (x : SymbolGroup K) :
    intUnitsMulEquivRootsOfUnityTwo K (hilbertHom K x).toMul = (normResidueHom K 2 x).toMul := by
  simp [hilbertHom, MulEquiv.toAdditive]

/-- The Hilbert homomorphism sends the symbol `{a, b}` to the Hilbert symbol `(a, b)_K`. -/
@[simp]
theorem hilbertHom_symbol (a b : Kˣ) : hilbertHom K (symbol a b) = .ofMul (hilbertSymbol a b) := by
  rw [← Additive.toMul.injective.eq_iff, ← (intUnitsMulEquivRootsOfUnityTwo K).injective.eq_iff,
    intUnitsMulEquivRootsOfUnityTwo_hilbertHom, normResidueHom_symbol, toMul_ofMul, toMul_ofMul,
    normResidueSymbol_two_eq]

/-- **The conic formula.** The Hilbert homomorphism sends `{a, b}` to the conic sign, which is `1`
exactly when `a x² + b y² = 1` has a solution in `K`. -/
theorem hilbertHom_symbol_eq_conicSymbol (a b : Kˣ) :
    hilbertHom K (symbol a b) = .ofMul (conicSymbol K (a : K) b) := by
  rw [hilbertHom_symbol, conicSymbol_eq_hilbertSymbol (NeZero.ne 2)]

/-- **Uniqueness of the Hilbert homomorphism.** An additive map `K₂(K) → ℤˣ` sending every symbol
`{a, b}` to the Hilbert symbol `(a, b)_K` is the Hilbert homomorphism. -/
theorem eq_hilbertHom {f : SymbolGroup K →+ Additive ℤˣ}
    (hf : ∀ a b : Kˣ, f (symbol a b) = .ofMul (hilbertSymbol a b)) : f = hilbertHom K :=
  addMonoidHom_ext fun a b ↦ by rw [hf, hilbertHom_symbol]

/-- The Hilbert homomorphism is onto `ℤˣ`: some symbol `{a, b}` has `(a, b)_K = -1`. -/
theorem hilbertHom_surjective : Function.Surjective (hilbertHom K) :=
  (intUnitsMulEquivRootsOfUnityTwo K).symm.toAdditive.surjective.comp normResidueHom_surjective

end SymbolGroup

end TauCeti
