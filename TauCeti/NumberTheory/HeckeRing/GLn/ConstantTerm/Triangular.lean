/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.UpperTriangular
public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.ConstantTerm.Triangular
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Commensurable

/-!
# Triangularity of the constant terms of spherical functions on `GL_n`

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, let `N(K)` be the
group of upper unitriangular matrices, and let `f` be a spherical function on `GL_n(K)` with values
in a commutative semiring `A`. Its constant term at `a : Fin n → ℤ` is the finite sum

`∑ f (ϖ ^ a * u)`, over `u` in `N(K) ⧸ N(R)`,

a coefficient of the unnormalized Satake transform of `f` (`HeckeRing.GLn.constantTerm`).

The Cartan decomposition says that `f` is determined by its values `f (ϖ ^ b)` at the *monotone*
exponents `b`. The matrix from values to constant terms is triangular for the majorization order:
the constant term at `a` only involves the values `f (ϖ ^ b)` with `a` majorized by `b`. For
monotone `a` the coefficient of `f (ϖ ^ a)` is moreover exactly `1`, since `ϖ ^ a * u` lies in
`GL_n(R) ϖ ^ a GL_n(R)` only for the trivial coset `u`. Hence, if addition in `A` is cancellative,
the constant terms at monotone exponents alone determine `f`.

If the residue field is finite, then every finitely supported function on monotone exponents is the
function of values of some `f`. If moreover `A` is a commutative ring, the constant terms at
monotone exponents identify the spherical Hecke algebra, as an `A`-module, with the finitely
supported functions on monotone exponents. The residue cardinality need not be invertible in `A`.

The restriction to monotone exponents matters for the second statement. For `n = 2` and a residue
field with `q` elements, the constant terms of the indicator function of
`GL_2(R) diag(ϖ, 1) GL_2(R)` are `1` at the monotone exponent `(0, 1)` and `q` at `(1, 0)`.

## Main definitions

* `HeckeRing.GLn.constantTermMonotoneEquiv`: over a commutative ring, and for a discrete valuation
  ring with finite quotients, the constant terms at monotone exponents give a linear equivalence
  from the spherical Hecke algebra to the finitely supported functions on monotone exponents.

## Main results

* `HeckeRing.GLn.isTriangularFamily_diagGL_zpow`: the triangularity, from which the other results
  follow by `Subgroup.IsTriangularFamily`.
* `HeckeRing.GLn.exists_monotone_of_constantTerm_ne_zero`: a nonzero constant term at `a` comes from
  a nonzero value at some monotone `b` majorizing `a`.
* `HeckeRing.GLn.constantTerm_eq_apply`: the constant term at `a` is `f (ϖ ^ a)` if `f` vanishes at
  the monotone exponents other than `a` which majorize `a`.
* `HeckeRing.GLn.eq_of_constantTerm_eq`: a spherical function is determined by its constant terms at
  monotone exponents, over any commutative semiring with cancellative addition.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33 (1979),
  part 1, §4.2, for the triangularity argument.
-/

public section

open Matrix TauCeti Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace HeckeRing.GLn

variable {R K A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ} [CommSemiring A] {ϖ : R} {π : Kˣ}

/-- **Triangularity of the constant terms on `GL_n`.** The matrices `ϖ ^ a`, for monotone exponents
`a`, represent the double cosets of `GL_n(R)`. If `ϖ ^ a N(K)` meets the double coset of `ϖ ^ b`,
with `b` monotone, then `a` is majorized by `b`. If moreover `a = b`, they meet only in the coset of
`ϖ ^ a`. -/
theorem isTriangularFamily_diagGL_zpow (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (integralGL R K (Fin n)).IsTriangularFamily (upperUnitriangularGroup (Fin n) K) Majorizes
      {a : Fin n → ℤ | Monotone a} fun a ↦ GeneralLinearGroup.diagonal fun i ↦ π ^ a i where
  exists_mem_doubleCoset g := ⟨_, Set.mem_ofPred.2 (GeneralLinearGroup.monotone_cartanExponents g),
    GeneralLinearGroup.mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g⟩
  rel_of_mem_doubleCoset {a _} hb _ hu h :=
    (GeneralLinearGroup.cartanExponents_eq_iff hϖ hπ _ _).2 ⟨Set.mem_ofPred.1 hb, h⟩ ▸
      GeneralLinearGroup.majorizes_cartanExponents_diagGL_zpow_mul hϖ hπ a hu
  mem_of_mem_doubleCoset ha _ hu h := (GeneralLinearGroup.cartanExponents_diagGL_zpow_mul_eq_iff
    hϖ hπ (Set.mem_ofPred.1 ha) hu).1
      ((GeneralLinearGroup.cartanExponents_eq_iff hϖ hπ _ _).2 ⟨Set.mem_ofPred.1 ha, h⟩)
  trans _ _ _ := Majorizes.trans
  antisymm ha hb hab hba :=
    hab.eq_of_monovary hba ((Set.mem_ofPred.1 ha).monovary (Set.mem_ofPred.1 hb))

/-- If the constant term of `f` at `a` is nonzero, then `f` is nonzero at `ϖ ^ b` for some monotone
`b` majorizing `a`. -/
theorem exists_monotone_of_constantTerm_ne_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : constantTerm π f a ≠ 0) :
    ∃ b, Monotone b ∧ Majorizes a b ∧
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) ≠ 0 := by
  rw [constantTerm_eq_constantTerm_diagonal] at h
  simpa only [Set.mem_ofPred] using
    (isTriangularFamily_diagGL_zpow hϖ hπ).exists_mem_of_constantTerm_ne_zero h

/-- **Unitriangularity.** If two spherical functions agree at `ϖ ^ b` for every monotone `b ≠ a`
majorizing the exponent `a`, then their constant terms at `a` differ by exactly as much as
their values at `ϖ ^ a`. The statement is additive, to make sense over a semiring. -/
theorem constantTerm_add_apply_eq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f f' : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : ∀ b, Monotone b → Majorizes a b → b ≠ a →
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) =
        f' (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) :
    constantTerm π f a + f' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) =
      constantTerm π f' a + f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) := by
  rw [constantTerm_eq_constantTerm_diagonal, constantTerm_eq_constantTerm_diagonal]
  exact (isTriangularFamily_diagGL_zpow hϖ hπ).constantTerm_add_apply_eq fun b hb ↦
    h b (Set.mem_ofPred.1 hb)

/-- If `f` vanishes at `ϖ ^ b` for every monotone `b ≠ a` majorizing the exponent `a`, then the
constant term of `f` at `a` is `f (ϖ ^ a)`. -/
theorem constantTerm_eq_apply (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : ∀ b, Monotone b → Majorizes a b → b ≠ a →
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) = 0) :
    constantTerm π f a = f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) :=
  (constantTerm_eq_constantTerm_diagonal π f a).trans
    ((isTriangularFamily_diagGL_zpow hϖ hπ).constantTerm_eq_apply fun b hb ↦
      h b (Set.mem_ofPred.1 hb))

/-- **Injectivity of the unnormalized Satake transform.** If addition in the coefficient semiring is
cancellative, a spherical function is determined by its constant terms at monotone exponents. The
residue field may be infinite, and its cardinality need not be invertible in the coefficients. -/
theorem eq_of_constantTerm_eq [IsCancelAdd A] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f f' : (integralGL R K (Fin n)).HeckeFunctionAlgebra A}
    (h : ∀ a, Monotone a → constantTerm π f a = constantTerm π f' a) : f = f' :=
  (isTriangularFamily_diagGL_zpow hϖ hπ).eq_of_constantTerm_eq fun a ha ↦ by
    simpa only [constantTerm_eq_constantTerm_diagonal] using h a (Set.mem_ofPred.1 ha)

section Indicator

variable {b : Fin n → ℤ} [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) •
  integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]

/-- For monotone `b`, the constant term of the indicator function of `GL_n(R) ϖ ^ b GL_n(R)` at `b`
itself is `1`. -/
theorem constantTerm_indicatorDoubleCoset_self (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hb : Monotone b) :
    constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) b = 1 :=
  (constantTerm_eq_constantTerm_diagonal ..).trans
    ((isTriangularFamily_diagGL_zpow hϖ hπ).constantTerm_indicatorDoubleCoset_self
      (Set.mem_ofPred.2 hb))

/-- The constant term of the indicator function of `GL_n(R) ϖ ^ b GL_n(R)` at `a` vanishes unless
`a` is majorized by `b`. -/
theorem majorizes_of_constantTerm_indicatorDoubleCoset_ne_zero (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ}
    (h : constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) a ≠ 0) : Majorizes a b := by
  obtain ⟨c, hc, hac, hne⟩ := exists_monotone_of_constantTerm_ne_zero hϖ hπ h
  have := GeneralLinearGroup.cartanExponents_eq_comp_sort_of_mem_doubleCoset hϖ hπ
    (support_indicatorDoubleCoset_subset _ A _ hne)
  rw [GeneralLinearGroup.cartanExponents_diagGL_zpow hϖ hπ hc] at this
  rwa [this, majorizes_comp_perm_right_iff] at hac

end Indicator

section Equiv

variable {A : Type*} [CommRing A]

/-- **The unnormalized Satake isomorphism for `GL_n`, on underlying modules.** Over a discrete
valuation ring with finite quotients and any commutative ring `A` of coefficients, sending a
spherical function to its constant terms at monotone exponents is an `A`-linear equivalence from
the spherical Hecke algebra to the finitely supported functions on monotone exponents. -/
noncomputable def constantTermMonotoneEquiv [Ring.HasFiniteQuotients R]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (integralGL R K (Fin n)).HeckeFunctionAlgebra A ≃ₗ[A] ({a : Fin n → ℤ // Monotone a} →₀ A) :=
  ((isTriangularFamily_diagGL_zpow hϖ hπ).constantTermEquiv
    (fun b _ ↦ (finite_setOf_majorizes b).subset fun _ ha ↦ ha.2) fun _ _ ↦ by
      rw [Subgroup.toConjAct_smul_eq_mulAut_conj_smul]
      exact Subgroup.Commensurable.commensurator_eq_top_iff.1
        commensurator_integralGL_eq_top _).trans
    (Finsupp.domLCongr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_ofPred))

/-- The value of `constantTermMonotoneEquiv` at `a` is the constant term at `a`. -/
@[simp]
theorem constantTermMonotoneEquiv_apply [Ring.HasFiniteQuotients R]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) (a : {a : Fin n → ℤ // Monotone a}) :
    constantTermMonotoneEquiv hϖ hπ f a = constantTerm π f a := by
  rw [constantTermMonotoneEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Subgroup.IsTriangularFamily.constantTermEquiv_apply, Equiv.subtypeEquivRight_symm_apply_coe,
    constantTerm_eq_constantTerm_diagonal]

end Equiv

end HeckeRing.GLn
