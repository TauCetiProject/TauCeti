/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.UpperTriangular
public import TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Finsupp.Supported
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair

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

* `HeckeRing.GLn.exists_monotone_of_constantTerm_ne_zero`: a nonzero constant term at `a` comes from
  a nonzero value at some monotone `b` majorizing `a`.
* `HeckeRing.GLn.constantTerm_eq_apply`: the constant term at `a` is `f (ϖ ^ a)` if `f` vanishes at
  the monotone exponents other than `a` which majorize `a`.
* `HeckeRing.GLn.eq_of_constantTerm_eq`: a spherical function is determined by its constant terms at
  monotone exponents, over any commutative semiring with cancellative addition.
* `HeckeRing.GLn.constantTerm_indicatorDoubleCoset_comp_sort`: the constant term of the indicator
  function of `GL_n(R) ϖ ^ b GL_n(R)` at the increasing rearrangement of `b` is `1`.
* `HeckeRing.GLn.constantTerm_indicatorDoubleCoset_add_const`: the constant terms of these indicator
  functions do not change when the same integer is added to all the entries of both exponents.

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

/-- If the constant term of `f` at `a` is nonzero, then `f` is nonzero at `ϖ ^ b` for some monotone
`b` majorizing `a`. -/
theorem exists_monotone_of_constantTerm_ne_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : constantTerm π f a ≠ 0) :
    ∃ b, Monotone b ∧ Majorizes a b ∧
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) ≠ 0 := by
  rw [constantTerm_apply] at h
  obtain ⟨u, hu⟩ := exists_ne_zero_of_finsum_ne_zero h
  rw [GeneralLinearGroup.apply_eq_apply_diagGL_zpow_cartanExponents hϖ hπ
    f.isHeckeFunction.biInvariant] at hu
  exact ⟨_, GeneralLinearGroup.monotone_cartanExponents _,
    GeneralLinearGroup.majorizes_cartanExponents_diagGL_zpow_mul hϖ hπ a u.out.property, hu⟩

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
  -- Split off the trivial coset, whose term is the value at `ϖ ^ a`.
  have hone (F : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) := add_finsum_cond_ne
    (QuotientGroup.mk 1) (F.finite_support_apply_mul_out (upperUnitriangularGroup (Fin n) K)
      (GeneralLinearGroup.diagonal fun i ↦ π ^ a i))
  -- On the other cosets `f` and `f'` agree.
  have hne (u : upperUnitriangularGroup (Fin n) K ⧸
      (integralGL R K (Fin n)).subgroupOf (upperUnitriangularGroup (Fin n) K))
      (hu : u ≠ QuotientGroup.mk 1) :
      f (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL (Fin n) K)) =
        f' (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL (Fin n) K)) := by
    have hmono := GeneralLinearGroup.monotone_cartanExponents (R := R)
      (GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * (u.out : GL (Fin n) K))
    rw [GeneralLinearGroup.apply_eq_apply_diagGL_zpow_cartanExponents hϖ hπ
        f.isHeckeFunction.biInvariant,
      GeneralLinearGroup.apply_eq_apply_diagGL_zpow_cartanExponents hϖ hπ
        f'.isHeckeFunction.biInvariant]
    refine h _ hmono
      (GeneralLinearGroup.majorizes_cartanExponents_diagGL_zpow_mul hϖ hπ a u.out.property)
      fun he ↦ hu (QuotientGroup.out_mem_iff.1 (Subgroup.mem_subgroupOf.2 ?_))
    exact (GeneralLinearGroup.cartanExponents_diagGL_zpow_mul_eq_iff hϖ hπ (he ▸ hmono)
      u.out.property).1 he
  rw [constantTerm_apply, constantTerm_apply, ← hone f, ← hone f', apply_mul_out_subgroupOf,
    apply_mul_out_subgroupOf, OneMemClass.coe_one, mul_one,
    finsum_congr fun u ↦ finsum_congr (hne u)]
  ac_rfl

/-- If `f` vanishes at `ϖ ^ b` for every monotone `b ≠ a` majorizing the exponent `a`, then the
constant term of `f` at `a` is `f (ϖ ^ a)`. -/
theorem constantTerm_eq_apply (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A} {a : Fin n → ℤ}
    (h : ∀ b, Monotone b → Majorizes a b → b ≠ a →
      f (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) = 0) :
    constantTerm π f a = f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) := by
  have key := constantTerm_add_apply_eq (f' := 0) hϖ hπ h
  rwa [zero_apply, add_zero, map_zero, Pi.zero_apply, zero_add] at key

/-- **Injectivity of the unnormalized Satake transform.** If addition in the coefficient semiring is
cancellative, a spherical function is determined by its constant terms at monotone exponents. The
residue field may be infinite, and its cardinality need not be invertible in the coefficients. -/
theorem eq_of_constantTerm_eq [IsCancelAdd A] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {f f' : (integralGL R K (Fin n)).HeckeFunctionAlgebra A}
    (h : ∀ a, Monotone a → constantTerm π f a = constantTerm π f' a) : f = f' := by
  refine DFunLike.coe_injective (GeneralLinearGroup.eq_of_apply_diagGL_zpow_eq hϖ hπ
    f.isHeckeFunction.biInvariant f'.isHeckeFunction.biInvariant ?_)
  by_contra! hne
  obtain ⟨a₀, ha₀⟩ := hne
  -- Among the exponents where `f` and `f'` differ, take one that is maximal for majorization.
  let S := {a : Fin n → ℤ | Monotone a ∧ f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) ≠
    f' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)}
  have hfin (F : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) :=
    finite_setOf_apply_diagGL_zpow_ne_zero hϖ.not_isUnit hπ
      (fun g _ hk ↦ F.isHeckeFunction.mul_right g hk) F.isHeckeFunction.finite_support
  have hS : S.Finite :=
    ((hfin f).union (hfin f')).subset fun a ⟨_, hfa⟩ ↦
      or_iff_not_imp_left.2 fun h0 h0' ↦ hfa ((not_not.1 h0).trans h0'.symm)
  obtain ⟨a, ⟨ha, hfa⟩, hmax⟩ := hS.exists_minimalFor (fun a k ↦ prefixSum k a) S ⟨a₀, ha₀⟩
  have key := constantTerm_add_apply_eq hϖ hπ (f := f) (f' := f') fun b hb hab hba ↦ by
    by_contra hfb
    have hle := (majorizes_iff_prefixSum_of_monotone ha hb).1 hab
    exact hba <| ((majorizes_iff_prefixSum_of_monotone hb ha).2
      ⟨hmax ⟨hb, hfb⟩ hle.1, hle.2.symm⟩).eq_of_monovary hab (hb.monovary ha)
  rw [h a ha] at key
  exact hfa (add_left_cancel key).symm

section Indicator

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The constant terms of the indicator function of a double coset are compatible with homomorphisms
of the coefficients. -/
theorem map_constantTerm_indicatorDoubleCoset {B m : Type*} [CommSemiring B] [Fintype m]
    [LinearOrder m] (f : A →+* B) (π : Kˣ) (g : GL m K)
    [(ConjAct.toConjAct g • integralGL R K m).IsFiniteRelIndex (integralGL R K m)] (a : m → ℤ) :
    f (constantTerm π (indicatorDoubleCoset (integralGL R K m) A g) a) =
      constantTerm π (indicatorDoubleCoset (integralGL R K m) B g) a := by
  classical
  rw [constantTerm_apply, constantTerm_apply, ← AddMonoidHom.coe_ofClass, AddMonoidHom.map_finsum _
    ((indicatorDoubleCoset (integralGL R K m) A g).finite_support_apply_mul_out _ _)]
  simp [Set.indicator_apply, apply_ite f]

variable {b : Fin n → ℤ} [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) •
  integralGL R K (Fin n)).IsFiniteRelIndex (integralGL R K (Fin n))]

private theorem eq_comp_sort_of_indicatorDoubleCoset_apply_diagGL_zpow_ne_zero (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {c : Fin n → ℤ} (hc : Monotone c)
    (h : indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)
      (GeneralLinearGroup.diagonal fun i ↦ π ^ c i) ≠ 0) : c = b ∘ Tuple.sort b :=
  (GeneralLinearGroup.cartanExponents_diagGL_zpow hϖ hπ hc).symm.trans <|
    GeneralLinearGroup.cartanExponents_eq_comp_sort_of_mem_doubleCoset hϖ hπ
      (support_indicatorDoubleCoset_subset _ A _ h)

/-- The constant term of the indicator function of `GL_n(R) ϖ ^ b GL_n(R)` at the increasing
rearrangement of `b` is `1`. -/
theorem constantTerm_indicatorDoubleCoset_comp_sort (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) (b ∘ Tuple.sort b) = 1 := by
  rw [constantTerm_eq_apply hϖ hπ fun c hc _ hcb ↦ by_contra fun h ↦
    hcb (eq_comp_sort_of_indicatorDoubleCoset_apply_diagGL_zpow_ne_zero hϖ hπ hc h),
    coe_indicatorDoubleCoset, Set.indicator_of_mem ?_, Pi.one_apply]
  have h := permutationGL_mul_diagGL_mul_inv (Tuple.sort b)⁻¹ fun i ↦ π ^ b i
  rw [inv_inv] at h
  exact DoubleCoset.mem_doubleCoset.2 ⟨_, permutationGL_mem_integralGL _, _,
    inv_mem (permutationGL_mem_integralGL (Tuple.sort b)⁻¹), h.symm⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The constant term of the indicator function of `GL_m(R) ϖ ^ b GL_m(R)` at `a` does not change
when the same integer is added to all the entries of `a` and `b`. -/
theorem constantTerm_indicatorDoubleCoset_add_const {m : Type*} [Fintype m] [LinearOrder m]
    (a b : m → ℤ) (c : ℤ)
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ b i) •
      integralGL R K m).IsFiniteRelIndex (integralGL R K m)]
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i ↦ π ^ (b i + c)) •
      integralGL R K m).IsFiniteRelIndex (integralGL R K m)] :
    constantTerm π (indicatorDoubleCoset (integralGL R K m) A
        (GeneralLinearGroup.diagonal fun i ↦ π ^ (b i + c))) (fun i ↦ a i + c) =
      constantTerm π (indicatorDoubleCoset (integralGL R K m) A
        (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) a := by
  classical
  rw [constantTerm_apply, constantTerm_apply]
  refine finsum_congr fun u ↦ ?_
  simp only [coe_indicatorDoubleCoset, Set.indicator_apply]
  refine if_congr ?_ rfl rfl
  rw [diagGL_zpow_add_const, diagGL_zpow_add_const, mul_assoc,
    DoubleCoset.mul_mem_doubleCoset_mul_iff_of_mem_center (scalar_mem_center _)]

/-- For monotone `b`, the constant term of the indicator function of `GL_n(R) ϖ ^ b GL_n(R)` at `b`
itself is `1`. -/
theorem constantTerm_indicatorDoubleCoset_self (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hb : Monotone b) :
    constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) b = 1 := by
  have h := constantTerm_indicatorDoubleCoset_comp_sort (A := A) (b := b) hϖ hπ
  rwa [Tuple.unique_monotone (τ := 1) (Tuple.monotone_sort b) hb] at h

/-- The constant term of the indicator function of `GL_n(R) ϖ ^ b GL_n(R)` at `a` vanishes unless
`a` is majorized by `b`. -/
theorem majorizes_of_constantTerm_indicatorDoubleCoset_ne_zero (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {a : Fin n → ℤ}
    (h : constantTerm π (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)) a ≠ 0) : Majorizes a b := by
  obtain ⟨c, hc, hac, hne⟩ := exists_monotone_of_constantTerm_ne_zero hϖ hπ h
  rwa [eq_comp_sort_of_indicatorDoubleCoset_apply_diagGL_zpow_ne_zero hϖ hπ hc hne,
    majorizes_comp_perm_right_iff] at hac

end Indicator

section Equiv

variable {A : Type*} [CommRing A]

/-- The constant terms at monotone exponents, as a finitely supported function. -/
private noncomputable def constantTermMonotone (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (integralGL R K (Fin n)).HeckeFunctionAlgebra A →ₗ[A] {a : Fin n → ℤ // Monotone a} →₀ A where
  toFun f := Finsupp.ofSupportFinite (fun a ↦ constantTerm π f a)
    ((finite_support_constantTerm hϖ.not_isUnit hπ f).preimage Subtype.val_injective.injOn)
  map_add' f f' := Finsupp.ext fun a ↦ congrFun (map_add (constantTerm π) f f') a
  map_smul' c f := Finsupp.ext fun a ↦ congrFun (map_smul (constantTerm π) c f) a

private theorem constantTermMonotone_apply (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) (a : {a : Fin n → ℤ // Monotone a}) :
    constantTermMonotone hϖ hπ f a = constantTerm π f a :=
  congrFun Finsupp.ofSupportFinite_coe a

private theorem constantTermMonotone_bijective [Ring.HasFiniteQuotients R] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    Function.Bijective (constantTermMonotone (A := A) (n := n) hϖ hπ) := by
  refine ⟨fun f f' h ↦ eq_of_constantTerm_eq hϖ hπ fun a ha ↦ ?_, LinearMap.range_eq_top.1 ?_⟩
  · simpa only [constantTermMonotone_apply] using DFunLike.congr_fun h ⟨a, ha⟩
  -- The indicator of the double coset of `ϖ ^ b` has constant term `1` at `b`. Its other nonzero
  -- constant terms at monotone exponents are at exponents which majorize fewer tuples than `b`.
  let v (b : {a : Fin n → ℤ // Monotone a}) := constantTermMonotone hϖ hπ
    (indicatorDoubleCoset (integralGL R K (Fin n)) A
      (GeneralLinearGroup.diagonal fun i ↦ π ^ b.val i))
  refine Finsupp.basisSingleOne.eq_top_of_mem_of_sub_smul_mem_span_image_apply_lt
    (fun b ↦ {a : Fin n → ℤ | Majorizes a b.val}.ncard) (v := v) (u := 1)
    (fun _ ↦ isUnit_one) (fun b ↦ ?_) fun b ↦ LinearMap.mem_range_self _ _
  have hvb : v b b = 1 := (constantTermMonotone_apply hϖ hπ _ b).trans
    (constantTerm_indicatorDoubleCoset_self hϖ hπ b.property)
  rw [Finsupp.coe_basisSingleOne, ← Finsupp.supported_eq_span_single, Pi.one_apply, one_smul,
    ← hvb]
  refine Finsupp.sub_single_mem_supported A (v b) b fun a ha ↦ or_iff_not_imp_right.2 fun hab ↦ ?_
  rw [Finsupp.mem_support_iff, constantTermMonotone_apply] at ha
  have hmaj := majorizes_of_constantTerm_indicatorDoubleCoset_ne_zero hϖ hπ ha
  exact Set.ncard_lt_ncard ⟨fun c hc ↦ Majorizes.trans hc hmaj, fun hsub ↦
    hab (Subtype.ext (hmaj.eq_of_monovary (hsub (Majorizes.refl b.val))
      (a.property.monovary b.property)))⟩ (finite_setOf_majorizes b.val)

/-- **The unnormalized Satake isomorphism for `GL_n`, on underlying modules.** Over a discrete
valuation ring with finite quotients and any commutative ring `A` of coefficients, sending a
spherical function to its constant terms at monotone exponents is an `A`-linear equivalence from
the spherical Hecke algebra to the finitely supported functions on monotone exponents. -/
noncomputable def constantTermMonotoneEquiv [Ring.HasFiniteQuotients R]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (integralGL R K (Fin n)).HeckeFunctionAlgebra A ≃ₗ[A] ({a : Fin n → ℤ // Monotone a} →₀ A) :=
  .ofBijective (constantTermMonotone hϖ hπ) (constantTermMonotone_bijective hϖ hπ)

/-- The value of `constantTermMonotoneEquiv` at `a` is the constant term at `a`. -/
@[simp]
theorem constantTermMonotoneEquiv_apply [Ring.HasFiniteQuotients R]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (f : (integralGL R K (Fin n)).HeckeFunctionAlgebra A) (a : {a : Fin n → ℤ // Monotone a}) :
    constantTermMonotoneEquiv hϖ hπ f a = constantTerm π f a :=
  constantTermMonotone_apply hϖ hπ f a

end Equiv

end HeckeRing.GLn
