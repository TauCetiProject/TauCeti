/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.SpanSingleton
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Inclusion
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.TopHomology
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic

/-!
# The cohomology ring of complex projective space

Let `k` be a commutative ring. The cohomology of `CPⁿ` with coefficients in `k` is free of rank one
in the even degrees `0, 2, …, 2n` and vanishes otherwise
(`TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf`,
`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd`). This file computes its cup
products (Hatcher, Theorem 3.12): for a class `a` generating `H²(CPⁿ; k)`, the power `aⁱ`
generates `H²ⁱ(CPⁿ; k)` for every `i ≤ n`
(`TauCeti.ComplexProjectiveSpace.span_of_one_pow_apply_eq_top`), so the even cohomology ring is a
truncated polynomial ring:

`k[X] / (X ^ (n + 1)) ≃ₐ[k] ⨁ i, H²ⁱ(CPⁿ; k)`, `X ↦ a`

(`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`). The ring on the right is the
commutative ring of even-degree classes with the cup product
(`TopCat.evenSingularCohomologyGCommRing`), graded by half the degree, and the cohomology is that
of singular chains with coefficients in `k`. For `k = ℤ` this is `H*(CPⁿ; ℤ) ≅ ℤ[a] / (aⁿ⁺¹)` with
`|a| = 2`.

## The argument

A class of `H²ⁱ(CPⁿ; k)`, `i ≤ n`, generates this free module of rank one exactly when its
evaluation on the generator of `H₂ᵢ(CPⁿ; k)` is a unit
(`TauCeti.ComplexProjectiveSpace.span_singleton_eq_top_iff_isUnit`). Three inputs then determine
the products.

* **Restriction.** The inclusion `CPⁿ → CPⁿ⁺¹` is `(2n + 1)`-connected, so restriction is an
  isomorphism on `Hᵐ` for `m ≤ 2n`
  (`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_inclusion`). It is a ring
  homomorphism, so it carries the powers of a generator of `H²(CPⁿ⁺¹; k)` to the powers of a
  generator of `H²(CPⁿ; k)`, and generators to generators in degrees at most `2n`.
* **Poincaré duality.** `CPⁿ` is a closed manifold with a homological orientation, since
  `H₂ₙ(CPⁿ; ℤ) ≅ ℤ` is nonzero. Capping with its fundamental class over `k` is an isomorphism
  `H²ⁱ(CPⁿ; k) → H₂ⱼ(CPⁿ; k)` for `i + j = n`
  (`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_fundamentalClassOver`), and
  `⟨x ⌣ y, [CPⁿ]⟩ = ⟨y, [CPⁿ] ⌢ x⟩`. If `x` and `y` are generators, `[CPⁿ] ⌢ x` generates
  `H₂ⱼ(CPⁿ; k)` and the Kronecker map identifies `H²ʲ(CPⁿ; k)` with the dual of this free module
  of rank one, so this pairing is a unit. Hence the cup product of generators of complementary
  degrees generates the top cohomology. No field or hereditary hypothesis on `k` is needed.
* **Induction over `n`.** If `aⁱ` generates `H²ⁱ` for `i ≤ n` on `CPⁿ`, restriction gives the
  same on `CPⁿ⁺¹`, and duality makes `aⁿ⁺¹ = aⁿ ⌣ a` a generator of the top cohomology of
  `CPⁿ⁺¹`. The degree-zero power `a⁰ = 1` generates `H⁰` since `CPⁿ` is path connected.

## Main results

* `TauCeti.ComplexProjectiveSpace.span_singleton_eq_top_iff_isUnit`: the generators of
  `H²ⁱ(CPⁿ; k)`, for `i ≤ n`, are the classes whose evaluation is a unit.
* `TauCeti.ComplexProjectiveSpace.span_singularCup_eq_top`: the cup product of generators of
  complementary degrees generates `H²ⁿ(CPⁿ; k)`.
* `TauCeti.ComplexProjectiveSpace.span_of_one_pow_apply_eq_top`: the power `aⁱ` of a generator
  `a` of `H²(CPⁿ; k)` generates `H²ⁱ(CPⁿ; k)` for `i ≤ n`.
* `TauCeti.ComplexProjectiveSpace.of_one_pow_eq_zero`: `aⁱ = 0` for `i > n`.
* `TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`:
  `k[X] / (X ^ (n + 1)) ≃ₐ[k] ⨁ i, H²ⁱ(CPⁿ; k)`, sending `X` to `a`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.12, and Section 3.3, Theorem 3.30 and Proposition 3.38.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Polynomial Module AlgebraicTopology

namespace TauCeti.ComplexProjectiveSpace

variable {k : Type} [CommRing k] {n : ℕ}

/-- The cohomology `H²ⁱ(CPⁿ; k)` of `CPⁿ` in the even degree `2 i`, with coefficients in a
commutative ring `k`, as a type: the graded piece of index `i` of the even cohomology ring
`⨁ i, H²ⁱ(CPⁿ; k)` (`TopCat.evenSingularCohomologyGCommRing`). -/
abbrev EvenCohomology (k : Type) [CommRing k] (n i : ℕ) : Type :=
  (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (𝟙_ (ModuleCat.{0} k)) k
    (𝟙_ (ModuleCat.{0} k)) (2 * i)

/-! ### Generators of the cohomology of `CPⁿ` -/

/-- **The generators of `H²ⁱ(CPⁿ; k)`.** For `i ≤ n`, a class generates the free module
`H²ⁱ(CPⁿ; k)` of rank one exactly when its evaluation on the generator of `H₂ᵢ(CPⁿ; k)`
(`TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf`) is a unit. -/
theorem span_singleton_eq_top_iff_isUnit {i : ℕ} (hi : i ≤ n) {x : EvenCohomology k n i} :
    k ∙ x = ⊤ ↔ IsUnit (singularCohomologyEquivSelf k (ModuleCat.of k k) hi x) :=
  LinearEquiv.span_singleton_eq_top_iff_isUnit _

/-- For `i ≤ n`, the free module `H²ⁱ(CPⁿ; k)` of rank one has a generator. -/
theorem exists_span_singleton_eq_top {i : ℕ} (hi : i ≤ n) :
    ∃ x : EvenCohomology k n i, k ∙ x = ⊤ :=
  ⟨(singularCohomologyEquivSelf k (ModuleCat.of k k) hi).symm 1,
    (span_singleton_eq_top_iff_isUnit hi).2 (by
      rw [LinearEquiv.apply_symm_apply]
      exact isUnit_one)⟩

/-- The unit class `1 ∈ H⁰(CPⁿ; k)` generates `H⁰(CPⁿ; k)`, since `CPⁿ` is path connected. -/
private theorem span_singularCohomologyZeroOne :
    k ∙ (TopCat.of (ComplexProjectiveSpace n)).singularCohomologyZeroOne (k := k) = ⊤ :=
  (LinearEquiv.span_singleton_eq_top_iff_isUnit (singularCohomologyZeroEvalEquiv
    (Classical.arbitrary (ComplexProjectiveSpace n)))).2 (by
      rw [singularCohomologyZeroEvalEquiv_apply,
        singularCohomologyZeroEval_singularCohomologyZeroOne]
      exact isUnit_one)

/-- Restriction along the inclusion `CPⁿ → CPⁿ⁺¹` carries a class of degree `2 i ≤ 2 n` to a
generator exactly when the class is a generator. -/
private theorem span_singularCohomologyMap_inclusion_eq_top_iff {i : ℕ} (hi : i ≤ n)
    {x : EvenCohomology k (n + 1) i} :
    k ∙ TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) (2 * i) x = ⊤ ↔
      k ∙ x = ⊤ := by
  have := isIso_singularCohomologyMap_inclusion k k (ModuleCat.of k k) (n := n) (m := 2 * i)
    (by omega)
  exact LinearEquiv.span_singleton_apply_eq_top_iff
    (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (inclusion n)) (2 * i))).toLinearEquiv

/-! ### Poincaré duality -/

/-- `CPⁿ` has a homological orientation: it is a compact connected manifold of dimension `2 n`
whose top integral homology `H₂ₙ(CPⁿ; ℤ) ≅ ℤ` is nonzero. -/
private theorem nonempty_homologicalOrientation (n : ℕ) (hn : finrank ℝ (Fin n → ℂ) = 2 * n) :
    Nonempty (HomologicalOrientation (ComplexProjectiveSpace n) (Fin n → ℂ) (2 * n)) := by
  rw [← nontrivial_singularHomology_iff_nonempty_homologicalOrientation hn]
  exact (singularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := n) le_rfl).toLinearEquiv
    |>.nontrivial_congr.2 inferInstance

/-- **The cup product of generators of complementary degrees generates the top cohomology of
`CPⁿ`.** For `i + j = n`, if `x` generates `H²ⁱ(CPⁿ; k)` and `y` generates `H²ʲ(CPⁿ; k)`, then
`x ⌣ y` generates `H²ⁿ(CPⁿ; k)`. By Poincaré duality, capping `x` with the fundamental class
gives a generator of `H₂ⱼ(CPⁿ; k)`, on which `y` takes a unit value; this value is the evaluation
of `x ⌣ y` on the fundamental class. -/
theorem span_singularCup_eq_top {i j : ℕ} {x : EvenCohomology k (i + j) i}
    {y : EvenCohomology k (i + j) j} (hx : k ∙ x = ⊤) (hy : k ∙ y = ⊤) :
    (k ∙ (TopCat.of (ComplexProjectiveSpace (i + j))).singularCup k (λ_ _).inv (λ_ _).hom
      (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm x y) = ⊤ := by
  set X := TopCat.of (ComplexProjectiveSpace (i + j))
  have hn : finrank ℝ (Fin (i + j) → ℂ) = 2 * (i + j) := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  obtain ⟨o⟩ := nonempty_homologicalOrientation (i + j) hn
  set μ := o.fundamentalClassOver hn k
  have h : 2 * i + 2 * j = 2 * (i + j) := (mul_add 2 i j).symm
  -- Capping with `μ` is an isomorphism `H²ⁱ ≅ H₂ⱼ`, so `μ ⌢ x` generates `H₂ⱼ ≅ k`.
  have hcap : k ∙ X.singularCapLinearMap k h μ x = ⊤ :=
    (LinearEquiv.span_singleton_apply_eq_top_iff (LinearEquiv.ofBijective _
      (o.bijective_singularCapLinearMap_fundamentalClassOver hn k h))).2 hx
  let ψ := (singularHomologyIso (ModuleCat.of k k) (n := i + j) (i := j) (by omega)).toLinearEquiv
  have hu : IsUnit (ψ (X.singularCapLinearMap k h μ x)) :=
    ψ.span_singleton_eq_top_iff_isUnit.1 hcap
  have hc : X.singularCapLinearMap k h μ x = ψ (X.singularCapLinearMap k h μ x) • ψ.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  -- So `⟨x ⌣ y, μ⟩ = ⟨y, μ ⌢ x⟩` is a unit times the evaluation of `y`, which is a unit.
  have hP : IsUnit (X.singularCupPairing k h μ x y) := by
    rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap, hc, map_smul,
      smul_eq_mul]
    refine hu.mul ?_
    have := (span_singleton_eq_top_iff_isUnit (n := i + j) (by omega)).1 hy
    rwa [singularCohomologyEquivSelf_apply] at this
  -- This pairing is the evaluation of `x ⌣ y` on `μ`, a linear form on `H²⁽ⁱ⁺ʲ⁾ ≅ k`.
  rw [TopCat.singularCupPairing_apply] at hP
  exact LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top
    ({ toFun := fun z ↦ (X.singularKronecker k (2 * (i + j)) z).hom μ
       map_add' := fun _ _ ↦ (by simp)
       map_smul' := fun _ _ ↦ (by simp) } : EvenCohomology k (i + j) (i + j) →ₗ[k] k)
    (singularCohomologyEquivSelf k (ModuleCat.of k k) (i := i + j) le_rfl) (LinearEquiv.refl k k)
    (Ideal.span_singleton_eq_top.2 hP)

/-! ### The powers of a generator of `H²(CPⁿ; k)` -/

/-- The power `a⁰ = 1` of a class of degree two is the unit class, which generates `H⁰(CPⁿ; k)`. -/
private theorem span_of_one_pow_zero_apply (a : EvenCohomology k n 1) :
    k ∙ (of (EvenCohomology k n) 1 a ^ 0) 0 = ⊤ := by
  rw [pow_zero, TopCat.one_evenSingularCohomology, of_eq_same]
  exact span_singularCohomologyZeroOne

/-- Restricting along `CPⁿ → CPⁿ⁺¹` carries the power `aᵈ` of a class of degree two to the power
of its restriction. -/
private theorem singularCohomologyMap_inclusion_of_one_pow_apply (a : EvenCohomology k (n + 1) 1)
    (d : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) (2 * d)
        ((of (EvenCohomology k (n + 1)) 1 a ^ d) d) =
      (of (EvenCohomology k n) 1
        (TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) (2 * 1) a) ^ d) d := by
  have h := congrArg (TopCat.evenSingularCohomologyAlgHom (k := k) (TopCat.ofHom (inclusion n)))
    (of_one_pow_eq_of_apply a d)
  rw [map_pow, TopCat.evenSingularCohomologyAlgHom_of, TopCat.evenSingularCohomologyAlgHom_of] at h
  rw [h, of_eq_same]

/-- **The powers of a generator of `H²(CPⁿ; k)` generate the even cohomology** (Hatcher,
Theorem 3.12): if `a` generates `H²(CPⁿ; k)` (for `n = 0` this group vanishes and `a = 0`), then
for every `d ≤ n` the power `aᵈ` in the even cohomology ring generates `H²ᵈ(CPⁿ; k)`. -/
theorem span_of_one_pow_apply_eq_top :
    ∀ {n : ℕ} {a : EvenCohomology k n 1}, k ∙ a = ⊤ → ∀ {d : ℕ}, d ≤ n →
      k ∙ (of (EvenCohomology k n) 1 a ^ d) d = ⊤
  | 0, a, _, d, hd => by
    obtain rfl : d = 0 := by omega
    exact span_of_one_pow_zero_apply a
  | n + 1, a, ha, d, hd => by
    -- In degrees `2 d ≤ 2 n`, restriction to `CPⁿ` is an isomorphism compatible with powers.
    have hlow : ∀ {d : ℕ}, d ≤ n → k ∙ (of (EvenCohomology k (n + 1)) 1 a ^ d) d = ⊤ := by
      intro d hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · exact span_of_one_pow_zero_apply a
      rw [← span_singularCohomologyMap_inclusion_eq_top_iff hd,
        singularCohomologyMap_inclusion_of_one_pow_apply]
      exact span_of_one_pow_apply_eq_top
        ((span_singularCohomologyMap_inclusion_eq_top_iff (by omega)).2 ha) hd
    rcases Nat.lt_or_ge d (n + 1) with hd' | hd'
    · exact hlow (by omega)
    -- In the top degree, `aⁿ⁺¹ = aⁿ ⌣ a` is a cup product of generators of complementary degrees.
    obtain rfl : d = n + 1 := by omega
    rw [pow_succ, of_one_pow_eq_of_apply a n, TopCat.of_mul_of_evenSingularCohomology, of_eq_same]
    exact span_singularCup_eq_top (hlow le_rfl) ha

/-- The cohomology of `CPⁿ` vanishes above degree `2 n`. -/
private theorem subsingleton_evenCohomology {d : ℕ} (hd : n < d) :
    Subsingleton (EvenCohomology k n d) :=
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_lt (n := n) (k := k)
    (ModuleCat.of k k) (ModuleCat.of k k) (m := 2 * d) (by omega))

/-- The powers `aᵈ` of a class of degree two vanish for `d > n`, since the cohomology of `CPⁿ`
vanishes above degree `2 n`. -/
theorem of_one_pow_eq_zero (a : EvenCohomology k n 1) {d : ℕ} (hd : n < d) :
    of (EvenCohomology k n) 1 a ^ d = 0 := by
  have := subsingleton_evenCohomology (k := k) hd
  rw [of_one_pow_eq_of_apply, Subsingleton.elim ((of _ 1 a ^ d) d) 0, map_zero]

/-- For a generator `a` of `H²(CPⁿ; k)`, the power `aᵈ` vanishes exactly when `d > n`, provided
`k` is nontrivial. -/
theorem of_one_pow_eq_zero_iff [Nontrivial k] {a : EvenCohomology k n 1} (ha : k ∙ a = ⊤)
    {d : ℕ} :
    of (EvenCohomology k n) 1 a ^ d = 0 ↔ n < d := by
  refine ⟨fun h ↦ not_le.1 fun hd ↦ ?_, of_one_pow_eq_zero a⟩
  have hu := (span_singleton_eq_top_iff_isUnit hd).1 (span_of_one_pow_apply_eq_top ha hd)
  rw [h, DirectSum.zero_apply, map_zero] at hu
  exact not_isUnit_zero hu

/-! ### The cohomology ring -/

/-- The polynomials in a generator `a` of `H²(CPⁿ; k)` exhaust the even cohomology ring: every
class of degree `2 d ≤ 2 n` is a multiple of `aᵈ`, and there are no classes above degree `2 n`. -/
theorem surjective_aeval_of_one {a : EvenCohomology k n 1} (ha : k ∙ a = ⊤) :
    Function.Surjective (aeval (R := k) (of (EvenCohomology k n) 1 a)) := by
  refine DirectSum.surjective_aeval_of_one fun d ↦ ?_
  by_cases hd : d ≤ n
  · exact span_of_one_pow_apply_eq_top ha hd
  · have := subsingleton_evenCohomology (k := k) (not_le.1 hd)
    exact Subsingleton.elim _ _

/-- The relations among the powers of a generator `a` of `H²(CPⁿ; k)` are the multiples of
`a ^ (n + 1) = 0`: the kernel of evaluation at `a` is generated by `X ^ (n + 1)`. -/
theorem ker_aeval_of_one {a : EvenCohomology k n 1} (ha : k ∙ a = ⊤) :
    RingHom.ker (aeval (R := k) (of (EvenCohomology k n) 1 a)) = Ideal.span {X ^ (n + 1)} := by
  have hmon : (X ^ (n + 1) : k[X]).Monic := monic_X_pow _
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hp
    rw [← modByMonic_eq_zero_iff_dvd hmon]
    have hdeg : (p %ₘ X ^ (n + 1)).natDegree < n + 1 := by
      nontriviality k
      simpa using natDegree_modByMonic_lt p hmon fun h ↦ by simpa using congrArg natDegree h
    have hr : aeval (of (EvenCohomology k n) 1 a) (p %ₘ X ^ (n + 1)) = 0 := by
      rw [modByMonic_eq_sub_mul_div p (X ^ (n + 1)), map_sub, map_mul, hp, aeval_X_pow,
        of_one_pow_eq_zero a (Nat.lt_succ_self n), zero_mul, sub_zero]
    ext d
    rw [coeff_zero]
    by_cases hd : d ≤ n
    · -- The component of degree `d` of the evaluation is `p_d • aᵈ`, and `aᵈ` is a generator.
      have hc := DirectSum.aeval_of_one_apply a (p %ₘ X ^ (n + 1)) d
      rw [hr, DirectSum.zero_apply] at hc
      have hu := (span_singleton_eq_top_iff_isUnit hd).1 (span_of_one_pow_apply_eq_top ha hd)
      have := congrArg (singularCohomologyEquivSelf k (ModuleCat.of k k) hd) hc
      rw [map_zero, map_smul, smul_eq_mul] at this
      exact hu.mul_left_eq_zero.1 this.symm
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨q, rfl⟩
    rw [map_mul, aeval_X_pow, of_one_pow_eq_zero a (Nat.lt_succ_self n), zero_mul]

/-- **The cohomology ring of `CPⁿ` is a truncated polynomial ring** (Hatcher, Theorem 3.12): for a
commutative ring `k` and a generator `a` of `H²(CPⁿ; k)`, evaluating polynomials at `a` is an
isomorphism of `k`-algebras `k[X] / (X ^ (n + 1)) ≃ ⨁ i, H²ⁱ(CPⁿ; k)` onto the even cohomology
ring. The odd cohomology of `CPⁿ` vanishes
(`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd`). For `k = ℤ` this is
`H*(CPⁿ; ℤ) ≅ ℤ[a] / (aⁿ⁺¹)`. -/
def evenSingularCohomologyAlgEquiv {a : EvenCohomology k n 1} (ha : k ∙ a = ⊤) :
    (k[X] ⧸ Ideal.span {(X : k[X]) ^ (n + 1)}) ≃ₐ[k] ⨁ i, EvenCohomology k n i :=
  (Ideal.quotientEquivAlgOfEq k (ker_aeval_of_one ha).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_aeval_of_one ha))

/-- The isomorphism `k[X] / (X ^ (n + 1)) ≃ ⨁ i, H²ⁱ(CPⁿ; k)` evaluates a polynomial at `a`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_mk {a : EvenCohomology k n 1} (ha : k ∙ a = ⊤)
    (p : k[X]) :
    evenSingularCohomologyAlgEquiv ha (Ideal.Quotient.mk _ p) =
      aeval (of (EvenCohomology k n) 1 a) p := by
  rw [evenSingularCohomologyAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

end TauCeti.ComplexProjectiveSpace
