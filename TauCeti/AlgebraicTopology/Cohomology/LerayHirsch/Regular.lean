/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Regular
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.ComplexProjective
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Product
import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.AlgebraicTopology.Cohomology.Cup.Even
import TauCeti.AlgebraicTopology.Cohomology.Cup.Prod
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Restriction
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Regular classes and the Leray–Hirsch theorem

The Leray–Hirsch theorem describes the cohomology of a bundle by that of its base and its fibre.
This file uses it to show that a class is not a zero divisor when its restriction to the fibres, or
to one slice of a product, is suitably regular: in a range of degrees for a bundle with fibre `CPᴺ`,
and in all degrees for a product with a space whose homology is free of finite rank.

## Classes of a `CPᴺ`-bundle that are not zero divisors

Let `p : E ⟶ B` be a bundle with fibre `CPᴺ`, trivial over the members of a finite cover of `B`, and
let `c ∈ H²(E; k)` restrict on every fibre to a generator. By the Leray–Hirsch theorem every class
of `E` is a combination `∑_{i ≤ N} p^* b_i ⌣ cⁱ` with unique coefficients in the cohomology of the
base. Then a class

`e = p^* b_d ⌣ cᵈ + p^* b_{d-1} ⌣ cᵈ⁻¹ + ⋯ + p^* b_0`

of degree `2 d` is not a zero divisor, in the range of degrees where there is no relation between
the powers of `c`, as soon as its leading coefficient `b_d ∈ H⁰(B; k)` is not a zero divisor: if cup
product with `b_d` is injective on the cohomology of `B` in degrees at most `m`, and
`2 d + m ≤ 2 N`, then `z ↦ e ⌣ z` is injective on `Hᵐ(E; k)`
(`TopCat.injective_singularCup_lerayHirsch_singularCohomologyPow`). The lower coefficients play no
role. The bound on the degree cannot be dropped, since `cᴺ⁺¹ = 0` on `CPᴺ` itself.

The leading coefficient is read off on the fibres, where `e` restricts to `b_d(x) cᵈ`. So the
hypothesis holds in the following two cases.

* The class `e` restricts on every fibre to a generator of its `H²ᵈ`. Then `b_d` is invertible,
  for every such bundle, with no connectedness or torsion hypothesis on the base, and every
  commutative ring of coefficients.
* The base is path connected and `e` restricts on one fibre to `r cᵈ`, where the scalar `r` acts
  injectively on the cohomology of `B` in degrees at most `m`. Then `b_d = r`. For `ℤ`-coefficients
  and `B` with torsion-free cohomology this asks only that `r ≠ 0`.

The second case is the form in which Atiyah and Bott use the criterion: for a circle acting on a
complex vector bundle over a space that it fixes, the equivariant Euler class restricts over a point
to the product of the weights times a power of the generator of `H²(BS¹)`, and so it is not a zero
divisor when no weight vanishes.

**The proof.** A family `(b_i)` is regarded as the polynomial `∑ b_i Xⁱ` over the cohomology ring of
`B`. The class `c` has even degree, so it is central, and the Leray–Hirsch map is evaluation at `c`.
As long as the total degree is at most `2 N`, a product of two such polynomials has no term above
`Xᴺ`, so injectivity of the Leray–Hirsch map shows that it vanishes if its value does. Its leading
coefficient is then `b_d` times the leading coefficient of the second factor, which must vanish.

## Regular classes on a product are detected on a slice

Let `k` be a commutative ring, let `X` be any space, and let `Y` be a path-connected space whose
homology with coefficients in `k` is free of finite rank in every degree. If a class
`c ∈ Hᵐ(X × Y; k)` restricts on one slice `X × {y}` to a regular element of the cohomology ring
`H*(X; k)`, then `c` is a regular element of `H*(X × Y; k)`
(`TopCat.isRegular_of_isRegular_singularCohomologyMap_slice`).

By the Leray–Hirsch theorem `H*(X × Y; k)` is a free module over `H*(X; k)` on the pullbacks of a
basis of `H*(Y; k)`. Filter it by the degree in `Y`. The class `c` is the pullback of its
restriction to the slice up to terms of positive degree in `Y`, so on the graded pieces of the
filtration the product with `c` is, up to sign, the product of each coefficient with that
restriction, and hence injective.

Atiyah and Bott use this to show that equivariant Euler classes over a fixed component `Y` of a
torus action, which are classes on `BT × Y`, are not zero divisors: the restriction to `BT × {y}` is
a product of weights.

## Main results

* `TopCat.injective_singularCup_lerayHirsch_singularCohomologyPow`: a class whose leading
  coefficient has injective cup product is not a zero divisor.
* `TopCat.injective_singularCup_of_span_eq_top_of_trivializations_complexProjectiveSpace`: a class
  generating the cohomology of the fibres is not a zero divisor.
* `TopCat.injective_singularCup_of_isSMulRegular_of_trivializations_complexProjectiveSpace`: over a
  path-connected base, a class restricting on one fibre to a regular multiple of `cᵈ` is not a zero
  divisor.
* `TopCat.injective_singularCup_tensorObj_complexProjectiveSpace`: the same for a product
  `X × CPᴺ`.
* `TopCat.isRegular_of_isRegular_singularCohomologyMap_slice`: a class on `X × Y` is regular if its
  restriction to a slice `X × {y}` is, for `Y` path connected with homology free of finite rank in
  every degree.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society of London A 308 (1983), 523–615, §13 (Proposition 13.4 and its
  proof).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 4.D
  (Theorem 4D.1, the Leray–Hirsch theorem).
-/

public section

noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open scoped DirectSum

universe w u

namespace TopCat

section Polynomial

open scoped Polynomial

variable {k : Type w} [CommRing k]

/-- `Hⁿ(X; k)`, as a type. -/
private abbrev Coh (k : Type w) [CommRing k] (X : TopCat.{w}) (n : ℕ) : Type w :=
  X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n

/-- The cohomology ring `H*(X; k)`. -/
private abbrev CohRing (k : Type w) [CommRing k] (X : TopCat.{w}) : Type w :=
  ⨁ n, Coh k X n

/-- The indices of the summands of the source of the Leray–Hirsch map of `1, c, …, cᴺ`. -/
private abbrev PowIndex (N n : ℕ) : Type :=
  Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, {i : ℕ // i ≤ N ∧ 2 * i = pq.val.1}

/-- The source of the Leray–Hirsch map of `1, c, …, cᴺ` in degree `n`. -/
private abbrev PowSource (k : Type w) [CommRing k] (B : TopCat.{w}) (N n : ℕ) : Type w :=
  ⨁ j : PowIndex N n, Coh k B (j.1.val.2)

variable {E B : TopCat.{w}} {N : ℕ}

/-- The family `(b_i)` as the polynomial `∑ b_i Xⁱ` over the cohomology ring of the base. -/
private def toPolynomial (N n : ℕ) : PowSource k B N n →+ (CohRing k B)[X] :=
  DirectSum.toAddMonoid fun j ↦ (Polynomial.monomial j.2.val).toAddMonoidHom.comp
    (DirectSum.of (Coh k B) j.1.val.2)

private theorem toPolynomial_of (n : ℕ) (j : PowIndex N n) (b : Coh k B (j.1.val.2)) :
    toPolynomial N n (DirectSum.of (fun j : PowIndex N n ↦ Coh k B (j.1.val.2)) j b) =
      Polynomial.monomial j.2.val (DirectSum.of (Coh k B) j.1.val.2 b) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The coefficients of the polynomial are the members of the family. -/
private theorem coeff_toPolynomial {n i q : ℕ} (h : 2 * i + q = n) (hi : i ≤ N)
    (x : PowSource k B N n) :
    (toPolynomial N n x).coeff i =
      DirectSum.of (Coh k B) q (x ⟨⟨(2 * i, q), h⟩, ⟨i, hi, rfl⟩⟩) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, Polynomial.coeff_add, hx, hy, DirectSum.add_apply, map_add]
  | of j b =>
    rw [toPolynomial_of]
    obtain ⟨⟨⟨d, q'⟩, h'⟩, ⟨i', hi', hd⟩⟩ := j
    dsimp only at h' hd b ⊢
    subst hd
    by_cases hii : i' = i
    · subst hii
      obtain rfl : q' = q := by omega
      rw [Polynomial.coeff_monomial_same, DirectSum.of_eq_same]
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hii),
        DirectSum.of_eq_of_ne _ _ _ fun he ↦ hii ?_, map_zero]
      have := congrArg (fun j : PowIndex N n ↦ j.1.val.1) he
      dsimp only at this
      omega

private theorem coeff_toPolynomial_eq_zero {n i : ℕ} (h : n < 2 * i) (x : PowSource k B N n) :
    (toPolynomial N n x).coeff i = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, Polynomial.coeff_add, hx, hy, add_zero]
  | of j b =>
    rw [toPolynomial_of, Polynomial.coeff_monomial_of_ne]
    have := j.1.property
    have := j.2.property.2
    omega

private theorem toPolynomial_injective (n : ℕ) :
    Function.Injective (toPolynomial (k := k) (B := B) N n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DirectSum.ext fun j ↦ ?_
  obtain ⟨⟨⟨d, q⟩, h⟩, ⟨i, hi, hd⟩⟩ := j
  dsimp only at hd h
  subst hd
  have := coeff_toPolynomial h hi x
  rw [hx, Polynomial.coeff_zero] at this
  exact DirectSum.of_injective (β := fun q ↦ Coh k B q) q (this.symm.trans (map_zero _).symm)

/-- As long as the degree is at most `2 N`, no power of `c` above `cᴺ` occurs in a product. -/
private theorem exists_toPolynomial_eq_mul {n m : ℕ} (h : n + m ≤ 2 * N) (x : PowSource k B N n)
    (y : PowSource k B N m) :
    ∃ z, toPolynomial N (n + m) z = toPolynomial N n x * toPolynomial N m y := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x x' hx hx' =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨z', hz'⟩ := hx'
    exact ⟨z + z', by rw [map_add, map_add, hz, hz', add_mul]⟩
  | of j a =>
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add y y' hy hy' =>
      obtain ⟨z, hz⟩ := hy
      obtain ⟨z', hz'⟩ := hy'
      exact ⟨z + z', by rw [map_add, map_add, hz, hz', mul_add]⟩
    | of j' b =>
      obtain ⟨⟨⟨d, q⟩, h₁⟩, ⟨i, hi, hd⟩⟩ := j
      obtain ⟨⟨⟨d', q'⟩, h₂⟩, ⟨i', hi', hd'⟩⟩ := j'
      dsimp only at h₁ h₂ hd hd' a b
      refine ⟨DirectSum.of (fun j : PowIndex N (n + m) ↦ Coh k B (j.1.val.2))
        ⟨⟨(d + d', q + q'), by dsimp only; omega⟩, ⟨i + i', by omega, by dsimp only; omega⟩⟩
        (B.singularCup k (λ_ _).inv (λ_ _).hom q q' (q + q') rfl a b), ?_⟩
      rw [toPolynomial_of, toPolynomial_of, toPolynomial_of, Polynomial.monomial_mul_monomial,
        of_mul_of_singularCohomology]

variable (p : E ⟶ B)
  (c : E.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2)

/-- Evaluation of polynomials over the cohomology ring of the base at the class `c`. -/
private def evalAt : (CohRing k B)[X] →+* CohRing k E :=
  Polynomial.eval₂RingHom' (singularCohomologyAlgHom (k := k) p : CohRing k B →+* CohRing k E)
    (DirectSum.of (Coh k E) 2 c) fun a ↦
      (E.commute_of_singularCohomology_of_even even_two c (singularCohomologyAlgHom p a)).symm

/-- The Leray–Hirsch map evaluates the polynomial of a family at `c`. -/
private theorem evalAt_toPolynomial (n : ℕ) (x : PowSource k B N n) :
    evalAt (k := k) p c (toPolynomial N n x) = DirectSum.of (Coh k E) n
      (lerayHirsch (k := k) p n (fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
        singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of j b =>
    obtain ⟨⟨⟨d, q⟩, h⟩, i⟩ := j
    rw [toPolynomial_of]
    -- `evalAt` applies `Polynomial.eval₂` by definition of `Polynomial.eval₂RingHom'`; a rewrite
    -- with `Polynomial.eval₂RingHom'_apply` is blocked by its commutation proof.
    refine (Polynomial.eval₂_monomial _ _).trans ?_
    rw [← DirectSum.lof_eq_of k _ (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        {i : ℕ // i ≤ N ∧ 2 * i = pq.val.1} ↦ Coh k B j.1.val.2) ⟨⟨(d, q), h⟩, i⟩ b,
      lerayHirsch_lof, of_singularCup, of_singularCohomologyPow, ← singularCohomologyAlgHom_of,
      AlgHom.coe_toRingHom]

/-- **A class with a regular leading coefficient is not a zero divisor.** Let `p : E ⟶ B` and
`c ∈ H²(E; k)` be such that the Leray–Hirsch map of the powers `1, c, …, cᴺ` is surjective in degree
`m` and injective in degree `n = 2 d + m ≤ 2 N`. Let `e = ∑_{i ≤ d} p^* b_i ⌣ cⁱ` be a class of
degree `2 d` whose leading coefficient `b_d ∈ H⁰(B; k)` has injective cup product on `H^q(B; k)` for
every `q ≤ m`. Then `z ↦ e ⌣ z` is injective on `Hᵐ(E; k)`. -/
theorem injective_singularCup_lerayHirsch_singularCohomologyPow {d m n : ℕ} (h : 2 * d + m = n)
    (hn : n ≤ 2 * N)
    (hsurj : Function.Surjective (lerayHirsch (k := k) p m
      fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
        singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)))
    (hinj : Function.Injective (lerayHirsch (k := k) p n
      fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
        singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)))
    (b : ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * d}, {i : ℕ // i ≤ N ∧ 2 * i = pq.val.1},
      B.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) j.1.val.2)
    (hb : ∀ q ≤ m, Function.Injective (B.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 q q (zero_add q)
        (b ⟨⟨(2 * d, 0), add_zero _⟩, ⟨d, by omega, rfl⟩⟩))) :
    Function.Injective (E.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom (2 * d) m n h
        (lerayHirsch p (2 * d) (fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
          singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)) b)) := by
  subst h
  have hd : d ≤ N := by omega
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := hsurj z
  -- The product of the two polynomials vanishes, since its value at `c` does.
  have hmul : toPolynomial N (2 * d) b * toPolynomial N m y = 0 := by
    obtain ⟨w, hw⟩ := exists_toPolynomial_eq_mul hn b y
    have h := evalAt_toPolynomial p c _ w
    rw [hw, map_mul, evalAt_toPolynomial, evalAt_toPolynomial, ← of_singularCup _ rfl, hz,
      map_zero] at h
    rw [← hw, hinj ((DirectSum.of_injective (β := Coh k E) _ (h.symm.trans
      (map_zero _).symm)).trans (map_zero _).symm), map_zero]
  suffices hy : toPolynomial N m y = 0 by
    rw [toPolynomial_injective m (hy.trans (map_zero _).symm), map_zero]
  -- Otherwise the product of the leading coefficients would vanish.
  by_contra hy
  set j := (toPolynomial N m y).natDegree with hj
  have hlead : (toPolynomial N m y).coeff j ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hy
  have hjm : 2 * j ≤ m := by
    by_contra! hjm
    exact hlead (coeff_toPolynomial_eq_zero hjm y)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hjm
  have hdeg : (toPolynomial N (2 * d) b).natDegree ≤ d :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦
      coeff_toPolynomial_eq_zero (by omega) b
  have hcoeff := Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg hj.ge
  rw [hmul, Polynomial.coeff_zero, coeff_toPolynomial (add_zero _) hd,
    coeff_toPolynomial hq.symm (by omega), ← of_singularCup _ (zero_add q)] at hcoeff
  refine hlead ?_
  rw [coeff_toPolynomial hq.symm (by omega), hb q (by omega) ((DirectSum.of_injective
    (β := Coh k B) q (hcoeff.symm.trans (map_zero _).symm)).trans (map_zero _).symm), map_zero]

end Polynomial

/-! ### Bundles with fibre `CPᴺ` -/

section ComplexProjectiveSpace

open TauCeti

variable {K : Type} [CommRing K] {N : ℕ} {E B : TopCat.{0}} {p : E ⟶ B}

/-- The restriction to the fibre over `x` of `∑ p^* b_i ⌣ cⁱ`, a class of degree `2 d`, is
`b_d(x) cᵈ`. -/
private theorem singularCohomologyMap_fiberι_lerayHirsch
    (c : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    {d : ℕ} (hd : d ≤ N)
    (b : ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * d}, {i : ℕ // i ≤ N ∧ 2 * i = pq.val.1},
      B.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) j.1.val.2) (x : B) :
    TopCat.singularCohomologyMap (p.fiberι x) (2 * d)
        (lerayHirsch p (2 * d) (fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
          singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)) b) =
      singularCohomologyZeroEval x (b ⟨⟨(2 * d, 0), add_zero _⟩, ⟨d, hd, rfl⟩⟩) •
        singularCohomologyPow (TopCat.singularCohomologyMap (p.fiberι x) 2 c) d
          (mul_comm d 2) := by
  have : Subsingleton {i : ℕ // i ≤ N ∧ 2 * i = 2 * d} :=
    ⟨fun i j ↦ Subtype.ext (by have := i.property.2; have := j.property.2; omega)⟩
  have : Fintype {i : ℕ // i ≤ N ∧ 2 * i = 2 * d} := Fintype.ofSubsingleton ⟨d, hd, rfl⟩
  rw [singularCohomologyMap_lerayHirsch_of_comp_eq_const _ _ x (p.fiberι_comp x),
    Fintype.sum_subsingleton _ ⟨d, hd, rfl⟩, singularCohomologyMap_singularCohomologyPow]

/-- On the fibre over a point `x` of the base set of a trivialization, `r ↦ r cᵈ` is injective for
`d ≤ N`, if `c` spans the cohomology of the fibre in degree two. -/
private theorem smul_left_injective_singularCohomologyPow_fiberι
    (t : Bundle.Trivialization (TopCat.of (ComplexProjectiveSpace N)) p) {x : B}
    (hx : x ∈ t.baseSet)
    {c : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2}
    (hc : Submodule.span K {TopCat.singularCohomologyMap (p.fiberι x) 2 c} = ⊤)
    {d : ℕ} (hd : d ≤ N) :
    Function.Injective fun r : K ↦
      r • singularCohomologyPow (TopCat.singularCohomologyMap (p.fiberι x) 2 c) d
        (mul_comm d 2) := by
  intro r r' h
  refine ComplexProjectiveSpace.smul_left_injective_singularCohomologyPow
    (span_singularCohomologyMap_fiberInclusion_eq_top t hx hc) hd ?_
  simpa only [map_smul, singularCohomologyMap_singularCohomologyPow, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, ← t.fiberInclusion_eq hx] using
      congrArg (TopCat.singularCohomologyMap (t.fiberIso hx).inv (2 * d)) h

/-- **The leading coefficient of a class.** In a bundle with fibre `CPᴺ` and a class `c` generating
the cohomology of the fibres, a class `e` of degree `2 d ≤ 2 N` has a leading coefficient
`u ∈ H⁰(B; K)`. On the fibre over `x` the class `e` restricts to `u(x) cᵈ`, where `r ↦ r cᵈ` is
injective, and `e` is not a zero divisor in degree `m` if cup product with `u` is injective in
degrees at most `m`. -/
private theorem exists_leadingCoeff {κ : Type*} (s : Finset κ)
    (t : κ → Bundle.Trivialization (TopCat.of (ComplexProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (c : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    (hc : ∀ x, Submodule.span K {TopCat.singularCohomologyMap (p.fiberι x) 2 c} = ⊤)
    {d m n : ℕ} (h : 2 * d + m = n) (hn : n ≤ 2 * N)
    (e : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) (2 * d)) :
    ∃ u : B.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 0,
      (∀ x, TopCat.singularCohomologyMap (p.fiberι x) (2 * d) e = singularCohomologyZeroEval x u •
          singularCohomologyPow (TopCat.singularCohomologyMap (p.fiberι x) 2 c) d (mul_comm d 2) ∧
        Function.Injective fun r : K ↦ r •
          singularCohomologyPow (TopCat.singularCohomologyMap (p.fiberι x) 2 c) d
            (mul_comm d 2)) ∧
      ((∀ q ≤ m, Function.Injective (B.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
          (λ_ (𝟙_ (ModuleCat.{0} K))).hom 0 q q (zero_add q) u)) →
        Function.Injective (E.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
          (λ_ (𝟙_ (ModuleCat.{0} K))).hom (2 * d) m n h e)) := by
  have hLH := lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace
    s t hcover c hc
  obtain ⟨b, rfl⟩ := (hLH (2 * d)).2 e
  have hd : d ≤ N := by omega
  refine ⟨b ⟨⟨(2 * d, 0), add_zero _⟩, ⟨d, hd, rfl⟩⟩,
    fun x ↦ ⟨singularCohomologyMap_fiberι_lerayHirsch c hd b x, ?_⟩,
    injective_singularCup_lerayHirsch_singularCohomologyPow p c h hn (hLH m).2 (hLH n).1 b⟩
  obtain ⟨i, -, hx⟩ := Set.mem_iUnion₂.1 (hcover.symm ▸ Set.mem_univ x)
  exact smul_left_injective_singularCohomologyPow_fiberι (t i) hx (hc x) hd

/-- **A class generating the cohomology of the fibres is not a zero divisor.** Let `p : E ⟶ B` have
finitely many trivializations `t i`, `i ∈ s`, with model fibre `CPᴺ`, whose base sets cover `B`, let
`c ∈ H²(E; K)` restrict on every fibre to a class spanning its `H²`, and let `e ∈ H²ᵈ(E; K)`
restrict on every fibre `p⁻¹(x)` to a class spanning `H²ᵈ(p⁻¹(x); K)`. Then `z ↦ e ⌣ z` is
injective on `Hᵐ(E; K)` as long as `2 d + m ≤ 2 N`. There is no connectedness or torsion hypothesis
on `B`, and `K` is any commutative ring. -/
theorem injective_singularCup_of_span_eq_top_of_trivializations_complexProjectiveSpace
    {κ : Type*} (s : Finset κ)
    (t : κ → Bundle.Trivialization (TopCat.of (ComplexProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (c : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    (hc : ∀ x, Submodule.span K {TopCat.singularCohomologyMap (p.fiberι x) 2 c} = ⊤)
    {d m n : ℕ} (h : 2 * d + m = n) (hn : n ≤ 2 * N)
    (e : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) (2 * d))
    (he : ∀ x, Submodule.span K {TopCat.singularCohomologyMap (p.fiberι x) (2 * d) e} = ⊤) :
    Function.Injective (E.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
      (λ_ (𝟙_ (ModuleCat.{0} K))).hom (2 * d) m n h e) := by
  obtain ⟨u, hu, hinj⟩ := exists_leadingCoeff s t hcover c hc h hn e
  -- On the fibre over `x`, `cᵈ` is a multiple `r e = r u(x) cᵈ` of `e`, so `r u(x) = 1`.
  refine hinj fun q _ ↦ (bijective_singularCup_right_of_forall_isUnit _ u (fun x ↦ ?_) q).1
  obtain ⟨hex, hx⟩ := hu x
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((he x).ge (Submodule.mem_top
    (x := singularCohomologyPow (TopCat.singularCohomologyMap (p.fiberι x) 2 c) d (mul_comm d 2))))
  refine IsUnit.of_mul_eq_one_right r (hx ?_)
  simpa only [mul_smul, one_smul, ← hex] using hr

/-- **A class restricting to a regular multiple of `cᵈ` on one fibre is not a zero divisor.** Let
`p : E ⟶ B` have finitely many trivializations `t i`, `i ∈ s`, with model fibre `CPᴺ`, whose base
sets cover a path-connected space `B`, and let `c ∈ H²(E; K)` restrict on every fibre to a class
spanning its `H²`. Let `e ∈ H²ᵈ(E; K)` restrict on the fibre over a point `x` to `r cᵈ`, where
`r ∈ K` acts injectively on `H^q(B; K)` for every `q ≤ m`: for instance `K = ℤ`, `r ≠ 0`, and the
cohomology of `B` is torsion-free. Then `z ↦ e ⌣ z` is injective on `Hᵐ(E; K)` as long as
`2 d + m ≤ 2 N`. -/
theorem injective_singularCup_of_isSMulRegular_of_trivializations_complexProjectiveSpace
    [PathConnectedSpace B] {κ : Type*} (s : Finset κ)
    (t : κ → Bundle.Trivialization (TopCat.of (ComplexProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (c : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    (hc : ∀ x, Submodule.span K {TopCat.singularCohomologyMap (p.fiberι x) 2 c} = ⊤)
    {d m n : ℕ} (h : 2 * d + m = n) (hn : n ≤ 2 * N)
    (e : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) (2 * d))
    (x : B) {r : K} (he : TopCat.singularCohomologyMap (p.fiberι x) (2 * d) e =
      r • singularCohomologyPow (TopCat.singularCohomologyMap (p.fiberι x) 2 c) d (mul_comm d 2))
    (hr : ∀ q ≤ m, IsSMulRegular
      (B.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) q) r) :
    Function.Injective (E.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
      (λ_ (𝟙_ (ModuleCat.{0} K))).hom (2 * d) m n h e) := by
  obtain ⟨u, hu, hinj⟩ := exists_leadingCoeff s t hcover c hc h hn e
  refine hinj fun q hq a a' haa ↦ hr q hq ?_
  -- The leading coefficient is the class `r • 1`.
  rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x u,
    (hu x).2 ((hu x).1.symm.trans he)] at haa
  simpa only [map_smul, LinearMap.smul_apply, singularCup_singularCohomologyZeroOne_left] using haa

/-! ### Products with `CPᴺ` -/

/-- **A class of `X × CPᴺ` restricting to a regular multiple of `bᵈ` is not a zero divisor.** Let
`X` be path connected, let `b` span `H²(CPᴺ; K)` and let `e ∈ H²ᵈ(X × CPᴺ; K)` restrict on a slice
`{x} × CPᴺ` to `r bᵈ`, where `r ∈ K` acts injectively on `H^q(X; K)` for every `q ≤ m`. Then
`z ↦ e ⌣ z` is injective on `Hᵐ(X × CPᴺ; K)` as long as `2 d + m ≤ 2 N`. -/
theorem injective_singularCup_tensorObj_complexProjectiveSpace {X : TopCat.{0}}
    [PathConnectedSpace X]
    {b : (TopCat.of (ComplexProjectiveSpace N)).singularCohomology (𝟙_ (ModuleCat.{0} K)) K
      (𝟙_ (ModuleCat.{0} K)) 2} (hb : Submodule.span K {b} = ⊤)
    {d m n : ℕ} (h : 2 * d + m = n) (hn : n ≤ 2 * N)
    (e : (X ⊗ TopCat.of (ComplexProjectiveSpace N)).singularCohomology (𝟙_ (ModuleCat.{0} K)) K
      (𝟙_ (ModuleCat.{0} K)) (2 * d))
    (x : X) {r : K} (he : TopCat.singularCohomologyMap
      (prodFiberInclusion X (TopCat.of (ComplexProjectiveSpace N)) x) (2 * d) e =
        r • singularCohomologyPow b d (mul_comm d 2))
    (hr : ∀ q ≤ m, IsSMulRegular
      (X.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) q) r) :
    Function.Injective ((X ⊗ TopCat.of (ComplexProjectiveSpace N)).singularCup K
      (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom (2 * d) m n h e) := by
  let F := TopCat.of (ComplexProjectiveSpace N)
  -- The class `c` is the pullback of `b`, so it restricts to `b` on every slice.
  have hc (y : X) : TopCat.singularCohomologyMap ((fst X F).fiberι y) 2
      (TopCat.singularCohomologyMap (snd X F) 2 b) = TopCat.singularCohomologyMap
        ((X.fstTrivialization F).fiberIso (mem_baseSet_fstTrivialization y)).hom 2 b := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, fiberι_fst_eq,
      Category.assoc, prodFiberInclusion_snd, Category.comp_id]
  refine injective_singularCup_of_isSMulRegular_of_trivializations_complexProjectiveSpace
    (Finset.univ (α := Unit)) (fun _ ↦ X.fstTrivialization F)
      (Set.eq_univ_of_forall fun y ↦ Set.mem_biUnion (Finset.mem_univ ())
        (mem_baseSet_fstTrivialization y))
    (TopCat.singularCohomologyMap (snd X F) 2 b) (fun y ↦ ?_) h hn e x ?_ hr
  · rw [hc, ← Set.image_singleton, Submodule.span_image, hb, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (ConcreteCategory.bijective_of_isIso _).2
  · rw [hc, ← singularCohomologyMap_singularCohomologyPow, ← map_smul, ← he,
      ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, fiberι_fst_eq]

end ComplexProjectiveSpace

/-! ### Products with a path-connected space -/

section Slice

open AlgebraicTopology DirectSum

variable {k : Type w} [CommRing k] {X Y : TopCat.{w}}

/-- The cohomology `Hⁿ(X; k)` with unit coefficients. -/
private abbrev H (k : Type w) [CommRing k] (X : TopCat.{w}) (n : ℕ) : ModuleCat.{w} k :=
  X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n

/-- The cup product `Hᵖ(X; k) × H^q(X; k) → Hⁿ(X; k)`. -/
private abbrev cup {p q n : ℕ} (h : p + q = n) (a : H k X p) (b : H k X q) : H k X n :=
  X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b

/-- The class `pr₁^* a ⌣ pr₂^* β` on `X × Y`. -/
private abbrev cross {q p n : ℕ} (h : q + p = n) (a : H k X q) (β : H k Y p) : H k (X ⊗ Y) n :=
  cup h (TopCat.singularCohomologyMap (fst X Y) q a) (TopCat.singularCohomologyMap (snd X Y) p β)

section Coordinates

variable {ι : ℕ → Type u} [∀ p, DecidableEq (ι p)]
  (b : ∀ p, Module.Basis (ι p) k
    (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p))
  [∀ p, Projective (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (𝟙_ (ModuleCat.{w} k))).obj Y)]
  (hF : ∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (𝟙_ (ModuleCat.{w} k))).obj Y))

/-- The coordinates of a class on `X × Y` over `H*(X; k)` for the basis `b` of `H*(Y; k)`. -/
private def coords (X : TopCat.{w}) (n : ℕ) : H k (X ⊗ Y) n ≃ₗ[k]
    ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1, H k X j.1.val.2 :=
  (lerayHirschProdEquiv X (fun p i ↦ b p i)
    (fun p _ ↦ ⟨(b p).linearIndependent, (b p).span_eq.ge⟩) fun p _ ↦ hF p).symm

private lemma coords_cross_basis {q p n : ℕ} (h : q + p = n) (a : H k X q) (i : ι p) :
    coords b hF X n (cross h a (b p i)) =
      DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1 ↦
        (H k X j.1.val.2 : Type w)) ⟨⟨(p, q), (add_comm p q).trans h⟩, i⟩ a := by
  rw [coords, LinearEquiv.symm_apply_eq, lerayHirschProdEquiv_apply, ← lof_eq_of k, lerayHirsch_lof]

/-- The coordinate at `j` of the product of a fixed class `z` with a class `c`, as a linear function
of `c`. -/
private def coordCup {n m l : ℕ} (hl : n + m = l) (z : H k (X ⊗ Y) n)
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1) :
    H k (X ⊗ Y) m →ₗ[k] H k X j.1.val.2 :=
  DirectSum.component k _ _ j ∘ₗ (coords b hF X l).toLinearMap ∘ₗ
    (X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom n m l hl z

private lemma coordCup_apply {n m l : ℕ} (hl : n + m = l) (z : H k (X ⊗ Y) n)
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1) (c : H k (X ⊗ Y) m) :
    coordCup b hF hl z j c = coords b hF X l (cup hl z c) j := by
  simp only [coordCup, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← DirectSum.apply_eq_component]

/-- The coordinates of `pr₁^* a ⌣ pr₂^* β` vanish outside the degree of `β`. -/
private lemma coords_cross_of_ne {q p n : ℕ} (h : q + p = n) (a : H k X q) (β : H k Y p)
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1) (hj : j.1.val.1 ≠ p) :
    coords b hF X n (cross h a β) j = 0 := by
  -- The coordinate is linear in `β`, so it is enough to treat the basis.
  have hf : coordCup b hF h (TopCat.singularCohomologyMap (fst X Y) q a) j ∘ₗ
      (TopCat.singularCohomologyMap (snd X Y) p).hom = 0 := (b p).ext fun i ↦ by
    rw [LinearMap.comp_apply, coordCup_apply, LinearMap.zero_apply]
    exact (congrArg (· j) (coords_cross_basis b hF h a i)).trans
      (DirectSum.of_eq_of_ne _ _ _ fun he ↦ hj (by rw [he]))
  exact (coordCup_apply b hF h _ j _).symm.trans (LinearMap.congr_fun hf β)

omit [∀ p, DecidableEq (ι p)] in
include b hF in
/-- A class `c` on `X × Y` is the pullback of its restriction to a slice up to classes of positive
degree in `Y`. -/
private lemma sub_mem_span_cross [PathConnectedSpace Y] (y : Y) {m : ℕ} (c : H k (X ⊗ Y) m) :
    c - TopCat.singularCohomologyMap (fst X Y) m
        (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c) ∈
      Submodule.span k {z | ∃ (q p : ℕ) (h : q + p = m) (α : H k X q) (β : H k Y p),
        p ≠ 0 ∧ cross h α β = z} := by
  classical
  obtain ⟨x, rfl⟩ := (coords b hF X m).symm.surjective c
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, sub_zero, zero_mem]
  | add x x' hx hx' =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hx hx'
  | of j α =>
    obtain ⟨⟨⟨p, q⟩, h⟩, i⟩ := j
    have h' : q + p = m := (add_comm q p).trans h
    rw [← coords_cross_basis b hF h' α i, LinearEquiv.symm_apply_apply]
    -- The restriction of `pr₁^* α ⌣ pr₂^* b` to the slice over `y`.
    have hs : TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m (cross h' α (b p i)) =
        cup h' α (TopCat.singularCohomologyMap (TopCat.const y) p (b p i)) := by
      rw [cross, cup, ← singularCup_naturality]
      simp only [← ConcreteCategory.comp_apply, ← singularCohomologyMap_comp, lift_fst, lift_snd,
        singularCohomologyMap_id, ConcreteCategory.id_apply]
    by_cases hp : p = 0
    · subst hp
      have hm : q = m := by omega
      subst hm
      have hb := TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne y (b 0 i)
      have h0 : cross h' α (b 0 i) = TopCat.singularCohomologyMap (fst X Y) q
          (cup h' α (TopCat.singularCohomologyMap (TopCat.const y) 0 (b 0 i))) := by
        rw [TauCeti.singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul, cross, cup, hb]
        simp only [cup, map_smul, TauCeti.singularCohomologyMap_singularCohomologyZeroOne,
          singularCup_singularCohomologyZeroOne_right,
          TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one]
      rw [hs, ← h0, sub_self]
      exact zero_mem _
    · have hconst : (TopCat.const (X := X) y).hom = ContinuousMap.const X y :=
        ContinuousMap.ext fun _ ↦ TopCat.const_apply _ _
      have h0 : TopCat.singularCohomologyMap (TopCat.const (X := X) y) p (b p i) = 0 := by
        rw [singularCohomologyMap_eq_zero_of_nullhomotopic (f := TopCat.const (X := X) y)
          (hconst ▸ ContinuousMap.nullhomotopic_of_constant y) hp]
        simp
      rw [hs, h0, cup, map_zero, map_zero, sub_zero]
      exact Submodule.subset_span ⟨q, p, h', α, b p i, hp, rfl⟩

/-- The coordinates of degree at most `p` in `Y` of the product of `pr₁^* a ⌣ pr₂^* bᵢ`, for `bᵢ`
of degree `p`, with a class `c`: only the coordinate at `bᵢ` is nonzero, and it is the product of
`a` with the restriction of `c` to a slice, up to sign. -/
private lemma coords_cup_cross [PathConnectedSpace Y] (y : Y) {q p n m l s : ℕ}
    (h : q + p = n) (hl : n + m = l) (hs : q + m = s) (a : H k X q) (i : ι p)
    (c : H k (X ⊗ Y) m) (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1)
    (hj : j.1.val.1 ≤ p) :
    coords b hF X l (cup hl (cross h a (b p i)) c) j =
      ((-1 : ℤ) ^ (p * m)) • DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l},
        ι pq.val.1 ↦ (H k X j.1.val.2 : Type w)) ⟨⟨(p, s), by omega⟩, i⟩
          (cup hs a (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c)) j := by
  -- Classes of positive degree in `Y` do not contribute in degrees at most `p`.
  have hr : ∀ r ∈ Submodule.span k {z | ∃ (q p : ℕ) (h : q + p = m) (α : H k X q) (β : H k Y p),
      p ≠ 0 ∧ cross h α β = z}, coords b hF X l (cup hl (cross h a (b p i)) r) j = 0 := by
    intro r hr
    rw [← coordCup_apply, ← LinearMap.mem_ker]
    refine Submodule.span_le.2 ?_ hr
    rintro _ ⟨q', p', h', α, β, hp', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, coordCup_apply, cup, cross, cross,
      singularCup_fst_snd_singularCup_fst_snd X Y h h' hl rfl rfl (by omega), map_zsmul,
      DirectSum.smul_apply, coords_cross_of_ne b hF _ _ _ _ (by omega), smul_zero]
  -- The product with the pullback of a class `e` on `X` is a product of coefficients.
  have he (e : H k X m) : cup hl (cross h a (b p i)) (TopCat.singularCohomologyMap (fst X Y) m e) =
      ((-1 : ℤ) ^ (p * m)) • cross (show s + p = l by omega) (cup hs a e) (b p i) := by
    have h1 := singularCup_fst_snd_singularCup_fst_snd X Y h (add_zero m) hl hs (add_zero p)
      (by omega) a (b p i) e (Y.singularCohomologyZeroOne (k := k))
    simpa only [cross, cup, TauCeti.singularCohomologyMap_singularCohomologyZeroOne,
      singularCup_singularCohomologyZeroOne_right] using h1
  have hc := hr _ (sub_mem_span_cross b hF y c)
  rw [cup, map_sub, map_sub, DirectSum.sub_apply, sub_eq_zero] at hc
  rw [cup, hc]
  refine (congrArg (fun z ↦ coords b hF X l z j) (he _)).trans ?_
  rw [map_zsmul, coords_cross_basis, DirectSum.smul_apply]

/-- The leading coefficient of a product. If the coordinates of a class of degree less than `p` in
`Y` vanish, then the coordinate at `b p i` of its product with `c` is, up to sign, the product of
its coordinate at `b p i` with the restriction of `c` to a slice. -/
private lemma coords_cup_symm [PathConnectedSpace Y] (y : Y) {q p n m l : ℕ} (h : p + q = n)
    (hl : n + m = l) (i : ι p) (c : H k (X ⊗ Y) m)
    (x : ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1, H k X j.1.val.2)
    (hx : ∀ j, j.1.val.1 < p → x j = 0) :
    coords b hF X l (cup hl ((coords b hF X n).symm x) c) ⟨⟨(p, q + m), by omega⟩, i⟩ =
      ((-1 : ℤ) ^ (p * m)) • cup rfl (x ⟨⟨(p, q), h⟩, i⟩)
        (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c) := by
  classical
  let J : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l}, ι pq.val.1 := ⟨⟨(p, q + m), by omega⟩, i⟩
  -- The coordinate at `J` of the product with `c`, as a linear function of the coordinates.
  let κ : (⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1, H k X j.1.val.2) →ₗ[k]
      H k X J.1.val.2 :=
    DirectSum.component k _ _ J ∘ₗ (coords b hF X l).toLinearMap ∘ₗ
      ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom n m l hl).flip c ∘ₗ
        (coords b hF X n).symm.toLinearMap
  have hκ_apply (z) : κ z = coords b hF X l (cup hl ((coords b hF X n).symm z) c) J := by
    simp only [κ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
      ← DirectSum.apply_eq_component]
  have hκ (p' q' : ℕ) (h' : p' + q' = n) (i' : ι p') (a : H k X q') (hp : p ≤ p') :
      κ (DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.val.1 ↦
          (H k X j.1.val.2 : Type w)) ⟨⟨(p', q'), h'⟩, i'⟩ a) =
        ((-1 : ℤ) ^ (p' * m)) • DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = l},
          ι pq.val.1 ↦ (H k X j.1.val.2 : Type w)) ⟨⟨(p', q' + m), by omega⟩, i'⟩
            (cup rfl a (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c)) J := by
    rw [hκ_apply, ← coords_cross_basis b hF ((add_comm q' p').trans h'),
      LinearEquiv.symm_apply_apply]
    exact coords_cup_cross b hF y _ hl rfl a i' c J hp
  have hx' : κ x = κ (DirectSum.of _ ⟨⟨(p, q), h⟩, i⟩ (x ⟨⟨(p, q), h⟩, i⟩)) := by
    conv_lhs => rw [← DirectSum.sum_support_of x, map_sum]
    refine Finset.sum_eq_single _ (fun j _ hj ↦ ?_) fun hj ↦ ?_
    · obtain ⟨⟨⟨p', q'⟩, h'⟩, i'⟩ := j
      rcases lt_or_ge p' p with hlt | hge
      · rw [hx _ hlt, map_zero, map_zero]
      · rw [hκ p' q' h' i' _ hge, DirectSum.of_eq_of_ne _ _ _ fun hJ ↦ hj ?_, smul_zero]
        obtain rfl : p = p' := congrArg (fun j ↦ j.1.val.1) hJ
        obtain rfl : q = q' := by omega
        rw [eq_of_heq (Sigma.mk.inj_iff.1 hJ).2]
    · rw [DFinsupp.notMem_support_iff.1 hj, map_zero, map_zero]
  rw [← hκ_apply, hx', hκ p q h i _ le_rfl, DirectSum.of_eq_same]

end Coordinates

/-- **Regular classes on a product are detected on a slice.** Let `Y` be a path-connected space
whose homology with coefficients in `k` is free of finite rank in every degree, and let `X` be any
space. If the restriction of `c ∈ Hᵐ(X × Y; k)` to the slice `X × {y}` is a regular element of the
cohomology ring `H*(X; k)`, then `c` is a regular element of `H*(X × Y; k)`. -/
theorem isRegular_of_isRegular_singularCohomologyMap_slice [PathConnectedSpace Y]
    [∀ p, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y)]
    [∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y)] (y : Y) {m : ℕ}
    (c : (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m)
    (hc : IsRegular (DirectSum.of (fun n ↦
      (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) m
        (TopCat.singularCohomologyMap (lift (𝟙 X) (TopCat.const y)) m c))) :
    IsRegular (DirectSum.of (fun n ↦
      ((X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        m c) := by
  classical
  have hfree (p : ℕ) := Y.free_singularCohomology_of_projective_homology_lt
    (R := 𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p fun _ _ ↦ inferInstance
  let b (p : ℕ) := Module.Free.chooseBasis k (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) p)
  -- `coords` takes the finiteness of the homology of `Y` as an explicit argument.
  have hF (p : ℕ) : Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
      (𝟙_ (ModuleCat.{w} k))).obj Y) := inferInstance
  rw [isRegular_of_singularCohomology_iff] at hc ⊢
  intro n l hl z hz
  obtain ⟨x, rfl⟩ := (coords b hF X n).symm.surjective z
  suffices h : ∀ p, ∀ j, j.1.val.1 = p → x j = 0 by
    rw [show x = 0 from DirectSum.ext fun j ↦ h _ j rfl, map_zero]
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rintro ⟨⟨⟨p, q⟩, h⟩, i⟩ rfl
    have hi := coords_cup_symm b hF y h hl i c x fun j hj ↦ ih _ hj j rfl
    rw [cup, hz, map_zero, DirectSum.zero_apply] at hi
    exact hc q _ rfl _ (((Int.isUnit_iff.2 (neg_one_pow_eq_or ℤ _)).smul_eq_zero).1 hi.symm)

end Slice

end TopCat
