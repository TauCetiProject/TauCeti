/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.ComplexProjective
import Mathlib.Algebra.Polynomial.Degree.Operations
import TauCeti.AlgebraicTopology.Cohomology.Cup.Even
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Restriction

/-!
# Classes of a `CPᴺ`-bundle that are not zero divisors

Let `p : E ⟶ B` be a bundle with fibre `CPᴺ`, trivial over the members of a finite cover of `B`, and
let `c ∈ H²(E; k)` restrict on every fibre to a generator. By the Leray–Hirsch theorem every class
of `E` is a combination `∑_{i ≤ N} p^* b_i ⌣ cⁱ` with unique coefficients in the cohomology of the
base. This file shows that a class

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

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society of London A 308 (1983), 523–615, §13 (Proposition 13.4).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 4.D
  (Theorem 4D.1, the Leray–Hirsch theorem).
-/

public section

noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Module
open scoped DirectSum Polynomial

universe w

namespace TopCat

section Polynomial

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

end TopCat
