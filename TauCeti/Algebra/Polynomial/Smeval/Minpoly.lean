/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Smeval
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Group.NatPowAssoc

/-!
# Polynomial evaluation and the minimal polynomial in a power-associative algebra

Let `S` be a power-associative, possibly non-associative, `R`-algebra: a non-associative semiring
with natural number powers satisfying Mathlib's `NatPowAssoc`, and an `R`-module structure
compatible with the product. For `x : S`, evaluating a polynomial at `x`, `p ↦ ∑ aₙ • x ^ n`
(Mathlib's `Polynomial.smeval`), is multiplicative by `Polynomial.smeval_mul`, so it is a ring
homomorphism `TauCeti.NatPowAssoc.smevalRingHom R x : R[X] →+* S`. Its range is the span `R[x]`
of the powers of `x` (`TauCeti.NatPowAssoc.range_smevalRingHom`), and it commutes with every
unital multiplicative `R`-linear map (`TauCeti.NatPowAssoc.map_smevalRingHom`).

Its kernel `TauCeti.NatPowAssoc.annIdeal R x` is the ideal of polynomials annihilating `x`. Over a
commutative ring the evaluation descends to an injective ring homomorphism
`TauCeti.NatPowAssoc.annIdealLift` from the commutative `R`-algebra `R[X] ⧸ annIdeal R x` onto
`R[x]`, and `TauCeti.NatPowAssoc.quotientAnnIdealEquivSpan` is the resulting `R`-linear
isomorphism. So `R[x]`, with the product of `S`, is the associative commutative algebra
`R[X] ⧸ annIdeal R x`, and the commutative algebra of Mathlib (ideals, the Chinese remainder
theorem, idempotents) applies to it.

Over a field `K`, the minimal polynomial `TauCeti.NatPowAssoc.minpoly K x` is Mathlib's minimal
polynomial of the class of `X` in that quotient (`TauCeti.NatPowAssoc.minpoly_def`). It generates
the annihilating ideal (`TauCeti.NatPowAssoc.annIdeal_eq_span_minpoly`), so it divides exactly the
polynomials vanishing at `x` (`TauCeti.NatPowAssoc.minpoly_dvd_iff`), and whenever the annihilating
ideal has a monic generator, that generator is `minpoly K x`
(`TauCeti.NatPowAssoc.eq_minpoly_of_monic`). It is monic when `S` is
finite-dimensional (`TauCeti.NatPowAssoc.monic_minpoly`), and its degree is `finrank K K[x]`
(`TauCeti.NatPowAssoc.natDegree_minpoly`; both are `0` when `x` satisfies no nonzero polynomial).

A unital commutative Jordan algebra `J` without `2`-torsion is an instance: with the recursive
powers `⟨fun y n => npowRec n y⟩` installed locally as the `Pow J ℕ` instance,
`TauCeti.Jordan.natPowAssoc` supplies `NatPowAssoc J`, and `x ^ n` is then `npowRec n x`. These are
the objects on which the spectral theorem for one element of a Euclidean Jordan algebra is built.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Sections II.1 and II.2.
-/

public section

open Polynomial

namespace TauCeti.NatPowAssoc

variable {S : Type*} [NonAssocSemiring S] [Pow S ℕ] [NatPowAssoc S]

section Semiring

variable (R : Type*) [Semiring R] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]

/-- Evaluation of polynomials at an element `x` of a power-associative algebra: the ring
homomorphism `p ↦ ∑ aₙ • x ^ n`, which is Mathlib's `Polynomial.smeval`. -/
noncomputable def smevalRingHom (x : S) : R[X] →+* S where
  toFun p := p.smeval x
  map_one' := by rw [smeval_one, one_smul, npow_zero]
  map_mul' p q := smeval_mul R p q x
  map_zero' := smeval_zero R x
  map_add' p q := smeval_add R p q x

variable {R} (x : S)

/-- Evaluation at `x` is Mathlib's `Polynomial.smeval`. -/
theorem smevalRingHom_apply (p : R[X]) : smevalRingHom R x p = p.smeval x :=
  (rfl)

@[simp]
theorem smevalRingHom_monomial (n : ℕ) (r : R) :
    smevalRingHom R x (monomial n r) = r • x ^ n := by
  rw [smevalRingHom_apply, smeval_monomial]

@[simp]
theorem smevalRingHom_C (r : R) : smevalRingHom R x (C r) = r • (1 : S) := by
  rw [smevalRingHom_apply, smeval_C, npow_zero]

@[simp]
theorem smevalRingHom_X_pow (n : ℕ) : smevalRingHom R x (X ^ n) = x ^ n := by
  rw [smevalRingHom_apply, smeval_X_pow]

@[simp]
theorem smevalRingHom_X : smevalRingHom R x X = x := by
  rw [smevalRingHom_apply, smeval_X, npow_one]

@[simp]
theorem smevalRingHom_smul (r : R) (p : R[X]) :
    smevalRingHom R x (r • p) = r • smevalRingHom R x p :=
  smeval_smul R p x r

/-- The values of polynomials at `x` are exactly the span of the powers of `x`. -/
theorem range_smevalRingHom :
    Set.range (smevalRingHom R x) = Submodule.span R (Set.range fun n => x ^ n) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    rw [smevalRingHom_apply, smeval_eq_sum]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · intro hy
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨n, rfl⟩ := hy
      exact ⟨X ^ n, smevalRingHom_X_pow x n⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ hy hz =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hz
      exact ⟨p + q, map_add _ p q⟩
    | smul r _ _ hy =>
      obtain ⟨p, rfl⟩ := hy
      exact ⟨r • p, smevalRingHom_smul x r p⟩

/-- Polynomial evaluation commutes with every unital multiplicative `R`-linear map between
power-associative algebras. -/
theorem map_smevalRingHom {S' F : Type*} [NonAssocSemiring S'] [Pow S' ℕ] [NatPowAssoc S']
    [Module R S'] [SMulCommClass R S' S'] [IsScalarTower R S' S'] [FunLike F S S']
    [RingHomClass F S S'] [MulActionHomClass F R S S'] (f : F) (p : R[X]) :
    f (smevalRingHom R x p) = smevalRingHom R (f x) p := by
  simp only [smevalRingHom_apply, smeval_eq_sum, Polynomial.sum, map_sum, Polynomial.smul_pow,
    map_smul, map_npow]

variable (R) in
/-- The ideal of polynomials vanishing at `x`: the kernel of evaluation at `x`. -/
def annIdeal : Ideal R[X] where
  carrier := {p | smevalRingHom R x p = 0}
  zero_mem' := map_zero _
  add_mem' hp hq := by simp_all
  smul_mem' _ _ hp := by simp_all

@[simp]
theorem mem_annIdeal {p : R[X]} : p ∈ annIdeal R x ↔ smevalRingHom R x p = 0 :=
  Iff.rfl

end Semiring

section CommRing

variable {R : Type*} [CommRing R] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]
  (x : S)

/-- Evaluation at `x` as a function on the quotient by the polynomials annihilating `x`. The
quotient `R[X] ⧸ annIdeal R x` is by definition the quotient by the setoid
`Submodule.quotientRel`, so `Quotient.lift` applies; Mathlib's `Ideal.Quotient.lift` needs an
associative codomain. -/
private noncomputable def annIdealLiftFun : R[X] ⧸ annIdeal R x → S :=
  Quotient.lift (smevalRingHom R x) fun p q h => by
    have hpq : p - q ∈ annIdeal R x := (Submodule.quotientRel_def _).mp h
    rw [← sub_add_cancel p q, map_add, (mem_annIdeal x).mp hpq, zero_add]

private theorem annIdealLiftFun_mk (p : R[X]) :
    annIdealLiftFun x (Ideal.Quotient.mk _ p) = smevalRingHom R x p := by
  rw [annIdealLiftFun, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk''_eq_mk,
    Quotient.mk''_eq_mk, Quotient.lift_mk]

variable (R) in
/-- Evaluation at `x` on the quotient of `R[X]` by the polynomials annihilating `x`: an injective
ring homomorphism from a commutative `R`-algebra onto the span of the powers of `x`. -/
noncomputable def annIdealLift : R[X] ⧸ annIdeal R x →+* S where
  toFun := annIdealLiftFun x
  map_one' := by rw [← map_one (Ideal.Quotient.mk _), annIdealLiftFun_mk, map_one]
  map_mul' a b := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, annIdealLiftFun_mk, annIdealLiftFun_mk, annIdealLiftFun_mk, map_mul]
  map_zero' := by rw [← map_zero (Ideal.Quotient.mk _), annIdealLiftFun_mk, map_zero]
  map_add' a b := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, annIdealLiftFun_mk, annIdealLiftFun_mk, annIdealLiftFun_mk, map_add]

@[simp]
theorem annIdealLift_mk (p : R[X]) :
    annIdealLift R x (Ideal.Quotient.mk _ p) = smevalRingHom R x p :=
  annIdealLiftFun_mk x p

/-- Evaluation on the quotient by the annihilating ideal is injective. -/
theorem annIdealLift_injective : Function.Injective (annIdealLift R x) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [annIdealLift_mk] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_annIdeal x).mpr ha)

@[simp]
theorem annIdealLift_smul (r : R) (a : R[X] ⧸ annIdeal R x) :
    annIdealLift R x (r • a) = r • annIdealLift R x a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
  simp only [Ideal.Quotient.mk_eq_mk, annIdealLift_mk, smevalRingHom_smul]

/-- Evaluation on the quotient by the annihilating ideal takes its values exactly in the span of
the powers of `x`. -/
theorem range_annIdealLift :
    Set.range (annIdealLift R x) = Submodule.span R (Set.range fun n => x ^ n) := by
  rw [← range_smevalRingHom x, ← Ideal.Quotient.mk_surjective.range_comp]
  exact congrArg Set.range (funext (annIdealLift_mk x))

variable (R) in
/-- The span of the powers of `x` is `R`-linearly isomorphic to `R[X] ⧸ annIdeal R x`, through
evaluation at `x`. -/
noncomputable def quotientAnnIdealEquivSpan :
    (R[X] ⧸ annIdeal R x) ≃ₗ[R] Submodule.span R (Set.range fun n => x ^ n) :=
  (LinearEquiv.ofInjective
    { toFun := annIdealLift R x
      map_add' := map_add _
      map_smul' := annIdealLift_smul x } (annIdealLift_injective x)).trans
    (LinearEquiv.ofEq _ _ (SetLike.coe_injective (range_annIdealLift x)))

@[simp]
theorem coe_quotientAnnIdealEquivSpan_apply (a : R[X] ⧸ annIdeal R x) :
    (quotientAnnIdealEquivSpan R x a : S) = annIdealLift R x a := by
  simp [quotientAnnIdealEquivSpan]

end CommRing

section Field

variable (K : Type*) [Field K] [Module K S] [SMulCommClass K S S] [IsScalarTower K S S] (x : S)

/-- The minimal polynomial of an element `x` of a power-associative algebra over a field: the
minimal polynomial of the class of `X` in `K[X] ⧸ annIdeal K x`. It generates the ideal of
polynomials vanishing at `x` (`TauCeti.NatPowAssoc.annIdeal_eq_span_minpoly`), it equals any monic
generator of that ideal (`TauCeti.NatPowAssoc.eq_minpoly_of_monic`), and it is monic when the
algebra is finite-dimensional (`TauCeti.NatPowAssoc.monic_minpoly`). It is `0` when `x` satisfies
no nonzero polynomial. -/
noncomputable def minpoly : K[X] :=
  _root_.minpoly K (Ideal.Quotient.mk (annIdeal K x) X)

theorem minpoly_def : minpoly K x = _root_.minpoly K (Ideal.Quotient.mk (annIdeal K x) X) :=
  (rfl)

/-- A polynomial is killed by the class of `X` in `K[X] ⧸ annIdeal K x` exactly when it vanishes
at `x`. -/
private theorem aeval_mk_X_eq_zero_iff {p : K[X]} :
    aeval (Ideal.Quotient.mk (annIdeal K x) X) p = 0 ↔ p ∈ annIdeal K x := by
  rw [← Ideal.Quotient.mkₐ_eq_mk K, aeval_algHom_apply, aeval_X_left_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- The minimal polynomial generates the ideal of polynomials vanishing at `x`. -/
theorem annIdeal_eq_span_minpoly : annIdeal K x = Ideal.span {minpoly K x} := by
  have h : RingHom.ker (aeval (Ideal.Quotient.mk (annIdeal K x) X)) = annIdeal K x := by
    ext p
    rw [RingHom.mem_ker, aeval_mk_X_eq_zero_iff]
  rw [← h, _root_.minpoly.ker_aeval_eq_span_minpoly, minpoly_def]

variable {K}

/-- Any monic generator of the ideal of polynomials vanishing at `x` is the minimal
polynomial. -/
theorem eq_minpoly_of_monic {p : K[X]} (hp : p.Monic) (h : annIdeal K x = Ideal.span {p}) :
    p = minpoly K x := by
  have hint : IsIntegral K (Ideal.Quotient.mk (annIdeal K x) X) :=
    ⟨p, hp, (aeval_def _ p).symm.trans <| (aeval_mk_X_eq_zero_iff K x).mpr <|
      h ▸ Ideal.mem_span_singleton_self p⟩
  refine eq_of_monic_of_associated hp ((minpoly_def K x).symm ▸ _root_.minpoly.monic hint) ?_
  rw [← Ideal.span_singleton_eq_span_singleton, ← h, annIdeal_eq_span_minpoly]

/-- The minimal polynomial divides exactly the polynomials vanishing at `x`. -/
theorem minpoly_dvd_iff {p : K[X]} : minpoly K x ∣ p ↔ smevalRingHom K x p = 0 := by
  rw [← mem_annIdeal, annIdeal_eq_span_minpoly, Ideal.mem_span_singleton]

@[simp]
theorem smevalRingHom_minpoly : smevalRingHom K x (minpoly K x) = 0 :=
  (minpoly_dvd_iff x).mp dvd_rfl

/-- The degree of the minimal polynomial of `x` is `finrank K K[x]`, the rank of the span of
the powers of `x`. Both are `0` when `x` satisfies no nonzero polynomial. -/
theorem natDegree_minpoly :
    (minpoly K x).natDegree = Module.finrank K (Submodule.span K (Set.range fun n => x ^ n)) := by
  rw [← (quotientAnnIdealEquivSpan K x).finrank_eq, annIdeal_eq_span_minpoly,
    finrank_quotient_span_eq_natDegree]

/-- The minimal polynomial of the image of `x` under a unital multiplicative `K`-linear map divides
the minimal polynomial of `x`. -/
theorem minpoly_map_dvd {S' F : Type*} [NonAssocSemiring S'] [Pow S' ℕ] [NatPowAssoc S']
    [Module K S'] [SMulCommClass K S' S'] [IsScalarTower K S' S'] [FunLike F S S']
    [RingHomClass F S S'] [MulActionHomClass F K S S'] (f : F) :
    minpoly K (f x) ∣ minpoly K x :=
  (minpoly_dvd_iff (f x)).mpr (by rw [← map_smevalRingHom, smevalRingHom_minpoly, map_zero])

/-- A nonzero minimal polynomial is monic. -/
theorem monic_minpoly_of_ne_zero (h : minpoly K x ≠ 0) : (minpoly K x).Monic :=
  _root_.minpoly.monic (of_not_not fun hx => h (_root_.minpoly.eq_zero hx))

end Field

section FiniteDimensional

-- Finite-dimensionality of the span of the powers is inherited through Mathlib's instances for
-- submodules, which need an additive group; a module over a field has one anyway.
variable {K A : Type*} [Field K] [NonAssocRing A] [Pow A ℕ] [NatPowAssoc A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- In a finite-dimensional power-associative algebra the minimal polynomial is monic. -/
theorem monic_minpoly [FiniteDimensional K A] (a : A) : (minpoly K a).Monic := by
  have : FiniteDimensional K (K[X] ⧸ annIdeal K a) :=
    Module.Finite.equiv (quotientAnnIdealEquivSpan K a).symm
  exact _root_.minpoly.monic (Algebra.IsIntegral.isIntegral _)

end FiniteDimensional

end TauCeti.NatPowAssoc
