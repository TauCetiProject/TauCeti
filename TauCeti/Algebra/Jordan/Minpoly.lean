/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.PowerAssoc
public import Mathlib.Algebra.Polynomial.Smeval
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomial evaluation and the minimal polynomial in a Jordan algebra

Let `J` be a unital commutative Jordan algebra over `R` without `2`-torsion, and `x : J`. Since
the recursive powers `npowRec n x` are power-associative (`TauCeti.Jordan.natPowAssoc`),
evaluating a polynomial at `x`, `p ↦ ∑ aₙ • npowRec n x`, is a ring homomorphism
`TauCeti.Jordan.smevalRingHom R h2 x : R[X] →+* J`, although `J` is not associative. Its range is
the span `R[x]` of the powers of `x` (`TauCeti.Jordan.range_smevalRingHom`), which is the smallest
submodule containing `1` and `x` and closed under the product
(`TauCeti.Jordan.span_range_npowRec_le`), and it commutes with every unital multiplicative
`R`-linear map, such as a unital Jordan homomorphism (`TauCeti.Jordan.map_smevalRingHom`).

Its kernel `TauCeti.Jordan.annIdeal R h2 x` is the ideal of polynomials annihilating `x`. Over a
commutative ring the evaluation descends to an injective ring homomorphism
`TauCeti.Jordan.annIdealLift` from the commutative `R`-algebra `R[X] ⧸ annIdeal R h2 x` onto
`R[x]`, and `TauCeti.Jordan.quotientAnnIdealEquivSpan` is the resulting `R`-linear isomorphism.
So `R[x]`, with the product of `J`, is the associative commutative algebra `R[X] ⧸ annIdeal R h2 x`,
and the commutative algebra of Mathlib (ideals, the Chinese remainder theorem, idempotents)
applies to it.

Over a field `K`, the minimal polynomial `TauCeti.Jordan.minpoly K h2 x` is Mathlib's minimal
polynomial of the class of `X` in that quotient. It generates the annihilating ideal
(`TauCeti.Jordan.annIdeal_eq_span_minpoly`), so it divides exactly the polynomials vanishing at
`x` (`TauCeti.Jordan.minpoly_dvd_iff`); it is monic when `J` is finite-dimensional
(`TauCeti.Jordan.monic_minpoly`), and its degree is the dimension of `K[x]`
(`TauCeti.Jordan.natDegree_minpoly`). These are the objects on which the spectral theorem for one
element of a Euclidean Jordan algebra is built.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Sections II.1 and II.2.
-/

public section

open Polynomial

namespace TauCeti.Jordan

section Span

variable {R A : Type*} [Semiring R] [NonAssocSemiring A] [Module R A]

/-- The span of the powers of `x` is contained in every submodule that contains `1` and `x` and
is closed under the product. -/
theorem span_range_npowRec_le {S : Submodule R A} {x : A} (h1 : 1 ∈ S) (hx : x ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    Submodule.span R (Set.range fun n => npowRec n x) ≤ S := by
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact h1
  | succ n ih => exact hmul _ ih _ hx

end Span

variable {J : Type*} [NonAssocCommRing J] [IsCommJordan J]

section Semiring

variable (R : Type*) [Semiring R] [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]

/-- Evaluation of polynomials at an element `x` of a commutative Jordan algebra without
`2`-torsion: the ring homomorphism `p ↦ ∑ aₙ • npowRec n x`. It is multiplicative because the
powers of `x` are power-associative. -/
noncomputable def smevalRingHom (h2 : IsSMulRegular J (2 : ℕ)) (x : J) : R[X] →+* J :=
  letI : Pow J ℕ := ⟨fun y n => npowRec n y⟩
  haveI : NatPowAssoc J := natPowAssoc h2
  { toFun := fun p => p.smeval x
    -- `x ^ 0` is `npowRec 0 x = 1` for the local `Pow` instance.
    map_one' := by rw [smeval_one, one_smul]; rfl
    map_mul' := fun p q => smeval_mul R p q x
    map_zero' := smeval_zero R x
    map_add' := fun p q => smeval_add R p q x }

variable {R} (h2 : IsSMulRegular J (2 : ℕ)) (x : J)

/-- Evaluation at `x` is the sum `∑ aₙ • npowRec n x` over the coefficients `aₙ` of `p`. -/
theorem smevalRingHom_apply (p : R[X]) :
    smevalRingHom R h2 x p = p.sum fun n a => a • npowRec n x :=
  letI : Pow J ℕ := ⟨fun y n => npowRec n y⟩
  smeval_eq_sum p x

@[simp]
theorem smevalRingHom_monomial (n : ℕ) (r : R) :
    smevalRingHom R h2 x (monomial n r) = r • npowRec n x := by
  rw [smevalRingHom_apply, sum_monomial_index _ _ (zero_smul R _)]

@[simp]
theorem smevalRingHom_C (r : R) : smevalRingHom R h2 x (C r) = r • (1 : J) := by
  rw [← monomial_zero_left, smevalRingHom_monomial, npowRec]

@[simp]
theorem smevalRingHom_X_pow (n : ℕ) : smevalRingHom R h2 x (X ^ n) = npowRec n x := by
  rw [← monomial_one_right_eq_X_pow, smevalRingHom_monomial, one_smul]

@[simp]
theorem smevalRingHom_X : smevalRingHom R h2 x X = x := by
  simpa only [pow_one, npowRec, one_mul] using smevalRingHom_X_pow h2 x 1

@[simp]
theorem smevalRingHom_smul (r : R) (p : R[X]) :
    smevalRingHom R h2 x (r • p) = r • smevalRingHom R h2 x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
  | monomial n a => rw [smul_monomial, smevalRingHom_monomial, smevalRingHom_monomial, smul_smul,
      smul_eq_mul]

/-- The values of polynomials at `x` are exactly the span of the powers of `x`. -/
theorem range_smevalRingHom :
    Set.range (smevalRingHom R h2 x) = Submodule.span R (Set.range fun n => npowRec n x) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    rw [smevalRingHom_apply]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · intro hy
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨n, rfl⟩ := hy
      exact ⟨X ^ n, smevalRingHom_X_pow h2 x n⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ hy hz =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hz
      exact ⟨p + q, map_add _ p q⟩
    | smul r _ _ hy =>
      obtain ⟨p, rfl⟩ := hy
      exact ⟨r • p, smevalRingHom_smul h2 x r p⟩

/-- Polynomial evaluation commutes with every unital multiplicative `R`-linear map between
commutative Jordan algebras, for instance with a unital Jordan homomorphism. -/
theorem map_smevalRingHom {J' F : Type*} [NonAssocCommRing J'] [IsCommJordan J'] [Module R J']
    [SMulCommClass R J' J'] [IsScalarTower R J' J'] [FunLike F J J'] [RingHomClass F J J']
    [MulActionHomClass F R J J'] (f : F) (h2' : IsSMulRegular J' (2 : ℕ)) (p : R[X]) :
    f (smevalRingHom R h2 x p) = smevalRingHom R h2' (f x) p := by
  have hpow (n : ℕ) : f (npowRec n x) = npowRec n (f x) := by
    induction n with
    | zero => exact map_one f
    | succ n ih => rw [npowRec, npowRec, map_mul, ih]
  rw [smevalRingHom_apply, smevalRingHom_apply, Polynomial.sum, Polynomial.sum, map_sum]
  simp only [map_smul, hpow]

variable (R) in
/-- The ideal of polynomials vanishing at `x`: the kernel of evaluation at `x`. -/
def annIdeal : Ideal R[X] where
  carrier := {p | smevalRingHom R h2 x p = 0}
  zero_mem' := map_zero _
  add_mem' hp hq := by simp_all
  smul_mem' _ _ hp := by simp_all

@[simp]
theorem mem_annIdeal {p : R[X]} : p ∈ annIdeal R h2 x ↔ smevalRingHom R h2 x p = 0 :=
  Iff.rfl

end Semiring

section CommRing

variable {R : Type*} [CommRing R] [Module R J] [SMulCommClass R J J] [IsScalarTower R J J]
  (h2 : IsSMulRegular J (2 : ℕ)) (x : J)

variable (R) in
/-- Evaluation at `x` on the quotient of `R[X]` by the polynomials annihilating `x`: an injective
ring homomorphism from a commutative `R`-algebra onto the span of the powers of `x`. -/
noncomputable def annIdealLift : R[X] ⧸ annIdeal R h2 x →+* J where
  -- Mathlib's `Ideal.Quotient.lift` needs an associative codomain, so the quotient map is
  -- lifted directly.
  toFun := Quotient.lift (smevalRingHom R h2 x) fun p q h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.quotientRel_def _).mp h
  map_one' := map_one (smevalRingHom R h2 x)
  map_mul' a b := Quotient.inductionOn₂ a b (map_mul (smevalRingHom R h2 x))
  map_zero' := map_zero (smevalRingHom R h2 x)
  map_add' a b := Quotient.inductionOn₂ a b (map_add (smevalRingHom R h2 x))

@[simp]
theorem annIdealLift_mk (p : R[X]) :
    annIdealLift R h2 x (Ideal.Quotient.mk _ p) = smevalRingHom R h2 x p :=
  (rfl)

/-- Evaluation on the quotient by the annihilating ideal is injective. -/
theorem annIdealLift_injective : Function.Injective (annIdealLift R h2 x) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [annIdealLift_mk] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_annIdeal h2 x).mpr ha)

@[simp]
theorem annIdealLift_smul (r : R) (a : R[X] ⧸ annIdeal R h2 x) :
    annIdealLift R h2 x (r • a) = r • annIdealLift R h2 x a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
  simp only [Ideal.Quotient.mk_eq_mk, annIdealLift_mk, smevalRingHom_smul]

/-- Evaluation on the quotient by the annihilating ideal takes its values exactly in the span of
the powers of `x`. -/
theorem range_annIdealLift :
    Set.range (annIdealLift R h2 x) =
      Submodule.span R (Set.range fun n => npowRec n x) := by
  rw [← range_smevalRingHom h2 x, ← Ideal.Quotient.mk_surjective.range_comp]
  exact congrArg Set.range (funext (annIdealLift_mk h2 x))

variable (R) in
/-- The span of the powers of `x` is `R`-linearly isomorphic to `R[X] ⧸ annIdeal R h2 x`, through
evaluation at `x`. -/
noncomputable def quotientAnnIdealEquivSpan :
    (R[X] ⧸ annIdeal R h2 x) ≃ₗ[R] Submodule.span R (Set.range fun n => npowRec n x) :=
  (LinearEquiv.ofInjective
    { toFun := annIdealLift R h2 x
      map_add' := map_add _
      map_smul' := annIdealLift_smul h2 x } (annIdealLift_injective h2 x)).trans
    (LinearEquiv.ofEq _ _ (SetLike.coe_injective (range_annIdealLift h2 x)))

@[simp]
theorem coe_quotientAnnIdealEquivSpan_apply (a : R[X] ⧸ annIdeal R h2 x) :
    (quotientAnnIdealEquivSpan R h2 x a : J) = annIdealLift R h2 x a := by
  simp [quotientAnnIdealEquivSpan]

end CommRing

section Field

variable (K : Type*) [Field K] [Module K J] [SMulCommClass K J J] [IsScalarTower K J J]
  (h2 : IsSMulRegular J (2 : ℕ)) (x : J)

/-- The minimal polynomial of an element `x` of a commutative Jordan algebra over a field: the
minimal polynomial of the class of `X` in `K[X] ⧸ annIdeal K h2 x`. It generates the ideal of
polynomials vanishing at `x` (`TauCeti.Jordan.annIdeal_eq_span_minpoly`), and it is monic when the
algebra is finite-dimensional (`TauCeti.Jordan.monic_minpoly`). -/
noncomputable def minpoly : K[X] :=
  _root_.minpoly K (Ideal.Quotient.mk (annIdeal K h2 x) X)

/-- The minimal polynomial generates the ideal of polynomials vanishing at `x`. -/
theorem annIdeal_eq_span_minpoly : annIdeal K h2 x = Ideal.span {minpoly K h2 x} := by
  have h : RingHom.ker (aeval (Ideal.Quotient.mk (annIdeal K h2 x) X)) =
      annIdeal K h2 x := by
    ext p
    rw [RingHom.mem_ker, ← Ideal.Quotient.mkₐ_eq_mk K, aeval_algHom_apply, aeval_X_left_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rw [← h, _root_.minpoly.ker_aeval_eq_span_minpoly, Ideal.span, minpoly]

variable {K}

/-- The minimal polynomial divides exactly the polynomials vanishing at `x`. -/
theorem minpoly_dvd_iff {p : K[X]} : minpoly K h2 x ∣ p ↔ smevalRingHom K h2 x p = 0 := by
  rw [← mem_annIdeal, annIdeal_eq_span_minpoly, Ideal.mem_span_singleton]

@[simp]
theorem smevalRingHom_minpoly : smevalRingHom K h2 x (minpoly K h2 x) = 0 :=
  (minpoly_dvd_iff h2 x).mp dvd_rfl

/-- The degree of the minimal polynomial of `x` is the dimension of the span of its powers. -/
theorem natDegree_minpoly :
    (minpoly K h2 x).natDegree =
      Module.finrank K (Submodule.span K (Set.range fun n => npowRec n x)) := by
  rw [← (quotientAnnIdealEquivSpan K h2 x).finrank_eq, annIdeal_eq_span_minpoly,
    finrank_quotient_span_eq_natDegree]

/-- In a finite-dimensional commutative Jordan algebra the minimal polynomial is monic. -/
theorem monic_minpoly [FiniteDimensional K J] : (minpoly K h2 x).Monic := by
  have : FiniteDimensional K (K[X] ⧸ annIdeal K h2 x) :=
    Module.Finite.equiv (quotientAnnIdealEquivSpan K h2 x).symm
  exact _root_.minpoly.monic (Algebra.IsIntegral.isIntegral _)

end Field

end TauCeti.Jordan
