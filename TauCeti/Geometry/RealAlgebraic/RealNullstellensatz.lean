/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Ideal.RealRadical
import TauCeti.Geometry.RealAlgebraic.ArtinLang

/-!
# The real Nullstellensatz

Let `R` be a real closed field and let `I` be an ideal of polynomials over `R` in finitely many
variables. The polynomials that vanish at every zero of `I` with coordinates in `R` form the real
radical of `I`: they are the polynomials `f` for which `f ^ (2 * m) + s ∈ I` for some `m` and some
sum of squares `s` (`Ideal.mem_realRadical_iff`). So `I` is the vanishing ideal of its zero set
exactly when it is real.

More generally, let `A` be a finitely generated commutative algebra over `R`. An element of `A` lies
in the real radical of an ideal `I` exactly when every algebra homomorphism `A → R` that vanishes on
`I` maps it to zero. For the proof, let `a` lie outside the real radical of `I`. Some real prime
ideal `P` contains `I` and not `a`. The fraction field of `A ⧸ P` has an ordering, in which the
class of `a` has a nonzero sign, and the Artin–Lang theorem gives a homomorphism `A ⧸ P → R` at
which `a` has the same sign.

## Main results

* `Ideal.mem_realRadical_iff_forall_algHom`: the real radical of an ideal of a finitely generated
  algebra over a real closed field, in terms of the points of the algebra over that field.
* `MvPolynomial.isReal_vanishingIdeal`: a vanishing ideal over a formally real field is real.
* `MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical`: the **real Nullstellensatz**.
* `MvPolynomial.vanishingIdeal_zeroLocus_eq_self_iff`: an ideal is the vanishing ideal of its zero
  set exactly when it is real.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 4.1.4,
  p. 84, and Corollary 4.1.8, p. 86.

The statements on polynomials are adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, `POLY/Positivity/Positivstellensatz.lean`, where they are
deduced from the Positivstellensatz.
-/

public section

/-- Let `A` be a finitely generated commutative algebra over a real closed field `R`. An element of
`A` lies in the real radical of an ideal `I` exactly when it is mapped to zero by every algebra
homomorphism `A → R` that vanishes on `I`. -/
theorem Ideal.mem_realRadical_iff_forall_algHom (R : Type*) {A : Type*} [Field R] [IsRealClosed R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] {I : Ideal A} {a : A} :
    a ∈ I.realRadical ↔ ∀ φ : A →ₐ[R] R, I ≤ RingHom.ker (φ : A →+* R) → φ a = 0 := by
  refine ⟨fun ha φ hφ ↦
    RingHom.mem_ker.1 ((realRadical_le_iff (RingHom.isReal_ker (φ : A →+* R))).2 hφ ha), fun h ↦ ?_⟩
  rw [realRadical_eq_sInf, mem_sInf]
  rintro P ⟨hIP, hP, hreal⟩
  by_contra haP
  have := P.isReal_iff_isSemireal_fractionRing.1 hreal
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := R)
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := FractionRing (A ⧸ P))
  -- The Artin–Lang theorem for `A ⧸ P` and the class of `a`, which is not zero.
  obtain ⟨y, hy⟩ := (IsScalarTower.toAlgHom R (A ⧸ P) (FractionRing (A ⧸ P))).exists_sign_eq
    fun _ : Unit ↦ Quotient.mk P a
  have hya : y (Quotient.mk P a) = 0 := h (y.comp (Quotient.mkₐ R P)) fun p hp ↦ by
    rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply, Quotient.mkₐ_eq_mk,
      Quotient.eq_zero_iff_mem.2 (hIP hp), map_zero]
  rw [hya, sign_zero, eq_comm, sign_eq_zero_iff, IsScalarTower.coe_toAlgHom',
    FaithfulSMul.algebraMap_eq_zero_iff, Quotient.eq_zero_iff_mem] at hy
  exact haP (hy ())

namespace MvPolynomial

variable {σ : Type*}

/-- The polynomials that vanish on a set of points with coordinates in a formally real field form a
real ideal. -/
theorem isReal_vanishingIdeal {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFormallyReal K]
    (V : Set (σ → K)) : (vanishingIdeal k V).IsReal :=
  Ideal.isReal_iff_forall_isSumSq.2 fun _ _ hs h ↦ mem_vanishingIdeal_iff.2 fun x hx ↦
    RingHom.mem_ker.1 <| (RingHom.isReal_ker (aeval (R := k) x : MvPolynomial σ k →+* K))
      |>.mem_of_sq_add_mem hs (RingHom.mem_ker.2 (mem_vanishingIdeal_iff.1 h x hx))

variable {R : Type*} [Field R] [IsRealClosed R] [Finite σ]

/-- **Real Nullstellensatz** (Bochnak–Coste–Roy, Corollary 4.1.8, p. 86): over a real closed field
`R`, the polynomials in finitely many variables that vanish at every zero of an ideal `I` with
coordinates in `R` form the real radical of `I`. -/
theorem vanishingIdeal_zeroLocus_eq_realRadical (I : Ideal (MvPolynomial σ R)) :
    vanishingIdeal R (zeroLocus R I) = I.realRadical := by
  refine le_antisymm (fun f hf ↦ ?_)
    ((Ideal.realRadical_le_iff (isReal_vanishingIdeal _)).2 (le_vanishingIdeal_zeroLocus I))
  refine (Ideal.mem_realRadical_iff_forall_algHom R).2 fun φ hφ ↦ ?_
  rw [aeval_unique φ] at hφ ⊢
  exact mem_vanishingIdeal_iff.1 hf _ (mem_zeroLocus_iff.2 fun p hp ↦ RingHom.mem_ker.1 (hφ hp))

/-- Over a real closed field, an ideal of polynomials in finitely many variables is the vanishing
ideal of its zero set exactly when it is real (Bochnak–Coste–Roy, Theorem 4.1.4, p. 84). -/
theorem vanishingIdeal_zeroLocus_eq_self_iff {I : Ideal (MvPolynomial σ R)} :
    vanishingIdeal R (zeroLocus R I) = I ↔ I.IsReal := by
  rw [vanishingIdeal_zeroLocus_eq_realRadical, Ideal.realRadical_eq_self_iff]

end MvPolynomial
