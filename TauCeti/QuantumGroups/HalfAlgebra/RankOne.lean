/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.QuantumGroups.HalfAlgebra.PolynomialProjection
import TauCeti.QuantumGroups.QuantumInteger.Span
import TauCeti.RingTheory.Algebraic.LinearIndependent

/-!
# Lusztig's half algebra on one generator

Pairing a power of a simple generator with a polynomial in that generator extracts the
corresponding coefficient, multiplied by the norm of the power. The norms are nonzero at a
generic Cartan parameter, so a simple generator generates a polynomial subalgebra in any rank.
In rank one this is the whole half algebra and the radical of the free pairing vanishes.
The radical also vanishes for empty index types, with no restriction on the parameter.

If `χ i i = t²` and no quantum factorial at `t` is zero, then the quantum divided powers `θᵢ^(n)`
at `t` are linearly independent in any rank (`linearIndependent_quantumDividedPower_halfGenerator`),
and in rank one they are a basis (`halfDividedPowerBasis`).

The rank-one norm is the quantum factorial times a power of the parameter in Lusztig's
form with generator norm one. So `θᵢⁿ = 0` if `[n]! = 0` and the parameter is not its own inverse,
and the product formula for the divided powers of `θᵢ` holds at every parameter.
See G. Lusztig, *Introduction to Quantum Groups*, §1.2 for the form and its normalization.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Polynomial

section Pairing

variable {R I : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R)
variable (hχ : ∀ i j, χ i j = χ j i)

/-- Pairing with the `n`th power of a simple generator extracts the `n`th coefficient of a
polynomial in that generator, weighted by the norm of the power. -/
theorem halfPairing_generator_pow_aeval (i : I) (n : ℕ) (p : Polynomial R) :
    halfPairing χ hχ (halfGenerator χ hχ i ^ n) (aeval (halfGenerator χ hχ i) p) =
      freePairing χ (ι R i ^ n) (ι R i ^ n) * p.coeff n := by
  have h : aeval (halfGenerator χ hχ i) p = halfMk χ hχ (aeval (ι R i) p) := by
    rw [← aeval_algHom_apply, halfMk_ι]
  rw [h, ← halfMk_ι, ← map_pow, halfPairing_halfMk, freePairing_ι_pow_left, freeToPolynomial_aeval]

/-- A power of a simple generator is nonzero when its norm for Lusztig's form is nonzero. -/
theorem halfGenerator_pow_ne_zero {i : I} {n : ℕ}
    (h : freePairing χ (ι R i ^ n) (ι R i ^ n) ≠ 0) : halfGenerator χ hχ i ^ n ≠ 0 := fun h0 =>
  h (by simpa [h0] using (halfPairing_generator_pow_aeval χ hχ i n (X ^ n)).symm)

/-- A power of a simple generator is zero exactly when its norm for Lusztig's form is zero. -/
theorem halfGenerator_pow_eq_zero_iff {i : I} {n : ℕ} :
    halfGenerator χ hχ i ^ n = 0 ↔ freePairing χ (ι R i ^ n) (ι R i ^ n) = 0 := by
  refine ⟨fun h ↦ by_contra fun h' ↦ halfGenerator_pow_ne_zero χ hχ h' h, fun h ↦ ?_⟩
  rw [← halfMk_ι, ← map_pow, halfMk_eq_zero_iff, mem_halfRadical]
  intro y
  rw [freePairing_ι_pow_left, h, zero_mul]

/-- Polynomial evaluation at a simple generator is injective when the norms of its powers for
Lusztig's form are not zero divisors. -/
theorem aeval_halfGenerator_injective (i : I)
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    Function.Injective (aeval (halfGenerator χ hχ i) : Polynomial R →ₐ[R] Half χ hχ) :=
  Function.LeftInverse.injective (halfToPolynomial_aeval χ hχ h)

/-- The powers of a simple generator of Lusztig's half algebra are linearly independent when
the norms of all of them are not zero divisors. -/
theorem linearIndependent_halfGenerator_pow (i : I)
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    LinearIndependent R fun n : ℕ => halfGenerator χ hχ i ^ n :=
  (transcendental_iff_injective.mpr (aeval_halfGenerator_injective χ hχ i h)).linearIndependent_pow

variable [IsDomain R]

/-- With at most one simple generator, an algebra map out of the free algebra kills the radical of
Lusztig's form as soon as it kills every power `θᵢⁿ` of norm zero. This supplies the radical
relations for a tuple of operators in rank one, at an arbitrary parameter. -/
theorem lift_eq_zero_of_mem_halfRadical_of_subsingleton [Subsingleton I] {A : Type*} [Semiring A]
    [Algebra R A] {g : I → A}
    (hg : ∀ (i : I) (n : ℕ), freePairing χ (ι R i ^ n) (ι R i ^ n) = 0 → g i ^ n = 0)
    {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) : FreeAlgebra.lift R g x = 0 := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
  · rw [show g = 0 from funext fun j => isEmptyElim j]
    exact lift_zero_eq_zero_of_mem_halfRadical hx
  · let : Nonempty I := ⟨i⟩
    have hsurj : Function.Surjective (aeval (ι R i) : Polynomial R →ₐ[R] FreeAlgebra R I) := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval,
        ← Set.range_eq_singleton (f := ι R) (fun j => congrArg (ι R) (Subsingleton.elim j i))]
      exact FreeAlgebra.adjoin_range_ι R I
    obtain ⟨p, rfl⟩ := hsurj x
    have hχ (j k : I) : χ j k = χ k j := by rw [Subsingleton.elim j k]
    have hz := (halfMk_eq_zero_iff χ hχ _).2 hx
    rw [← aeval_algHom_apply, halfMk_ι] at hz
    rw [← aeval_algHom_apply, FreeAlgebra.lift_ι_apply, aeval_eq_sum_range]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hn := halfPairing_generator_pow_aeval χ hχ i n p
    rw [hz, map_zero, eq_comm, mul_eq_zero] at hn
    rcases hn with hn | hn
    · rw [hg i n hn, smul_zero]
    · rw [hn, zero_smul]

/-- For at most one simple generator, nonzero norms of its powers force the radical of
the free pairing to vanish. -/
theorem halfIdeal_eq_bot_of_subsingleton [Subsingleton I]
    (h : ∀ (i : I) (n : ℕ), freePairing χ (ι R i ^ n) (ι R i ^ n) ≠ 0) :
    halfIdeal χ hχ = ⊥ := by
  refine le_antisymm (fun x hx => Ideal.mem_bot.mpr ?_) bot_le
  have hid : FreeAlgebra.lift R (ι R) = AlgHom.id R (FreeAlgebra R I) :=
    FreeAlgebra.lift_comp_ι (AlgHom.id R (FreeAlgebra R I))
  simpa only [hid, AlgHom.id_apply] using
    lift_eq_zero_of_mem_halfRadical_of_subsingleton χ (g := ι R)
    (fun i n hn => (h i n hn).elim) ((mem_halfIdeal χ hχ).1 hx)

end Pairing

section Polynomial

variable {R I : Type*} [CommRing R] [DecidableEq I] [Subsingleton I] (χ : I → I → R)
variable (hχ : ∀ i j, χ i j = χ j i)

/-- In rank one with zero radical, the polynomial algebra identifies with Lusztig's half algebra,
with `X` mapped to the simple generator. -/
def polynomialEquivHalf (h : halfIdeal χ hχ = ⊥) (i : I) : Polynomial R ≃ₐ[R] Half χ hχ := by
  let f : Polynomial R →ₐ[R] Half χ hχ := aeval (halfGenerator χ hχ i)
  let g := halfLift χ hχ (FreeAlgebra.lift R (fun _ => (Polynomial.X : Polynomial R))) (by
    intro x hx
    rw [← mem_halfIdeal χ hχ, h, Ideal.mem_bot] at hx
    simp [hx])
  exact AlgEquiv.ofAlgHom f g
    (half_algHom_ext_generators χ hχ fun j => by
      rw [Subsingleton.elim j i, AlgHom.comp_apply, AlgHom.id_apply]
      simp [f, g]) (by ext; simp [f, g])

/-- The polynomial comparison acts by evaluation at the simple generator. -/
@[simp]
theorem polynomialEquivHalf_apply (h : halfIdeal χ hχ = ⊥) (i : I) (p : Polynomial R) :
    polynomialEquivHalf χ hχ h i p = aeval (halfGenerator χ hχ i) p :=
  (rfl)

/-- The inverse polynomial comparison sends the simple generator to `X`. -/
@[simp]
theorem polynomialEquivHalf_symm_generator (h : halfIdeal χ hχ = ⊥) (i j : I) :
    (polynomialEquivHalf χ hχ h i).symm (halfGenerator χ hχ j) = Polynomial.X := by
  apply (polynomialEquivHalf χ hχ h i).injective
  simp [Subsingleton.elim j i]

end Polynomial

section QuantumFactorial

variable {K I : Type*} [Field K] [DecidableEq I] (χ : I → I → K)

/-- If the diagonal braiding at `i` is `t²`, the norm of `θᵢⁿ` is
`t^(n(n-1)/2) [n]_t!` in the form with generator norm one. -/
theorem freePairing_ι_pow_ι_pow_quantumFactorial (i : I) {t : K}
    (ht : t - t⁻¹ ≠ 0) (hχ : χ i i = t ^ 2) (n : ℕ) :
    freePairing χ (ι K i ^ n) (ι K i ^ n) = t ^ (n.choose 2) * quantumFactorial t n := by
  rw [freePairing_ι_pow_ι_pow, hχ]
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [← pow_mul] at ih ⊢
    rw [Finset.prod_range_succ, ih, sum_range_pow_two_mul_eq_pow_mul_quantumInteger ht,
      Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add, quantumFactorial_succ]
    push_cast
    ring

/-- If the diagonal braiding at `i` is `t²` and `θᵢⁿ` has norm zero, then `[n]_t! = 0`. This holds
for every `t`, as `[n]_t! = 0` for `n > 0` when `t - t⁻¹ = 0`. -/
theorem quantumFactorial_eq_zero_of_freePairing_ι_pow_eq_zero {i : I} {t : K}
    (hχ : χ i i = t ^ 2) {n : ℕ} (h : freePairing χ (ι K i ^ n) (ι K i ^ n) = 0) :
    quantumFactorial t n = 0 := by
  by_cases h1 : t - t⁻¹ = 0
  · rcases n with _ | n
    · simp at h
    · rw [quantumFactorial_succ, quantumInteger_def, h1, div_zero, mul_zero]
  · rw [freePairing_ι_pow_ι_pow_quantumFactorial χ i h1 hχ] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (ne_zero_of_sub_inv_ne_zero h1))

/-- If the diagonal braiding at `i` is `t²` with `t ≠ t⁻¹`, and `[n]_t! = 0`, then `θᵢⁿ = 0` in the
half algebra. -/
theorem halfGenerator_pow_eq_zero_of_quantumFactorial_eq_zero (hsymm : ∀ i j, χ i j = χ j i)
    {i : I} {t : K} (ht : t - t⁻¹ ≠ 0) (hχ : χ i i = t ^ 2) {n : ℕ}
    (h : quantumFactorial t n = 0) : halfGenerator χ hsymm i ^ n = 0 := by
  rw [halfGenerator_pow_eq_zero_iff, freePairing_ι_pow_ι_pow_quantumFactorial χ i ht hχ, h,
    mul_zero]

/-- The product `θᵢ^(a) θᵢ^(b) = [a + b choose a]_t θᵢ^(a + b)` in the half algebra, if the diagonal
braiding at `i` is `t²`. This holds for every `t`: if `[a + b]_t! = 0`, then both sides are zero. -/
theorem quantumDividedPower_halfGenerator_mul_quantumDividedPower_halfGenerator
    (hsymm : ∀ i j, χ i j = χ j i) {i : I} {t : K} (hχ : χ i i = t ^ 2) (a b : ℕ) :
    quantumDividedPower t (halfGenerator χ hsymm i) a *
        quantumDividedPower t (halfGenerator χ hsymm i) b =
      quantumBinomial t (a + b) a • quantumDividedPower t (halfGenerator χ hsymm i) (a + b) := by
  by_cases hab : quantumFactorial t (a + b) = 0
  · rw [quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero hab, smul_zero]
    rcases quantumDividedPower_cases t (halfGenerator χ hsymm i) (halfGenerator χ hsymm i) a b with
      h | h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
    · have ht := sub_inv_ne_zero_of_quantumFactorial_ne_zero (n := max a b)
        (fun h0 ↦ by simp [show a = 0 by omega, show b = 0 by omega] at hab) h
      rw [quantumDividedPower_def, quantumDividedPower_def, smul_mul_smul_comm, ← pow_add,
        halfGenerator_pow_eq_zero_of_quantumFactorial_eq_zero χ hsymm ht hχ hab, smul_zero]
  · exact quantumDividedPower_mul_quantumDividedPower _ hab

end QuantumFactorial

section DividedPower

variable {K I : Type*} [Field K] [DecidableEq I] {χ : I → I → K} {hχ : ∀ i j, χ i j = χ j i}
  {i : I} {t : K}

/-- If `χ i i = t²` and no quantum factorial at `t` is zero, then the quantum divided powers
`θᵢ^(n)` at `t` are linearly independent. -/
theorem linearIndependent_quantumDividedPower_halfGenerator (ht : χ i i = t ^ 2)
    (hgen : ∀ n, quantumFactorial t n ≠ 0) :
    LinearIndependent K (quantumDividedPower t (halfGenerator χ hχ i)) :=
  linearIndependent_quantumDividedPower hgen <|
    linearIndependent_halfGenerator_pow χ hχ i fun n => (IsRegular.of_ne_zero fun h =>
      hgen n (quantumFactorial_eq_zero_of_freePairing_ι_pow_eq_zero χ ht h)).left

/-- If `i` is the only index and no quantum factorial at `t` is zero, then the quantum divided
powers `θᵢ^(n)` at `t` span the half algebra. -/
theorem span_range_quantumDividedPower_halfGenerator_eq_top [Subsingleton I]
    (hgen : ∀ n, quantumFactorial t n ≠ 0) :
    Submodule.span K (Set.range (quantumDividedPower t (halfGenerator χ hχ i))) = ⊤ := by
  rw [← toSubmodule_adjoin_range_quantumDividedPower hgen fun _ _ => ⟨_, rfl⟩,
    Algebra.toSubmodule_eq_top, eq_top_iff, ← adjoin_range_halfGenerator χ hχ]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨j, rfl⟩
  obtain rfl := Subsingleton.elim i j
  exact ⟨1, quantumDividedPower_one
    (sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (hgen 1)) _⟩

variable [Subsingleton I] (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)

variable (χ hχ i) in
/-- The basis of the half algebra formed by the quantum divided powers `θᵢ^(n)` at `t`, if `i` is
the only index, `χ i i = t²` and no quantum factorial at `t` is zero. -/
def halfDividedPowerBasis : Module.Basis ℕ K (Half χ hχ) :=
  .mk (linearIndependent_quantumDividedPower_halfGenerator ht hgen)
    (span_range_quantumDividedPower_halfGenerator_eq_top hgen).ge

@[simp]
theorem halfDividedPowerBasis_apply (n : ℕ) :
    halfDividedPowerBasis χ hχ i ht hgen n = quantumDividedPower t (halfGenerator χ hχ i) n :=
  Module.Basis.mk_apply ..

end DividedPower

section Cartan

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
variable (D : CartanDatum I X Y) {q : K}

/-- The powers of a simple generator have nonzero norms when its parameter is generic. -/
theorem freePairing_ι_pow_ι_pow_ne_zero {i : I}
    (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (n : ℕ) :
    freePairing (cartanBraiding D q) (ι K i ^ n) (ι K i ^ n) ≠ 0 := fun h =>
  quantumFactorial_ne_zero hi n
    (quantumFactorial_eq_zero_of_freePairing_ι_pow_eq_zero _ (cartanBraiding_self D q i) h)

/-- At a generic Cartan parameter the radical vanishes for a datum of rank at most one.
In rank one this gives the polynomial comparison `polynomialEquivHalf`. -/
theorem halfIdeal_cartanBraiding_eq_bot [Subsingleton I] (hq : IsGenericQuantumParameter q) :
    halfIdeal (cartanBraiding D q) (cartanBraiding_symm D q) = ⊥ :=
  halfIdeal_eq_bot_of_subsingleton _ _ fun i n =>
    freePairing_ι_pow_ι_pow_ne_zero D (hq.pow (D.symmetrizer_pos i)) n

end Cartan

end TauCeti
