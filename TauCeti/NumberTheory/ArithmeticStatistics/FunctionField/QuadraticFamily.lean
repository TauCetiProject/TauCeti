/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Quadratic
public import TauCeti.RingTheory.Polynomial.Monic.Squarefree
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Quadratic function fields of a fixed squarefree degree

Let `K` be a field with `2 ≠ 0`, for instance `𝔽_q` with `q` odd, and `n ≥ 0`. Every quadratic
extension of the rational function field `K(t)` is `L_f = K(t)[y] / (y² - f)` for a squarefree
polynomial `f ∈ K[t]` (`TauCeti.exists_squarefree_sq_eq_of_finrank_ratFunc_eq_two`). This file
sets up the family of such `f` of degree exactly `n` up to the ambiguity of that description.

* `Polynomial.QuadraticFunctionField f` is `L_f = K(t)[y] / (y² - f)`, set up in
  `TauCeti.FieldTheory.FunctionField.Quadratic`; it is a field when `f` has odd degree
  (`Polynomial.irreducible_quadraticPoly`).
* `TauCeti.QuadraticFamily K n` is the set `P_n = Polynomial.squarefreePolysOfDegree K n` modulo
  `f ~ u² f` for `u ∈ Kˣ` (`TauCeti.QuadraticFamily.squareClassSetoid`), the family `S_n` of
  Ellenberg–Venkatesh–Westerland.
* Two squarefree polynomials give `K(t)`-isomorphic algebras exactly when they differ by a square
  constant (`Polynomial.nonempty_algEquiv_quadraticFunctionField_iff`), so the classes of
  `QuadraticFamily K n` are exactly the isomorphism classes of the `L_f` with `f ∈ P_n`
  (`TauCeti.QuadraticFamily.mk_eq_mk_iff_nonempty_algEquiv`). For odd `n` every `L_f` is a field,
  so `S_n` parametrizes, up to `K(t)`-isomorphism, the quadratic extensions `L_f` of `K(t)` with
  `f` squarefree of degree `n`. Functions on `S_n` are defined with
  `TauCeti.QuadraticFamily.lift`, and `TauCeti.QuadraticFamily.ind` is its induction principle.

Over a finite field `𝔽_q` with `q` odd, each class has exactly `(q - 1) / 2` representatives
(`TauCeti.QuadraticFamily.natCard_fiber`), so averages over `S_n` are averages over `P_n`, and
`|S_n| = 2 s_n` where `s_n` counts the monic squarefree polynomials of degree `n`
(`TauCeti.natCard_quadraticFamily`). Hence `|S₀| = 2`, `|S₁| = 2q` and `|S_n| = 2 (qⁿ - qⁿ⁻¹)` for
`n ≥ 2`. The monic polynomials are representatives of the classes whose leading coefficient is a
square, exactly half of them (`TauCeti.QuadraticFamily.two_mul_ncard_image_mk_monic`).

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §8.7.
-/

public section

open Polynomial

namespace TauCeti

/-- Multiplying by `u²` and then by `v²` is multiplying by `(v u)²`. -/
private theorem C_sq_mul_C_sq_mul {K : Type*} [Field K] (u v : Kˣ) (f : K[X]) :
    C ((v : K) ^ 2) * (C ((u : K) ^ 2) * f) = C (((v * u : Kˣ) : K) ^ 2) * f := by
  rw [← mul_assoc, ← C_mul, ← mul_pow, Units.val_mul]

variable (K : Type*) [Field K] (n : ℕ)

/-- Two squarefree polynomials of degree `n` are equivalent when one is `u² f` for a nonzero
constant `u` and the other is `f`: the orbits of the squares `(Kˣ)²` acting on
`Polynomial.squarefreePolysOfDegree K n` by multiplication. -/
def QuadraticFamily.squareClassSetoid : Setoid (squarefreePolysOfDegree K n) where
  r f g := ∃ u : Kˣ, (g : K[X]) = C ((u : K) ^ 2) * f
  iseqv.refl _ := ⟨1, by simp⟩
  iseqv.symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [hu, C_sq_mul_C_sq_mul, inv_mul_cancel]; simp⟩
  iseqv.trans := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, by rw [hv, hu, C_sq_mul_C_sq_mul]⟩

variable {K n} in
/-- Two squarefree polynomials of degree `n` are related by
`TauCeti.QuadraticFamily.squareClassSetoid` exactly when the second is a nonzero square constant
times the first. -/
@[simp]
theorem QuadraticFamily.squareClassSetoid_iff {f g : squarefreePolysOfDegree K n} :
    squareClassSetoid K n f g ↔ ∃ u : Kˣ, (g : K[X]) = C ((u : K) ^ 2) * f :=
  Iff.rfl

/-- **The family `S_n` of quadratic function fields of degree `n`.** The squarefree polynomials
`f ∈ K[t]` of degree `n` up to multiplication by the squares of `Kˣ`. A class `[f]` stands for the
quadratic algebra `L_f = K(t)[y] / (y² - f)` (`Polynomial.QuadraticFunctionField`), which is
determined by the class up to isomorphism and determines it
(`TauCeti.QuadraticFamily.mk_eq_mk_iff_nonempty_algEquiv`). -/
def QuadraticFamily : Type _ :=
  Quotient (QuadraticFamily.squareClassSetoid K n)

namespace QuadraticFamily

variable {K n}

/-- The class `[f]` of a squarefree polynomial of degree `n`. -/
def mk (f : squarefreePolysOfDegree K n) : QuadraticFamily K n :=
  Quotient.mk _ f

theorem mk_surjective : Function.Surjective (mk : squarefreePolysOfDegree K n → _) :=
  Quotient.mk_surjective

/-- **Induction on `S_n`.** To prove a statement for every class, prove it for the class `[f]` of
each squarefree polynomial `f` of degree `n`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem ind {motive : QuadraticFamily K n → Prop} (h : ∀ f, motive (mk f))
    (x : QuadraticFamily K n) : motive x :=
  Quotient.ind h x

/-- A function on `S_n` defined by a function `φ` on squarefree polynomials of degree `n` that
takes the same value on `f` and `u² f` for every `u ∈ Kˣ`. -/
def lift {β : Sort*} (φ : squarefreePolysOfDegree K n → β)
    (h : ∀ (f g : squarefreePolysOfDegree K n) (u : Kˣ), (g : K[X]) = C ((u : K) ^ 2) * f →
      φ f = φ g) :
    QuadraticFamily K n → β :=
  Quotient.lift φ fun f g ⟨u, hu⟩ ↦ h f g u hu

/-- `TauCeti.QuadraticFamily.lift φ h` takes the value `φ f` on the class `[f]`. -/
@[simp]
theorem lift_mk {β : Sort*} (φ : squarefreePolysOfDegree K n → β)
    (h : ∀ (f g : squarefreePolysOfDegree K n) (u : Kˣ), (g : K[X]) = C ((u : K) ^ 2) * f →
      φ f = φ g)
    (f : squarefreePolysOfDegree K n) : lift φ h (mk f) = φ f :=
  (rfl)

/-- Two squarefree polynomials have the same class exactly when one is a square constant times the
other. -/
theorem mk_eq_mk_iff {f g : squarefreePolysOfDegree K n} :
    mk f = mk g ↔ ∃ u : Kˣ, (g : K[X]) = C ((u : K) ^ 2) * f :=
  Quotient.eq

/-- **The classes of `S_n` are the isomorphism classes of quadratic function fields.** Away from
characteristic two, `[f] = [g]` if and only if `K(t)[y] / (y² - f)` and `K(t)[y] / (y² - g)` are
isomorphic over `K(t)`. -/
theorem mk_eq_mk_iff_nonempty_algEquiv [NeZero (2 : K)] {f g : squarefreePolysOfDegree K n} :
    mk f = mk g ↔ Nonempty
      (QuadraticFunctionField (f : K[X]) ≃ₐ[RatFunc K] QuadraticFunctionField (g : K[X])) := by
  rw [mk_eq_mk_iff, nonempty_algEquiv_quadraticFunctionField_iff
    (mem_squarefreePolysOfDegree_iff.mp f.property).1
    (mem_squarefreePolysOfDegree_iff.mp g.property).1]

instance [Finite K] : Finite (QuadraticFamily K n) :=
  Quotient.finite _

/-- **Every class of `S_n` has `(q - 1) / 2` representatives**, in the form `2 · #[f] = q - 1`: the
representatives of `[f]` are the `s f` for `s` in the subgroup of squares of `𝔽_qˣ`, which has
index two when `q` is odd. Cardinalities are `Nat.card`, so for an infinite field both sides are
`0`. -/
theorem two_mul_natCard_fiber [NeZero (2 : K)] (x : QuadraticFamily K n) :
    2 * Nat.card {f // mk f = x} = Nat.card K - 1 := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  have hf0 : (f : K[X]) ≠ 0 := (mem_squarefreePolysOfDegree_iff.mp f.property).1.ne_zero
  -- The representatives of `[f]` are the `C s * f` for `s` a square in `Kˣ`.
  let φ : (powMonoidHom 2 : Kˣ →* Kˣ).range → {g // mk g = mk f} := fun s ↦
    ⟨⟨C ((s : Kˣ) : K) * f, (C_mul_mem_squarefreePolysOfDegree_iff (s : Kˣ).ne_zero).mpr
      f.property⟩, by
      obtain ⟨u, hu⟩ := s.property
      exact (mk_eq_mk_iff.mpr ⟨u, by simp [← hu]⟩).symm⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun s t hst ↦ Subtype.ext (Units.ext (C_injective (mul_right_cancel₀ hf0 ?_))), ?_⟩
    · exact congrArg (fun g : {g // mk g = mk f} ↦ (g.val : K[X])) hst
    · rintro ⟨g, hg⟩
      obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hg.symm
      exact ⟨⟨u ^ 2, u, rfl⟩, Subtype.ext (Subtype.ext (by simp [φ, hu]))⟩
  -- The squares have index two.
  have hchar : ringChar K ≠ 2 := fun h ↦ two_ne_zero (α := K) (by
    simpa [h] using CharP.cast_eq_zero K (ringChar K))
  rw [← Nat.card_eq_of_bijective φ hφ, FiniteField.two_mul_natCard_range_powMonoidHom_two hchar]

/-- **Every class of `S_n` has `(q - 1) / 2` representatives** in `P_n`, for `q` odd. -/
theorem natCard_fiber [NeZero (2 : K)] (x : QuadraticFamily K n) :
    Nat.card {f // mk f = x} = (Nat.card K - 1) / 2 := by
  rw [← two_mul_natCard_fiber x, Nat.mul_div_cancel_left _ two_pos]

/-- Distinct monic polynomials have distinct classes: `u² f = g` with `f, g` monic forces
`u² = 1`. -/
theorem injOn_mk_monic : Set.InjOn (mk : squarefreePolysOfDegree K n → _) {f | (f : K[X]).Monic} :=
  fun f hf g hg hfg ↦ by
    obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hfg
    have h1 : (u : K) ^ 2 = 1 := by
      have := congrArg leadingCoeff hu
      rwa [leadingCoeff_mul, leadingCoeff_C, hf.leadingCoeff, hg.leadingCoeff, mul_one,
        eq_comm] at this
    exact Subtype.ext (by rw [hu, h1, C_1, one_mul])

/-- **A class has a monic representative exactly when its leading coefficients are squares.** -/
theorem exists_monic_mk_eq_iff {f : squarefreePolysOfDegree K n} :
    (∃ g : squarefreePolysOfDegree K n, (g : K[X]).Monic ∧ mk g = mk f) ↔
      IsSquare (f : K[X]).leadingCoeff := by
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hgf
    exact ⟨u, by rw [hu, leadingCoeff_mul, leadingCoeff_C, hg.leadingCoeff, mul_one, sq]⟩
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact leadingCoeff_ne_zero.mpr (mem_squarefreePolysOfDegree_iff.mp f.property).1.ne_zero
        (by rw [hb, mul_zero])
    refine ⟨⟨C (b⁻¹ ^ 2) * f, (C_mul_mem_squarefreePolysOfDegree_iff (by simpa)).mpr
      f.property⟩, ?_, mk_eq_mk_iff.mpr ⟨Units.mk0 b hb0, ?_⟩⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hb]
      field_simp
    · rw [← mul_assoc, ← C_mul, ← mul_pow, Units.val_mk0, mul_inv_cancel₀ hb0]
      simp

end QuadraticFamily

/-- **Size of the family `S_n`.** Over a finite field `𝔽_q` with `q` odd, `|S_n| = 2 s_n`, where
`s_n` is the number of monic squarefree polynomials of degree `n`: the `(q - 1) s_n` squarefree
polynomials of degree `n` fall into classes of `(q - 1) / 2`. -/
theorem natCard_quadraticFamily [Finite K] [NeZero (2 : K)] :
    Nat.card (QuadraticFamily K n) = 2 * (monicSquarefreePolysOfDegree K n).ncard := by
  have := Fintype.ofFinite (QuadraticFamily K n)
  have hq : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hP : Nat.card (squarefreePolysOfDegree K n) * 2 = Nat.card (QuadraticFamily K n) *
      (Nat.card K - 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv QuadraticFamily.mk), Nat.card_sigma,
      Finset.sum_mul]
    simp_rw [mul_comm _ 2, QuadraticFamily.two_mul_natCard_fiber, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rw [Nat.card_coe_set_eq, ncard_squarefreePolysOfDegree] at hP
  exact Nat.eq_of_mul_eq_mul_right hq (by rw [← hP]; ring)

/-- `|S₀| = 2` over `𝔽_q` with `q` odd: the nonzero constants modulo squares. -/
theorem natCard_quadraticFamily_zero [Finite K] [NeZero (2 : K)] :
    Nat.card (QuadraticFamily K 0) = 2 := by
  rw [natCard_quadraticFamily, monicSquarefreePolysOfDegree_zero, Set.ncard_singleton]

/-- `|S₁| = 2q` over `𝔽_q` with `q` odd. -/
theorem natCard_quadraticFamily_one [Finite K] [NeZero (2 : K)] :
    Nat.card (QuadraticFamily K 1) = 2 * Nat.card K := by
  rw [natCard_quadraticFamily, ncard_monicSquarefreePolysOfDegree_one]

/-- **`|S_n| = 2 (qⁿ - qⁿ⁻¹)`** over `𝔽_q` with `q` odd, for every `n ≥ 2`, in particular for the
odd `n ≥ 3` for which every class is a quadratic field extension of `𝔽_q(t)`. -/
theorem natCard_quadraticFamily_of_two_le [Finite K] [NeZero (2 : K)] {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (QuadraticFamily K n) = 2 * (Nat.card K ^ n - Nat.card K ^ (n - 1)) := by
  rw [natCard_quadraticFamily, ncard_monicSquarefreePolysOfDegree K hn]

namespace QuadraticFamily

variable {K n}

/-- **The monic representatives cover exactly half of `S_n`** over `𝔽_q` with `q` odd: `P_n^mon`
injects into `S_n` (`TauCeti.QuadraticFamily.injOn_mk_monic`) and `|S_n| = 2 s_n`. -/
theorem two_mul_ncard_image_mk_monic [Finite K] [NeZero (2 : K)] :
    2 * (mk '' {f : squarefreePolysOfDegree K n | (f : K[X]).Monic}).ncard =
      Nat.card (QuadraticFamily K n) := by
  rw [natCard_quadraticFamily, injOn_mk_monic.ncard_image,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 2
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, mem_squarefreePolysOfDegree_iff,
    mem_monicSquarefreePolysOfDegree_iff, exists_and_left, exists_prop, exists_eq_right_right]

end QuadraticFamily

end TauCeti
