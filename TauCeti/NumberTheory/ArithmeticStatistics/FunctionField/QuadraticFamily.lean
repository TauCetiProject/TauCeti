/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Monic.Squarefree
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.Polynomial.Squarefree.Basic
import TauCeti.FieldTheory.Kummer.Quadratic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Quadratic function fields of a fixed squarefree degree

Let `K` be a field with `2 ≠ 0`, for instance `𝔽_q` with `q` odd, and `n ≥ 0`. Every quadratic
extension of the rational function field `K(t)` is `L_f = K(t)[y] / (y² - f)` for a squarefree
polynomial `f ∈ K[t]` (`TauCeti.exists_squarefree_sq_eq_of_finrank_ratFunc_eq_two`). This file
sets up the family of such `f` of degree exactly `n` up to the ambiguity of that description.

* `Polynomial.quadraticPoly f` is `y² - f` over `K(t)` and `Polynomial.QuadraticFunctionField f` is
  `L_f = AdjoinRoot (y² - f)`, a `K(t)`-algebra of dimension two. It is a field exactly when `f` is
  not a square, in particular when `f` has odd degree (`Polynomial.irreducible_quadraticPoly`).
  For `h = 0` this is the algebra `TauCeti.HyperellipticCurve.Model.FunctionField` of the model
  `y² = f`; that carrier fixes a genus bound on `deg f` and writes the equation as `Y² + h Y - f`,
  whereas the family here is indexed by `f` alone, in the Kummer form `Y² - f` that the
  isomorphism criterion `TauCeti.nonempty_algEquiv_adjoinRoot_X_sq_sub_C_iff` is stated for.
* `TauCeti.QuadraticFamily K n` is the set `P_n = Polynomial.squarefreePolysOfDegree K n` modulo
  `f ~ u² f` for `u ∈ Kˣ` (`TauCeti.QuadraticFamily.squareClassSetoid`), the family `S_n` of
  Ellenberg–Venkatesh–Westerland.
* Two squarefree polynomials give `K(t)`-isomorphic algebras exactly when they differ by a square
  constant (`Polynomial.nonempty_algEquiv_quadraticFunctionField_iff`), so the classes of
  `QuadraticFamily K n` are exactly the isomorphism classes of the `L_f` with `f ∈ P_n`
  (`TauCeti.QuadraticFamily.mk_eq_mk_iff_nonempty_algEquiv`). For odd `n` every `L_f` is a field,
  so `S_n` parametrizes quadratic extensions of `K(t)`.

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

namespace Polynomial

variable {K : Type*} [Field K]

/-- The polynomial `y² - f` over the rational function field `K(t)`, for `f ∈ K[t]`. -/
noncomputable def quadraticPoly (f : K[X]) : (RatFunc K)[X] :=
  X ^ 2 - C (algebraMap K[X] (RatFunc K) f)

/-- The defining formula of `Polynomial.quadraticPoly`. -/
theorem quadraticPoly_def (f : K[X]) :
    quadraticPoly f = X ^ 2 - C (algebraMap K[X] (RatFunc K) f) := (rfl)

theorem monic_quadraticPoly (f : K[X]) : (quadraticPoly f).Monic :=
  monic_X_pow_sub_C _ two_ne_zero

@[simp]
theorem natDegree_quadraticPoly (f : K[X]) : (quadraticPoly f).natDegree = 2 :=
  natDegree_X_pow_sub_C _

/-- `y² - f` is irreducible over `K(t)` exactly when `f` is not a square in `K[t]`. -/
theorem irreducible_quadraticPoly_iff {f : K[X]} :
    Irreducible (quadraticPoly f) ↔ ¬IsSquare f := by
  rw [quadraticPoly, irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two,
    ← IsIntegrallyClosedIn.isSquare_algebraMap_iff (A := RatFunc K)]
  simp only [IsSquare, sq, ne_eq, not_exists]
  exact ⟨fun h b hb ↦ h b hb.symm, fun h b hb ↦ h b hb.symm⟩

/-- **`y² - f` is irreducible for `f` of odd degree**, since a square has even degree. -/
theorem irreducible_quadraticPoly {f : K[X]} (hf : Odd f.natDegree) :
    Irreducible (quadraticPoly f) := by
  refine irreducible_quadraticPoly_iff.mpr fun ⟨g, hg⟩ ↦ ?_
  rcases eq_or_ne g 0 with rfl | hg0
  · simp_all
  · rw [hg, natDegree_mul hg0 hg0] at hf
    exact Nat.not_even_iff_odd.mpr hf ⟨_, rfl⟩

/-- The quadratic `K(t)`-algebra `L_f = K(t)[y] / (y² - f)`. It is a field when `f` is not a square
(`Polynomial.irreducible_quadraticPoly_iff`); the instance `AdjoinRoot.instField` applies once the
irreducibility is supplied as a `Fact`. -/
abbrev QuadraticFunctionField (f : K[X]) : Type _ :=
  AdjoinRoot (quadraticPoly f)

/-- The generator `y` of `L_f` is a square root of `f`. -/
theorem root_quadraticPoly_sq (f : K[X]) :
    AdjoinRoot.root (quadraticPoly f) ^ 2 =
      algebraMap (RatFunc K) (QuadraticFunctionField f) (algebraMap K[X] (RatFunc K) f) := by
  rw [AdjoinRoot.algebraMap_eq]
  exact root_X_pow_sub_C_pow 2 _

/-- `L_f` is a quadratic extension: it has dimension two over `K(t)`. -/
@[simp]
theorem finrank_quadraticFunctionField (f : K[X]) :
    Module.finrank (RatFunc K) (QuadraticFunctionField f) = 2 := by
  rw [(AdjoinRoot.powerBasis' (monic_quadraticPoly f)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_quadraticPoly]

/-- **Isomorphism criterion for quadratic function fields.** Away from characteristic two, for
squarefree `f, g ∈ K[t]` the algebras `K(t)[y] / (y² - f)` and `K(t)[y] / (y² - g)` are
`K(t)`-isomorphic if and only if `g = u² f` for some nonzero constant `u`. -/
theorem nonempty_algEquiv_quadraticFunctionField_iff [NeZero (2 : K)] {f g : K[X]}
    (hf : Squarefree f) (hg : Squarefree g) :
    Nonempty (QuadraticFunctionField f ≃ₐ[RatFunc K] QuadraticFunctionField g) ↔
      ∃ u : Kˣ, g = C ((u : K) ^ 2) * f := by
  have : NeZero (2 : RatFunc K) := NeZero.nat_of_injective (n := 2)
    (f := algebraMap K (RatFunc K)) (algebraMap K (RatFunc K)).injective
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  rw [← hf.isSquare_mul_iff_exists_eq_C_sq_mul hg,
    ← IsIntegrallyClosedIn.isSquare_algebraMap_iff (A := RatFunc K), map_mul]
  exact TauCeti.nonempty_algEquiv_adjoinRoot_X_sq_sub_C_iff
    ((map_ne_zero_iff _ hinj).mpr hf.ne_zero) ((map_ne_zero_iff _ hinj).mpr hg.ne_zero)

end Polynomial

namespace TauCeti

variable (K : Type*) [Field K] (n : ℕ)

/-- Two squarefree polynomials of degree `n` are equivalent when one is `u² f` for a nonzero
constant `u` and the other is `f`: the orbits of the squares `(Kˣ)²` acting on
`Polynomial.squarefreePolysOfDegree K n` by multiplication. -/
def QuadraticFamily.squareClassSetoid : Setoid (squarefreePolysOfDegree K n) where
  r f g := ∃ u : Kˣ, (g : K[X]) = C ((u : K) ^ 2) * f
  iseqv.refl _ := ⟨1, by simp⟩
  iseqv.symm := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by
    rw [hu, ← mul_assoc, ← C_mul, ← mul_pow, Units.inv_mul, one_pow, C_1, one_mul]⟩
  iseqv.trans := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, by
    rw [hv, hu, ← mul_assoc, ← C_mul, ← mul_pow, Units.val_mul]⟩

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
      exact mk_eq_mk_iff.mpr ⟨u⁻¹, by
        rw [← hu, powMonoidHom_apply, ← mul_assoc, ← C_mul, ← Units.val_pow_eq_pow_val,
          ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, C_1, one_mul]⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun s t hst ↦ Subtype.ext (Units.ext (C_injective (mul_right_cancel₀ hf0 ?_))), ?_⟩
    · exact congrArg (fun g : {g // mk g = mk f} ↦ (g.val : K[X])) hst
    · rintro ⟨g, hg⟩
      obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp hg.symm
      exact ⟨⟨u ^ 2, u, rfl⟩, Subtype.ext (Subtype.ext (by simp [φ, hu]))⟩
  -- The squares have index two: the kernel of squaring is `{± 1}`.
  have hchar : ringChar K ≠ 2 := fun h ↦ two_ne_zero (α := K) (by
    simpa [h] using CharP.cast_eq_zero K (ringChar K))
  have hker := Subgroup.card_ker_mul_card_range (powMonoidHom 2 : Kˣ →* Kˣ)
  rw [← rootsOfUnity_eq_ker, (IsPrimitiveRoot.neg_one (ringChar K) hchar).card_rootsOfUnity,
    Nat.card_units] at hker
  rw [← Nat.card_eq_of_bijective φ hφ, hker]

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
    · rw [Units.val_mk0, ← mul_assoc, ← C_mul, ← mul_pow, mul_inv_cancel₀ hb0, one_pow, C_1,
        one_mul]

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
