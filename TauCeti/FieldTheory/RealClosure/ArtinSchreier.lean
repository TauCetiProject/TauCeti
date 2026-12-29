/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.FieldTheory.ArtinSchreier.Cyclic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.RealClosure.QuadraticExtension
import TauCeti.FieldTheory.Separable.PerfectField
import TauCeti.RingTheory.Trace.CharP

/-!
# The Artin–Schreier theorem

If an algebraically closed field `C` has finite degree greater than one over a subfield `F`, then
`[C : F] = 2` and `F` is real closed
(`TauCeti.RealClosure.finrank_eq_two_of_isAlgClosed_of_one_lt_finrank` and
`TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_one_lt_finrank`). Consequently a nontrivial
automorphism of finite order of an algebraically closed field has order two and a real closed fixed
field (`TauCeti.RealClosure.orderOf_eq_two_of_isOfFinOrder` and
`TauCeti.RealClosure.isRealClosed_fixedField_zpowers`). This is what controls the torsion of
absolute Galois groups: a field whose absolute Galois group has a nontrivial element of finite order
is contained in a real closed field, hence is formally real.

The extension `C / F` is Galois (`IsGalois.of_isAlgClosed_top`). The first step shows
that `C` has no prime degree `ℓ ≠ 2` over any subfield:

* if `ℓ` is the characteristic `p` of `F`, then `C` is the splitting field of an irreducible
  Artin–Schreier polynomial `X ^ p - X - a` over `F` (`TauCeti.ArtinSchreier.isCyclic_tfae`).
  Tracing a root of `X ^ p - X - a θ`, with `θ` of trace one, shows that `a = c ^ p - c` for some
  `c` in `F`, a root of that polynomial in `F`, which is a contradiction;
* if `ℓ` is odd and invertible in `F`, then `F` contains the `ℓ`-th roots of unity, whose degree
  over `F` is at most `ℓ - 1` and divides `ℓ`. By Kummer theory `C = F(α)` with `α ^ ℓ = a` in `F`
  and `a` not an `ℓ`-th power in `F`; then `X ^ ℓ ^ 2 - a` is irreducible over `F`, so its roots in
  `C` have degree `ℓ ^ 2 > [C : F]`.

Now let `i` be a square root of `-1` in `C`. If `C ≠ F(i)`, a subgroup of prime order of
`Gal(C/F(i))` has a fixed field `E ⊇ F(i)` with `[C : E]` prime, hence two. Then `-1` is a square
in `E` and `C` is an algebraically closed quadratic extension of `E`, which is impossible
(`TauCeti.RealClosure.not_isSquare_neg_one_of_isAlgClosed_of_isQuadraticExtension`). Hence
`[C : F] ≤ [F(i) : F] ≤ 2`, and an algebraically closed quadratic extension makes `F` real closed
(`TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_isQuadraticExtension`).

## Main results

* `TauCeti.RealClosure.finrank_eq_two_of_isAlgClosed_of_one_lt_finrank` and
  `TauCeti.RealClosure.isRealClosed_of_isAlgClosed_of_one_lt_finrank`: the Artin–Schreier theorem.
* `TauCeti.RealClosure.orderOf_eq_two_of_isOfFinOrder` and
  `TauCeti.RealClosure.isRealClosed_fixedField_zpowers`: automorphisms of finite order of an
  algebraically closed field.
* `TauCeti.RealClosure.apply_eq_inv_of_pow_eq_one`: such an automorphism, if it is not trivial,
  inverts the roots of unity.

## References

* E. Artin and O. Schreier, *Eine Kennzeichnung der reell abgeschlossenen Körper*, Abh. Math.
  Sem. Univ. Hamburg 5 (1927), 225–231.
* S. Lang, *Algebra*, third edition, Chapter VI, Corollary 9.3; the two cases of prime degree follow
  its proof, through Theorems 6.4 and 9.1.
-/

public section

namespace TauCeti.RealClosure

open Module Polynomial _root_.IntermediateField

variable {F C : Type*} [Field F] [Field C] [Algebra F C] [IsAlgClosed C]

/-- If an algebraically closed field `C` is finite of characteristic `p` over `F`, then every
element of `F` has the form `c ^ p - c` for some `c` in `F`. -/
private theorem exists_pow_sub_self_eq [FiniteDimensional F C] (p : ℕ) [Fact p.Prime] [CharP C p]
    (a : F) : ∃ c : F, c ^ p - c = a := by
  have := IsGalois.of_isAlgClosed_top F C
  obtain ⟨θ, hθ⟩ := Algebra.trace_surjective F C 1
  have hdeg : (X ^ p - X - Polynomial.C (a • θ) : C[X]).degree ≠ 0 := by
    have hX : (X ^ p - X : C[X]).degree = p := degree_X_pow_sub_X (Fact.out : p.Prime).one_lt
    rw [degree_sub_C (by rw [hX]; exact_mod_cast (Fact.out : p.Prime).pos), hX]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  have hx' : x ^ p - x = a • θ := by simpa [sub_eq_zero] using hx
  have : CharP F p := (algebraMap F C).charP (algebraMap F C).injective p
  refine ⟨Algebra.trace F C x, ?_⟩
  rw [← Algebra.trace_pow_expChar, ← map_sub, hx']
  simp [hθ]

/-- An algebraically closed field `C` does not have degree `p` over a subfield `F` of
characteristic `p`. -/
private theorem finrank_ne_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP F p] : finrank F C ≠ p := by
  intro h
  have : FiniteDimensional F C := Module.finite_of_finrank_pos (h ▸ hp.out.pos)
  have := IsGalois.of_isAlgClosed_top F C
  have : CharP C p := charP_of_injective_algebraMap (algebraMap F C).injective p
  have : IsCyclic Gal(C/F) := isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, h])
  -- `C` is generated by a root of an irreducible polynomial `X ^ p - X - a`, with `a` in `F`.
  have hcyc : IsGalois F C ∧ IsCyclic Gal(C/F) := ⟨inferInstance, inferInstance⟩
  obtain ⟨a, hirr, -⟩ := ((ArtinSchreier.isCyclic_tfae h).out 1 2).1 hcyc
  -- But `a = c ^ p - c` with `c` in `F`, so this polynomial has the root `c`.
  obtain ⟨c, hc⟩ := exists_pow_sub_self_eq (C := C) p a
  exact (ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p).1 hirr c hc

/-- If an algebraically closed field `C` has prime degree `ℓ` over a subfield `F` in which `ℓ` is
invertible, then `F` contains a primitive `ℓ`-th root of unity. -/
private theorem exists_isPrimitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime) (h : finrank F C = ℓ)
    (hℓF : (ℓ : F) ≠ 0) : ∃ ζ : F, IsPrimitiveRoot ζ ℓ := by
  have : FiniteDimensional F C := Module.finite_of_finrank_pos (h ▸ hℓ.pos)
  have : NeZero (ℓ : C) := ⟨by simpa using (algebraMap F C).injective.ne hℓF⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic ℓ C) (degree_cyclotomic_pos ℓ C hℓ.pos).ne'
  -- The degree of `ζ` over `F` divides `ℓ = [C : F]` and is at most `φ(ℓ) = ℓ - 1`.
  have hdvd : (minpoly F ζ).natDegree ∣ ℓ := h ▸ minpoly.degree_dvd (IsIntegral.of_finite F ζ)
  have hle : (minpoly F ζ).natDegree ≤ ℓ - 1 := by
    have hroot : aeval ζ (cyclotomic ℓ F) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    have := natDegree_le_of_dvd (minpoly.dvd F ζ hroot) (cyclotomic_ne_zero ℓ F)
    rwa [natDegree_cyclotomic, Nat.totient_prime hℓ] at this
  have h1 : (minpoly F ζ).natDegree = 1 :=
    ((Nat.dvd_prime hℓ).1 hdvd).resolve_right (by have := hℓ.one_lt; omega)
  obtain ⟨ζ₀, rfl⟩ := minpoly.natDegree_eq_one_iff.1 h1
  exact ⟨ζ₀, ((isRoot_cyclotomic_iff).1 hζ).of_map_of_injective (algebraMap F C).injective⟩

/-- An algebraically closed field `C` does not have odd prime degree `ℓ` over a subfield `F` in
which `ℓ` is invertible. -/
private theorem finrank_ne_of_prime_of_ne_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2)
    (hℓF : (ℓ : F) ≠ 0) : finrank F C ≠ ℓ := by
  intro h
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : FiniteDimensional F C := Module.finite_of_finrank_pos (h ▸ hℓ.pos)
  have := IsGalois.of_isAlgClosed_top F C
  have : IsCyclic Gal(C/F) := isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, h])
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot hℓ h hℓF
  -- By Kummer theory `C = F(α)` with `α ^ ℓ = a` in `F` and `X ^ ℓ - a` irreducible.
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic F C
    ⟨ζ, (mem_primitiveRoots (finrank_pos)).2 (h ▸ hζ)⟩
  have hirr := irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hα
  rw [h] at hirr
  -- So `a` is not an `ℓ`-th power in `F`, and `X ^ ℓ ^ 2 - a` is irreducible over `F` as well.
  have hirr2 := irreducible_X_pow_sub_C_of_prime_pow_of_ne_two hℓ h2 2
    (pow_ne_of_irreducible_X_pow_sub_C hirr dvd_rfl hℓ.ne_one)
  -- A root `β` of it in `C` then has degree `ℓ ^ 2` over `F`, which exceeds `[C : F] = ℓ`.
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F C a) (pow_pos hℓ.pos 2)
  have hmin : X ^ ℓ ^ 2 - Polynomial.C a = minpoly F β :=
    minpoly.eq_of_irreducible_of_monic hirr2 (by simp [hβ])
      (monic_X_pow_sub_C _ (pow_pos hℓ.pos 2).ne')
  have hle := minpoly.natDegree_le (A := F) β
  rw [← hmin, natDegree_X_pow_sub_C, h] at hle
  nlinarith [hℓ.two_le]

/-- If an algebraically closed field `C` has prime degree `ℓ` over a subfield `F`, then `ℓ = 2`. -/
private theorem eq_two_of_finrank_eq_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h : finrank F C = ℓ) :
    ℓ = 2 := by
  by_contra h2
  by_cases hℓF : (ℓ : F) = 0
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have : CharP F ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 hℓF
    exact finrank_ne_of_charP ℓ h
  · exact finrank_ne_of_prime_of_ne_two hℓ h2 hℓF h

/-- If `-1` is a square in `F`, then an algebraically closed field `C` of finite degree over `F` is
`F` itself. -/
private theorem finrank_eq_one_of_isSquare_neg_one [FiniteDimensional F C]
    (hF : IsSquare (-1 : F)) : finrank F C = 1 := by
  by_contra hne
  have := IsGalois.of_isAlgClosed_top F C
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Gal(C/F)) ℓ
    (by rwa [IsGalois.card_aut_eq_finrank])
  -- The fixed field `E` of an automorphism of order `ℓ` has `[C : E] = ℓ`, hence `[C : E] = 2`.
  set E := fixedField (Subgroup.zpowers g)
  have hE : finrank E C = ℓ := by rw [finrank_fixedField_zpowers_eq_orderOf, hg]
  have : Algebra.IsQuadraticExtension E C := ⟨hE.trans (eq_two_of_finrank_eq_prime hℓ hE)⟩
  -- But `-1` is a square in `E`, which has the algebraically closed quadratic extension `C`.
  obtain ⟨r, hr⟩ := hF
  exact not_isSquare_neg_one_of_isAlgClosed_of_isQuadraticExtension (R := E) (K := C)
    ⟨algebraMap F E r, by rw [← map_mul, ← hr, map_neg, map_one]⟩

/-- **The Artin–Schreier theorem.** If an algebraically closed field `C` has finite degree greater
than one over a subfield `F`, then this degree is two. -/
theorem finrank_eq_two_of_isAlgClosed_of_one_lt_finrank (h : 1 < finrank F C) :
    finrank F C = 2 := by
  have : FiniteDimensional F C := Module.finite_of_finrank_pos (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : C) two_pos
  -- Over `F(i)`, in which `-1` is a square, `C` has degree one.
  have h1 : finrank F⟮i⟯ C = 1 := finrank_eq_one_of_isSquare_neg_one
    ⟨⟨i, mem_adjoin_simple_self F i⟩, Subtype.ext (by simp [← hi, sq])⟩
  -- And `F(i)` has degree at most two over `F`, since `i` is a root of `X ^ 2 + 1`.
  have hle : finrank F F⟮i⟯ ≤ 2 := by
    rw [adjoin.finrank (IsIntegral.of_finite F i)]
    have := natDegree_le_of_dvd (minpoly.dvd F i (p := X ^ 2 + Polynomial.C 1) (by simp [hi]))
      (X_pow_add_C_ne_zero two_pos 1)
    rwa [natDegree_X_pow_add_C] at this
  rw [← finrank_mul_finrank F F⟮i⟯ C, h1, mul_one] at h ⊢
  omega

/-- **The Artin–Schreier theorem.** A field over which an algebraically closed field has finite
degree greater than one is real closed. -/
theorem isRealClosed_of_isAlgClosed_of_one_lt_finrank (h : 1 < finrank F C) : IsRealClosed F :=
  have : Algebra.IsQuadraticExtension F C := ⟨finrank_eq_two_of_isAlgClosed_of_one_lt_finrank h⟩
  isRealClosed_of_isAlgClosed_of_isQuadraticExtension (K := C)

/-- A nontrivial automorphism of finite order of an algebraically closed field has order two. -/
theorem orderOf_eq_two_of_isOfFinOrder {k : Type*} [Field k] [Algebra k C] {σ : C ≃ₐ[k] C}
    (hσ : IsOfFinOrder σ) (h1 : σ ≠ 1) : orderOf σ = 2 := by
  rw [← finrank_fixedField_zpowers_eq_orderOf]
  exact finrank_eq_two_of_isAlgClosed_of_one_lt_finrank (one_lt_finrank_fixedField_zpowers hσ h1)

/-- The fixed field of a nontrivial automorphism of finite order of an algebraically closed field is
real closed. -/
theorem isRealClosed_fixedField_zpowers {k : Type*} [Field k] [Algebra k C] {σ : C ≃ₐ[k] C}
    (hσ : IsOfFinOrder σ) (h1 : σ ≠ 1) : IsRealClosed (fixedField (Subgroup.zpowers σ)) :=
  isRealClosed_of_isAlgClosed_of_one_lt_finrank (one_lt_finrank_fixedField_zpowers hσ h1)

/-- **A nontrivial automorphism `σ` of finite order of an algebraically closed field inverts the
roots of unity**: `σ z = z⁻¹` if `z ^ n = 1` for some `n ≠ 0`. -/
theorem apply_eq_inv_of_pow_eq_one {k : Type*} [Field k] [Algebra k C] {σ : C ≃ₐ[k] C}
    (hσ : IsOfFinOrder σ) (h1 : σ ≠ 1) {n : ℕ} (hn : n ≠ 0) {z : C} (hz : z ^ n = 1) :
    σ z = z⁻¹ := by
  have := isRealClosed_fixedField_zpowers hσ h1
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := fixedField (Subgroup.zpowers σ))
  have hσσ (x : C) : σ (σ x) = x := by
    rw [← AlgEquiv.mul_apply, ← sq, ← orderOf_eq_two_of_isOfFinOrder hσ h1, pow_orderOf_eq_one,
      AlgEquiv.one_apply]
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  -- for a square root `w` of `z`, the product `w * σ w` is a root of unity in the real closed fixed
  -- field of `σ`, so its square `z * σ z` is a nonnegative root of unity, hence `1`
  have hmem : w * σ w ∈ fixedField (Subgroup.zpowers σ) := by
    rw [mem_fixedField_zpowers_iff, map_mul, hσσ, mul_comm]
  have hpow : ((⟨w * σ w, hmem⟩ : fixedField (Subgroup.zpowers σ)) ^ 2) ^ n = 1 :=
    Subtype.ext <| by
      push_cast
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, hz, map_one, one_mul]
  have hone := congrArg Subtype.val ((pow_eq_one_iff_of_nonneg (sq_nonneg _) hn).mp hpow)
  push_cast at hone
  exact eq_inv_of_mul_eq_one_right (by rw [map_pow, ← mul_pow, hone])

end TauCeti.RealClosure
