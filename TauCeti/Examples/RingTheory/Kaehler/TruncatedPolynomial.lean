/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Div
import TauCeti.Algebra.CharP.Frobenius.Flat
import TauCeti.RingTheory.Derivation.Quotient.Basic

/-!
# Frobenius and closed functions on a truncated polynomial algebra

Let `k` be a commutative ring of prime characteristic `p` and `B = k[x] / (x ^ p)`. This algebra is
not smooth over `k`, and two properties of the Frobenius of smooth algebras fail for it.

* The Frobenius of `B` maps to the kernel of `d : B → Ω[B⁄k]`, which is `k`, but it is not
  injective: if `k` is reduced, its kernel is the ideal `(x)`.
* The Frobenius of `B` is not flat, so it does not make `B` a free module over itself.
-/

namespace TauCeti.Examples.TruncatedPolynomial

open Polynomial KaehlerDifferential

variable (k : Type*) [CommRing k] (p : ℕ)

/-- The ring `B = k[x] / (x ^ p)`, called `Truncated k p` below. -/
public noncomputable abbrev Truncated : Type _ := k[X] ⧸ Ideal.span {(X : k[X]) ^ p}

/-- The class of the variable in `B`. -/
public noncomputable abbrev root : Truncated k p := Ideal.Quotient.mk _ X

private theorem root_pow : root k p ^ p = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

variable [Fact p.Prime] [CharP k p]

private theorem root_ne_zero : root k p ≠ 0 := by
  have := CharP.nontrivial_of_char_ne_one (R := k) (Fact.out : p.Prime).ne_one
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  exact fun h ↦ one_ne_zero (coeff_X_one.symm.trans (h 1 (Fact.out : p.Prime).one_lt))

/-- The ring `B` has characteristic `p`. -/
public instance : CharP (Truncated k p) p := by
  have : Nontrivial (Truncated k p) := ⟨root k p, 0, root_ne_zero k p⟩
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (algebraMap k (Truncated k p)), CharP.cast_eq_zero, map_zero]

/-- The kernel of `d : B → Ω[B⁄k]` consists of the constants. -/
public theorem D_eq_zero_iff (b : Truncated k p) :
    D k (Truncated k p) b = 0 ↔ b ∈ (algebraMap k (Truncated k p)).range := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    -- the derivative is well defined modulo `x ^ (p - 1)`
    let J : Ideal (Truncated k p) := Ideal.span {root k p ^ (p - 1)}
    let q : k[X] →ₗ[k[X]] Truncated k p ⧸ J :=
      (J.mkQ.restrictScalars k[X]) ∘ₗ (Algebra.linearMap k[X] (Truncated k p))
    let D₀ : Derivation k k[X] (Truncated k p ⧸ J) := q.compDer derivative'
    have hD (g : k[X]) (hg : g ∈ Ideal.span {(X : k[X]) ^ p}) : D₀ g = 0 := by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hg
      have hX (y : Truncated k p ⧸ J) : (X : k[X]) ^ p • y = 0 := by
        obtain ⟨y, rfl⟩ := J.mkQ_surjective y
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (Submodule.Quotient.mk_eq_zero J).mpr ?_
        convert J.zero_mem
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      rw [Derivation.leibniz, hX, add_zero, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k,
        CharP.cast_eq_zero, zero_smul, smul_zero]
    have h0 : D₀ f = 0 := by
      rw [← D₀.liftQuotient_mk _ hD, ← Derivation.liftKaehlerDifferential_comp_D, h, map_zero]
    have h1 : Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ p}) (derivative f) ∈ J :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_pow, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at hc
    have h2 : X ^ (p - 1) ∣ derivative f :=
      (dvd_sub_right (dvd_mul_left _ c)).mp ((pow_dvd_pow X (Nat.sub_le p 1)).trans hc)
    refine ⟨f.coeff 0, Eq.symm ((Ideal.Quotient.mk_eq_mk_iff_sub_mem f (C (f.coeff 0))).mpr ?_)⟩
    refine Ideal.mem_span_singleton.mpr (X_pow_dvd_iff.mpr fun i hi ↦ ?_)
    cases i with
    | zero => simp
    | succ i =>
      have h3 := X_pow_dvd_iff.mp h2 i (by lia)
      have hu : IsUnit ((i + 1 : ℕ) : k) := (CharP.isUnit_natCast_iff (Fact.out : p.Prime)).mpr
        (Nat.not_dvd_of_pos_of_lt i.succ_pos hi)
      rw [coeff_derivative, ← Nat.cast_succ] at h3
      simpa [coeff_C] using hu.mul_left_eq_zero.mp h3
  · rintro ⟨a, rfl⟩
    exact (D k (Truncated k p)).map_algebraMap a

-- The Frobenius of `B` takes values in the kernel of `d`.
example (b : Truncated k p) : D k (Truncated k p) (frobenius (Truncated k p) p b) = 0 := by
  rw [frobenius_def, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero,
    zero_smul]

/-- If `k` is reduced, the kernel of the Frobenius of `B` is the ideal `(x)`. -/
public theorem ker_frobenius [IsReduced k] :
    RingHom.ker (frobenius (Truncated k p) p) = Ideal.span {root k p} := by
  refine le_antisymm (fun b hb ↦ ?_) ?_
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [RingHom.mem_ker, frobenius_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hb
    have hf : f.coeff 0 ^ p = 0 := by
      rw [coeff_zero_eq_eval_zero, ← eval_pow, ← coeff_zero_eq_eval_zero]
      exact X_pow_dvd_iff.mp hb 0 (Fact.out : p.Prime).pos
    exact Ideal.mem_span_singleton.mpr
      (map_dvd _ (X_dvd_iff.mpr (eq_zero_of_pow_eq_zero hf)))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, frobenius_def, root_pow]

/-- The Frobenius of `B` is not flat. -/
public theorem not_flat_frobenius : ¬ (frobenius (Truncated k p) p).Flat := fun h ↦
  have := isReduced_of_flat_frobenius p (Fact.out : p.Prime).one_lt h
  root_ne_zero k p (eq_zero_of_pow_eq_zero (root_pow k p))

end TauCeti.Examples.TruncatedPolynomial
