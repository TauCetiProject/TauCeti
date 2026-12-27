/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Polynomial.Derivation
import TauCeti.Algebra.CharP.Frobenius.Flat
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Frobenius and closed functions on a truncated polynomial algebra

Let `k` be a commutative ring of prime characteristic `p` and `B = k[x] / (x ^ p)`. For a smooth
algebra over `𝔽_p`, the absolute Frobenius is injective and flat, and its image is the kernel of
`d`. The algebra `B` is not smooth over `k`, and already for `k = 𝔽_p` these properties fail.

* The Frobenius of `B` maps to the kernel of `d : B → Ω[B⁄k]`, which is `k`, but it is not
  injective: if `k` is reduced, its kernel is the ideal `(x)`.
* The Frobenius of `B` is not flat, so it does not make `B` a free module over itself.
-/

namespace TauCeti.Examples.TruncatedPolynomial

open Polynomial KaehlerDifferential

variable (k : Type*) [CommRing k] (p : ℕ)

/-- The ring `B = k[x] / (x ^ p)`. -/
local notation "B" => AdjoinRoot (X ^ p : k[X])

/-- The class of the variable in `B`. -/
local notation "x" => AdjoinRoot.root (X ^ p : k[X])

/-- The class of the variable in `k[x] / (x ^ p)` has `p`-th power zero. -/
@[simp]
public theorem root_pow : x ^ p = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- The class of the variable in `k[x] / (x ^ p)` is not zero if `k` is nontrivial and `p > 1`. -/
public theorem root_ne_zero [Nontrivial k] (hp : 1 < p) : x ≠ 0 := by
  rw [← AdjoinRoot.mk_X]
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow p) X_ne_zero (by simpa using hp)

variable [hp : Fact p.Prime] [CharP k p]

/-- For `k` of prime characteristic `p`, the ring `k[x] / (x ^ p)` has characteristic `p`. -/
public instance : CharP B p := by
  have := CharP.nontrivial_of_char_ne_one (R := k) hp.out.ne_one
  have : Nontrivial B := ⟨x, 0, root_ne_zero k p hp.out.one_lt⟩
  exact charP_of_ringHom_of_prime (algebraMap k B) p

/-- For `k` of prime characteristic `p` and `B = k[x] / (x ^ p)`, the kernel of `d : B → Ω[B⁄k]`
consists of the constants. -/
public theorem D_eq_zero_iff (b : B) : D k B b = 0 ↔ b ∈ (algebraMap k B).range := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective b
    -- the derivative preserves the multiples of `x ^ p`, as `p = 0` in `k`
    have hd (g : k[X]) (hg : AdjoinRoot.mkₐ (X ^ p : k[X]) g = 0) :
        AdjoinRoot.mkₐ (X ^ p : k[X]) (derivative' g) = 0 := by
      rw [AdjoinRoot.coe_mkₐ, AdjoinRoot.mk_eq_zero] at hg ⊢
      obtain ⟨g, rfl⟩ := hg
      simp
    let D₀ : Derivation k B B :=
      .liftOfSurjective (f := AdjoinRoot.mkₐ (X ^ p : k[X])) AdjoinRoot.mk_surjective hd
    have h0 : AdjoinRoot.mk (X ^ p : k[X]) (derivative f) = 0 := by
      have h1 : D₀ (AdjoinRoot.mkₐ _ f) = AdjoinRoot.mkₐ _ (derivative' f) :=
        Derivation.liftOfSurjective_apply _ hd f
      rw [AdjoinRoot.coe_mkₐ, ← Derivation.liftKaehlerDifferential_comp_D, h, map_zero] at h1
      simpa using h1.symm
    rw [AdjoinRoot.mk_eq_zero, X_pow_dvd_iff] at h0
    refine ⟨f.coeff 0, ?_⟩
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, AdjoinRoot.mk_X_pow_eq_mk_iff]
    rintro (_ | i) hi
    · simp
    · have hu : IsUnit ((i + 1 : ℕ) : k) := (CharP.isUnit_natCast_iff hp.out).mpr
        (Nat.not_dvd_of_pos_of_lt i.succ_pos hi)
      have h1 := h0 i (by lia)
      rw [coeff_derivative, ← Nat.cast_succ] at h1
      simpa [coeff_C] using (hu.mul_left_eq_zero.mp h1).symm
  · rintro ⟨a, rfl⟩
    exact (D k B).map_algebraMap a

-- The Frobenius of `B` takes values in the kernel of `d`.
example (b : B) : D k B (frobenius B p b) = 0 := by
  rw [frobenius_def]
  exact (D k B).map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero B p) b

/-- For `k` reduced of prime characteristic `p`, the kernel of the Frobenius of `k[x] / (x ^ p)` is
the ideal `(x)`. -/
public theorem ker_frobenius [IsReduced k] :
    RingHom.ker (frobenius B p) = Ideal.span {x} := by
  refine le_antisymm (fun b hb ↦ ?_) ?_
  · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective b
    rw [RingHom.mem_ker, frobenius_def, ← map_pow, AdjoinRoot.mk_eq_zero] at hb
    have hf : f.coeff 0 ^ p = 0 := by
      rw [coeff_zero_eq_eval_zero, ← eval_pow, ← coeff_zero_eq_eval_zero]
      exact X_pow_dvd_iff.mp hb 0 hp.out.pos
    rw [Ideal.mem_span_singleton, ← AdjoinRoot.mk_X]
    exact map_dvd _ (X_dvd_iff.mpr (eq_zero_of_pow_eq_zero hf))
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, frobenius_def, root_pow]

/-- For `k` of prime characteristic `p`, the Frobenius of `k[x] / (x ^ p)` is not flat. -/
public theorem not_flat_frobenius : ¬ (frobenius B p).Flat := fun h ↦
  have := isReduced_of_flat_frobenius p hp.out.one_lt h
  have := CharP.nontrivial_of_char_ne_one (R := k) hp.out.ne_one
  root_ne_zero k p hp.out.one_lt (eq_zero_of_pow_eq_zero (root_pow k p))

end TauCeti.Examples.TruncatedPolynomial
