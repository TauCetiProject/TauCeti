/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Basic

/-!
# Homology does not commute with base change along Frobenius

Let `p` be a prime, `k` a nontrivial commutative ring of characteristic `p` and `A = k[ε]` the dual
numbers over `k`. The complex `K = [A --ε--> A]`, in degrees `0` and `1`, has `H⁰(K) = (ε)`. The
Frobenius `F` of `A` sends `ε` to `ε ^ p = 0`, so its base change along `F` is `[A --0--> A]`, with
`H⁰ = A`. The base change map `F^* H⁰(K) → H⁰(F^* K)` sends `1 ⊗ ε` to `F ε = 0`, so it is zero, and
it is not surjective.

Hence a comparison of the Frobenius pullback of the cohomology of a family with the cohomology of
the pulled-back family needs a hypothesis, such as flatness of the Frobenius or of the cohomology.
-/

namespace TauCeti.Examples.HomologyFrobenius

open LinearMap TensorProduct DualNumber

section Annihilator

variable {A : Type*} [CommRing A] {t : A} (S : Type*) [CommRing S] [Algebra A S]

/-- If `t` is zero in `S`, then `1 ⊗ t m = 0` in `S ⊗ M`. -/
private theorem one_tmul_smul (hS : algebraMap A S t = 0) {M : Type*} [AddCommGroup M] [Module A M]
    (m : M) : (1 : S) ⊗ₜ[A] (t • m) = 0 := by
  rw [← smul_tmul, ← Algebra.algebraMap_eq_smul_one, hS, zero_tmul]

/-- If `t` is zero in `S` and every element of `A` killed by `t` is a multiple of `t`, then the
base change map to `S` on the homology of `0 → A --t--> A` is zero. -/
public theorem homologyBaseChange_eq_zero (hS : algebraMap A S t = 0)
    (ht : ∀ a, t * a = 0 → t ∣ a) :
    homologyBaseChange S (0 : A →ₗ[A] A) (lsmul A A t) = 0 := by
  ext ⟨_, a, ha, rfl⟩
  obtain ⟨b, rfl⟩ := ht a (by simpa using ha)
  simpa [Algebra.smul_def] using one_tmul_smul S hS ((range (0 : A →ₗ[A] A)).mkQ b)

/-- If moreover `S ≠ 0`, the base change map is not surjective: the homology of `0 → S --0--> S` is
`S`. -/
public theorem not_surjective_homologyBaseChange [Nontrivial S] (hS : algebraMap A S t = 0)
    (ht : ∀ a, t * a = 0 → t ∣ a) :
    ¬ Function.Surjective (homologyBaseChange S (0 : A →ₗ[A] A) (lsmul A A t)) := by
  intro hsurj
  have hmem : (1 : S) ⊗ₜ[A] (1 : A) ∈ ker ((lsmul A A t).baseChange S) := by
    simpa using one_tmul_smul S hS (1 : A)
  obtain ⟨x, hx⟩ := hsurj ⟨_, _, hmem, rfl⟩
  have hx := congrArg Subtype.val
    (hx.symm.trans (LinearMap.congr_fun (homologyBaseChange_eq_zero S hS ht) x))
  have h : (1 : S) ⊗ₜ[A] (1 : A) = 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hx
  exact one_ne_zero (α := S) (by simpa using congrArg (TensorProduct.rid A S) h)

end Annihilator

/-- The ring `A`, regarded as an algebra over itself through its Frobenius. -/
private def FrobeniusTarget (_p : ℕ) (A : Type*) : Type _ := A

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]

private instance : CharP k[ε] p :=
  charP_of_injective_algebraMap (R := k) (A := k[ε]) TrivSqZeroExt.inl_injective p

private instance (A : Type*) [CommRing A] : CommRing (FrobeniusTarget p A) :=
  inferInstanceAs (CommRing A)

private instance (A : Type*) [CommRing A] [CharP A p] : Algebra A (FrobeniusTarget p A) :=
  (frobenius A p).toAlgebra

private theorem algebraMap_eps : algebraMap k[ε] (FrobeniusTarget p k[ε]) ε = 0 := by
  have h : (ε : k[ε]) ^ p = 0 := pow_eq_zero_of_le (Fact.out : p.Prime).two_le (by simp [pow_two])
  exact h

private theorem eps_dvd (a : k[ε]) (ha : ε * a = 0) : ε ∣ a := by
  have h : a.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd ha
  exact ⟨TrivSqZeroExt.inl a.snd, TrivSqZeroExt.ext (by simp [h]) (by simp)⟩

-- The map `F^* H⁰(K) → H⁰(F^* K)` is zero.
example : homologyBaseChange (FrobeniusTarget p k[ε]) (0 : k[ε] →ₗ[k[ε]] k[ε])
    (lsmul k[ε] k[ε] ε) = 0 :=
  homologyBaseChange_eq_zero _ (algebraMap_eps p k) (eps_dvd k)

-- It is not surjective, since `H⁰(F^* K) = A` is nonzero.
example : ¬ Function.Surjective (homologyBaseChange (FrobeniusTarget p k[ε])
    (0 : k[ε] →ₗ[k[ε]] k[ε]) (lsmul k[ε] k[ε] ε)) := by
  have := CharP.nontrivial_of_char_ne_one (R := k) (Fact.out : p.Prime).ne_one
  have : Nontrivial (FrobeniusTarget p k[ε]) := inferInstanceAs (Nontrivial k[ε])
  exact not_surjective_homologyBaseChange _ (algebraMap_eps p k) (eps_dvd k)

end TauCeti.Examples.HomologyFrobenius
