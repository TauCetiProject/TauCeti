/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.RingTheory.TensorProduct.Along
import TauCeti.Algebra.CharP.Lemmas

/-!
# The relative Frobenius of a commutative algebra

Let `p` be a prime which vanishes in the commutative semiring `k`, and let `σ : k →+* k` be the
Frobenius `c ↦ c ^ p`, here `TauCeti.powRingHom k p hk`. The Frobenius twist of a commutative
`k`-algebra `A` is the base change `A^(p) = k ⊗[k, σ] A`, here `TauCeti.TensorAlong σ A`. The
relative Frobenius is the homomorphism of `k`-algebras

`A^(p) →ₐ[k] A`, `c ⊗ a ↦ c • a ^ p`.

For a commutative bialgebra it is a homomorphism of bialgebras, see
`TauCeti.Algebra.Bialgebra.RelativeFrobenius`.

## Main definitions

* `TauCeti.relativeFrobeniusAlgHom hk A`: the relative Frobenius of a commutative algebra.

## Main results

* `TauCeti.one_tmul_relativeFrobeniusAlgHom`: followed by `a ↦ 1 ⊗ a`, the relative Frobenius is the
  absolute Frobenius of the twist.
* `TauCeti.relativeFrobeniusAlgHom_map`: every homomorphism of algebras commutes with the relative
  Frobenius.

## References

* The Stacks Project, chapter Varieties, section Frobenii.
-/

public section

noncomputable section

namespace TauCeti

open TensorAlong

variable {k : Type*} [CommSemiring k] {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0)

variable (A : Type*) [CommSemiring A] [Algebra k A]

/-- The **relative Frobenius** `A^(p) →ₐ[k] A`, `c ⊗ a ↦ c • a ^ p`, of a commutative algebra `A`
over a semiring `k` in which the prime `p` vanishes. -/
def relativeFrobeniusAlgHom : TensorAlong (powRingHom k p hk) A →ₐ[k] A where
  __ := liftRingHom (algebraMap k A) (powRingHom A p (natCast_eq_zero_of_algebra hk A)) fun c ↦ by
    simp
  commutes' c := by
    rw [algebraMap_apply]
    exact (liftRingHom_tmul _ _ _ c 1).trans (by simp)

variable {A}

@[simp, grind =]
theorem relativeFrobeniusAlgHom_tmul (c : k) (a : A) :
    relativeFrobeniusAlgHom hk A (tmul c a) = c • a ^ p := by
  rw [Algebra.smul_def, ← powRingHom_apply (natCast_eq_zero_of_algebra hk A)]
  exact liftRingHom_tmul _ _ _ c a

/-- The relative Frobenius followed by the tautological map `a ↦ 1 ⊗ a` is the absolute Frobenius
of the twist. -/
theorem one_tmul_relativeFrobeniusAlgHom (x : TensorAlong (powRingHom k p hk) A) :
    (tmul 1 (relativeFrobeniusAlgHom hk A x) : TensorAlong (powRingHom k p hk) A) = x ^ p := by
  rw [← powRingHom_apply (natCast_eq_zero_of_algebra hk _)]
  induction x using TensorAlong.inductionOn with
  | tmul c a => simp [tmul_smul]
  | add x y hx hy => rw [map_add, tmul_add, hx, hy, map_add]

/-- Every homomorphism of commutative algebras commutes with the relative Frobenius. -/
theorem relativeFrobeniusAlgHom_map {A' : Type*} [CommSemiring A'] [Algebra k A'] (g : A →ₐ[k] A')
    (x : TensorAlong (powRingHom k p hk) A) :
    relativeFrobeniusAlgHom hk A' (TensorAlong.map _ g.toLinearMap x) =
      g (relativeFrobeniusAlgHom hk A x) := by
  induction x using TensorAlong.inductionOn with
  | tmul c a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti
