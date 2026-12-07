/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Linear independence of powers of an automorphism

Distinct powers of a ring automorphism are linearly independent as functions over a domain.
This is the cyclic-family case of Dedekind's independence of characters.
-/

public section

namespace RingEquiv

/-- If no positive power up to `r` is the identity, the first `r + 1` powers of the
automorphism are linearly independent as functions. -/
theorem linearIndependent_pow_of_ne_one {K : Type*} [CommRing K] [IsDomain K]
    (σ : K ≃+* K) {r : ℕ} (hord : ∀ k : ℕ, 0 < k → k ≤ r → σ ^ k ≠ 1) :
    LinearIndependent K (fun j : Fin (r + 1) ↦ ⇑(σ ^ j.val)) := by
  have hstep {a b : Fin (r + 1)} (hlt : a.val < b.val) (hab : σ ^ a.val = σ ^ b.val) :
      False := by
    apply hord (b.val - a.val) (Nat.sub_pos_of_lt hlt) (by omega)
    rw [pow_sub σ hlt.le, hab, mul_inv_cancel]
  refine (linearIndependent_monoidHom K K).comp (fun j : Fin (r + 1) ↦
    (σ ^ j.val).toRingHom.toMonoidHom) fun i j hij ↦ ?_
  have hpow : σ ^ i.val = σ ^ j.val := RingEquiv.ext fun x ↦ DFunLike.congr_fun hij x
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (hstep hlt hpow).elim
  · exact Fin.ext heq
  · exact (hstep hgt hpow.symm).elim

end RingEquiv
