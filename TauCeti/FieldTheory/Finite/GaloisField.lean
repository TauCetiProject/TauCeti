/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Embeddings between Galois fields

For a prime `p` and positive integers `m, m'`, the field `𝔽_{p^m} = GaloisField p m` embeds into
`𝔽_{p^{m'}}` exactly when `m ∣ m'`, and then `𝔽_{p^{m'}}` has degree `m' / m` over `𝔽_{p^m}` for any
embedding. The degree does not depend on the embedding, since it is forced by the degrees `m` and
`m'` over the common prime field `ZMod p` (any two ring homomorphisms out of `ZMod p` agree).

These are the forms in which the transitivity of the trace and the restriction of additive
characters are read along an embedding `𝔽_{p^m} → 𝔽_{p^{m'}}`; for instance Mathlib's
`FiniteField.algebraMap_trace_eq_sum_pow` becomes `Tr(y) = ∑_{i < m'/m} y ^ (p ^ m) ^ i`.

Positivity of both degrees is needed: `GaloisField p 0` is the splitting field of the zero
polynomial `X ^ 1 - X`, that is `ZMod p`, so it has degree one over `ZMod p`, not zero.

## Main results

* `TauCeti.FiniteField.finrank_galoisField_galoisField`: for `m, m' ≠ 0` and any algebra
  structure of `𝔽_{p^{m'}}` over `𝔽_{p^m}`, the degree is `m' / m`.
* `TauCeti.FiniteField.nonempty_algHom_galoisField_iff_dvd`: for `m, m' ≠ 0`, there is a
  `ZMod p`-algebra embedding `𝔽_{p^m} → 𝔽_{p^{m'}}` exactly when `m ∣ m'`.
* `TauCeti.FiniteField.isSquare_neg_one_galoisField_three_two`: `-1` is a square in `𝔽₉`.
-/

public section

namespace TauCeti.FiniteField

variable (p : ℕ) [Fact p.Prime] {m m' : ℕ}

/-- For positive `m` and `m'`, `𝔽_{p^{m'}}` has degree `m' / m` over `𝔽_{p^m}`, for any algebra
structure (that is, along any embedding `𝔽_{p^m} → 𝔽_{p^{m'}}`). -/
theorem finrank_galoisField_galoisField [Algebra (GaloisField p m) (GaloisField p m')]
    (hm : m ≠ 0) (hm' : m' ≠ 0) : Module.finrank (GaloisField p m) (GaloisField p m') = m' / m := by
  -- Any two ring homomorphisms out of `ZMod p` agree, so the prime field is a common base.
  have : IsScalarTower (ZMod p) (GaloisField p m) (GaloisField p m') :=
    .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have h := Module.finrank_mul_finrank (ZMod p) (GaloisField p m) (GaloisField p m')
  rw [GaloisField.finrank p hm, GaloisField.finrank p hm'] at h
  exact (Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hm) h.symm).symm

/-- For positive `m` and `m'`, there is a `ZMod p`-algebra embedding `𝔽_{p^m} → 𝔽_{p^{m'}}`
exactly when `m ∣ m'`. -/
theorem nonempty_algHom_galoisField_iff_dvd (hm : m ≠ 0) (hm' : m' ≠ 0) :
    Nonempty (GaloisField p m →ₐ[ZMod p] GaloisField p m') ↔ m ∣ m' := by
  rw [_root_.FiniteField.nonempty_algHom_iff_finrank_dvd, GaloisField.finrank p hm,
    GaloisField.finrank p hm']

/-- `𝔽₉` contains a square root of `-1`, since `9 ≡ 1 mod 4`. -/
theorem isSquare_neg_one_galoisField_three_two : IsSquare (-1 : GaloisField 3 2) := by
  let _ := Fintype.ofFinite (GaloisField 3 2)
  refine _root_.FiniteField.isSquare_neg_one_iff.mpr ?_
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by norm_num)]
  norm_num

end TauCeti.FiniteField
