/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.GaloisField
public import TauCeti.NumberTheory.AddCharacter.FiniteField

/-!
# The canonical additive characters of the Galois fields

For a prime `p` let `ψ_m = TauCeti.FiniteField.stdAddChar (GaloisField p m)` be the canonical
additive character `x ↦ exp(2 π i Tr_{𝔽_{p^m}/𝔽_p}(x) / p)` of `𝔽_{p^m}`; it is
`ZMod.stdAddChar` lifted through the trace (`TauCeti.FiniteField.liftTrace_zmod_stdAddChar`).
These are the characters against which Kloosterman sums over all the extensions `𝔽_{p^m}` of `𝔽_p`
are formed, and the facts below are what makes this family compatible with extension of scalars.

Let `m, m' ≥ 1` and let `𝔽_{p^{m'}}` be an algebra over `𝔽_{p^m}`, for instance through an
embedding `ι`, which exists exactly when `m ∣ m'`
(`TauCeti.FiniteField.nonempty_algHom_galoisField_iff_dvd`).

* **Tower law.** `ψ_{m'} = ψ_m ∘ Tr_{𝔽_{p^{m'}}/𝔽_{p^m}}`. This is the case of Galois fields of
  `TauCeti.FiniteField.liftTrace_stdAddChar`, which holds for every extension of finite fields.
* **Power law.** On the image of `𝔽_{p^m}`, `ψ_{m'}` is `ψ_m ^ (m' / m)`, since the relative
  trace of an element of `𝔽_{p^m}` is `m' / m` times that element. So the restriction does not
  depend on the embedding, and it is trivial exactly when `p ∣ m' / m`.

The restriction is a power, not `ψ_m` itself: for `𝔽₄/𝔽₂` the relative trace of `1` is `1 + 1 = 0`,
so `ψ_2` is trivial on `𝔽₂` while `ψ_1(1) = -1`. Both degrees must be positive, because
`GaloisField p 0` is `𝔽_p`, of degree one rather than zero.

## Main results

* `TauCeti.FiniteField.stdAddChar_galoisField_algebraMap`: `ψ_{m'}(x) = ψ_m(x) ^ (m' / m)` for
  `x ∈ 𝔽_{p^m}`.
* `TauCeti.FiniteField.stdAddChar_galoisField_compAddMonoidHom_algebraMap_eq_one_iff`: the
  restriction of `ψ_{m'}` to `𝔽_{p^m}` is trivial exactly when `p ∣ m' / m`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Chapter 2, Theorem 2.26 (transitivity of the
  trace) and Chapter 5, §1 (the canonical additive character).
-/

public section

namespace TauCeti.FiniteField

variable (p : ℕ) [Fact p.Prime] {m m' : ℕ} [Algebra (GaloisField p m) (GaloisField p m')]

/-- **Power law.** For positive `m` and `m'`, the canonical additive character of `𝔽_{p^{m'}}`
restricts on `𝔽_{p^m}` to the `(m' / m)`-th power of that of `𝔽_{p^m}`, whichever the embedding. -/
theorem stdAddChar_galoisField_algebraMap (hm : m ≠ 0) (hm' : m' ≠ 0) (x : GaloisField p m) :
    stdAddChar (GaloisField p m') (algebraMap (GaloisField p m) (GaloisField p m') x) =
      stdAddChar (GaloisField p m) x ^ (m' / m) := by
  rw [stdAddChar_algebraMap, finrank_galoisField_galoisField p hm hm']

/-- For positive `m` and `m'`, the canonical additive character of `𝔽_{p^{m'}}` is trivial on
`𝔽_{p^m}` exactly when `p` divides the relative degree `m' / m`. -/
theorem stdAddChar_galoisField_compAddMonoidHom_algebraMap_eq_one_iff (hm : m ≠ 0)
    (hm' : m' ≠ 0) :
    (stdAddChar (GaloisField p m')).compAddMonoidHom
        (algebraMap (GaloisField p m) (GaloisField p m') :
          GaloisField p m →+ GaloisField p m') = 1 ↔
      p ∣ m' / m := by
  rw [stdAddChar_compAddMonoidHom_algebraMap_eq_one_iff, finrank_galoisField_galoisField p hm hm',
    ringChar.eq (GaloisField p m) p]

end TauCeti.FiniteField
