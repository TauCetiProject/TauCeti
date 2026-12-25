/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.NumberTheory.AddCharacter.FiniteField
public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.LucasSequence.Basic
import TauCeti.NumberTheory.KloostermanSum.Moment

/-!
# Symmetric-power moments of Kloosterman sums

Let `F` be a finite field with `q` elements and `ψ` an additive character of `F`. For `a ∈ Fˣ`
write `Kl₂(a) = K(1, ψ; 1, a) = ∑_{x ∈ Fˣ} ψ(x + a x⁻¹)` for the Kloosterman sum. Its negative is
the trace `α + β` of the geometric Frobenius at `a` on the rank-two Kloosterman sheaf, whose
determinant is `α β = q`, and the trace of Frobenius on the `k`-th symmetric power is
`h_k(α + β, α β) = ∑_{i ≤ k} αⁱ β^{k - i}`. In Tau Ceti `h_k(t, d)` is the Lucas sequence
`TauCeti.lucasU t d (k + 1)`, which is the trace of `Sym^k f` for an endomorphism `f` of a free
module of rank two with trace `t` and determinant `d`
(`LinearMap.trace_symmetricPower_map_eq_lucasU`). The `k`-th symmetric-power moment is

  `m_k(ψ) = ∑_{a ∈ Fˣ} h_k(-Kl₂(a), q)`.

Over `F = 𝔽_{p^m}` with its canonical character `TauCeti.FiniteField.stdAddChar` these are the
moments `m₂ᵏ(p^m)` of Fresán, Sabbah and Yu, whose generating series in `m` is the reciprocal
characteristic polynomial of Frobenius on the cohomology of `Sym^k Kl₂`.

Replacing `ψ` by `ψ(c ·)` for `c ∈ Fˣ` replaces `Kl₂(a)` by `Kl₂(c² a)`, and the sum over
`a ∈ Fˣ` is unchanged. For characters with values in an `RCLike` field every nontrivial character
of `F` is such a shift of any other, so there the moments depend on `ψ` only through its
triviality. Likewise a field isomorphism carrying `ψ` to `ψ'`
preserves the moments, and a ring homomorphism of the coefficients commutes with them, so over
`ℂ` the moments are real. Both laws come from the corresponding laws for the rank-two
hyper-Kloosterman sums, which agree with `Kl₂` at unit parameters.

The first three moments are explicit. As `h₀ = 1` the zeroth moment is `#Fˣ = q - 1`. For
`ψ ≠ 1`, `h₁(t, q) = t` and `∑_{a ∈ Fˣ} Kl₂(a) = 1` give the first moment `-1`, and
`h₂(t, q) = t² - q` together with `∑_{a ∈ Fˣ} Kl₂(a)² = q (q - 1) - 1` give the second moment
`-1`. These are the identities `Z₁(p; T) = Z₂(p; T) = 1 - T` of [FSY, §1.1].

## Main definitions

* `TauCeti.symPowerKloostermanMoment ψ k`: the `k`-th symmetric-power moment
  `∑_{a ∈ Fˣ} h_k(-K(1, ψ; 1, a), q)`.
* `TauCeti.symPowerKloostermanMomentAt p k m`: the `k`-th symmetric-power moment over
  `𝔽_{p^m}` with its canonical additive character.

## Main results

* `TauCeti.symPowerKloostermanMoment_eq_sum_hyperKloosterman`: the moment through the rank-two
  hyper-Kloosterman sums.
* `TauCeti.symPowerKloostermanMoment_mulShift`: the moments of `ψ` and of `ψ(c ·)` agree for
  `c ∈ Fˣ`.
* `TauCeti.symPowerKloostermanMoment_eq_of_ne_one`: two nontrivial characters with values in an
  `RCLike` field have the same moments.
* `TauCeti.symPowerKloostermanMoment_ringEquiv`: a field isomorphism preserves the moments.
* `TauCeti.map_symPowerKloostermanMoment`: a ring homomorphism of the coefficients commutes with the
  moments; `TauCeti.star_symPowerKloostermanMoment`: complex moments are real.
* `TauCeti.symPowerKloostermanMoment_zero`, `TauCeti.symPowerKloostermanMoment_one`,
  `TauCeti.symPowerKloostermanMoment_two`: the moments `q - 1`, `-1` and `-1` for `k = 0, 1, 2`,
  the last two for `ψ ≠ 1`.
* `TauCeti.symPowerKloostermanMomentAt_eq_sum`: for `m ≠ 0`, the moment over `𝔽_{p^m}` written
  out through `ZMod.stdAddChar`, the trace to `ZMod p` and `p ^ m`.
* `TauCeti.symPowerKloostermanMomentAt_zero`, `TauCeti.symPowerKloostermanMomentAt_one`,
  `TauCeti.symPowerKloostermanMomentAt_two`: the extension moments `p^m - 1`, `-1` and `-1`.
  The zeroth evaluation requires `m ≠ 0`; the first and second hold for every `m` because
  `FiniteField.stdAddChar ≠ 1`.

## References

* [FSY] J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. 171 (2022), 1649–1747, §1.1: the symmetric-power moments and their generating series.
* N. M. Katz, *Gauss sums, Kloosterman sums, and monodromy groups*, Annals of Mathematics Studies
  116, Princeton University Press, 1988: the Kloosterman sheaf and its Frobenius traces.
-/

public section

open Finset

namespace TauCeti

variable {F R : Type*} [Field F] [Finite F] [CommRing R]

/-- The `k`-th **symmetric-power moment** of the Kloosterman sums of an additive character `ψ` of a
finite field `F` with `q` elements: `∑_{a ∈ Fˣ} h_k(-K(1, ψ; 1, a), q)`, where
`h_k(t, d) = lucasU t d (k + 1)` is the trace on `Sym^k` of a rank-two endomorphism with trace `t`
and determinant `d`. For the canonical character of `𝔽_{p^m}` it is the moment `m₂ᵏ(p^m)` of
Fresán, Sabbah and Yu. -/
noncomputable def symPowerKloostermanMoment (ψ : AddChar F R) (k : ℕ) : R := by
  classical
  letI := Fintype.ofFinite F
  exact ∑ a : Fˣ, lucasU (-kloostermanSum 1 ψ 1 a) (Nat.card F) (k + 1)

/-- The defining sum of `symPowerKloostermanMoment`, for any `Fintype` instance on `Fˣ`. -/
theorem symPowerKloostermanMoment_def [Fintype Fˣ] (ψ : AddChar F R) (k : ℕ) :
    symPowerKloostermanMoment ψ k =
      ∑ a : Fˣ, lucasU (-kloostermanSum 1 ψ 1 a) (Nat.card F) (k + 1) := by
  unfold symPowerKloostermanMoment
  congr!

/-- The moment through the rank-two hyper-Kloosterman sums: at a unit `a`, `K(1, ψ; 1, a)` is the
hyper-Kloosterman sum `Kl₂(ψ; a)`. -/
theorem symPowerKloostermanMoment_eq_sum_hyperKloosterman [Fintype Fˣ] (ψ : AddChar F R) (k : ℕ) :
    symPowerKloostermanMoment ψ k =
      ∑ a : Fˣ, lucasU (-hyperKloosterman F 2 ψ a) (Nat.card F) (k + 1) := by
  rw [symPowerKloostermanMoment_def]
  refine sum_congr rfl fun a _ ↦ ?_
  have h := kloostermanSum_one_eq_hyperKloosterman ψ 1 a
  rw [Units.val_one, one_mul] at h
  rw [h]

/-- **Scaling the character.** Replacing `ψ` by `ψ(c ·)` for a unit `c` replaces `K(1, ψ; 1, a)` by
`K(1, ψ; 1, c² a)`, so the moments are unchanged. -/
@[simp]
theorem symPowerKloostermanMoment_mulShift (ψ : AddChar F R) (c : Fˣ) (k : ℕ) :
    symPowerKloostermanMoment (ψ.mulShift c) k = symPowerKloostermanMoment ψ k := by
  classical
  have := Fintype.ofFinite F
  simp only [symPowerKloostermanMoment_eq_sum_hyperKloosterman, hyperKloosterman_mulShift]
  exact Fintype.sum_equiv (Equiv.mulLeft (c ^ 2)) _ _ fun a ↦ by simp

/-- **Independence of the character.** Two nontrivial additive characters of a finite field with
values in an `RCLike` field have the same symmetric-power moments. -/
theorem symPowerKloostermanMoment_eq_of_ne_one {K : Type*} [RCLike K] {ψ ψ' : AddChar F K}
    (hψ : ψ ≠ 1) (hψ' : ψ' ≠ 1) (k : ℕ) :
    symPowerKloostermanMoment ψ' k = symPowerKloostermanMoment ψ k := by
  obtain ⟨c, rfl, -⟩ := (AddChar.IsPrimitive.of_ne_one hψ).existsUnique_mulShift_eq ψ'
  have hc : c ≠ 0 := by
    rintro rfl
    exact hψ' (AddChar.mulShift_zero ψ)
  exact symPowerKloostermanMoment_mulShift ψ (Units.mk0 c hc) k

/-- **Transport along a field isomorphism.** For an isomorphism `e : F ≃+* F'` of finite fields
and a character `ψ` of `F'`, the moments of `ψ ∘ e` are those of `ψ`. -/
theorem symPowerKloostermanMoment_ringEquiv {F' : Type*} [Field F'] [Finite F'] (e : F ≃+* F')
    (ψ : AddChar F' R) (k : ℕ) :
    symPowerKloostermanMoment (ψ.compAddMonoidHom e.toAddMonoidHom) k =
      symPowerKloostermanMoment ψ k := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  have he (a : Fˣ) : Units.map (e : F →* F') a = Units.mapEquiv e.toMulEquiv a :=
    Units.ext (by simp)
  simp only [symPowerKloostermanMoment_eq_sum_hyperKloosterman, ← hyperKloosterman_ringEquiv, he,
    Nat.card_congr e.toEquiv]
  exact Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv) _ _ fun a ↦ rfl

/-- A ring homomorphism `f` of the coefficients carries the moments of `ψ` to those of `f ∘ ψ`. -/
theorem map_symPowerKloostermanMoment {R' : Type*} [CommRing R'] (f : R →+* R') (ψ : AddChar F R)
    (k : ℕ) :
    f (symPowerKloostermanMoment ψ k) =
      symPowerKloostermanMoment (f.toMonoidHom.compAddChar ψ) k := by
  classical
  have := Fintype.ofFinite F
  simp only [symPowerKloostermanMoment_eq_sum_hyperKloosterman, map_sum, map_lucasU, map_neg,
    map_natCast, hyperKloosterman_ringHomComp]

/-- The symmetric-power moments of a complex additive character are real. -/
@[simp]
theorem star_symPowerKloostermanMoment (ψ : AddChar F ℂ) (k : ℕ) :
    star (symPowerKloostermanMoment ψ k) = symPowerKloostermanMoment ψ k := by
  classical
  have := Fintype.ofFinite F
  simp only [symPowerKloostermanMoment_def, star_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← starRingEnd_apply, map_lucasU, map_neg, map_natCast, starRingEnd_apply,
    star_kloostermanSum_one]

/-- **The zeroth moment.** As `h₀ = 1`, the zeroth moment counts the units: it is `q - 1`. -/
@[simp]
theorem symPowerKloostermanMoment_zero (ψ : AddChar F R) :
    symPowerKloostermanMoment ψ 0 = Nat.card Fˣ := by
  classical
  have := Fintype.ofFinite F
  simp [symPowerKloostermanMoment_def, Nat.card_eq_fintype_card]

/-- **The first moment.** For a nontrivial `ψ` with values in a domain, `h₁(t, q) = t` and
`∑_{a ∈ Fˣ} K(1, ψ; 1, a) = 1`, so the first moment is `-1`. -/
theorem symPowerKloostermanMoment_one [IsDomain R] {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    symPowerKloostermanMoment ψ 1 = -1 := by
  classical
  have := Fintype.ofFinite F
  simp [symPowerKloostermanMoment_def, sum_neg_distrib, sum_kloostermanSum_one_units hψ one_ne_zero]

/-- **The second moment.** For a nontrivial `ψ` with values in a domain, `h₂(t, q) = t² - q` and
`∑_{a ∈ Fˣ} K(1, ψ; 1, a)² = q (q - 1) - 1`, so the second moment is `-1`. -/
theorem symPowerKloostermanMoment_two [IsDomain R] {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    symPowerKloostermanMoment ψ 2 = -1 := by
  classical
  have := Fintype.ofFinite F
  have h := sum_sq_kloostermanSum_one_units hψ 1
  rw [Units.val_one] at h
  rw [symPowerKloostermanMoment_def]
  simp only [Nat.reduceAdd, lucasU_three, neg_sq, sum_sub_distrib, h, sum_const, card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring

variable (p : ℕ) [Fact p.Prime]

/-- The `k`-th symmetric-power Kloosterman moment over `𝔽_{p^m}`, using its canonical additive
character. At `m = 0` this uses Mathlib's `GaloisField p 0`; only positive extension degrees
enter the generating series. -/
noncomputable def symPowerKloostermanMomentAt (k m : ℕ) : ℂ :=
  symPowerKloostermanMoment (FiniteField.stdAddChar (GaloisField p m)) k

/-- The extension moment is the moment of the existing canonical character of the Galois
field, with no additional choice of additive character. -/
theorem symPowerKloostermanMomentAt_def (k m : ℕ) :
    symPowerKloostermanMomentAt p k m =
      symPowerKloostermanMoment (FiniteField.stdAddChar (GaloisField p m)) k := (rfl)

/-- **The extension moment as an explicit sum.** For `m ≠ 0`, the moment over `𝔽_{p^m}` is
`∑_{a ∈ 𝔽_{p^m}ˣ} h_k(-∑_{x ∈ 𝔽_{p^m}ˣ} e(Tr(x + a x⁻¹)), p^m)`, where `e = ZMod.stdAddChar` and
`Tr` is the trace of `𝔽_{p^m}` to `ZMod p`: the moment `m₂ᵏ(p^m)` of Fresán, Sabbah and Yu
written out from its definition. -/
theorem symPowerKloostermanMomentAt_eq_sum {m : ℕ} (hm : m ≠ 0) (k : ℕ)
    [Fintype (GaloisField p m)ˣ] :
    symPowerKloostermanMomentAt p k m =
      ∑ a : (GaloisField p m)ˣ, lucasU
        (-∑ x : (GaloisField p m)ˣ, ZMod.stdAddChar
          (Algebra.trace (ZMod p) (GaloisField p m) (x + a * (x : GaloisField p m)⁻¹)))
        ((p : ℂ) ^ m) (k + 1) := by
  rw [symPowerKloostermanMomentAt_def, symPowerKloostermanMoment_def, GaloisField.card p m hm,
    Nat.cast_pow]
  refine sum_congr rfl fun a _ ↦ ?_
  simp [kloostermanSum_def, FiniteField.stdAddChar_apply (p := p)]

/-- The zeroth symmetric-power moment counts the nonzero elements of `𝔽_{p^m}`. -/
theorem symPowerKloostermanMomentAt_zero {m : ℕ} (hm : m ≠ 0) :
    symPowerKloostermanMomentAt p 0 m = (p : ℂ) ^ m - 1 := by
  rw [symPowerKloostermanMomentAt_def, symPowerKloostermanMoment_zero, Nat.card_units,
    GaloisField.card p m hm]
  simp [Nat.cast_sub (Nat.one_le_pow m p (Fact.out : p.Prime).pos)]

/-- The first symmetric-power moment is `-1` in every extension. -/
@[simp]
theorem symPowerKloostermanMomentAt_one (m : ℕ) :
    symPowerKloostermanMomentAt p 1 m = -1 := by
  rw [symPowerKloostermanMomentAt_def]
  exact symPowerKloostermanMoment_one (FiniteField.stdAddChar_ne_one _)

/-- The second symmetric-power moment is `-1` in every extension. -/
@[simp]
theorem symPowerKloostermanMomentAt_two (m : ℕ) :
    symPowerKloostermanMomentAt p 2 m = -1 := by
  rw [symPowerKloostermanMomentAt_def]
  exact symPowerKloostermanMoment_two (FiniteField.stdAddChar_ne_one _)

end TauCeti
