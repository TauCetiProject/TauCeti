/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Dual
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
-- Proof-only: the Hasse bound `a_q² ≤ 4q`.
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
-- Proof-only: `π̂ = a_q - π`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
-- Proof-only: `π` kills the differentials.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Differential
-- Proof-only: the pullback of `ω` is additive in the morphism.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
-- Proof-only: `[m] = [n]` only if `m = n`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp
-- Proof-only: supersingularity and ordinarity read off the separable degree of `[p ^ k]`, and
-- supersingularity as factorisation of `[p ^ k]` through `F^(2k)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
-- Proof-only: the units of the endomorphism ring are the endomorphisms of degree one.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
-- Proof-only: `[n] = n • 1` and `deg [p ^ k] = p ^ (2k)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree

/-!
# Supersingularity over a finite field

Let `W` be an elliptic curve over a finite field `F` with `q = p ^ f` elements, `π = π_q` its
Frobenius endomorphism, `π̂` the dual of `π` and `a_q = q + 1 - #W(F)` the trace of Frobenius. This
file proves that `W` is supersingular exactly when `π̂` is purely inseparable, and ordinary exactly
when `π̂` is separable (Silverman V.3.1(b), for the `q`-power Frobenius). It then proves the trace
criterion: `W` is supersingular exactly when `p ∣ a_q`, equivalently `#W(F) ≡ 1 (mod p)`
(Silverman V.4.1(a)). Over a prime field `𝔽_p` with `p ≥ 5`, the Hasse bound `a_p² ≤ 4p` sharpens
this to `a_p = 0`, that is `#W(𝔽_p) = p + 1` (Silverman V.4.1(b)). The sharpening fails for
`p = 2, 3` and over non-prime fields, where supersingular curves with `a_q ≠ 0` exist, so the
divisibility is the criterion in general.

Since `π̂ ∘ π = [q]` and `π` is purely inseparable, `π̂` carries the whole separable degree of
`[q] = [p ^ f]`. That separable degree is `1` on a supersingular curve and `q` on an ordinary one,
while `deg π̂ = q`. The identity `π + π̂ = [a_q]` and `π^*ω = 0` give `π̂^*ω = a_q ω` for the
invariant differential `ω`, so `π̂` is separable exactly when `a_q` is nonzero in `F`.

Over a field with `q = p ^ (2k)` elements, the `p ^ (2k)`-power relative Frobenius `F^(2k)` and
`π` pull the function field of `W` back to the same subfield, that of `q`-th powers. A
supersingular `[p ^ k]` factors through `F^(2k)`
(`WeierstrassCurve.isSupersingular_iff_existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq`), so
`[p ^ k] = v ∘ π` for an automorphism `v` of `W` over `F`, and `π = [p ^ k] ∘ u` for the unique
automorphism `u = v⁻¹`. The Frobenius trace is then `a_q = p ^ k · t`, where `t` is the trace of
`u` (`TauCeti.Isogeny.frobeniusTrace_eq_mul_polar_degree_of_ofIsogeny_frobeniusIsogeny_eq_zsmul`),
and `t² ≤ 4 deg u = 4`; so `a_q ∈ {0, ±p ^ k, ±2 p ^ k}`. The case `a_q = ±2 p ^ k` is that of a
scalar Frobenius `[±p ^ k]`
(`TauCeti.Isogeny.frobeniusTrace_eq_two_mul_iff_ofIsogeny_frobeniusIsogeny_eq`).

## Main results

* `WeierstrassCurve.isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny`: `W` is
  supersingular exactly when `π̂` is purely inseparable.
* `WeierstrassCurve.isOrdinary_iff_isSeparable_dualFrobeniusIsogeny`: `W` is ordinary exactly
  when `π̂` is separable.
* `TauCeti.Isogeny.pullbackDifferential_dualFrobeniusIsogeny_invariantDifferential`:
  `π̂^*ω = a_q ω`.
* `WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace` and
  `WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace`: `W` is supersingular exactly when
  `p ∣ a_q`.
* `WeierstrassCurve.isSupersingular_iff_card_point_modEq_one`: `W` is supersingular exactly when
  `#W(F) ≡ 1 (mod p)`.
* `WeierstrassCurve.isSupersingular_iff_frobeniusTrace_eq_zero` and
  `WeierstrassCurve.isSupersingular_iff_card_point_eq`: over `𝔽_p` with `p ≥ 5`, `W` is
  supersingular exactly when `a_p = 0`, that is `#W(𝔽_p) = p + 1`.
* `WeierstrassCurve.IsSupersingular.existsUnique_ofIsogeny_frobeniusIsogeny_eq_nsmul_val`: over a
  field with `p ^ (2k)` elements, `π = [p ^ k] ∘ u` for a unique automorphism `u`.
* `WeierstrassCurve.IsSupersingular.exists_abs_le_two_and_frobeniusTrace_eq_mul`: over a field
  with `p ^ (2k)` elements, `a_q = p ^ k · t` with `|t| ≤ 2`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.12, III.5.2, III.6.1,
  V.1.2, V.3.1 and V.4.1.
* A. A. Burungale, S. Kobayashi, K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, Lemmas 5.1 and 5.2.
-/

public section

open TauCeti.Isogeny

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- **The dual of Frobenius pulls the invariant differential back to `a_q ω`**, where `a_q` is the
trace of Frobenius. In particular `π̂` is separable exactly when `a_q` is nonzero in `F`. -/
@[simp]
theorem pullbackDifferential_dualFrobeniusIsogeny_invariantDifferential :
    (dualFrobeniusIsogeny W).pullbackDifferential (invariantDifferential W) =
      W.frobeniusTrace • invariantDifferential W := by
  -- `π̂ = [a_q] - π`, and `simp` uses `π^*ω = 0`
  rw [← Hom.pullbackDifferential_ofIsogeny, ofIsogeny_dualFrobeniusIsogeny,
    Hom.pullbackDifferential_sub_invariantDifferential,
    Hom.pullbackDifferential_zsmul_id_invariantDifferential]
  simp

end TauCeti.Isogeny

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]

/-- Over a finite field of exponential characteristic `p`, the characteristic `p` is prime,
`#F = p ^ f` with `f ≠ 0`, and the dual of Frobenius has the separable degree of `[p ^ f]`. -/
private theorem exists_separableDegree_dualFrobeniusIsogeny_eq :
    p.Prime ∧ ∃ f : ℕ, f ≠ 0 ∧ Nat.card F = p ^ f ∧
      (dualFrobeniusIsogeny W.toAffine).separableDegree = (mulByIntIsogenyOfNeZero W.toAffine
        (pow_ne_zero f (mod_cast expChar_ne_zero F p : (p : ℤ) ≠ 0))).separableDegree := by
  -- a finite field has prime characteristic, so `p` is that characteristic
  rcases expChar_is_prime_or_one F p with hp | rfl
  · have := (expChar_prime_iff (R := F) hp).1 ‹ExpChar F p›
    let _ := Fintype.ofFinite F
    obtain ⟨f, -, hq⟩ := FiniteField.card F p
    rw [← Nat.card_eq_fintype_card] at hq
    refine ⟨hp, f, f.ne_zero, hq, ?_⟩
    rw [separableDegree_dualFrobeniusIsogeny]
    congr 1
    exact (mulByIntIsogeny_inj W.toAffine _ _).2 (by rw [hq, Nat.cast_pow])
  · have := charZero_of_expChar_one' F
    have : Infinite F := .of_injective _ (Nat.cast_injective (R := F))
    exact (not_finite F).elim

/-- **Supersingularity is pure inseparability of the dual of Frobenius**: an elliptic curve over a
finite field of characteristic `p` is supersingular exactly when `π̂ = π̂_q` is purely inseparable
(Silverman V.3.1(b)). -/
theorem isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny :
    W.IsSupersingular p ↔ IsPurelyInseparable
      (dualFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange W.toAffine.FunctionField := by
  obtain ⟨-, f, hf, -, h⟩ := exists_separableDegree_dualFrobeniusIsogeny_eq p W
  rw [← separableDegree_eq_one_iff_isPurelyInseparable, h,
    isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one p W hf]

/-- **Ordinarity is separability of the dual of Frobenius**: an elliptic curve over a finite
field of characteristic `p` is ordinary exactly when `π̂ = π̂_q` is separable
(Silverman V.3.1(b)). -/
theorem isOrdinary_iff_isSeparable_dualFrobeniusIsogeny :
    W.IsOrdinary p ↔ Algebra.IsSeparable
      (dualFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange W.toAffine.FunctionField := by
  obtain ⟨hp, f, hf, hq, h⟩ := exists_separableDegree_dualFrobeniusIsogeny_eq p W
  rw [← separableDegree_eq_degree_iff_isSeparable, h, degree_dualFrobeniusIsogeny, hq,
    isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq p W hp hf]

/-- **The trace criterion for ordinarity**: an elliptic curve over a finite field of
characteristic `p` is ordinary exactly when `p` does not divide its trace of Frobenius `a_q`
(Silverman V.4.1(a)). -/
theorem isOrdinary_iff_not_dvd_frobeniusTrace :
    W.IsOrdinary p ↔ ¬(p : ℤ) ∣ W.frobeniusTrace := by
  have : CharP F p :=
    (expChar_prime_iff (R := F) (exists_separableDegree_dualFrobeniusIsogeny_eq p W).1).1 ‹_›
  -- `π̂` is separable exactly when it does not kill `ω`, and `π̂^*ω = a_q ω`
  rw [isOrdinary_iff_isSeparable_dualFrobeniusIsogeny, isSeparable_iff_pullbackDifferential_ne_zero]
  simp [Affine.zsmul_invariantDifferential_eq_zero_iff, CharP.intCast_eq_zero_iff F p,
    -frobeniusTrace_def]

/-- **The trace criterion for supersingularity**: an elliptic curve over a finite field of
characteristic `p` is supersingular exactly when `p` divides its trace of Frobenius `a_q`
(Silverman V.4.1(a)). -/
theorem isSupersingular_iff_dvd_frobeniusTrace :
    W.IsSupersingular p ↔ (p : ℤ) ∣ W.frobeniusTrace := by
  rw [← not_isOrdinary, isOrdinary_iff_not_dvd_frobeniusTrace, not_not]

/-- **Supersingularity by point count**: an elliptic curve over a finite field of characteristic
`p` is supersingular exactly when its number of points, the point at infinity included, is
`1` modulo `p` (Silverman V.4.1(a)). -/
theorem isSupersingular_iff_card_point_modEq_one :
    W.IsSupersingular p ↔ Nat.card W.toAffine.Point ≡ 1 [MOD p] := by
  obtain ⟨-, f, hf, hq, -⟩ := exists_separableDegree_dualFrobeniusIsogeny_eq p W
  -- `a_q = q + (1 - #W(F))` and `p ∣ q`
  have hpq : (p : ℤ) ∣ Nat.card F := by
    rw [hq, Nat.cast_pow]
    exact dvd_pow_self _ hf
  rw [isSupersingular_iff_dvd_frobeniusTrace, frobeniusTrace_eq_card_point, add_sub_assoc,
    dvd_add_right hpq]
  simp [Nat.modEq_iff_dvd]

/-- **Over `𝔽_p` with `p ≥ 5`, supersingularity is the vanishing of the trace**: an elliptic curve
over a field with `p ≥ 5` elements, `p` its characteristic, is supersingular exactly when its trace
of Frobenius `a_p` is `0` (Silverman V.4.1(b)). For `p = 2, 3`, and over fields that are not prime,
`isSupersingular_iff_dvd_frobeniusTrace` is the criterion. -/
theorem isSupersingular_iff_frobeniusTrace_eq_zero (hq : Nat.card F = p) (hp : 5 ≤ p) :
    W.IsSupersingular p ↔ W.frobeniusTrace = 0 := by
  refine (isSupersingular_iff_dvd_frobeniusTrace p W).trans
    ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h ▸ dvd_zero _⟩
  have hHasse := W.frobeniusTrace_sq_le_four_mul_card
  rw [hk, hq] at hHasse
  rw [hk, mul_eq_zero, Int.natCast_eq_zero]
  right
  -- `p² k² ≤ 4 p` gives `p k² ≤ 4`, which `p ≥ 5` and `k² ≥ 1` contradict
  by_contra hk0
  have hpk : p * k ^ 2 ≤ 4 := le_of_mul_le_mul_left (by linarith [hHasse]) (by omega : (0 : ℤ) < p)
  nlinarith [sq_abs k, Int.one_le_abs hk0]

omit [Finite F] in
/-- **Over `𝔽_p` with `p ≥ 5`, a curve is supersingular exactly when it has `p + 1` points**, the
point at infinity included (Silverman V.4.1(b)). -/
theorem isSupersingular_iff_card_point_eq (hq : Nat.card F = p) (hp : 5 ≤ p) :
    W.IsSupersingular p ↔ Nat.card W.toAffine.Point = p + 1 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rw [isSupersingular_iff_frobeniusTrace_eq_zero p W hq hp, frobeniusTrace_eq_card_point, hq,
    sub_eq_zero, eq_comm]
  norm_cast

section SquareField

open TauCeti

variable {W} {k : ℕ}

/-- Over a field with `p ^ (2k)` elements, a supersingular `[p ^ k]` factors through Frobenius:
its pulled-back function field lies in that of `F^(2k)`, which is the field of `q`-th powers. -/
private theorem IsSupersingular.existsUnique_comp_frobeniusIsogeny_eq
    (hq : Nat.card F = p ^ (2 * k)) (hW : W.IsSupersingular p) :
    ∃! v : Isogeny W.toAffine W.toAffine, v.comp (frobeniusIsogeny W.toAffine) =
      mulByIntIsogenyOfNeZero W.toAffine
        (pow_ne_zero k (mod_cast expChar_ne_zero F p : (p : ℤ) ≠ 0)) := by
  -- `k ≠ 0`, as the field has more than one element
  have hk : k ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := F)
    rw [mul_zero, pow_zero] at hq
    lia
  refine (existsUnique_comp_eq_iff_fieldRange_le _ _).2 ?_
  calc (mulByIntIsogenyOfNeZero W.toAffine
        (pow_ne_zero k (mod_cast expChar_ne_zero F p : (p : ℤ) ≠ 0))).fieldPullback.fieldRange
      ≤ (iterateRelativeFrobeniusIsogeny p W.toAffine (2 * k)).fieldPullback.fieldRange :=
        (existsUnique_comp_eq_iff_fieldRange_le _ _).1
          ((isSupersingular_iff_existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p W hk).1 hW)
    _ ≤ (frobeniusIsogeny W.toAffine).fieldPullback.fieldRange :=
        (fieldRange_iterateRelativeFrobeniusIsogeny_le_iff p W.toAffine (2 * k)).2 fun z ↦
          AlgHom.mem_fieldRange.2 ⟨z, by rw [fieldPullback_frobeniusIsogeny_apply, hq]⟩

/-- **Over `𝔽_(p^(2k))` a supersingular Frobenius is `[p ^ k]` times an automorphism**: if `F` has
`p ^ (2k)` elements and `W` is supersingular, then `π = [p ^ k] ∘ u` for a unique automorphism `u`
of `W` over `F`. The automorphism is the inverse of the factor `v` in `[p ^ k] = v ∘ π`, which has
degree one. -/
theorem IsSupersingular.existsUnique_ofIsogeny_frobeniusIsogeny_eq_nsmul_val
    (hq : Nat.card F = p ^ (2 * k)) (hW : W.IsSupersingular p) :
    ∃! u : (Hom W.toAffine W.toAffine)ˣ,
      Hom.ofIsogeny (frobeniusIsogeny W.toAffine) = p ^ k • (u : Hom W.toAffine W.toAffine) := by
  obtain ⟨v, hv, -⟩ := hW.existsUnique_comp_frobeniusIsogeny_eq p hq
  -- `v` has degree one, as `[p ^ k]` and `π` both have degree `p ^ (2k)`
  have hdeg : v.degree = 1 := by
    have h := congrArg Isogeny.degree hv
    rw [degree_comp, degree_frobeniusIsogeny, hq, degree_mulByIntIsogenyOfNeZero_natCast_pow] at h
    exact (Nat.mul_eq_right (expChar_pow_pos F p (2 * k)).ne').1 h
  obtain ⟨V, hV⟩ := (Hom.isUnit_iff_degree_eq_one (f := Hom.ofIsogeny v)).2
    (by rwa [Hom.degree_ofIsogeny])
  -- in the endomorphism ring, `V π = p ^ k`
  have hVπ : (V : Hom W.toAffine W.toAffine) * Hom.ofIsogeny (frobeniusIsogeny W.toAffine) =
      p ^ k • 1 := by
    rw [hV, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, hv, ofIsogeny_mulByIntIsogeny, Hom.one_def,
      ← Nat.cast_pow, natCast_zsmul]
  refine ⟨V⁻¹, ?_, fun u hu ↦ ?_⟩
  · rw [← Units.inv_mul_cancel_left V (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)), hVπ,
      mul_smul_comm, mul_one]
  · -- `p ^ k • u = p ^ k • V⁻¹`, and the endomorphisms are torsion-free
    refine Units.ext (nsmul_right_injective (pow_ne_zero k (expChar_ne_zero F p)) ?_)
    dsimp only at hu ⊢
    rw [← hu, ← Units.inv_mul_cancel_left V (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)), hVπ,
      mul_smul_comm, mul_one]

/-- **The Frobenius trace of a supersingular curve over `𝔽_(p^(2k))`**: if `F` has `p ^ (2k)`
elements and `W` is supersingular, then `a_q = p ^ k · t` with `|t| ≤ 2`, so
`a_q ∈ {0, ±p ^ k, ±2 p ^ k}`. Here `t` is the trace of the automorphism `u` with
`π = [p ^ k] ∘ u` of
`WeierstrassCurve.IsSupersingular.existsUnique_ofIsogeny_frobeniusIsogeny_eq_nsmul_val`, so
`a_q = p ^ k · t` by
`TauCeti.Isogeny.frobeniusTrace_eq_mul_polar_degree_of_ofIsogeny_frobeniusIsogeny_eq_zsmul`, and
`|t| ≤ 2` by `TauCeti.Isogeny.Hom.abs_polar_degree_le_two_of_degree_eq_one`. -/
theorem IsSupersingular.exists_abs_le_two_and_frobeniusTrace_eq_mul
    (hq : Nat.card F = p ^ (2 * k)) (hW : W.IsSupersingular p) :
    ∃ t : ℤ, |t| ≤ 2 ∧ W.frobeniusTrace = p ^ k * t := by
  obtain ⟨u, hu, -⟩ := hW.existsUnique_ofIsogeny_frobeniusIsogeny_eq_nsmul_val p hq
  rw [← natCast_zsmul] at hu
  refine ⟨_, Hom.abs_polar_degree_le_two_of_degree_eq_one (Hom.degree_coe_units u), ?_⟩
  rw [frobeniusTrace_eq_mul_polar_degree_of_ofIsogeny_frobeniusIsogeny_eq_zsmul _ hu,
    Nat.cast_pow]

end SquareField

end WeierstrassCurve

end
