/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.JInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
-- Proof-only: supersingularity is pure inseparability of `[p ^ k]`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
-- Proof-only: an isogeny factors through `F^n` exactly when `p ^ n` divides its inseparable degree.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
-- Proof-only: an isogeny of degree one is a change of variables.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
-- Proof-only: `a_q` is the trace of `π`, and the trace `t` of `f` satisfies `t² ≤ 4 deg f`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Scalar
-- Proof-only: the units of the endomorphism ring are the endomorphisms of degree one.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
-- Proof-only: `[n] = n • 1` and `deg [n] = n²`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree

/-!
# Supersingular curves and powers of Frobenius

Let `W` be an elliptic curve over a field `K` of exponential characteristic `p`. This file proves
that `W` is supersingular exactly when multiplication by `p ^ k`, for any `k ≠ 0`, factors through
the `p ^ (2k)`-power relative Frobenius `F^(2k) : W → W⁽ᵖ²ᵏ⁾`, and that the factor
`W⁽ᵖ²ᵏ⁾ → W` then has degree one (Silverman II.2.12 and V.3.1). Both isogenies have degree
`p ^ (2k)`, and supersingularity says that `[p ^ k]` is purely inseparable, which is exactly the
condition of the factorisation theorem.

Two consequences follow.

* **Supersingular `j`-invariants lie in `𝔽_(p²)`**: for `k = 1` the factor is an isomorphism
  `W⁽ᵖ²⁾ ≅ W`, so `j(W) ^ (p ^ 2) = j(W⁽ᵖ²⁾) = j(W)`.
* **Frobenius over `𝔽_(p^(2k))`**: if `F` has `q = p ^ (2k)` elements, `F^(2k)` and the Frobenius
  endomorphism `π` of `W` pull the function field of `W` back to the same subfield, that of `q`-th
  powers. So `[p ^ k] = v ∘ π` for an automorphism `v` of `W` over `F`, and
  `π = [p ^ k] ∘ u` for the unique automorphism `u = v⁻¹`. The Frobenius trace is then
  `a_q = p ^ k · t`, where `t` is the trace of `u`
  (`TauCeti.Isogeny.frobeniusTrace_eq_polar_degree_ofIsogeny_frobeniusIsogeny`), and
  `t² ≤ 4 deg u = 4`; so `a_q ∈ {0, ±p ^ k, ±2 p ^ k}`. The case `a_q = ±2 p ^ k` is that of a
  scalar Frobenius `[±p ^ k]`
  (`TauCeti.Isogeny.frobeniusTrace_eq_two_mul_iff_ofIsogeny_frobeniusIsogeny_eq`).

## Main results

* `WeierstrassCurve.isSupersingular_iff_existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq`:
  for `k ≠ 0`, `W` is supersingular exactly when `[p ^ k] = v ∘ F^(2k)` for a (unique) isogeny `v`.
* `WeierstrassCurve.degree_eq_one_of_comp_iterateRelativeFrobeniusIsogeny_eq`: such a factor `v`
  has degree one.
* `WeierstrassCurve.IsSupersingular.j_pow_pow_two_eq_self`: a supersingular `j`-invariant
  satisfies `j ^ (p ^ 2) = j`, and `TauCeti.pow_pow_two_eq_self_of_mem_supersingularJInvariants`
  restates it for the supersingular `j`-locus.
* `WeierstrassCurve.IsSupersingular.existsUnique_ofIsogeny_frobeniusIsogeny_eq_nsmul_units`: over a
  field with `p ^ (2k)` elements, `π = [p ^ k] ∘ u` for a unique automorphism `u`.
* `WeierstrassCurve.IsSupersingular.exists_abs_le_two_and_frobeniusTrace_eq_mul`: over a field
  with `p ^ (2k)` elements, `a_q = p ^ k · t` with `|t| ≤ 2`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.12, III.1.4, V.2.3.1 and
  V.3.1.
* A. A. Burungale, S. Kobayashi, K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, Lemmas 5.1 and 5.2.
-/

public section

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve

section Field

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (W : WeierstrassCurve K) [W.IsElliptic]

/-- `[p ^ k]` has degree `p ^ (2k)`. -/
private theorem degree_mulByIntIsogenyOfNeZero_expChar_pow (k : ℕ) :
    (mulByIntIsogenyOfNeZero W.toAffine
      (pow_ne_zero k (mod_cast expChar_ne_zero K p : (p : ℤ) ≠ 0))).degree = p ^ (2 * k) := by
  rw [degree_mulByIntIsogenyOfNeZero, Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul, mul_comm]

/-- **Supersingularity is factorisation of `[p ^ k]` through `F^(2k)`**: for `k ≠ 0`, `W` is
supersingular exactly when `[p ^ k] = v ∘ F^(2k)` for an isogeny `v : W⁽ᵖ²ᵏ⁾ → W`, which is then
unique. Both sides say that `[p ^ k]`, of degree `p ^ (2k)`, is purely inseparable
(Silverman II.2.12 and V.3.1). -/
theorem isSupersingular_iff_existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq {k : ℕ}
    (hk : k ≠ 0) :
    W.IsSupersingular p ↔
      ∃! v : Isogeny (W.map (iterateFrobenius K p (2 * k))).toAffine W.toAffine,
        v.comp (iterateRelativeFrobeniusIsogeny p W.toAffine (2 * k)) =
          mulByIntIsogenyOfNeZero W.toAffine
            (pow_ne_zero k (mod_cast expChar_ne_zero K p : (p : ℤ) ≠ 0)) := by
  rw [existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff,
    isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one p W hk]
  -- the separable and inseparable degrees of `[p ^ k]` multiply to `p ^ (2k)`
  have h := separableDegree_mul_inseparableDegree (mulByIntIsogenyOfNeZero W.toAffine
    (pow_ne_zero k (mod_cast expChar_ne_zero K p : (p : ℤ) ≠ 0)))
  rw [degree_mulByIntIsogenyOfNeZero_expChar_pow] at h
  constructor
  · intro h1
    rw [h1, one_mul] at h
    rw [h]
  · rintro ⟨c, hc⟩
    rw [hc] at h
    refine Nat.eq_one_of_mul_eq_one_right (n := c)
      (Nat.eq_of_mul_eq_mul_left (expChar_pow_pos K p (2 * k)) ?_)
    rw [mul_one]
    nth_rw 2 [← h]
    ring

/-- **A factor of `[p ^ k]` through `F^(2k)` has degree one**: if `[p ^ k] = v ∘ F^(2k)`, then
`v` has degree one, since `[p ^ k]` and `F^(2k)` both have degree `p ^ (2k)`. By
`TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one`, `v` is an isomorphism. -/
theorem degree_eq_one_of_comp_iterateRelativeFrobeniusIsogeny_eq {k : ℕ}
    {v : Isogeny (W.map (iterateFrobenius K p (2 * k))).toAffine W.toAffine}
    (hv : v.comp (iterateRelativeFrobeniusIsogeny p W.toAffine (2 * k)) =
      mulByIntIsogenyOfNeZero W.toAffine
        (pow_ne_zero k (mod_cast expChar_ne_zero K p : (p : ℤ) ≠ 0))) :
    v.degree = 1 := by
  have h := congrArg Isogeny.degree hv
  rw [degree_comp, degree_iterateRelativeFrobeniusIsogeny,
    degree_mulByIntIsogenyOfNeZero_expChar_pow] at h
  exact (Nat.mul_eq_right (expChar_pow_pos K p (2 * k)).ne').1 h

/-- **A supersingular `j`-invariant lies in `𝔽_(p²)`**: if `W` is supersingular, then
`j(W) ^ (p ^ 2) = j(W)`. Multiplication by `p` is the relative Frobenius `W → W⁽ᵖ²⁾` followed by an
isomorphism `W⁽ᵖ²⁾ ≅ W`, and `j(W⁽ᵖ²⁾) = j(W) ^ (p ^ 2)` (Silverman V.3.1). -/
theorem IsSupersingular.j_pow_pow_two_eq_self (hW : W.IsSupersingular p) :
    W.j ^ p ^ 2 = W.j := by
  obtain ⟨v, hv, -⟩ :=
    (isSupersingular_iff_existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p W one_ne_zero).1 hW
  obtain ⟨C, hC, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one v
    (degree_eq_one_of_comp_iterateRelativeFrobeniusIsogeny_eq p W hv)
  -- compare `j = Δ⁻¹ c₄³`, which needs no ellipticity instance, along `C • W⁽ᵖ²⁾ = W`
  have hj := congrArg (fun E : WeierstrassCurve K ↦ E.Δ⁻¹ * E.c₄ ^ 3) hC
  rwa [← j_eq, ← j_eq, variableChange_j, map_j, iterateFrobenius_def, mul_one] at hj

end Field

section FiniteField

variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] {W : WeierstrassCurve F}
  [W.IsElliptic] {k : ℕ}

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
theorem IsSupersingular.existsUnique_ofIsogeny_frobeniusIsogeny_eq_nsmul_units
    (hq : Nat.card F = p ^ (2 * k)) (hW : W.IsSupersingular p) :
    ∃! u : (Hom W.toAffine W.toAffine)ˣ,
      Hom.ofIsogeny (frobeniusIsogeny W.toAffine) = p ^ k • (u : Hom W.toAffine W.toAffine) := by
  obtain ⟨v, hv, -⟩ := hW.existsUnique_comp_frobeniusIsogeny_eq p hq
  -- `v` has degree one, as `[p ^ k]` and `π` both have degree `p ^ (2k)`
  have hdeg : v.degree = 1 := by
    have h := congrArg Isogeny.degree hv
    rw [degree_comp, degree_frobeniusIsogeny, hq, degree_mulByIntIsogenyOfNeZero_expChar_pow] at h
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
`a_q ∈ {0, ±p ^ k, ±2 p ^ k}`. Here `t` is the trace of the automorphism `u` with `π = [p ^ k] ∘ u`,
and `t² ≤ 4 deg u = 4`. -/
theorem IsSupersingular.exists_abs_le_two_and_frobeniusTrace_eq_mul
    (hq : Nat.card F = p ^ (2 * k)) (hW : W.IsSupersingular p) :
    ∃ t : ℤ, |t| ≤ 2 ∧ W.frobeniusTrace = p ^ k * t := by
  obtain ⟨u, hu, -⟩ := hW.existsUnique_ofIsogeny_frobeniusIsogeny_eq_nsmul_units p hq
  refine ⟨QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) u 1, ?_, ?_⟩
  · -- `t² ≤ 4 deg u = 4`
    have h := Hom.sq_polar_degree_le_four_mul_degree (u : Hom W.toAffine W.toAffine)
    rw [Hom.degree_coe_units, Nat.cast_one, mul_one] at h
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · -- `a_q` is the trace of `π = p ^ k • u`, and the trace is linear
    rw [frobeniusTrace_eq_polar_degree_ofIsogeny_frobeniusIsogeny,
      ← funext (Hom.degreeForm_apply (W₁ := W.toAffine) (W₂ := W.toAffine)), hu, ← natCast_zsmul,
      QuadraticMap.polar_smul_left, smul_eq_mul, Nat.cast_pow]

end FiniteField

end WeierstrassCurve

namespace TauCeti

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]

/-- **The supersingular `j`-locus lies in `𝔽_(p²)`**: every supersingular `j`-invariant over a
field of exponential characteristic `p` satisfies `j ^ (p ^ 2) = j`. -/
theorem pow_pow_two_eq_self_of_mem_supersingularJInvariants {j : K}
    (hj : j ∈ supersingularJInvariants K p) : j ^ p ^ 2 = j := by
  obtain ⟨W, _, hW, rfl⟩ := mem_supersingularJInvariants.1 hj
  exact hW.j_pow_pow_two_eq_self

end TauCeti

end
