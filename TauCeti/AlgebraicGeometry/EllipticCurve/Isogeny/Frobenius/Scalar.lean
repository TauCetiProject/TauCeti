/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
-- Proof-only: `π² = a_q π - q`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
-- Proof-only: base change of morphisms commutes with integer multiples and the identity.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
-- Proof-only: `[n] = n • 1` is injective in `n`, and `deg (n • f) = n² deg f`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
-- Proof-only: the `module` tactic.
import Mathlib.Tactic.Module

/-!
# The trace of Frobenius in the endomorphism ring, and scalar Frobenius

Let `W` be an elliptic curve over a finite field `F` with `q` elements, `π` its Frobenius
endomorphism and `a_q` its Frobenius trace. This file identifies `a_q` with the trace of `π` in the
endomorphism ring, and characterises when `π` is **scalar**, that is, multiplication `[m]` by an
integer `m`.

Frobenius is a root of `X² - a_q X + q` (Silverman V.2.3.1), and every endomorphism is a root of
`X² - t X + deg` for its trace `t` (Silverman III.6.2), so `a_q` is the trace of `π`. As the trace
is linear, `π = [n] ∘ f` gives `a_q = n t` for the trace `t` of `f`; this is the shape of Frobenius
on a supersingular curve over a field with `p²` elements, where `n = p` and `f` is an
automorphism.

If `m² = q`, the root `m` of `X² - a_q X + q` is double exactly when `a_q = 2m`, and then
`(π - m)² = 0` in the endomorphism ring, a domain, so `π = [m]`. Conversely `π = [m]` forces
`deg π = m² = q` and `a_q = 2m`. So Frobenius is scalar exactly when `a_q² = 4q`, the edge of the
Hasse interval. A scalar Frobenius acts on the points over every extension of `F` as multiplication
by `m`, so it preserves every subgroup of those points.

## Main results

* `TauCeti.Isogeny.frobeniusTrace_eq_polar_degree_ofIsogeny_frobeniusIsogeny`: `a_q` is the trace
  `deg (π + 1) - deg π - 1` of `π` in the endomorphism ring.
* `TauCeti.Isogeny.frobeniusTrace_eq_two_mul_iff_ofIsogeny_frobeniusIsogeny_eq`: if `m² = q`, then
  `a_q = 2m` exactly when `π = [m]`.
* `TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_mem_range_intCast_iff`: Frobenius is an integer
  exactly when `a_q² = 4q`.
* `TauCeti.Isogeny.pointMap_ofIsogeny_baseChangeFrobenius_eq_zsmul` and
  `TauCeti.Isogeny.pointMap_ofIsogeny_baseChangeFrobenius_mem`: a scalar Frobenius `[m]` acts on the
  points over an extension as `P ↦ m • P`, so it preserves every subgroup of them.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.2 and V.2.3.1.
* A. A. Burungale, S. Kobayashi, K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, Lemma 5.1.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- **The Frobenius trace is the trace of Frobenius in the endomorphism ring**:
`a_q = deg (π + 1) - deg π - 1`. Both `a_q` and the trace `t` of `π` make `π` a root of
`X² - c X + q` (Silverman III.6.2 and V.2.3.1), so `(a_q - t) π = 0`, and `π ≠ 0`. -/
theorem frobeniusTrace_eq_polar_degree_ofIsogeny_frobeniusIsogeny :
    W.frobeniusTrace =
      QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ))
        (Hom.ofIsogeny (frobeniusIsogeny W)) 1 := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W
  rw [← Hom.mul_def, Hom.mul_self_eq_polar_smul_sub_degree, Hom.degree_ofIsogeny,
    degree_frobeniusIsogeny, ← Hom.one_def, natCast_zsmul, sub_left_inj] at h
  -- `t π = a_q π`, read in the domain `End(W)` of characteristic zero
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_inj' (Hom.ofIsogeny_ne_zero _), Int.cast_inj] at h
  exact h.symm

/-- **Frobenius is the scalar `m` exactly when its trace is `2m`**: if `m² = q`, then `a_q = 2m`
exactly when `π = [m]` in the endomorphisms of an elliptic curve over a field with `q` elements.
For `q = p²` and `m = ±p` this is the scalar Frobenius of a supersingular curve. -/
theorem frobeniusTrace_eq_two_mul_iff_ofIsogeny_frobeniusIsogeny_eq {m : ℤ}
    (hm : m ^ 2 = Nat.card F) :
    W.frobeniusTrace = 2 * m ↔ Hom.ofIsogeny (frobeniusIsogeny W) = m • Hom.id W := by
  -- `π² = a_q π - m²`
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W
  rw [← Hom.mul_def, ← Hom.one_def, ← natCast_zsmul, ← hm] at h
  rw [← Hom.one_def]
  constructor
  · -- `(π - m)² = π² - 2 m π + m² = 0`, and the endomorphisms form a domain
    intro ha
    rw [ha] at h
    rw [← sub_eq_zero, ← mul_self_eq_zero (M₀ := Hom W W)]
    calc (Hom.ofIsogeny (frobeniusIsogeny W) - m • 1) *
          (Hom.ofIsogeny (frobeniusIsogeny W) - m • 1)
        = Hom.ofIsogeny (frobeniusIsogeny W) * Hom.ofIsogeny (frobeniusIsogeny W) -
            (2 * m) • Hom.ofIsogeny (frobeniusIsogeny W) + (m ^ 2) • 1 := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module
      _ = 0 := by rw [h]; module
  · -- `m² = a_q m - m²` as integers, and `m ≠ 0` since `m² = q`
    intro hπ
    rw [hπ, smul_mul_smul_comm, one_mul, smul_smul, ← sub_smul, Hom.one_def] at h
    have h' := Hom.zsmul_id_injective (W₁ := W) h
    have hm0 : m ≠ 0 := by
      rintro rfl
      have := Nat.card_pos (α := F)
      lia
    apply mul_left_cancel₀ hm0
    linear_combination -h'

/-- **Frobenius is an integer exactly at the edge of the Hasse interval**: `π = [m]` for some
integer `m` exactly when `a_q² = 4q`, and then `m = a_q / 2` with `m² = q`. Compare
`TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_notMem_range_intCast_of_not_isSquare`. -/
theorem ofIsogeny_frobeniusIsogeny_mem_range_intCast_iff :
    Hom.ofIsogeny (frobeniusIsogeny W) ∈ Set.range (Int.cast : ℤ → Hom W W) ↔
      W.frobeniusTrace ^ 2 = 4 * Nat.card F := by
  simp only [Set.mem_range, ← zsmul_one, Hom.one_def]
  constructor
  · -- `π = [m]` has degree `m² = q`, and then `a_q = 2m`
    rintro ⟨m, hπ⟩
    replace hπ := hπ.symm
    have hdeg := congrArg Hom.degree hπ
    rw [Hom.degree_ofIsogeny, degree_frobeniusIsogeny, Hom.degree_zsmul, Hom.degree_id,
      mul_one] at hdeg
    have hm : m ^ 2 = Nat.card F := by rw [hdeg, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    rw [(frobeniusTrace_eq_two_mul_iff_ofIsogeny_frobeniusIsogeny_eq W hm).2 hπ, ← hm]
    ring
  · -- `a_q² = 4q` is even, so `a_q = 2m` with `m² = q`
    intro ha
    obtain ⟨m, hm⟩ := (Int.even_pow' two_ne_zero).1 ⟨2 * Nat.card F, by rw [ha]; ring⟩
    have hmq : m ^ 2 = Nat.card F := by
      have h4 : 4 * m ^ 2 = 4 * Nat.card F := by rw [← ha, hm]; ring
      linarith
    exact ⟨m, ((frobeniusTrace_eq_two_mul_iff_ofIsogeny_frobeniusIsogeny_eq W hmq).1 (by lia)).symm⟩

variable {W} {K : Type*} [Field K] [Algebra F K] [DecidableEq K]

/-- **A scalar Frobenius acts on points by multiplication**: if `π = [m]`, then over every
extension `K` of `F` the Frobenius of `W⁄K` sends each point `P` to `m • P`. -/
theorem pointMap_ofIsogeny_baseChangeFrobenius_eq_zsmul {m : ℤ}
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W) = m • Hom.id W) (P : (W⁄K).toAffine.Point) :
    (Hom.ofIsogeny (baseChangeFrobenius K W)).pointMap P = m • P := by
  -- base change `π = [m]` to `K`; `W⁄K` and `W.map (algebraMap F K)` are the same curve, but
  -- `WeierstrassCurve.baseChange` is semireducible, so only `exact` sees through it
  have h : Hom.ofIsogeny (baseChangeFrobenius K W) = m • Hom.id (W⁄K).toAffine := by
    have h := congrArg (fun f ↦ Hom.map f (algebraMap F K)) hπ
    simp only [Hom.map_zsmul, Hom.id_map, Hom.ofIsogeny_map] at h
    rw [baseChangeFrobenius_def]
    exact h
  rw [h, Hom.zsmul_pointMap, Hom.id_pointMap]

/-- **A scalar Frobenius preserves every subgroup of points**: if `π = [m]`, then over every
extension `K` of `F` the Frobenius of `W⁄K` maps each subgroup of `W(K)` into itself. -/
theorem pointMap_ofIsogeny_baseChangeFrobenius_mem {m : ℤ}
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W) = m • Hom.id W)
    {G : AddSubgroup (W⁄K).toAffine.Point} {P : (W⁄K).toAffine.Point} (hP : P ∈ G) :
    (Hom.ofIsogeny (baseChangeFrobenius K W)).pointMap P ∈ G := by
  rw [pointMap_ofIsogeny_baseChangeFrobenius_eq_zsmul hπ]
  exact G.zsmul_mem hP m

end TauCeti.Isogeny

end
