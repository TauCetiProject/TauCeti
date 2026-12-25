/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
-- Proof-only: base change of morphisms commutes with integer multiples and the identity.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange

/-!
# A scalar Frobenius on points

Let `W` be an elliptic curve over a finite field `F` and `π` its Frobenius endomorphism. When `π`
is **scalar**, that is multiplication `[m]` by an integer `m`, it acts on the points over every
extension `K` of `F` as multiplication by `m`, so it preserves every subgroup of those points. By
`TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_mem_range_intCast_iff` this happens exactly when
`a_q² = 4q`; it is the case of a supersingular curve over a field with `p²` elements whose
Frobenius trace is `±2p`.

## Main results

* `TauCeti.Isogeny.pointMap_ofIsogeny_baseChangeFrobenius_eq_zsmul` and
  `TauCeti.Isogeny.pointMap_ofIsogeny_baseChangeFrobenius_mem`: a scalar Frobenius `[m]` acts on the
  points over an extension as `P ↦ m • P`, so it preserves every subgroup of them.

## References

* A. A. Burungale, S. Kobayashi, K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, Lemma 5.1.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] [Finite F] {W : WeierstrassCurve.Affine F} [W.IsElliptic]
  {K : Type*} [Field K] [Algebra F K] [DecidableEq K]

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
