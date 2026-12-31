/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Complex
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.FaltingsMetric.Isogeny

/-!
# Tests for the Faltings metric of a complex abelian scheme

* Pulling back along multiplication by `n ≠ 0` on an abelian scheme of dimension `g` multiplies the
  Faltings metric by `n²ᵍ`.
* In relative dimension zero the unit of `⋀⁰ ω = ℂ` has norm one.
-/

public section

open CategoryTheory AlgebraicGeometry Module exteriorPower
open TauCeti.AlgebraicGeometry

namespace TauCeti.Examples.AbelianScheme

variable (A : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of ℂ)))

/-- Multiplication by `n` multiplies the Faltings metric by `n²ᵍ`. -/
example {f : A ⟶ A} (hf : AbelianScheme.IsIsogeny f) {n : ℤ}
    (hn : AbelianScheme.toAbelianVarietyHom f = AbelianVariety.mulBy A.toAbelianVariety n) {g : ℕ}
    (hg : A.toAbelianVariety.dim = g) (α β : ⋀[ℂ]^g A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm g
        (map g (AbelianVariety.cotangentSpaceMap (AbelianScheme.toAbelianVarietyHom f)) α)
        (map g (AbelianVariety.cotangentSpaceMap (AbelianScheme.toAbelianVarietyHom f)) β) =
      (n.natAbs : ℂ) ^ (2 * g) * A.faltingsForm g α β := by
  rw [hf.faltingsForm_map, hn, AbelianVariety.deg_mulBy_of_dim_eq _ hg, Nat.cast_pow]

/-- In relative dimension zero the unit of the zeroth exterior power has norm one. -/
example (hA : A.relativeDimension (IsLocalRing.closedPoint ℂ) = 0) :
    A.faltingsForm 0 (ιMulti ℂ 0 Fin.elim0) (ιMulti ℂ 0 Fin.elim0) = 1 := by
  have : Subsingleton A.toAbelianVariety.TangentSpace :=
    Module.finrank_zero_iff.1 (A.finrank_tangentSpace_toAbelianVariety.trans hA)
  rw [AbelianScheme.faltingsForm_self_eq_normSq_mul_abs_det_fromRows_re_im (Basis.empty _)
    (Basis.empty _)]
  simp

end TauCeti.Examples.AbelianScheme
