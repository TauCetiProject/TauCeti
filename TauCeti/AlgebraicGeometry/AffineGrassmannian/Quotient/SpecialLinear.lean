/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.SpecialLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.FiniteFlat
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Isogeny

/-!
# The map of loop Grassmannians induced by `SLₙ → PGLₙ`

The conjugation homomorphism `SLₙ → PGLₙ` is a central isogeny with kernel `μₙ`, the scalar
matrices of determinant one. Over a field `k` and for `n ≥ 1`, the induced map of loop
Grassmannians `Gr_{SLₙ} ⟶ Gr_{PGLₙ}` is a monomorphism of fpqc sheaves on all commutative
`k`-algebras if and only if `n ≠ 0` in `k`.

If `n ≠ 0` in `k`, this is the general statement for central isogenies of prime-to-`p` degree
(`TauCeti.CommHopfAlgCat.IsCentralIsogeny.mono_loopGrassmannianMap_of_natCast_finrank_ne_zero`). If
`n = 0` in `k`, the failure is visible over the dual numbers: the scalar matrix `1 + ε t⁻¹` has
determinant `1 + n ε t⁻¹ = 1`, so it is a loop of `SLₙ`. It is not a positive loop, but it is
central, so its image in `PGLₙ` is trivial
(`TauCeti.SpecialLinear.exists_loopGroupFunctor_map_conjugationMap_app_eq_one`). No failure of this
shape is visible over a reduced algebra, which has no such `ε`. The same argument over the dual
numbers of `k / n` shows that `n` is invertible in `k` whenever the induced map is a monomorphism
over a commutative ring `k`.

## Main results

* `TauCeti.SpecialLinear.mono_loopGrassmannianMap_conjugationMap_iff`: the criterion over a field.
* `TauCeti.SpecialLinear.isUnit_natCast_of_mono_loopGrassmannianMap_conjugationMap`: the necessary
  condition over a commutative ring.

## References

* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
  (2008), 118–198, §6.a.
-/

public section

open CategoryTheory HahnSeries WithConv TauCeti.HopfAlgebra
open scoped LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.SpecialLinear

universe u

variable (n : ℕ)

/-- If `Gr_{SLₙ} ⟶ Gr_{PGLₙ}` is a monomorphism over a commutative ring `k` and `n ≥ 1`, then `n` is
invertible in `k`. -/
theorem isUnit_natCast_of_mono_loopGrassmannianMap_conjugationMap [NeZero n] {k : Type u}
    [CommRing k] (h : Mono (conjugationMap n k).loopGrassmannianMap) : IsUnit (n : k) := by
  -- Over the dual numbers of `S = k / n`, the scalar matrix `1 + ε t⁻¹` is a loop of `SLₙ` with
  -- trivial image, so it is a positive loop.
  let S := k ⧸ Ideal.span {(n : k)}
  have hn : (n : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(n : k)})), Ideal.Quotient.mk_singleton_self]
  obtain ⟨g, hg, hgs⟩ := exists_loopGroupFunctor_map_conjugationMap_app_eq_one (k := k) n
    (DualNumber.eps_mul_eps (R := S)) (by rw [← Nat.cast_smul_eq_nsmul S, hn, zero_smul])
  have hpos := mem_range_positiveLoopToLoop_app_iff.1
    ((_root_.CommHopfAlgCat.Hom.mono_loopGrassmannianMap_iff _).1 h _ g (hg ▸ one_mem _))
  -- Its upper left entry is `1 + ε t⁻¹`, so the coefficient `ε` of `t⁻¹` vanishes, and `S = 0`.
  have h0 : (1 + single (-1) DualNumber.eps : (DualNumber S)⸨X⸩).coeff (-1) = 0 := by
    have hentry : (pointsMulEquiv (R := k) (A := (DualNumber S)⸨X⸩) n g).val 0 0 =
        1 + single (-1) DualNumber.eps := by
      rw [hgs, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    -- `rw` cannot rewrite the entry in terms of `g`, because the group of loops containing `g` is
    -- the group of points in Laurent series only after unfolding.
    rw [← hentry]
    exact (congrArg (HahnSeries.coeff · (-1)) (coe_pointsMulEquiv_apply k n g 0 0)).trans
      (hpos _ (-1) (by decide))
  have h1 : (1 : S) = 0 := by simpa using congrArg TrivSqZeroExt.snd h0
  exact Ideal.span_singleton_eq_top.1
    (Ideal.Quotient.subsingleton_iff.1 (subsingleton_of_zero_eq_one h1.symm))

/-- **`Gr_{SLₙ} ⟶ Gr_{PGLₙ}` over a field.** For `n ≥ 1`, the map of loop Grassmannians induced by
`SLₙ → PGLₙ` is a monomorphism exactly when `n` is nonzero in the ground field. -/
theorem mono_loopGrassmannianMap_conjugationMap_iff [NeZero n] {k : Type u} [Field k] :
    Mono (conjugationMap n k).loopGrassmannianMap ↔ (n : k) ≠ 0 := by
  refine ⟨fun h ↦ (isUnit_natCast_of_mono_loopGrassmannianMap_conjugationMap n h).ne_zero,
    fun hn ↦ ?_⟩
  refine
    (isCentralIsogeny_conjugationMap n k).mono_loopGrassmannianMap_of_natCast_finrank_ne_zero ?_
  rw [kernelHopfIdeal_conjugationMap]
  exact (congrArg Nat.cast (finrank_centerCoordinate (k := k) n (NeZero.pos n))).trans_ne hn

end TauCeti.SpecialLinear
