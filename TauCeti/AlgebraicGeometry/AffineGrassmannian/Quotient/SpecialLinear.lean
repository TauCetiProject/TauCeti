/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
import Mathlib.Algebra.DualNumber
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
(`TauCeti.CommHopfAlgCat.IsCentralIsogeny.mono_loopGrassmannianMap_of_finrank_ne_zero`). If `n = 0`
in `k`, the failure is visible over the dual numbers: the scalar matrix `1 + ε t⁻¹` has determinant
`1 + n ε t⁻¹ = 1`, so it is a loop of `SLₙ`. It is not a positive loop, but it is central, so its
image in `PGLₙ` is trivial. No failure of this shape is visible over a reduced algebra, which has no
such `ε`.

## Main results

* `TauCeti.SpecialLinear.exists_loopGroupFunctor_map_conjugationMap_app_eq_one`: if `ε ^ 2 = 0` and
  `n ε = 0`, the scalar matrix `1 + ε t⁻¹` is a loop of `SLₙ` with trivial image in `PGLₙ`.
* `TauCeti.SpecialLinear.mono_loopGrassmannianMap_conjugationMap_iff`: the criterion.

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

/-- **A scalar loop with a pole.** If `ε ^ 2 = 0` and `n ε = 0` in `R`, the scalar matrix
`1 + ε t⁻¹` is a loop of `SLₙ` over `R` whose image in `PGLₙ` is trivial. -/
theorem exists_loopGroupFunctor_map_conjugationMap_app_eq_one {k : Type u} [CommRing k]
    {R : Type u} [CommRing R] [Algebra k R] {ε : R} (hε : ε * ε = 0) (hn : n • ε = 0) :
    ∃ g : (loopGroup k (coordinateHopfAlgebra k n)).obj (CommAlgCat.of k R),
      ((CommHopfAlgCat.loopGroupFunctor k).map (conjugationMap n k).op).app (.of k R) g = 1 ∧
        (pointsMulEquiv (R := k) (A := R⸨X⸩) n g : Matrix (Fin n) (Fin n) R⸨X⸩) =
          Matrix.scalar (Fin n) (1 + single (-1) ε) := by
  have hpow : (1 + single (-1) ε : R⸨X⸩) ^ n = 1 := by
    obtain ⟨c, hc⟩ := add_pow_expansion (1 : R⸨X⸩) (single (-1) ε) n
    rw [hc, one_pow, one_pow, mul_one, sq, single_mul_single, hε, single_eq_zero, mul_zero,
      add_zero, ← nsmul_eq_mul, add_eq_left]
    exact (map_nsmul (single.addMonoidHom (-1 : ℤ)) n ε).symm.trans
      ((congrArg _ hn).trans single_eq_zero)
  let s : Matrix.SpecialLinearGroup (Fin n) R⸨X⸩ :=
    ⟨Matrix.scalar (Fin n) (1 + single (-1) ε), by simpa using hpow⟩
  let g := (pointsMulEquiv (R := k) (A := R⸨X⸩) n).symm s
  have hg : pointsMulEquiv (R := k) (A := R⸨X⸩) n g = s := MulEquiv.apply_symm_apply _ s
  refine ⟨g, ?_, congrArg Subtype.val hg⟩
  refine ((CommHopfAlgCat.loopGroupFunctor_map_app_apply k
    (conjugationMap n k).op (.of k R) g).trans
    (BialgHom.mapDomain_apply _ _)).trans <|
      (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff (conjugationMap n k)
        (CommAlgCat.of k R⸨X⸩) g).2 ?_
  rw [mem_quotientPointsSubgroup_kernelHopfIdeal_conjugationMap_iff, hg]
  exact Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨_, by simpa using hpow, rfl⟩

/-- **`Gr_{SLₙ} ⟶ Gr_{PGLₙ}` over a field.** For `n ≥ 1`, the map of loop Grassmannians induced by
`SLₙ → PGLₙ` is a monomorphism exactly when `n` is nonzero in the ground field. -/
theorem mono_loopGrassmannianMap_conjugationMap_iff [NeZero n] {k : Type u} [Field k] :
    Mono (conjugationMap n k).loopGrassmannianMap ↔ (n : k) ≠ 0 := by
  constructor
  · intro h hn
    obtain ⟨g, hg, hgs⟩ := exists_loopGroupFunctor_map_conjugationMap_app_eq_one (k := k) n
      (DualNumber.eps_mul_eps (R := k)) (by rw [← Nat.cast_smul_eq_nsmul k, hn, zero_smul])
    have hpos := mem_range_positiveLoopToLoop_app_iff.1
      ((_root_.CommHopfAlgCat.Hom.mono_loopGrassmannianMap_iff _).1 h _ g (hg ▸ one_mem _))
    have h0 := (congrArg (HahnSeries.coeff · (-1)) ((coe_pointsMulEquiv_apply k n g 0 0).symm.trans
      (congrFun (congrFun hgs 0) 0))).symm.trans (hpos _ (-1) (by decide))
    simpa using congrArg TrivSqZeroExt.snd h0
  · intro hn
    refine (isCentralIsogeny_conjugationMap n k).mono_loopGrassmannianMap_of_finrank_ne_zero ?_
    rw [kernelHopfIdeal_conjugationMap]
    exact (congrArg Nat.cast (finrank_centerCoordinate (k := k) n (NeZero.pos n))).trans_ne hn

end TauCeti.SpecialLinear
