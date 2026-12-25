/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Isogeny
import TauCeti.Algebra.Ring.SquareZero

/-!
# Loops of `SLₙ` with trivial image in `PGLₙ`

The kernel of the conjugation homomorphism `SLₙ → PGLₙ` consists of the scalar matrices of
determinant one, so a loop of `SLₙ` has trivial image in the loop group of `PGLₙ` exactly when it is
a scalar matrix. Such a loop need not be positive over a nonreduced ring: if `ε ^ 2 = 0` and
`n ε = 0`, the scalar matrix `1 + ε t⁻¹` has determinant `1 + n ε t⁻¹ = 1`.

## Main results

* `TauCeti.SpecialLinear.exists_loopGroupFunctor_map_conjugationMap_app_eq_one`: if `ε ^ 2 = 0` and
  `n ε = 0`, the scalar matrix `1 + ε t⁻¹` is a loop of `SLₙ` with trivial image in `PGLₙ`.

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

universe u w

variable (n : ℕ)

/-- **A scalar loop with a pole.** If `ε ^ 2 = 0` and `n ε = 0` in `R`, the scalar matrix
`1 + ε t⁻¹` is a loop of `SLₙ` over `R` whose image in `PGLₙ` is trivial. -/
theorem exists_loopGroupFunctor_map_conjugationMap_app_eq_one {k : Type u} [CommRing k]
    {R : Type w} [CommRing R] [Algebra k R] {ε : R} (hε : ε * ε = 0) (hn : n • ε = 0) :
    ∃ g : (loopGroup k (coordinateHopfAlgebra k n)).obj (CommAlgCat.of k R),
      ((CommHopfAlgCat.loopGroupFunctor k).map (conjugationMap n k).op).app (.of k R) g = 1 ∧
        (pointsMulEquiv (R := k) (A := R⸨X⸩) n g : Matrix (Fin n) (Fin n) R⸨X⸩) =
          Matrix.scalar (Fin n) (1 + single (-1) ε) := by
  have hsmul : n • (single (-1) ε : R⸨X⸩) = 0 :=
    (map_nsmul (single.addMonoidHom (-1 : ℤ)) n ε).symm.trans (by simp [hn])
  have hpow : (1 + single (-1) ε : R⸨X⸩) ^ n = 1 := by
    rw [one_add_pow_of_sq_eq_zero (by simp [sq, single_mul_single, hε]), hsmul, add_zero]
  let s : Matrix.SpecialLinearGroup (Fin n) R⸨X⸩ :=
    ⟨Matrix.scalar (Fin n) (1 + single (-1) ε), by simpa using hpow⟩
  let g := (pointsMulEquiv (R := k) (A := R⸨X⸩) n).symm s
  have hg : pointsMulEquiv (R := k) (A := R⸨X⸩) n g = s := MulEquiv.apply_symm_apply _ s
  refine ⟨g, ?_, congrArg Subtype.val hg⟩
  refine (_root_.CommHopfAlgCat.Hom.loopGroupFunctor_map_app_eq_one_iff_mem_quotientPointsSubgroup
    (conjugationMap n k) (.of k R) g).2 ?_
  rw [mem_quotientPointsSubgroup_kernelHopfIdeal_conjugationMap_iff, hg]
  exact Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨_, by simpa using hpow, rfl⟩

end TauCeti.SpecialLinear
