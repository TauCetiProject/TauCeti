/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Symplectic.Transvection
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Simplicity of the symplectic Lie algebra

For a nondegenerate alternating form on a nonzero finite-dimensional space over a field of
characteristic different from two, the Lie algebra of skew-adjoint endomorphisms is simple.
The matrix form gives simplicity of `LieAlgebra.Symplectic.sp` on a nonempty finite index type.

For a chosen form, `hB.isSimple_skewAdjointLieSubalgebra hnd` turns alternation and
nondegeneracy into simplicity. For the standard matrix algebra, the instance
`LieAlgebra.Symplectic.isSimple_sp` supplies this result by typeclass inference.

## References

* J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, Example (Cₙ), pp. 94–95.
* P. Deligne, *La conjecture de Weil. I*, Lemme 5.11, for the rank-one spanning argument.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {B : BilinForm K V}

private abbrev rankOne (hB : B.IsAlt) (u : V) : skewAdjointLieSubalgebra B :=
  ⟨(B.flip u).smulRight u, smulRight_flip_mem_skewAdjointSubmodule hB u⟩

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}

private theorem rankOne_mem_of_pairing_ne_zero [NeZero (2 : K)] (hB : B.IsAlt)
    (I : LieIdeal K (skewAdjointLieSubalgebra B)) {X : skewAdjointLieSubalgebra B}
    (hX : X ∈ I) {u : V} (hu : B (X.val u) u ≠ 0) : rankOne hB u ∈ I := by
  have hm := I.lie_mem (x := rankOne hB u) (I.lie_mem (x := rankOne hB u) hX)
  have heq : ⁅rankOne hB u, ⁅rankOne hB u, X⁆⁆ = (-(2 : K) * B (X.val u) u) • rankOne hB u :=
    by
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket]
      exact (B.flip u).lie_smulRight_lie_smulRight u (hB.self_eq_zero u) X.val
  rw [heq] at hm
  exact (I.toSubmodule.smul_mem_iff (mul_ne_zero (neg_ne_zero.mpr (NeZero.ne _)) hu)).mp hm

/-- Membership of a rank-one operator propagates along every nonzero pairing. -/
private theorem rankOne_mem_of_apply_ne_zero [NeZero (2 : K)] (hB : B.IsAlt)
    (I : LieIdeal K (skewAdjointLieSubalgebra B)) {u v : V} (hu : rankOne hB u ∈ I)
    (huv : B u v ≠ 0) : rankOne hB v ∈ I := by
  apply rankOne_mem_of_pairing_ne_zero hB I hu
  have hvu : B v u ≠ 0 := by rwa [← hB.neg_eq, neg_ne_zero]
  simpa [rankOne, smul_eq_mul] using mul_ne_zero hvu huv

private theorem eq_top_of_rankOne_mem [FiniteDimensional K V] (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (I : LieIdeal K (skewAdjointLieSubalgebra B))
    (hall : ∀ v, rankOne hB v ∈ I) : I = ⊤ := by
  have hspan : B.skewAdjointSubmodule ≤
      I.toSubmodule.map (skewAdjointLieSubalgebra B).toSubmodule.subtype := by
    rw [← span_smulRight_flip_eq_skewAdjointSubmodule hB hnd, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨rankOne hB v, hall v, rfl⟩
  let p := (skewAdjointLieSubalgebra B).toSubmodule
  have htop : (⊤ : Submodule K p).map p.subtype ≤ I.toSubmodule.map p.subtype := by
    calc
      (⊤ : Submodule K p).map p.subtype = p := p.map_subtype_top
      _ = B.skewAdjointSubmodule := skewAdjointLieSubalgebra_toSubmodule B
      _ ≤ _ := hspan
  exact top_unique ((Submodule.map_le_map_iff_of_injective
    p.injective_subtype _ _).mp htop : ⊤ ≤ I.toSubmodule)

private theorem eq_top_of_skewAdjoint_ideal_ne_bot [NeZero (2 : K)] [FiniteDimensional K V]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) (I : LieIdeal K (skewAdjointLieSubalgebra B))
    (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := I.toSubmodule) (fun he ↦ hI (LieSubmodule.toSubmodule_injective he))
  obtain ⟨u, hu⟩ := skewAdjointLieSubalgebra.exists_apply_self_ne_zero X hB hnd
    (IsRegular.of_ne_zero (NeZero.ne (2 : K))).left hX0
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hNu := rankOne_mem_of_pairing_ne_zero hB I hX hu
  apply eq_top_of_rankOne_mem hB hnd I
  intro v
  by_cases hv : v = 0
  · subst v
    have hz : rankOne hB 0 = 0 := Subtype.ext (by simp)
    rw [hz]
    exact I.zero_mem
  obtain ⟨w, huw, hvw⟩ := hnd.1.exists_apply_ne_zero_and_apply_ne_zero hu0 hv
  exact rankOne_mem_of_apply_ne_zero hB I (rankOne_mem_of_apply_ne_zero hB I hNu huw)
    (by rwa [← hB.neg_eq, neg_ne_zero])

/-- A nondegenerate alternating form on a nonzero finite-dimensional vector space over a
field of characteristic different from two has simple skew-adjoint Lie algebra. -/
theorem IsAlt.isSimple_skewAdjointLieSubalgebra [NeZero (2 : K)] [FiniteDimensional K V]
    [Nontrivial V] (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    LieAlgebra.IsSimple K (skewAdjointLieSubalgebra B) where
  eq_bot_or_eq_top I := or_iff_not_imp_left.mpr (eq_top_of_skewAdjoint_ideal_ne_bot hB hnd I)
  non_abelian := hB.not_isLieAbelian_skewAdjointLieSubalgebra hnd.ne_zero

end LinearMap.BilinForm

namespace LieAlgebra.Symplectic

open Matrix

/-- The standard symplectic matrix Lie algebra of any positive rank is simple over fields
whose characteristic is different from two. -/
instance isSimple_sp (l K : Type*) [Fintype l] [DecidableEq l] [Nonempty l] [Field K]
    [NeZero (2 : K)] : LieAlgebra.IsSimple K (sp l K) := by
  let B := (J l K).toBilin'
  have hJ : B.toMatrix (Pi.basisFun K _) = J l K := by
    rw [LinearMap.BilinForm.toMatrix_basisFun]
    exact LinearMap.BilinForm.toMatrix'_toBilin' _
  let e : sp l K ≃ₗ⁅K⁆ skewAdjointLieSubalgebra B :=
    TauCeti.skewAdjointLieEquivOfBasis (Pi.basisFun K _) B hJ
  exact e.isSimple_iff.mpr ((Matrix.isAlt_toBilin'_J l K).isSimple_skewAdjointLieSubalgebra
    (LinearMap.BilinForm.nondegenerate_of_toMatrix_eq_J hJ))

end LieAlgebra.Symplectic
