/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.SemiDirect

/-!
# Semidirect sums over an abelian ideal

Let `K ⋊⁅ψ⁆ L` be the semidirect sum of Lie algebras twisted by `ψ : L →ₗ⁅R⁆ LieDerivation R K K`
(Mathlib's `LieAlgebra.SemiDirectSum`). When `K` is abelian, the kernel of the projection
`K ⋊⁅ψ⁆ L → L` is an abelian, hence solvable, ideal, so it lies in the radical. If moreover some
`x : L` acts nontrivially on `K`, that ideal is not central, so the semidirect sum does not have
central radical: over a field of characteristic zero, it is not reductive. This is the Lie-algebra
reason why groups such as the Euclidean motion groups `ℝⁿ ⋊ O(n)`, `n ≥ 2`, are not reductive.

On an abelian Lie algebra every linear endomorphism is a Lie derivation
(`LieDerivation.ofIsLieAbelian`), which is how such twisting maps `ψ` are built from linear actions.

## Main declarations

* `LieDerivation.ofIsLieAbelian`: a linear endomorphism of an abelian Lie algebra, as a Lie
  derivation.
* `LieAlgebra.SemiDirectSum.isLieAbelian_ker_projr`: for abelian `K`, the kernel of
  `projr : K ⋊⁅ψ⁆ L → L` is abelian.
* `LieAlgebra.SemiDirectSum.ker_projr_le_radical`: that kernel lies in the radical.
* `LieAlgebra.SemiDirectSum.not_hasCentralRadical`: if `ψ x y ≠ 0` for some `x` and `y`, the
  semidirect sum does not have central radical.
-/

public section

namespace LieDerivation

variable {R K : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [IsLieAbelian K]

/-- On an abelian Lie algebra every linear endomorphism is a Lie derivation: both sides of the
Leibniz rule vanish. -/
@[expose]
def ofIsLieAbelian (f : K →ₗ[R] K) : LieDerivation R K K where
  toLinearMap := f
  leibniz' a b := by simp only [trivial_lie_zero, map_zero, sub_self]

/-- The derivation attached to a linear endomorphism of an abelian Lie algebra is that
endomorphism. -/
@[simp]
theorem ofIsLieAbelian_apply (f : K →ₗ[R] K) (x : K) : ofIsLieAbelian f x = f x :=
  rfl

end LieDerivation

namespace LieAlgebra.SemiDirectSum

variable {R K L : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [LieRing L] [LieAlgebra R L]
  (ψ : L →ₗ⁅R⁆ LieDerivation R K K)

/-- An element of the semidirect sum lies in the kernel of the projection to `L` exactly when its
`L`-component vanishes. -/
theorem mem_ker_projr {x : K ⋊⁅ψ⁆ L} : x ∈ (projr ψ).ker ↔ x.right = 0 := by
  rw [LieHom.mem_ker, projr_mk]

variable [IsLieAbelian K]

/-- If `K` is abelian, the kernel of the projection `K ⋊⁅ψ⁆ L → L` is an abelian ideal. -/
instance isLieAbelian_ker_projr : IsLieAbelian (projr ψ).ker where
  trivial x y := by
    obtain ⟨⟨a, r⟩, hx⟩ := x
    obtain ⟨⟨b, s⟩, hy⟩ := y
    rw [mem_ker_projr] at hx hy
    dsimp only at hx hy
    subst hx hy
    apply Subtype.ext
    change (⁅(⟨a, 0⟩ : K ⋊⁅ψ⁆ L), ⟨b, 0⟩⁆ : K ⋊⁅ψ⁆ L) = 0
    rw [lie_eq_mk, zero_eq_mk]
    simp only [trivial_lie_zero, map_zero, LieDerivation.zero_apply, add_zero, sub_zero,
      lie_zero]

/-- If `K` is abelian, the kernel of the projection `K ⋊⁅ψ⁆ L → L` is a solvable ideal, so it lies
in the radical. -/
theorem ker_projr_le_radical : (projr ψ).ker ≤ radical R (K ⋊⁅ψ⁆ L) :=
  le_sSup (show IsSolvable (projr ψ).ker from inferInstance)

/-- **A semidirect sum by a nontrivial action on an abelian Lie algebra does not have central
radical.** If `ψ x y ≠ 0`, the element `(y, 0)` of the abelian ideal `ker projr` does not commute
with `(0, x)`. -/
theorem not_hasCentralRadical {x : L} {y : K} (h : ψ x y ≠ 0) :
    ¬ HasCentralRadical R (K ⋊⁅ψ⁆ L) := by
  intro hc
  have hmem : (⟨y, 0⟩ : K ⋊⁅ψ⁆ L) ∈ center R (K ⋊⁅ψ⁆ L) := by
    rw [← hc.radical_eq_center]
    exact ker_projr_le_radical ψ ((mem_ker_projr ψ).mpr rfl)
  have hlie := (LieModule.mem_maxTrivSubmodule R (K ⋊⁅ψ⁆ L) (K ⋊⁅ψ⁆ L) _).mp hmem ⟨0, x⟩
  rw [lie_eq_mk, zero_eq_mk] at hlie
  apply h
  simpa only [trivial_lie_zero, map_zero, LieDerivation.zero_apply, zero_add, sub_zero] using
    congrArg SemiDirectSum.left hlie

end LieAlgebra.SemiDirectSum
