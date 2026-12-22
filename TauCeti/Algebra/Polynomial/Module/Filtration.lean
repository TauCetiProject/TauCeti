/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.Bounded
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# Degree filtration of polynomial modules

`PolynomialModule.degreeLE R N V` is the submodule of `PolynomialModule R V` whose coefficients
vanish above `N`, following `Polynomial.degreeLE`. The coefficient equivalence for
`PolynomialModule` identifies it with the bounded finitely supported sequences, hence with
`Fin (N + 1) → V` (`PolynomialModule.degreeLEEquiv`).

## Main results

* `PolynomialModule.finrank_degreeLE`: over a ring with the strong rank condition and for `V`
  free and finite, `degreeLE R N V` has rank `finrank R V * (N + 1)`.
* `PolynomialModule.degreeLE_eq_bot_of_subsingleton`: `degreeLE R N V = ⊥` when `V` is
  subsingleton.
* `PolynomialModule.shiftLinearMap`: multiplication by `X` as an `R`-linear coefficient shift.
-/

public noncomputable section

namespace PolynomialModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Polynomial-module elements whose coefficients vanish above `N`. -/
def degreeLE (R : Type*) [CommRing R] (N : ℕ) (V : Type*)
    [AddCommGroup V] [Module R V] : Submodule R (PolynomialModule R V) :=
  (Finsupp.boundedSubmodule R N V).comap (PolynomialModule.coeffLinearEquiv R R).toLinearMap

/-- `degreeLE R N V` is canonically its bounded coefficient sequence. -/
def degreeLECoeffEquiv (N : ℕ) :
    degreeLE R N V ≃ₗ[R] Finsupp.boundedSubmodule R N V :=
  (PolynomialModule.coeffLinearEquiv R R).ofSubmodule' (Finsupp.boundedSubmodule R N V)

/-- Coefficient evaluation identifies `degreeLE R N V` with `Fin (N + 1) → V`. -/
def degreeLEEquiv (N : ℕ) :
    degreeLE R N V ≃ₗ[R] (Fin (N + 1) → V) :=
  degreeLECoeffEquiv N ≪≫ₗ Finsupp.boundedLinearEquiv N

/-- Membership in `degreeLE R N V` means that every coefficient above `N` vanishes. -/
theorem mem_degreeLE_iff (N : ℕ) (p : PolynomialModule R V) :
    p ∈ degreeLE R N V ↔ ∀ n, N < n → p.coeff n = 0 := by
  exact Finsupp.mem_boundedSubmodule_iff (R := R) (V := V) N p.coeff

@[simp]
theorem degreeLEEquiv_apply (N : ℕ) (p : degreeLE R N V)
    (i : Fin (N + 1)) : degreeLEEquiv N p i = p.val.coeff i := by
  -- Pass through the explicit coefficient-submodule equivalence before evaluating.
  change Finsupp.boundedLinearEquiv N (degreeLECoeffEquiv N p) i = _
  rw [Finsupp.boundedLinearEquiv_apply]
  rfl

@[simp]
theorem degreeLEEquiv_symm_coeff_of_le (N n : ℕ) (h : n ≤ N)
    (a : Fin (N + 1) → V) :
    ((degreeLEEquiv (R := R) (V := V) N).symm a).val.coeff n =
      a ⟨n, Nat.lt_succ_of_le h⟩ := by
  have hread := congrFun ((degreeLEEquiv (R := R) (V := V) N).apply_symm_apply a)
    ⟨n, Nat.lt_succ_of_le h⟩
  simpa only [degreeLEEquiv_apply] using hread

@[simp]
theorem degreeLEEquiv_symm_coeff_of_lt (N n : ℕ) (h : N < n)
    (a : Fin (N + 1) → V) :
    ((degreeLEEquiv (R := R) (V := V) N).symm a).val.coeff n = 0 := by
  exact (mem_degreeLE_iff N _).1
    ((degreeLEEquiv (R := R) (V := V) N).symm a).property n h

/-- `degreeLE R 0 V` is canonically equivalent to its single coefficient. -/
def degreeLEZeroEquiv : degreeLE R 0 V ≃ₗ[R] V :=
  degreeLEEquiv (R := R) (V := V) 0 ≪≫ₗ
    LinearEquiv.piUnique R (fun _ : Fin 1 ↦ V)

@[simp]
theorem degreeLEZeroEquiv_apply (p : degreeLE R 0 V) :
    degreeLEZeroEquiv p = p.val.coeff 0 := by
  simp [degreeLEZeroEquiv]

noncomputable instance instFiniteDegreeLE (N : ℕ) [Module.Finite R V] :
    Module.Finite R (degreeLE R N V) :=
  Module.Finite.of_surjective (degreeLEEquiv N).symm.toLinearMap
    (degreeLEEquiv N).symm.surjective

/-- `degreeLE R N V` has rank `finrank R V * (N + 1)`. -/
theorem finrank_degreeLE [StrongRankCondition R] [Module.Free R V] [Module.Finite R V]
    (N : ℕ) : Module.finrank R (degreeLE R N V) = Module.finrank R V * (N + 1) := by
  rw [LinearEquiv.finrank_eq (degreeLEEquiv N), Module.finrank_pi_fintype]
  simp [Nat.mul_comm]

/-- `degreeLE R N V` is `⊥` when the coefficient module is subsingleton. -/
theorem degreeLE_eq_bot_of_subsingleton [Subsingleton V] (N : ℕ) :
    degreeLE R N V = ⊥ := by
  ext p
  constructor
  · intro _
    rw [Submodule.mem_bot]
    apply PolynomialModule.coeff_injective
    ext n
    exact Subsingleton.elim _ _
  · rintro rfl
    exact Submodule.zero_mem _

/-- For `d`-component coefficients, `degreeLE R N (Fin d → R)` has rank `d * (N + 1)`. -/
theorem finrank_degreeLE_fin [StrongRankCondition R] (d N : ℕ) :
    Module.finrank R (degreeLE R N (Fin d → R)) = d * (N + 1) := by
  rw [finrank_degreeLE]
  simp

/-- With no coefficient coordinates, `degreeLE R N (Fin 0 → R)` is `⊥`. -/
theorem degreeLE_fin_zero_eq_bot (N : ℕ) : degreeLE R N (Fin 0 → R) = ⊥ :=
  degreeLE_eq_bot_of_subsingleton N

/-- Multiplication by `X` on `PolynomialModule R V`, as the `R`-linear coefficient shift whose
polynomial evaluation defines the `R[X]`-module structure. Its body is exposed so that
`Module.AEval'` of it is the `R[X]`-module `PolynomialModule R V` by definition. -/
@[expose]
def shiftLinearMap (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V] :
    PolynomialModule R V →ₗ[R] PolynomialModule R V :=
  (coeffLinearEquiv R R).symm.toLinearMap.comp
    ((Finsupp.lmapDomain V R Nat.succ).comp (coeffLinearEquiv R R).toLinearMap)

/-- The coefficient shift is multiplication by `X`. -/
theorem shiftLinearMap_apply (q : PolynomialModule R V) :
    shiftLinearMap R V q = (Polynomial.X : Polynomial R) • q := by
  rw [smul_def, Polynomial.aeval_X]
  rfl

end PolynomialModule
