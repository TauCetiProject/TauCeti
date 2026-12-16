/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary

import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# The compact block and its cyclic-span action

Equal-sign matrices form a Lie subalgebra whose action intertwines projection onto
the compact cyclic span in a signature-adjoint representation.
-/

public section

namespace TauCeti

open Finset Matrix Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n]

section Algebraic

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M} {ε : n → Bool} {x : M}

/-- The Lie algebra of matrices supported on the equal-sign blocks. -/
def glCompactBlock (ε : n → Bool) : LieSubalgebra R (Matrix n n R) where
  carrier := {A | ∀ i j, ε i ≠ ε j → A i j = 0}
  add_mem' hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' := by simp
  smul_mem' c _ hA i j hij := by simp [hA i j hij]
  lie_mem' {A B} hA hB := by
    intro i j hij
    -- The associative-ring Lie bracket on matrices is the commutator.
    change (A * B - B * A) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hzero (U V : Matrix n n R)
        (hU : ∀ a b, ε a ≠ ε b → U a b = 0)
        (hV : ∀ a b, ε a ≠ ε b → V a b = 0) :
        (∑ k, U i k * V k j) = 0 := by
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hik : ε i = ε k
      · have hkj : ε k ≠ ε j := fun h ↦ hij (hik.trans h)
        rw [hV k j hkj, mul_zero]
      · rw [hU i k hik, zero_mul]
    rw [hzero A B hA hB, hzero B A hB hA, sub_self]

/-- A matrix belongs to the compact block precisely when its opposite-sign entries vanish. -/
@[simp]
theorem mem_glCompactBlock_iff {A : Matrix n n R} :
    A ∈ glCompactBlock (R := R) ε ↔ ∀ i j, ε i ≠ ε j → A i j = 0 :=
  Iff.rfl

/-- A compact-block matrix vanishes on every opposite-sign pair. -/
theorem glCompactBlock_apply_eq_zero (A : glCompactBlock (R := R) ε) {a b : n} (hab : ε a ≠ ε b) :
    (A : Matrix n n R) a b = 0 :=
  (mem_glCompactBlock_iff.mp A.property) a b hab

/-- A compact matrix unit, considered as an element of the compact-block Lie algebra. -/
def glCompactBlockSingle (ε : n → Bool) (a b : n) (hab : ε a = ε b) :
    glCompactBlock (R := R) ε :=
  ⟨single a b 1, mem_glCompactBlock_iff.mpr (by
    intro i j hij
    by_cases hi : i = a
    · subst i
      by_cases hj : j = b
      · subst j
        exact (hij hab).elim
      · simp [Ne.symm hj]
    · simp [Ne.symm hi])⟩

/-- A compact matrix unit has the ordinary matrix unit as its underlying matrix. -/
@[simp]
theorem coe_glCompactBlockSingle (a b : n) (hab : ε a = ε b) :
    (glCompactBlockSingle (R := R) ε a b hab : Matrix n n R) = single a b 1 := by
  unfold glCompactBlockSingle
  rfl

private theorem compactBlock_mapsTo {S : Submodule R M}
    (hS : ∀ a b, ε a = ε b → ∀ y ∈ S, ρ (single a b 1) y ∈ S)
    (A : glCompactBlock (R := R) ε) (y : M) (hy : y ∈ S) : ρ (A : Matrix n n R) y ∈ S := by
  have hA : ∀ i j, ε i ≠ ε j → (A : Matrix n n R) i j = 0 := A.property
  rw [matrix_eq_sum_single (A : Matrix n n R)]
  simp only [map_sum, LinearMap.sum_apply]
  refine S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ ?_
  by_cases hij : ε i = ε j
  · rw [← mul_one ((A : Matrix n n R) i j), ← smul_eq_mul, ← Matrix.smul_single,
      map_smul, LinearMap.smul_apply]
    exact S.smul_mem _ (hS i j hij y hy)
  · rw [hA i j hij, Matrix.single_zero, map_zero, LinearMap.zero_apply]
    exact S.zero_mem

/-- The compact action on the cyclic span, obtained by restricting the given representation. -/
def glCompactBlockSpanAction (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M)
    (ε : n → Bool) (x : M) : glCompactBlock (R := R) ε →ₗ⁅R⁆ Module.End R (glBlockSpan ρ ε x) where
  toFun A := (ρ (A : Matrix n n R)).restrict (fun y hy ↦
    compactBlock_mapsTo (fun _ _ hab _ hv ↦ map_single_mem_glBlockSpan ρ hab hv) A y hy)
  map_add' A B := LinearMap.ext fun y ↦ Subtype.ext (by
    -- Coercing the compact-block sum gives the matrix sum; restriction only bundles the output.
    change ρ ((A : Matrix n n R) + (B : Matrix n n R)) y = _
    rw [map_add, LinearMap.add_apply]
    rfl)
  map_smul' c A := LinearMap.ext fun y ↦ Subtype.ext (by
    -- Scalar multiplication on both subtypes is inherited, so compare the ambient values.
    change ρ (c • (A : Matrix n n R)) y = _
    rw [map_smul, LinearMap.smul_apply]
    rfl)
  map_lie' {A B} := LinearMap.ext fun y ↦ Subtype.ext (by
    -- The compact-block bracket coerces to the matrix bracket; restriction preserves evaluation.
    change ρ ⁅(A : Matrix n n R), (B : Matrix n n R)⁆ y = _
    rw [LieHom.map_lie]
    rfl)

/-- The restricted compact action agrees with the ambient action on the cyclic span. -/
@[simp]
theorem coe_glCompactBlockSpanAction_apply
    (A : glCompactBlock (R := R) ε) (y : glBlockSpan ρ ε x) :
    (glCompactBlockSpanAction ρ ε x A y : M) = ρ (A : Matrix n n R) y := by
  unfold glCompactBlockSpanAction
  rfl

end Algebraic

variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {x : H}

/-- Projection to the cyclic span intertwines the compact action. -/
theorem orthogonalProjectionOnto_glBlockSpan_intertwines
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (A : glCompactBlock (R := ℂ) ε) (y : H) :
    (glBlockSpan ρ ε x).orthogonalProjectionOnto (ρ (A : Matrix n n ℂ) y) =
      glCompactBlockSpanAction ρ ε x A ((glBlockSpan ρ ε x).orthogonalProjectionOnto y) := by
  let S := glBlockSpan ρ ε x
  let T := ρ (A : Matrix n n ℂ)
  have hS : S.IsReducing T := by
    refine (S.isReducing_iff T).mpr ⟨(Module.End.mem_invtSubmodule T).mpr ?_,
      (Module.End.mem_invtSubmodule T).mpr ?_⟩
    · exact compactBlock_mapsTo (fun _ _ hab _ hv ↦ map_single_mem_glBlockSpan ρ hab hv) A
    · exact compactBlock_mapsTo (fun a b hab v hv ↦
        map_single_mem_orthogonal_of_compact_stable hρ hab
          (fun _ hu ↦ map_single_mem_glBlockSpan ρ hab.symm hu) hv) A
  have h := (S.isReducing_iff_commute_starProjection T).mp hS
  apply Subtype.ext
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, S, T,
    coe_orthogonalProjectionOnto_apply, coe_glCompactBlockSpanAction_apply] using congr($(h.eq) y)

end TauCeti
