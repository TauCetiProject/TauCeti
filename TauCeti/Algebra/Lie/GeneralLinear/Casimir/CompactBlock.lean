/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary
public import TauCeti.Algebra.Lie.GeneralLinear.CompactBlock

import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# The action of the compact block on a cyclic span

The compact block `TauCeti.glCompactBlock ε` acts on the compact cyclic span `glBlockSpan ρ ε x` by
restriction. In a representation satisfying the signed adjoint identity on the pairs with
`ε a = ε b`, orthogonal projection onto the span intertwines the two actions.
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

/-- The compact action on the cyclic span, obtained by restricting the given representation. -/
def glCompactBlockSpanAction (ρ : Matrix n n R →ₗ⁅R⁆ Module.End R M)
    (ε : n → Bool) (x : M) : glCompactBlock (R := R) ε →ₗ⁅R⁆ Module.End R (glBlockSpan ρ ε x) where
  toFun A := (ρ (A : Matrix n n R)).restrict fun _ ↦ map_mem_of_mem_glCompactBlock_of_compact_stable
    (fun _ _ hab _ hv ↦ map_single_mem_glBlockSpan ρ hab hv) A.property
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

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool} {x : H}

/-- In a signature-adjoint representation, projection to the cyclic span intertwines the compact
action. -/
theorem orthogonalProjectionOnto_glBlockSpan_intertwines
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (A : glCompactBlock (R := 𝕜) ε) (y : H) :
    (glBlockSpan ρ ε x).orthogonalProjectionOnto (ρ (A : Matrix n n 𝕜) y) =
      glCompactBlockSpanAction ρ ε x A ((glBlockSpan ρ ε x).orthogonalProjectionOnto y) := by
  let S := glBlockSpan ρ ε x
  let T := ρ (A : Matrix n n 𝕜)
  have hS : S.IsReducing T := by
    refine (S.isReducing_iff T).mpr ⟨(Module.End.mem_invtSubmodule T).mpr fun _ ↦ ?_,
      (Module.End.mem_invtSubmodule T).mpr fun _ ↦ ?_⟩
    · exact map_mem_of_mem_glCompactBlock_of_compact_stable
        (fun _ _ hab _ hv ↦ map_single_mem_glBlockSpan ρ hab hv) A.property
    · exact map_mem_of_mem_glCompactBlock_of_compact_stable (fun a b hab v hv ↦
        map_single_mem_orthogonal_of_stable hρ hab.symm
          (fun _ hu ↦ map_single_mem_glBlockSpan ρ hab.symm hu) hv) A.property
  have h := (S.isReducing_iff_commute_starProjection T).mp hS
  apply Subtype.ext
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, S, T,
    coe_orthogonalProjectionOnto_apply, coe_glCompactBlockSpanAction_apply] using congr($(h.eq) y)

end TauCeti
