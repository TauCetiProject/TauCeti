/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Pulling vector fields back along diffeomorphisms

A diffeomorphism `h : M → N` pulls a vector field `V` on `N` back to the vector field
`h^* V = (dh)⁻¹ ∘ V ∘ h` on `M` (`VectorField.mpullback`). This file records that pullback is
functorial on diffeomorphisms: pulling back along `h` and along `h⁻¹` are inverse operations
(`Diffeomorph.mpullback_symm_mpullback`, `Diffeomorph.mpullback_mpullback_symm`), and pulling back
along a composite is pulling back along each factor in turn (`Diffeomorph.mpullback_trans`). These
are the global forms, for diffeomorphisms, of Mathlib's pointwise chain rules
`VectorField.mpullbackWithin_comp_of_left` and `VectorField.mpullbackWithin_comp_of_right`.
-/

public section

open Manifold VectorField
open scoped ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- Pulling a vector field back along a diffeomorphism and then along its inverse returns the
vector field. -/
@[simp]
theorem mpullback_symm_mpullback (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (V : Π y : N, TangentSpace J y) : mpullback J I h.symm (mpullback I J h V) = V := by
  ext y
  -- `(h⁻¹)^* h^* V = (h ∘ h⁻¹)^* V = V`.
  have hcomp := mpullbackWithin_comp_of_left (I := J) (I' := I) (I'' := J) (V := V)
    (g := h) (f := h.symm) (s := Set.univ) (t := Set.univ) (x₀ := y)
    (h.symm.mdifferentiable hn y).mdifferentiableWithinAt (Set.mapsTo_univ _ _)
    (uniqueMDiffWithinAt_univ J)
    (by rw [mfderivWithin_univ]; exact h.isInvertible_mfderiv hn)
  simp only [mpullbackWithin_univ] at hcomp
  rw [← hcomp, show (h : M → N) ∘ h.symm = id from funext h.apply_symm_apply, mpullback_id]

/-- Pulling a vector field back along the inverse of a diffeomorphism and then along the
diffeomorphism returns the vector field. -/
@[simp]
theorem mpullback_mpullback_symm (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (V : Π x : M, TangentSpace I x) : mpullback I J h (mpullback J I h.symm V) = V := by
  -- `h⁻¹⁻¹` and `h` have the same underlying function.
  simpa only [show (h.symm.symm : M → N) = h from funext fun _ ↦ rfl] using
    h.symm.mpullback_symm_mpullback hn V

/-- Pulling a vector field back along a composite of diffeomorphisms is pulling it back along the
second and then along the first. -/
theorem mpullback_trans {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace P]
    [ChartedSpace H'' P] (h : M ≃ₘ^n⟮I, J⟯ N) (h' : N ≃ₘ^n⟮J, K⟯ P) (hn : n ≠ 0)
    (V : Π z : P, TangentSpace K z) :
    mpullback I K (h.trans h') V = mpullback I J h (mpullback J K h' V) := by
  ext x
  have hcomp := mpullbackWithin_comp_of_left (I := I) (I' := J) (I'' := K) (V := V)
    (g := h') (f := h) (s := Set.univ) (t := Set.univ) (x₀ := x)
    (h.mdifferentiable hn x).mdifferentiableWithinAt (Set.mapsTo_univ _ _)
    (uniqueMDiffWithinAt_univ I)
    (by rw [mfderivWithin_univ]; exact h'.isInvertible_mfderiv hn)
  rw [coe_trans]
  simpa only [mpullbackWithin_univ] using hcomp

end Diffeomorph
