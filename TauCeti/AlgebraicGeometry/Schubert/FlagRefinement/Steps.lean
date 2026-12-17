/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Grassmannian

/-!
# Lists of nested quotient kernels

The type `Steps` names the nested families in
`TauCeti.AlgebraicGeometry.flagSchemeHomEquiv`. Keeping the kernels in an arbitrary module
lets us also describe the flags of a subquotient before any extension of scalars.
`Refinements` specifies the additional condition at the retained indices of a flag.

Adapted from Richard Eager's `Grassmannians.Refinement.Steps` and
`Grassmannians.Refinement.Family` (the definition of `Refinements`).
-/

public section

open scoped Module.Grassmannian TensorProduct

namespace TauCeti.AlgebraicGeometry.FlagRefinement

universe u v w

/-- A flag of kernels in `M` whose finite projective quotients have ranks `q`. -/
abbrev Steps (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (q : Fin n → ℕ) :=
  {W : ∀ i, G(q i, M; A) // ∀ ⦃i j⦄, i < j → (W i).toSubmodule ≤ (W j).toSubmodule}

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ} in
/-- The kernels are nested even for a weak inequality of indices. -/
theorem Steps.mono {q : Fin n → ℕ} (G : Steps A M q) {i j} (hij : i ≤ j) :
    (G.val i).toSubmodule ≤ (G.val j).toSubmodule := by
  have hm : Monotone fun k ↦ (G.val k).toSubmodule := monotone_iff_forall_lt.mpr G.property
  exact hm hij

/-- Refinements of `F` after extension to `B`. Every retained kernel agrees with its
extension of scalars, including when the index map repeats a step. -/
abbrev Refinements {R : Type v} {A : Type u} {M : Type w} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] {n m : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}
    (F : Steps A (A ⊗[R] M) (q ∘ e)) (B : Type u) [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] :=
  {W : Steps B (B ⊗[R] M) q //
    ∀ i, W.val (e i) = Module.Grassmannian.map (IsScalarTower.toAlgHom R A B) (F.val i)}

end TauCeti.AlgebraicGeometry.FlagRefinement
