/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Surjectivity of an adjoint onto a finite-dimensional submodule

If `A` and `B` are adjoint on submodules `S` and `P`, mapping `S` into `P` and back, the
injectivity of `A` on the finite-dimensional source `S` makes the round trip surjective on `S`.
In particular, `B` maps `P` onto `S` even when `P` is infinite-dimensional.
-/

public section

open scoped InnerProductSpace

namespace Submodule

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- An adjoint `B` of a forward map `A` between `S` and `P` maps `P` onto `S` if `S` is
finite-dimensional and `A` is injective on `S`. The adjoint identity is only needed on `S × P`. -/
theorem map_eq_of_adjoint_of_injOn (P : Submodule 𝕜 F) {S : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 S] {A : E →ₗ[𝕜] F} {B : F →ₗ[𝕜] E}
    (h : ∀ x ∈ S, ∀ z ∈ P, ⟪A x, z⟫_𝕜 = ⟪x, B z⟫_𝕜)
    (hA : Set.InjOn A S) (hforward : S.map A ≤ P) (hback : P.map B ≤ S) :
    P.map B = S := by
  have hround : S.map (B ∘ₗ A) ≤ P.map B := by
    rw [Submodule.map_comp]
    exact Submodule.map_mono hforward
  have hinj : Set.InjOn (B ∘ₗ A) S := by
    rw [Set.injOn_iff_map_eq_zero]
    intro x hx hxzero
    have hAx : A x ∈ P := hforward (Submodule.mem_map_of_mem hx)
    have hinner := h x hx (A x) hAx
    rw [LinearMap.comp_apply] at hxzero
    rw [hxzero, inner_zero_right] at hinner
    exact hA hx S.zero_mem ((inner_self_eq_zero.mp hinner).trans A.map_zero.symm)
  have hsurj := (LinearMap.injOn_iff_surjOn
    (Submodule.map_le_iff_le_comap.mp (hround.trans hback))).mp hinj
  exact le_antisymm hback ((Submodule.surjOn_iff_le_map.mp hsurj).trans hround)

end Submodule
