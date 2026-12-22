/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint.FiniteDimensional

/-!
# Surjectivity of reverse chains of arrows

A weighted reverse chain of adjoint arrows maps a terminal submodule onto the finite-dimensional
base of an arrow triangle if the forward chain maps the base into that terminal submodule and the
reverse chain maps back into the base.

This is the linear-algebra step for `New.Data.gridLevelForms_eq_map_transposedChain` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/FirstPath.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/FirstPath.lean
-/

public section

open scoped InnerProductSpace
open TauCeti.ArrowTriangle

namespace TauCeti.IsArrowTriangle

variable {𝕜 I V : Type*} [RCLike 𝕜]
  {F : ℕ → ℕ → Type*} [∀ i n, NormedAddCommGroup (F i n)]
  [∀ i n, InnerProductSpace 𝕜 (F i n)] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {m : ℕ} {w : I → ℕ → ℝ} {a : I → ∀ i n, F i n →ₗ[𝕜] F i (n + 1)}
  {d : I → ∀ i n, F i (n + 1) →ₗ[𝕜] F (i + 1) n} {j : ∀ i, V →ₗᵢ[𝕜] F i 0}

/-- In an arrow triangle with a finite-dimensional base, the reverse chain of adjoint arrows
maps a terminal submodule onto the base if the forward chain maps the base into the terminal
submodule and the reverse chain maps back into the base. The terminal submodule need not be
finite-dimensional: the forward image alone supplies preimages. -/
theorem map_weightedReverseChain_eq_range [FiniteDimensional 𝕜 V]
    (htri : IsArrowTriangle m w a d j) {b : I → ∀ i n, F i (n + 1) →ₗ[𝕜] F i n}
    {t : I} {i n : ℕ} (hin : i + n ≤ m) (P : Submodule 𝕜 (F i n))
    (h : ∀ k < n, ∀ (x : F i k) (z : F i (k + 1)), ⟪a t i k x, z⟫_𝕜 = ⟪x, b t i k z⟫_𝕜)
    (hforward : LinearMap.range (weightedChain w a t i n ∘ₗ (j i).toLinearMap) ≤ P)
    (hback : P ≤ (LinearMap.range (j i).toLinearMap).comap (weightedReverseChain w b t i n)) :
    P.map (weightedReverseChain w b t i n) = LinearMap.range (j i).toLinearMap := by
  refine P.map_eq_of_adjoint_of_injOn
    (fun x _ z _ ↦ inner_weightedChain_eq_inner_weightedReverseChain h x z) ?_ ?_
    (Submodule.map_le_iff_le_comap.mpr hback)
  · rw [Set.injOn_iff_map_eq_zero]
    rintro _ ⟨x, rfl⟩ hx
    rw [htri.eq_zero_of_weightedChain_eq_zero n i hin x hx, map_zero]
  · simpa only [LinearMap.range_comp] using hforward

end TauCeti.IsArrowTriangle
