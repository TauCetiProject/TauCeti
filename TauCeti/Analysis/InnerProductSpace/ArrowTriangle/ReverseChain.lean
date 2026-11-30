/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Reverse chains of arrows

The reverse arrows *in one row* are distinct from the descents *between rows* of an arrow
triangle. If each reverse arrow is adjoint to the corresponding forward arrow, their weighted
composites are adjoint. On a finite-dimensional space of base vectors on which the forward
chain is injective, the reverse chain recovers every base vector from the forward image as
soon as the round trip preserves the base space.

This is the linear-algebra step for `New.Data.gridLevelForms_eq_map_transposedChain` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/FirstPath.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/FirstPath.lean
-/

public section

open scoped InnerProductSpace

namespace TauCeti.ArrowTriangle

variable {𝕜 I : Type*} [RCLike 𝕜] {F : ℕ → ℕ → Type*}

section ReverseChain

variable [∀ i n, AddCommMonoid (F i n)] [∀ i n, Module 𝕜 (F i n)]
  (w : I → ℕ → ℝ) (b : I → ∀ i n, F i (n + 1) →ₗ[𝕜] F i n)

/-- Return along the first `n` arrows of row `i`, from `F i n` to `F i 0`, with the same real
weight on each edge as in the forward chain. -/
def weightedReverseChain (t : I) (i : ℕ) : ∀ n, F i n →ₗ[𝕜] F i 0
  | 0 => LinearMap.id
  | n + 1 => weightedReverseChain t i n ∘ₗ ((w t n : 𝕜) • b t i n)

/-- The reverse chain of length zero is the identity. -/
@[simp]
theorem weightedReverseChain_zero (t : I) (i : ℕ) :
    weightedReverseChain w b t i 0 = LinearMap.id := (rfl)

/-- A reverse chain of length `n + 1` starts with the last weighted reverse arrow. -/
@[simp]
theorem weightedReverseChain_succ_apply (t : I) (i n : ℕ) (z : F i (n + 1)) :
    weightedReverseChain w b t i (n + 1) z =
      weightedReverseChain w b t i n ((w t n : 𝕜) • b t i n z) := (rfl)

end ReverseChain

/-- If each used reverse arrow is adjoint to the corresponding forward arrow, then the two
weighted chains are adjoint. Neither completeness nor nonzero weights are needed. -/
theorem inner_weightedChain_eq_inner_weightedReverseChain
    [∀ i n, NormedAddCommGroup (F i n)] [∀ i n, InnerProductSpace 𝕜 (F i n)]
    {w : I → ℕ → ℝ} {a : I → ∀ i n, F i n →ₗ[𝕜] F i (n + 1)}
    {b : I → ∀ i n, F i (n + 1) →ₗ[𝕜] F i n} {t : I} {i n : ℕ}
    (h : ∀ k < n, ∀ (x : F i k) (z : F i (k + 1)), ⟪a t i k x, z⟫_𝕜 = ⟪x, b t i k z⟫_𝕜)
    (x : F i 0) (z : F i n) :
    ⟪weightedChain w a t i n x, z⟫_𝕜 = ⟪x, weightedReverseChain w b t i n z⟫_𝕜 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weightedChain_succ_apply, weightedReverseChain_succ_apply,
      ← ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)), inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, h n (Nat.lt_succ_self n)]

end TauCeti.ArrowTriangle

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
  let A := weightedChain w a t i n ∘ₗ (j i).toLinearMap
  let B := weightedReverseChain w b t i n
  -- The round trip descends to an endomorphism of `V`, with trivial kernel by adjointness.
  let C := (B ∘ₗ A).codRestrictOfInjective (j i).toLinearMap (j i).injective
    (fun x ↦ hback (hforward (LinearMap.mem_range_self A x)))
  have hC : Function.Injective C := by
    refine (LinearMap.ker_eq_bot.mp ?_)
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    rw [LinearMap.mem_ker] at hx
    have hz : B (A x) = 0 := by
      simpa only [C, LinearMap.codRestrictOfInjective_comp_apply, LinearMap.comp_apply, map_zero]
        using congrArg (j i).toLinearMap hx
    have ha : ⟪A x, A x⟫_𝕜 = ⟪j i x, B (A x)⟫_𝕜 :=
      inner_weightedChain_eq_inner_weightedReverseChain (w := w) h (j i x) (A x)
    rw [hz, inner_zero_right] at ha
    exact htri.eq_zero_of_weightedChain_eq_zero n i hin x (inner_self_eq_zero.mp ha)
  have hcomp : (j i).toLinearMap ∘ₗ C = B ∘ₗ A :=
    LinearMap.codRestrictOfInjective_comp _ _ _ _
  have hrange : LinearMap.range (B ∘ₗ A) = LinearMap.range (j i).toLinearMap := by
    rw [← hcomp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hC), Submodule.map_top]
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr hback) ?_
  rw [← hrange, LinearMap.range_comp]
  exact Submodule.map_mono hforward

end TauCeti.IsArrowTriangle
