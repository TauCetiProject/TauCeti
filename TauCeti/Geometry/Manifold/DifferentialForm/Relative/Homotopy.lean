/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator.FirstJet

/-!
# Primitives from a homotopy on an open set

Let `W` be an open subset of a manifold `M` and `S : W × [0, 1] → W` a smooth homotopy from
`S (·, 0)` to the identity. For a closed form `Δ` on `M` vanishing at every point of the image of
`S (·, 0)`, the homotopy operator gives a primitive `β = h (S^* Δ)` of the restriction of `Δ` to
`W` (`TauCeti.exists_relative_primitive_of_homotopy`), by the homotopy formula
`d β = S (·, 1)^* Δ - S (·, 0)^* Δ`. Moreover `β` vanishes at every point that `S` fixes at all
times, and so does its first jet, as `Δ` vanishes there
(`TauCeti.hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq`). It is invariant
under every diffeomorphism of `M` preserving `W` and `Δ` and commuting with `S`.

This is the relative Poincaré lemma for an arbitrary homotopy, without a vector bundle structure:
for fibre scaling on a vector bundle, `S (·, 0)` is the retraction onto the zero section, which `S`
fixes at all times. When `S` commutes with a group action, `β` is invariant, with no averaging over
the group.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ}

/-- **The homotopy-operator primitive on an open set.** Let `S` be a smooth homotopy of an open set
`W` of `M`, from `S (·, 0)` to the identity, and let `Δ` be a closed form on `M` vanishing at every
point of the image of `S (·, 0)`. Then `β = h (S^* Δ)` is a smooth primitive of `Δ` on `W`. It
vanishes at every point which `S` fixes at all times, with zero first jet there: its chart
expression has zero derivative at the chart point. It is invariant under every diffeomorphism of
`M` preserving `W` and `Δ` and commuting with `S`. -/
theorem exists_relative_primitive_of_homotopy {W : Opens M} {Δ : SmoothForm I M F (k + 1)}
    (hΔ : Δ.IsClosed) (S : W × Icc (0 : ℝ) 1 → W) (hS : ContMDiff (I.prod (𝓡∂ 1)) I ∞ S)
    (hS1 : ∀ x, S (x, 1) = x) (hS0 : ∀ x, Δ.val (S (x, 0) : M) = 0) :
    ∃ β : SmoothForm I W F k, mextDeriv β.val = mpullback (F := F) I I (Subtype.val : W → M) Δ.val ∧
      (∀ x, (∀ t, S (x, t) = x) → β.val x = 0 ∧ HasFDerivWithinAt (RoughForm.inChartAt β.val x)
        (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) (range I) (extChartAt I x x)) ∧
      ∀ (g : M ≃ₘ⟮I, I⟯ M) (hgW : ∀ x, x ∈ W ↔ g x ∈ W), mpullback (F := F) I I g Δ.val = Δ.val →
        (∀ x t, S (g.subtype hgW x, t) = g.subtype hgW (S (x, t))) →
          mpullback (F := F) (k := k) I I (g.subtype hgW) β.val = β.val := by
  set η := SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal Δ
  have hηv : η.val = mpullback (F := F) I I (Subtype.val : W → M) Δ.val :=
    SmoothForm.coe_mpullback _ _ _
  have hηc : mextDeriv η.val = 0 := (SmoothForm.isClosed_def _).1 (hΔ.mpullback _ _)
  -- `IsSmoothForm.homotopyOperator` at `r = ⊤` is stated for a `C^(⊤ + 1)` manifold.
  have : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) W := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨⟨homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I S η.val),
    (IsSmoothForm.homotopyOperator (r := ⊤)
      (η.isSmoothForm.mpullback hS)).mem_smoothBundleForms⟩, ?_, fun x hx ↦ ?_,
    fun g hgW hgΔ hgS ↦ ?_⟩
  · -- `d β = S (·, 1)^* η - S (·, 0)^* η`, the first term is `η` and the second vanishes.
    rw [mextDeriv_homotopyOperator_mpullback (hS.of_le (by simp))
      (η.isSmoothForm.of_le (by simp)) hηc]
    have h1 : (fun x ↦ S (x, 1)) = id := funext hS1
    have h0 : mpullback (F := F) I I (fun x ↦ S (x, 0)) η.val = 0 := by
      funext x
      refine mpullback_apply_eq_zero ?_
      rw [SmoothForm.coe_mpullback_subtype_val_apply]
      exact hS0 x
    rw [h1, mpullback_id, h0, sub_zero, hηv]
  · -- `η` vanishes at `x = S (x, 0)`, so the first jet of `β` vanishes there too.
    have : IsManifold I 2 W := IsManifold.of_le (n := ∞) (by simp)
    have hη₀ : η.val x = 0 := by
      rw [SmoothForm.coe_mpullback_subtype_val_apply, ← hx 0]
      exact hS0 x
    exact ⟨homotopyOperator_mpullback_apply_eq_zero hx η.val,
      hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq (hS.of_le (by simp)) hx
        (η.isSmoothForm.contDiffWithinAt_inChartAt_self x).continuousWithinAt hη₀⟩
  · -- The homotopy is equivariant and `η` is invariant, so the homotopy operator is invariant.
    refine mpullback_homotopyOperator_mpullback_of_comp_eq (hS.mdifferentiable (by simp))
      ((η.isSmoothForm.mpullback hS).of_le (by simp)) ((g.subtype hgW).mdifferentiable (by simp))
      ((g.subtype hgW).mdifferentiable (by simp)) ?_ hgS
    rw [hηv, mpullback_subtype_mpullback_subtype_val g (by simp) hgW, hgΔ]

end TauCeti
