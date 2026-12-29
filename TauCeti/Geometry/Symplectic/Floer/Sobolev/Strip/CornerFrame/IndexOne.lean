/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Holomorphic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.MovingBoundary
public import TauCeti.RingTheory.Polynomial.SymmetricPower

/-!
# Strips in the symmetric power with an index-one frame are regular

Let `w` be a map from a neighbourhood of the strip `0 ≤ Im z ≤ 1` to `Sym ℂ m`, holomorphic in the
elementary symmetric coordinates. The linearization of the Cauchy–Riemann equation at `w` is
`∂s + i ∂t` on sections with boundary values in given real subspaces `T₀ s` and `T₁ s` of `ℂᵐ`, the
tangent spaces of the boundary conditions. The map `w` has an *index-one frame*
(`TauCeti.StripSobolev.HasIndexOneFrame`) when this operator splits along a holomorphic corner
frame, one member of which is the derivative of `w`, with a rate in `(-π, 0)` at `∞`, while all its
other rates are in `(0, π)`. The operator is then onto, so that `w` is regular, and its kernel is
the line spanned by the derivative of `w`, the tangent of the translations of the strip.

## Main definitions

* `TauCeti.StripSobolev.HasIndexOneFrame`: strips in `Sym ℂ m` with an index-one frame.

## Main results

In the namespace `TauCeti.StripSobolev.HasIndexOneFrame`:

* `surjective_movingCauchyRiemann`: the linearization is onto.
* `exists_ker_movingCauchyRiemann_eq_span`: its kernel is spanned by the derivative of the strip.
* `finrank_ker_movingCauchyRiemann`: its kernel has dimension one.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

/-- A map `w` from a neighbourhood of the strip `0 ≤ Im z ≤ 1` to `Sym ℂ m`, holomorphic in the
elementary symmetric coordinates, **has an index-one frame** for the boundary conditions `T₀` and
`T₁`, when there is a holomorphic corner frame which spans `T₀ s` at `s` and `T₁ s` at `s + i`, one
member of which is the derivative of `w`, with rates in `(0, π)` at `-∞` and in `(-π, 0)` at `∞`,
while the other members have rates in `(0, π)` at both ends. -/
structure HasIndexOneFrame {m : ℕ} (w : ℂ → Sym ℂ m) (T₀ T₁ : ℝ → Submodule ℝ (Fin m → ℂ)) :
    Prop where
  /-- The frame. -/
  exists_frame : ∃ (ε : ℝ) (a : Fin m → ℂ → Fin m → ℂ) (α β : Fin m → ℝ) (j : Fin m),
    IsHolomorphicCornerFrame a α β ε ∧
    DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ m (w z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
    EqOn (a j) (deriv fun z ↦ Sym.coeffEquiv ℂ m (w z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
    (∀ i, α i ∈ Ioo 0 π) ∧ β j ∈ Ioo (-π) 0 ∧ (∀ i ≠ j, β i ∈ Ioo 0 π) ∧
    (∀ s : ℝ, Submodule.span ℝ (range fun i ↦ a i s) = T₀ s) ∧
    ∀ s : ℝ, Submodule.span ℝ (range fun i ↦ a i (s + Complex.I)) = T₁ s

namespace HasIndexOneFrame

section Regularity

variable {m : ℕ} {w : ℂ → Sym ℂ m} {T₀ T₁ : ℝ → Submodule ℝ (Fin m → ℂ)}
  (h : HasIndexOneFrame w T₀ T₁)
include h

/-- **Regularity.** The linearization `∂s + i ∂t` at a strip with an index-one frame is onto. -/
theorem surjective_movingCauchyRiemann :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin m → ℂ))
      T₀ T₁) := by
  obtain ⟨ε, a, α, β, j, ha, -, -, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.surjective_movingCauchyRiemann hα fun i ↦ by
    rcases eq_or_ne i j with rfl | hi
    exacts [.inl hβj, .inr (hβ i hi)]
  rwa [funext h₀, funext h₁] at key

/-- The kernel of the linearization at a strip with an index-one frame is the line spanned by the
derivative of the strip, the tangent of its translations. -/
theorem exists_ker_movingCauchyRiemann_eq_span :
    ∃ x : jetClosure 2 (movingTestSection T₀ T₁),
      (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin m → ℂ)) T₀ T₁).ker =
        ℝ ∙ x ∧
      (fun z ↦ ((x : Lp ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) 2 stripMeasure) z).1)
        =ᵐ[stripMeasure] fun z ↦
          deriv (fun t ↦ Sym.coeffEquiv ℂ m (w t)) (z.1 + z.2 * Complex.I) := by
  obtain ⟨ε, a, α, β, j, ha, -, haj, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.exists_ker_movingCauchyRiemann_eq_span hα hβj hβ
  rw [funext h₀, funext h₁] at key
  obtain ⟨x, hx, hxa⟩ := key
  refine ⟨x, hx, hxa.trans ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact haj (by constructor <;> simp <;> linarith [hz.2.1, hz.2.2, ha.pos])

/-- The kernel of the linearization at a strip with an index-one frame is one-dimensional. Since the
operator is onto, its index is `1`. -/
theorem finrank_ker_movingCauchyRiemann :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin m → ℂ))
      T₀ T₁).ker = 1 := by
  obtain ⟨ε, a, α, β, j, ha, -, -, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.finrank_ker_movingCauchyRiemann hα fun i ↦ by
    rcases eq_or_ne i j with rfl | hi
    exacts [.inl hβj, .inr (hβ i hi)]
  rw [funext h₀, funext h₁] at key
  refine key.trans (Finset.card_eq_one.2 ⟨j, ?_⟩)
  ext i
  rw [Finset.mem_filter_univ, Finset.mem_singleton]
  refine ⟨fun hi ↦ by_contra fun hij ↦ ?_, fun hi ↦ hi ▸ hβj.2⟩
  exact absurd hi (hβ i hij).1.not_gt

end Regularity

end HasIndexOneFrame

end TauCeti.StripSobolev
