/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Holomorphic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.MovingBoundary

/-!
# Strips with an index-one frame are regular

Let `f` be a holomorphic map from a neighbourhood of the strip `0 ≤ Im z ≤ 1` to a
finite-dimensional complex vector space `E`, such as a strip in a symmetric power in elementary
symmetric coordinates.
The linearization of the Cauchy–Riemann equation at `f` is `∂s + i ∂t` on sections with boundary
values in given real subspaces `T₀ s` and `T₁ s` of `E`, the tangent spaces of the boundary
conditions. The map `f` has an *index-one frame* (`TauCeti.StripSobolev.HasIndexOneFrame`) when this
operator splits along a holomorphic corner frame, one member of which is the derivative of `f`, with
a rate in `(-π, 0)` at `∞`, while all its other rates are in `(0, π)`. The operator is then onto, so
that `f` is regular, and its kernel is the line spanned by the derivative of `f`, the tangent of the
translations of the strip.

## Main definitions

* `TauCeti.StripSobolev.HasIndexOneFrame`: strips with an index-one frame.

## Main results

In the namespace `TauCeti.StripSobolev.HasIndexOneFrame`:

* `map`: the image under a complex linear equivalence.
* `surjective_movingCauchyRiemann`: the linearization is onto.
* `exists_ker_movingCauchyRiemann_eq_span`: its kernel is spanned by the derivative of the strip.
* `finrank_ker_movingCauchyRiemann`: its kernel has dimension one.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map `f` from a neighbourhood of the strip `0 ≤ Im z ≤ 1` to a complex vector space `E`
**has an index-one frame** for the boundary conditions `T₀` and `T₁`, when it is holomorphic there
and there is a holomorphic corner frame which spans `T₀ s` at `s` and `T₁ s` at `s + i`, one member
of which is the derivative of `f`, with rates in `(0, π)` at `-∞` and in `(-π, 0)` at `∞`, while the
other members have rates in `(0, π)` at both ends. The number `n` of members of the frame is the
dimension of `E`. -/
structure HasIndexOneFrame (f : ℂ → E) (T₀ T₁ : ℝ → Submodule ℝ E) : Prop where
  /-- The frame. -/
  exists_frame : ∃ (n : ℕ) (ε : ℝ) (a : Fin n → ℂ → E) (α β : Fin n → ℝ) (j : Fin n),
    IsHolomorphicCornerFrame a α β ε ∧
    DifferentiableOn ℂ f (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
    EqOn (a j) (deriv f) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
    (∀ i, α i ∈ Ioo 0 π) ∧ β j ∈ Ioo (-π) 0 ∧ (∀ i ≠ j, β i ∈ Ioo 0 π) ∧
    (∀ s : ℝ, Submodule.span ℝ (range fun i ↦ a i s) = T₀ s) ∧
    ∀ s : ℝ, Submodule.span ℝ (range fun i ↦ a i (s + Complex.I)) = T₁ s

namespace HasIndexOneFrame

/-- An index-one frame is carried by a complex linear equivalence `e` to an index-one frame of
`e ∘ f`, for the images under `e` of the boundary conditions. -/
theorem map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E}
    {T₀ T₁ : ℝ → Submodule ℝ E} (h : HasIndexOneFrame f T₀ T₁) (e : E ≃L[ℂ] F) :
    HasIndexOneFrame (fun z ↦ e (f z)) (fun s ↦ (T₀ s).map ((e : E →ₗ[ℂ] F).restrictScalars ℝ))
      fun s ↦ (T₁ s).map ((e : E →ₗ[ℂ] F).restrictScalars ℝ) := by
  obtain ⟨n, ε, a, α, β, j, ha, hf, haj, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have hspan (g : Fin n → E) : Submodule.span ℝ (range fun i ↦ e (g i)) =
      (Submodule.span ℝ (range g)).map ((e : E →ₗ[ℂ] F).restrictScalars ℝ) := by
    rw [Submodule.map_span, ← range_comp, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, comp_def]
  refine ⟨n, ε, fun i z ↦ e (a i z), α, β, j, ha.map e,
    (e : E →L[ℂ] F).differentiable.comp_differentiableOn hf, fun z hz ↦ ?_, hα, hβj, hβ,
    fun s ↦ by rw [hspan, h₀], fun s ↦ by rw [hspan, h₁]⟩
  have hfz : DifferentiableAt ℂ f z :=
    hf.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)
  refine (congrArg e (haj hz)).trans ?_
  exact ((e : E →L[ℂ] F).hasFDerivAt.comp_hasDerivAt z hfz.hasDerivAt).deriv.symm

section Regularity

variable [FiniteDimensional ℂ E] {f : ℂ → E} {T₀ T₁ : ℝ → Submodule ℝ E}
  (h : HasIndexOneFrame f T₀ T₁)
include h

/-- **Regularity.** The linearization `∂s + i ∂t` at a strip with an index-one frame is onto. -/
theorem surjective_movingCauchyRiemann :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E) T₀ T₁) := by
  obtain ⟨n, ε, a, α, β, j, ha, -, -, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.surjective_movingCauchyRiemann hα fun i ↦ by
    rcases eq_or_ne i j with rfl | hi
    exacts [.inl hβj, .inr (hβ i hi)]
  rwa [funext h₀, funext h₁] at key

/-- The kernel of the linearization at a strip with an index-one frame is the line spanned by the
derivative of the strip, the tangent of its translations. -/
theorem exists_ker_movingCauchyRiemann_eq_span :
    ∃ x : jetClosure 2 (movingTestSection T₀ T₁),
      (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E) T₀ T₁).ker = ℝ ∙ x ∧
      (fun z ↦ ((x : Lp (E × E × E) 2 stripMeasure) z).1)
        =ᵐ[stripMeasure] fun z ↦ deriv f (z.1 + z.2 * Complex.I) := by
  obtain ⟨n, ε, a, α, β, j, ha, -, haj, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.exists_ker_movingCauchyRiemann_eq_span hα hβj hβ
  rw [funext h₀, funext h₁] at key
  obtain ⟨x, hx, hxa⟩ := key
  refine ⟨x, hx, hxa.trans ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact haj (by constructor <;> simp <;> linarith [hz.2.1, hz.2.2, ha.pos])

/-- The kernel of the linearization at a strip with an index-one frame is one-dimensional. Since the
operator is onto, its index is `1`. -/
theorem finrank_ker_movingCauchyRiemann :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E) T₀ T₁).ker = 1 := by
  obtain ⟨n, ε, a, α, β, j, ha, -, -, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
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
