/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Pullback along a partial diffeomorphism between its source and target

A partial diffeomorphism `Φ` from `M` to `M'` is a diffeomorphism between its source and its
target, as open subsets of `M` and `M'` (`PartialDiffeomorph.toDiffeomorphSourceTarget`).
Pulling the restriction of a form on `M'` to the target back along it gives, at each point of the
source, the pullback of the form along `Φ` (`TauCeti.mpullback_toDiffeomorphSourceTarget_apply`,
in `TauCeti.Geometry.Manifold.DifferentialForm.Opens`). Hence a partial diffeomorphism pulling one
form back to another on its source restricts to a diffeomorphism of open subsets pulling the
restricted forms back to each other
(`TauCeti.SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff`), the form in which local
normal-form theorems for differential forms state their conclusion.

Likewise, if a partial diffeomorphism pulls `τ` back to `σ` on its source, then a smooth map `f`
into its source pulls `σ` back to the pullback of `τ` along the composition
(`TauCeti.SmoothForm.mpullback_eq_mpullback_of_partialDiffeomorph`).
-/

public section

open TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']

/-- **A partial diffeomorphism pulling `τ` back to `σ` is a diffeomorphism of open subsets doing
so.** The restriction `Φ.toDiffeomorphSourceTarget` of a smooth partial diffeomorphism `Φ` pulls
the restriction of `τ` to the target of `Φ` back to the restriction of `σ` to its source exactly
when `Φ` pulls `τ` back to `σ` at every point of its source. -/
theorem SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff
    (Φ : PartialDiffeomorph I I' M M' ∞) {σ : SmoothForm I M F k} {τ : SmoothForm I' M' F k} :
    SmoothForm.mpullback Φ.toDiffeomorphSourceTarget Φ.toDiffeomorphSourceTarget.contMDiff
        (SmoothForm.mpullback (Subtype.val : (⟨Φ.target, Φ.open_target⟩ : Opens M') → M')
          contMDiff_subtypeVal τ) =
      SmoothForm.mpullback (Subtype.val : (⟨Φ.source, Φ.open_source⟩ : Opens M) → M)
        contMDiff_subtypeVal σ ↔
      ∀ x ∈ Φ.source, TauCeti.mpullback I I' Φ τ.val x = σ.val x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Subtype.ext (funext fun x ↦ ?_)⟩
  · have hx' := congrArg (fun β : SmoothForm I _ F k ↦ β.val ⟨x, hx⟩) h
    simp only [SmoothForm.coe_mpullback, mpullback_toDiffeomorphSourceTarget_apply Φ,
      mpullback_subtype_val_apply] at hx'
    -- The two sides live in the fibres at `⟨x, hx⟩` of the source and at `x` of `M`, which are
    -- both the model fibre.
    exact hx'
  · simp only [SmoothForm.coe_mpullback, mpullback_toDiffeomorphSourceTarget_apply Φ,
      mpullback_subtype_val_apply]
    exact h x x.property

/-- Let a partial diffeomorphism `Φ` pull `τ` back to `σ` on its source, and let `f` be a smooth map
into the source of `Φ`. Then the composition `g` of `f` with `Φ` pulls `τ` back to the pullback of
`σ` along `f`. -/
theorem SmoothForm.mpullback_eq_mpullback_of_partialDiffeomorph {EP HP P : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J ∞ P] {n : ℕ∞ω} (hn : n ≠ 0)
    (Φ : PartialDiffeomorph I I' M M' n) {σ : SmoothForm I M F k} {τ : SmoothForm I' M' F k}
    (hΦ : ∀ x ∈ Φ.source, TauCeti.mpullback I I' Φ τ.val x = σ.val x) {f : P → M} {g : P → M'}
    (hf : ContMDiff J I ∞ f) (hg : ContMDiff J I' ∞ g) (hfΦ : ∀ x, f x ∈ Φ.source)
    (hgf : ∀ x, g x = Φ (f x)) :
    SmoothForm.mpullback g hg τ = SmoothForm.mpullback f hf σ := by
  obtain rfl : g = Φ ∘ f := funext hgf
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    mpullback_comp_at (hf.mdifferentiable (by simp) x) (Φ.mdifferentiableAt hn (hfΦ x))]
  exact mpullback_apply_congr (hΦ _ (hfΦ x))

end TauCeti
