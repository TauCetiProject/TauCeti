/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph

/-!
# The Morse–Smale conditions under diffeomorphisms

Let `σ : M → M'` be a diffeomorphism between compact boundaryless manifolds, and `X₀`, `X₁`
pseudo-gradients on `M` adapted to `f₀` and `f₁`, which `σ` intertwines with pseudo-gradients
`X₀'` and `X₁'` on `M'` adapted to `f₀'` and `f₁'`: `dσ (Xᵢ y) = Xᵢ' (σ y)`. Then `σ` carries the
unstable and stable manifolds of `X₀` and `X₁` onto those of `X₀'` and `X₁'`
(`TauCeti.IsAdaptedPseudoGradient.preimage_unstableSet_diffeomorph`,
`TauCeti.IsAdaptedPseudoGradient.preimage_stableSet_diffeomorph`), and its differential carries
transverse intersections to transverse intersections
(`HasMFDerivAt.span_mtangentConeAt_image_sup_eq_top`). So the Morse–Smale condition for the pair
`(X₀', X₁')` pulls back to the Morse–Smale condition for `(X₀, X₁)`, and likewise for a single
pseudo-gradient.

The intertwining hypothesis holds for the pullbacks `σ^* X₀'` and `σ^* X₁'`
(`TauCeti.IsAdaptedPseudoGradient.mpullback`, `Diffeomorph.mfderiv_apply_mpullback`), whose
unstable and stable manifolds are therefore the preimages under `σ` of those of `X₀'` and `X₁'`
(`TauCeti.IsAdaptedPseudoGradient.unstableSet_mpullback`,
`TauCeti.IsAdaptedPseudoGradient.stableSet_mpullback`). For instance, the stable manifolds of
the pullback of a Morse–Smale pseudo-gradient `X₁` along the transition diffeomorphism of a
continuation are again those of a Morse–Smale pseudo-gradient, which is what the transversality
condition for continuations compares with the unstable manifolds of the pseudo-gradient at the
other end.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `span_mtangentConeAt_flow_sup_eq_top_iff`: transversality of an unstable and a stable manifold
  holds at a point exactly when it holds at any point of its orbit.
* `IsMorseSmalePair.pullback`: the Morse–Smale condition for a pair pulls back along a
  diffeomorphism intertwining the fields.
* `IsMorseSmale.pullback`: the Morse–Smale condition pulls back along a diffeomorphism
  intertwining the fields.
* `unstableSet_mpullback`, `stableSet_mpullback`: the unstable and stable manifolds of the pullback
  `σ^* X'` are the preimages under `σ` of those of `X'`.
* `isMorseSmalePair_mpullback_iff`: for a diffeomorphism `Φ : M → M'`, the pair `(X₀, Φ^* X₁')`
  is Morse–Smale exactly when the unstable manifolds of `X₀` meet the preimages under `Φ` of the
  stable manifolds of `X₁'` transversally.
* `isMorseSmalePair_mpullback_iff_of_finrank_eq_one`: in dimension one, `(X₀, Φ^* X₁')` is
  Morse–Smale exactly when `Φ` carries no critical point of index `0` of `f₀` to a critical point
  of index `1` of `f₁'`.
* `image_flow_unstableSet_inter_preimage_stableSet`,
  `isMorseSmalePair_mpullback_iff_of_apply_eq_flow`: for `Ψ = Φ_t^{X₁} ∘ Φ ∘ Φ_s^{X₀}`, the
  time-`s` map of `X₀` carries `W^u_{X₀}(p) ∩ Ψ⁻¹ (W^s_{X₁}(q))` onto
  `W^u_{X₀}(p) ∩ Φ⁻¹ (W^s_{X₁}(q))`, and `(X₀, Ψ^* X₁)` is Morse–Smale exactly when
  `(X₀, Φ^* X₁)` is.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ f₁ : M → ℝ} {f₀' f₁' : M' → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₀' X₁' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'}

namespace IsAdaptedPseudoGradient

section Pullback

variable {f' : M' → ℝ} {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x}
  (hX' : IsAdaptedPseudoGradient f' X') (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M')

/-- The unstable manifolds of the pullback `σ^* X'` are the preimages under `σ` of those of `X'`:
`W^u_{σ^* X'}(p) = σ⁻¹ (W^u_{X'}(σ p))`. -/
@[simp]
theorem unstableSet_mpullback (p : M) :
    (hX'.mpullback σ).flow.unstableSet p = σ ⁻¹' hX'.flow.unstableSet (σ p) :=
  (preimage_unstableSet_diffeomorph (hX'.mpullback σ) hX'
    (σ.mfderiv_apply_mpullback (by simp) X') p).symm

/-- The stable manifolds of the pullback `σ^* X'` are the preimages under `σ` of those of `X'`:
`W^s_{σ^* X'}(q) = σ⁻¹ (W^s_{X'}(σ q))`. -/
@[simp]
theorem stableSet_mpullback (q : M) :
    (hX'.mpullback σ).flow.stableSet q = σ ⁻¹' hX'.flow.stableSet (σ q) :=
  (preimage_stableSet_diffeomorph (hX'.mpullback σ) hX'
    (σ.mfderiv_apply_mpullback (by simp) X') q).symm

end Pullback

/-- **Transversality along a trajectory.** The unstable manifold of `a` and the stable manifold of
`b` are transverse at a point `y` exactly when they are transverse at any point of the orbit of
`y`. -/
theorem span_mtangentConeAt_flow_sup_eq_top_iff {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) (t : ℝ) (a b y : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) (hX.flow t y)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) (hX.flow t y)) = ⊤ ↔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤ := by
  have h := (hX.flowDiffeomorph t).span_mtangentConeAt_preimage_sup_eq_top_iff (by simp)
    (hX.flow.unstableSet a) (hX.flow.stableSet b) y
  rw [preimage_flowDiffeomorph_unstableSet, preimage_flowDiffeomorph_stableSet,
    flowDiffeomorph_apply] at h
  exact h.symm

/-- **The Morse–Smale condition for a pair pulls back along a diffeomorphism.** If `σ` intertwines
`X₀` with `X₀'` and `X₁` with `X₁'`, and `(X₀', X₁')` is a Morse–Smale pair, then so is
`(X₀, X₁)`: at a point `y` of `W^u_{X₀}(a) ∩ W^s_{X₁}(b)`, the differential of `σ⁻¹` at `σ y`
carries the transverse intersection `W^u_{X₀'}(σ a) ∩ W^s_{X₁'}(σ b)` there onto
`W^u_{X₀}(a) ∩ W^s_{X₁}(b)`. -/
theorem IsMorseSmalePair.pullback {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₀' : IsAdaptedPseudoGradient f₀' X₀'}
    {hX₁' : IsAdaptedPseudoGradient f₁' X₁'} (h : IsMorseSmalePair hX₀' hX₁')
    (hσ₀ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X₀ y) = X₀' (σ y))
    (hσ₁ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X₁ y) = X₁' (σ y)) :
    IsMorseSmalePair hX₀ hX₁ := by
  refine isMorseSmalePair_iff.2 fun a b y hy ↦ ?_
  rw [← preimage_unstableSet_diffeomorph hX₀ hX₀' hσ₀,
    ← preimage_stableSet_diffeomorph hX₁ hX₁' hσ₁] at hy ⊢
  exact (σ.span_mtangentConeAt_preimage_sup_eq_top_iff (by simp) _ _ y).2
    (h.span_mtangentConeAt_sup_eq_top hy)

/-- **The Morse–Smale condition pulls back along a diffeomorphism.** If `σ` intertwines `X` with
`X'` and `X'` is Morse–Smale, then so is `X`. -/
theorem IsMorseSmale.pullback {f : M → ℝ} {f' : M' → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
    {hX' : IsAdaptedPseudoGradient f' X'} (h : hX'.IsMorseSmale)
    (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X' (σ y)) : hX.IsMorseSmale :=
  (isMorseSmalePair_self_iff hX).1 <|
    ((isMorseSmalePair_self_iff hX').2 h).pullback hσX hσX

/-- **The Morse–Smale condition for a pair pulled back at one end.** For a diffeomorphism
`Φ : M → M'` and a pseudo-gradient `X₁'` on `M'`, the pair `(X₀, Φ^* X₁')` is Morse–Smale exactly
when, for all points `a` of `M` and `b` of `M'`, the unstable manifold `W^u_{X₀}(a)` meets the
preimage `Φ⁻¹ (W^s_{X₁'}(b))` transversally: the stable manifolds of `Φ^* X₁'` are these
preimages. -/
theorem isMorseSmalePair_mpullback_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    (hX₁' : IsAdaptedPseudoGradient f₁' X₁') (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M') :
    IsMorseSmalePair hX₀ (hX₁'.mpullback Φ) ↔ ∀ ⦃a : M⦄ ⦃b : M'⦄ ⦃y : M⦄,
      y ∈ hX₀.flow.unstableSet a ∩ Φ ⁻¹' hX₁'.flow.stableSet b →
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ ⁻¹' hX₁'.flow.stableSet b) y) = ⊤ := by
  simp_rw [isMorseSmalePair_iff, stableSet_mpullback hX₁' Φ]
  refine ⟨fun h a b y hy ↦ ?_, fun h a b y hy ↦ h hy⟩
  have h' := @h a (Φ.symm b) y
  rw [Φ.apply_symm_apply] at h'
  exact h' hy

omit [CompactSpace M'] [T2Space M'] in
/-- **Morse–Smale pairs pulled back at one end, in dimension one.** On manifolds of dimension `1`,
for a diffeomorphism `Φ : M → M'`, the pair `(X₀, Φ^* X₁')` is Morse–Smale exactly when `Φ` carries
no critical point of index `0` of `f₀` to a critical point of index `1` of `f₁'`. This is
`isMorseSmalePair_iff_of_finrank_eq_one` for `Φ^* X₁'`, adapted to `f₁' ∘ Φ`, whose critical points
and Morse indices at `x` are those of `f₁'` at `Φ x`. -/
theorem isMorseSmalePair_mpullback_iff_of_finrank_eq_one (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁' : IsAdaptedPseudoGradient f₁' X₁') (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hE : Module.finrank ℝ E = 1) :
    IsMorseSmalePair hX₀ (hX₁'.mpullback Φ) ↔ ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ x = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f₀ x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₁' (Φ x) = 0 →
        manifoldMorseIndex 𝓘(ℝ, E) f₁' (Φ x) ≠ 1 := by
  rw [isMorseSmalePair_iff_of_finrank_eq_one hf₀ hE]
  refine forall_congr' fun x ↦ forall₂_congr fun _ _ ↦ ?_
  rw [mfderiv_comp_diffeomorph_eq_zero_iff]
  -- At a critical point `x` of `f₁' ∘ Φ`, its Morse index is that of `f₁'` at `Φ x`.
  exact imp_congr_right fun hx ↦ by
    rw [(hX₁'.exists_morseChart (Φ x) hx).choose.manifoldMorseIndex_eq_of_comp rfl]

/-- The time-`s` map of the flow of `X₀` carries `W^u_{X₀}(p) ∩ Ψ⁻¹ (W^s_{X₁}(q))` onto
`W^u_{X₀}(p) ∩ Φ⁻¹ (W^s_{X₁}(q))`, for `Ψ = Φ_t^{X₁} ∘ Φ ∘ Φ_s^{X₀}`: the flow of `X₀` preserves
its unstable manifolds, and the flow of `X₁` its stable manifolds. -/
theorem image_flow_unstableSet_inter_preimage_stableSet (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (Φ : M → M) (s t : ℝ) (p q : M) :
    hX₀.flow s '' (hX₀.flow.unstableSet p ∩
      (hX₁.flow t ∘ Φ ∘ hX₀.flow s) ⁻¹' hX₁.flow.stableSet q) =
      hX₀.flow.unstableSet p ∩ Φ ⁻¹' hX₁.flow.stableSet q := by
  have hinv (z : M) : hX₀.flow s (hX₀.flow (-s) z) = z := by
    rw [← Flow.map_add]
    simp
  ext z
  simp only [mem_image, mem_inter_iff, mem_preimage, Function.comp_apply,
    Flow.apply_mem_stableSet_iff]
  refine ⟨?_, fun hz ↦ ⟨hX₀.flow (-s) z, ?_, hinv z⟩⟩
  · rintro ⟨y, ⟨hyu, hys⟩, rfl⟩
    exact ⟨(Flow.apply_mem_unstableSet_iff _ _).2 hyu, hys⟩
  · rw [hinv z]
    exact ⟨(Flow.apply_mem_unstableSet_iff _ _).2 hz.1, hz.2⟩

/-- **The Morse–Smale condition is invariant under the end flows.** If `Ψ` is the diffeomorphism
`Φ` preceded by the time-`s` map of the flow of `X₀` and followed by the time-`t` map of the flow of
`X₁`, then `(X₀, Ψ^* X₁)` is a Morse–Smale pair exactly when `(X₀, Φ^* X₁)` is. -/
theorem isMorseSmalePair_mpullback_iff_of_apply_eq_flow (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) {Φ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {s t : ℝ}
    (h : ∀ x, Ψ x = hX₁.flow t (Φ (hX₀.flow s x))) :
    IsMorseSmalePair hX₀ (hX₁.mpullback Ψ) ↔ IsMorseSmalePair hX₀ (hX₁.mpullback Φ) := by
  rw [isMorseSmalePair_mpullback_iff hX₁, isMorseSmalePair_mpullback_iff hX₁]
  set σ := hX₀.flowDiffeomorph s
  have hσ (x : M) : σ x = hX₀.flow s x := hX₀.flowDiffeomorph_apply s x
  -- The time map `σ` preserves the unstable manifolds of `X₀`, and `Ψ⁻¹` is `σ⁻¹ ∘ Φ⁻¹` on the
  -- stable manifolds of `X₁`.
  have hS (b : M) : Ψ ⁻¹' hX₁.flow.stableSet b = σ ⁻¹' (Φ ⁻¹' hX₁.flow.stableSet b) := by
    ext y
    rw [mem_preimage, h, Flow.apply_mem_stableSet_iff, mem_preimage, mem_preimage, hσ]
  -- The differential of `σ` carries the tangent spaces at `y` to those at `σ y`.
  have key (a b y : M) :
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ ⁻¹' hX₁.flow.stableSet b) y) = ⊤ ↔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) (σ y)) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ ⁻¹' hX₁.flow.stableSet b) (σ y)) = ⊤ := by
    have h := σ.span_mtangentConeAt_preimage_sup_eq_top_iff (by simp) (hX₀.flow.unstableSet a)
      (Φ ⁻¹' hX₁.flow.stableSet b) y
    rwa [hX₀.preimage_flowDiffeomorph_unstableSet s a, ← hS] at h
  have hmem (a b y : M) : y ∈ hX₀.flow.unstableSet a ∩ Ψ ⁻¹' hX₁.flow.stableSet b ↔
      σ y ∈ hX₀.flow.unstableSet a ∩ Φ ⁻¹' hX₁.flow.stableSet b := by
    rw [← image_flow_unstableSet_inter_preimage_stableSet hX₀ hX₁ Φ s t a b, hσ,
      show ⇑Ψ = hX₁.flow t ∘ Φ ∘ hX₀.flow s from funext h]
    exact ((hX₀.flow.toHomeomorph s).injective.mem_set_image).symm
  refine ⟨fun hΨ a b z hz ↦ ?_, fun hΦ a b y hy ↦ (key a b y).2 (hΦ ((hmem a b y).1 hy))⟩
  have hz' : σ (σ.symm z) = z := σ.apply_symm_apply z
  rw [← hz'] at hz ⊢
  exact (key a b _).1 (hΨ ((hmem a b _).2 hz))

end IsAdaptedPseudoGradient

end TauCeti
