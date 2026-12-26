/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Relative dimension at a finite stage

Let `S = lim Dᵢ` be a cofiltered limit of schemes with affine transition maps and let
`p : X ⟶ D_{i₀}` be quasi-compact and locally of finite presentation over a quasi-compact member.
If the base change of `p` to `S` is smooth of relative dimension `n`, then so is its base change
to some `Dⱼ` (`CategoryTheory.Limits.IsLimit.exists_smoothOfRelativeDimension_pullback_snd`).

Smoothness alone already passes to a finite stage
(`CategoryTheory.Limits.IsLimit.exists_smooth_pullback_snd`, Stacks 0C0C), so the point is the
relative dimension. The points of the source near which a smooth morphism `f` is smooth of
relative dimension `n` form an open and closed subset
(`AlgebraicGeometry.Scheme.Hom.isClopen_setOf_smoothOfRelativeDimension_ι_comp`). For the smooth
model of `p` at a stage, the complement is therefore a quasi-compact open, and its preimage in the
base change to `S` is empty, since near each of its points the base change would have two
different relative dimensions. A quasi-compact open with empty preimage in the limit has empty
preimage at a later stage
(`CategoryTheory.Limits.IsLimit.exists_pullbackFst_preimage_eq_pullbackFst_preimage`, Stacks 01Z4),
where the model is then smooth of relative dimension `n` everywhere.

The base need not be reduced or Noetherian, and the relative dimension is that of standard smooth
charts, so the statement is scheme-theoretic, not a condition on geometric fibres.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_smoothOfRelativeDimension_pullback_snd`: **smoothness of
  relative dimension `n` at a finite stage**.

## References

* The Stacks Project, [Tag 0C0C](https://stacks.math.columbia.edu/tag/0C0C) and
  [Tag 01Z4](https://stacks.math.columbia.edu/tag/01Z4).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace CategoryTheory.Limits.IsLimit

-- If the base change of a smooth morphism `f` along `b` is smooth of relative dimension `n`, then
-- `f` is smooth of relative dimension `n` near the image of every point of the base change: near
-- such a point, the base change also has the relative dimension of `f` near its image.
private theorem exists_smoothOfRelativeDimension_ι_comp_of_pullback {X Y T : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] (b : T ⟶ Y) {n : ℕ} [SmoothOfRelativeDimension n (pullback.snd f b)]
    (z : (pullback f b : Scheme.{u})) :
    ∃ V : X.Opens, pullback.fst f b z ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨W, k, hzW, hW⟩ :=
    f.exists_smoothOfRelativeDimension_ι_comp_of_smooth (pullback.fst f b z)
  have := MorphismProperty.of_isPullback (f.isPullback_pullback_fst_preimage W b) hW
  have : SmoothOfRelativeDimension n ((⊤ : Scheme.Opens _).ι ≫ pullback.snd f b) :=
    IsZariskiLocalAtSource.comp ‹_› _
  have := SmoothOfRelativeDimension.smooth k ((pullback.fst f b ⁻¹ᵁ W).ι ≫ pullback.snd f b)
  have := SmoothOfRelativeDimension.smooth n ((⊤ : Scheme.Opens _).ι ≫ pullback.snd f b)
  obtain rfl := (pullback.snd f b).relativeDimension_eq_of_mem (n₁ := k) (n₂ := n)
    (U := pullback.fst f b ⁻¹ᵁ W) hzW (Opens.mem_top z)
  exact ⟨W, hzW, hW⟩

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)] {c : Cone D}

/-- **Smoothness of relative dimension `n` at a finite stage.** Let `S = lim Dᵢ` be a cofiltered
limit of schemes with affine transition maps, and let `p : X ⟶ D_{i₀}` be quasi-compact and locally
of finite presentation over a quasi-compact member. If the base change of `p` to `S` is smooth of
relative dimension `n`, then so is its base change to some `Dⱼ`. -/
theorem exists_smoothOfRelativeDimension_pullback_snd (hc : IsLimit c) {i₀ : I}
    [CompactSpace (D.obj i₀)] {X : Scheme.{u}} (p : X ⟶ D.obj i₀) [QuasiCompact p]
    [LocallyOfFinitePresentation p] {n : ℕ}
    [SmoothOfRelativeDimension n (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), SmoothOfRelativeDimension n (pullback.snd p (D.map a)) := by
  have : Smooth (pullback.snd p (c.π.app i₀)) := SmoothOfRelativeDimension.smooth n _
  -- A smooth model `f` of `p` at a stage `j`, with quasi-compact source.
  obtain ⟨j, a, hj⟩ := hc.exists_smooth_pullback_snd p
  let f := pullback.snd p (D.map a)
  have : Smooth f := hj
  have : CompactSpace (D.obj j) := QuasiCompact.compactSpace_of_compactSpace (D.map a)
  have : CompactSpace (pullback p (D.map a) : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace f
  -- The points near which `f` is not smooth of relative dimension `n` form a quasi-compact open.
  have hL := f.isClopen_setOf_smoothOfRelativeDimension_ι_comp n
  let L : Scheme.Opens (pullback p (D.map a)) := ⟨_, hL.isClosed.isOpen_compl⟩
  have hLc : IsCompact (L : Set (pullback p (D.map a) : Scheme.{u})) :=
    hL.isOpen.isClosed_compl.isCompact
  -- Over the limit, the base change of `f` is the base change of `p`.
  have hS : SmoothOfRelativeDimension n (pullback.snd f (c.π.app j)) := by
    have : SmoothOfRelativeDimension n (pullback.snd p (c.π.app j ≫ D.map a)) := by
      rwa [c.w a]
    rw [← pullbackLeftPullbackSndIso_hom_snd p (D.map a) (c.π.app j)]
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).mpr this
  -- So the preimage of `L` over the limit is empty.
  have hT : pullback.fst f (c.π.app j) ⁻¹ᵁ L = ⊥ := by
    refine eq_bot_iff.mpr fun z hz ↦ ?_
    have hz' : ¬∃ V : Scheme.Opens (pullback p (D.map a)),
        pullback.fst f (c.π.app j) z ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
      simpa [L] using hz
    exact hz' (exists_smoothOfRelativeDimension_ι_comp_of_pullback f _ z)
  -- The open `L` is quasi-compact, so its preimage is already empty at a later stage `k`.
  obtain ⟨k, t, hk⟩ := hc.exists_pullbackFst_preimage_eq_pullbackFst_preimage f hLc
    (V := ⊥) (by simp) (by rw [hT, Scheme.Hom.preimage_bot])
  rw [Scheme.Hom.preimage_bot] at hk
  -- There every point lies over an open of the model on which it has relative dimension `n`.
  have hn : SmoothOfRelativeDimension n (pullback.snd f (D.map t)) := by
    refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦ ?_
    obtain ⟨V, hxV, hV⟩ : ∃ V : Scheme.Opens (pullback p (D.map a)),
        pullback.fst f (D.map t) x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
      by_contra h
      have : x ∈ pullback.fst f (D.map t) ⁻¹ᵁ L := by simpa [L] using h
      simp [hk] at this
    exact ⟨_, hxV,
      MorphismProperty.of_isPullback (f.isPullback_pullback_fst_preimage V (D.map t)) hV⟩
  refine ⟨k, t ≫ a, ?_⟩
  rw [D.map_comp]
  exact MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ hn

end CategoryTheory.Limits.IsLimit
