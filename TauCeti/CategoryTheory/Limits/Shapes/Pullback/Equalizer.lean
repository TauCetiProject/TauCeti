/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Equalizers as base changes of relative diagonals

Two maps `u v : X ⟶ Y` that agree after `t : Y ⟶ S` have as equalizer the base change of the
relative diagonal `Y ⟶ Y ×_S Y` along `(u, v) : X ⟶ Y ×_S Y`
(`CategoryTheory.Limits.isPullback_equalizer_diagonal`). This is the relative form of Mathlib's
`CategoryTheory.Limits.isPullback_equalizer_prod`, which uses the absolute diagonal `Y ⟶ Y ⨯ Y`.
It transfers properties of the diagonal of `t`, such as being a closed immersion for a separated
morphism of schemes, to the inclusion of the equalizer. Conversely, if that base change exists,
then so does the equalizer (`CategoryTheory.Limits.hasEqualizer_of_hasPullback_diagonal`); no other
pullbacks or products are needed.

The proof of `CategoryTheory.Limits.isPullback_equalizer_diagonal` is adapted from Mathlib's proof
of `CategoryTheory.Limits.isPullback_equalizer_prod`, with the projections of `Y ×_S Y` in place
of those of `Y ⨯ Y`.

## References

* The Stacks Project, tag 01KM, whose proof identifies the equalizer of two morphisms over `S`
  with this base change of the diagonal.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] {X Y S : C}

/-- The equalizer of `u v : X ⟶ Y` with `u ≫ t = v ≫ t` is the pullback of the diagonal
`Y ⟶ Y ×_S Y` of `t` along the map `(u, v) : X ⟶ Y ×_S Y`. -/
theorem isPullback_equalizer_diagonal {u v : X ⟶ Y} (t : Y ⟶ S) [HasEqualizer u v]
    [HasPullback t t] (h : u ≫ t = v ≫ t) :
    IsPullback (equalizer.ι u v) (equalizer.ι u v ≫ u) (pullback.lift u v h)
      (pullback.diagonal t) := by
  refine ⟨⟨by ext <;> simp [equalizer.condition u v]⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · refine fun s ↦ equalizer.lift s.fst ?_
    have H₁ : s.fst ≫ u = s.snd := by simpa using congr($s.condition ≫ pullback.fst t t)
    have H₂ : s.fst ≫ v = s.snd := by simpa using congr($s.condition ≫ pullback.snd t t)
    exact H₁.trans H₂.symm
  · exact fun s ↦ by simp
  · exact fun s ↦ by simpa using congr($s.condition ≫ pullback.fst t t)
  · exact fun s m hm _ ↦ by ext; simp [*]

/-- Let `u v : X ⟶ Y` agree after `t : Y ⟶ S`. If the base change of the relative diagonal of `t`
along `(u, v) : X ⟶ Y ×_S Y` exists, then `u` and `v` have an equalizer. -/
theorem hasEqualizer_of_hasPullback_diagonal {u v : X ⟶ Y} (t : Y ⟶ S)
    [HasPullback t t] (h : u ≫ t = v ≫ t)
    [HasPullback (pullback.lift u v h) (pullback.diagonal t)] : HasEqualizer u v := by
  let r := pullback.lift u v h
  have hu : pullback.fst r (pullback.diagonal t) ≫ u = pullback.snd r (pullback.diagonal t) := by
    simpa [r] using congr($(pullback.condition (f := r) (g := pullback.diagonal t)) ≫
      pullback.fst t t)
  have hv : pullback.fst r (pullback.diagonal t) ≫ v = pullback.snd r (pullback.diagonal t) := by
    simpa [r] using congr($(pullback.condition (f := r) (g := pullback.diagonal t)) ≫
      pullback.snd t t)
  have hr (s : Fork u v) : s.ι ≫ r = (s.ι ≫ u) ≫ pullback.diagonal t := by
    ext <;> simp [r, s.condition]
  exact ⟨⟨⟨Fork.ofι _ (hu.trans hv.symm), Fork.IsLimit.mk _
    (fun s ↦ pullback.lift s.ι (s.ι ≫ u) (hr s)) (fun s ↦ pullback.lift_fst _ _ _)
    fun s m hm ↦ pullback.hom_ext (by simpa using hm) (by simpa [← hu] using hm =≫ u)⟩⟩⟩

end CategoryTheory.Limits
