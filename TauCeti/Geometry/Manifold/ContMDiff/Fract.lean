/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Topology.Algebra.Order.Floor
import TauCeti.Geometry.Diffeomorphism.Group

/-!
# Smoothness of periodizations

Let `ψ` be a homeomorphism of `M` which is `C^n` with a `C^n` inverse, and `G : X × ℝ → M` a `C^n`
map with `G (y, t + 1) = ψ (G (y, t))` for `t` slightly below `0`. Then the twisted periodization
`(y, t) ↦ ψ^⌊t⌋ (G (y, fract t))` is `C^n` (`ContMDiff.zpow_floor_comp_fract_snd`): near every
point it is a translate of `G` followed by a power of `ψ`
(`TauCeti.apply_zpow_floor_fract_snd_eventuallyEq`), and these powers are `C^n` as elements of the
group of self-diffeomorphisms. It satisfies the seam relation `u (y, t + 1) = ψ (u (y, t))` for
every `t`, and agrees with `G` on `X × [0, 1)`.

For `ψ = 1` this says that a `C^n` map `G` which is periodic in its second coordinate near `0`,
`G (y, t + 1) = G (y, t)` for `t` slightly below `0`, has a `C^n` periodization
`(y, t) ↦ G (y, fract t)` (`ContMDiff.comp_fract_snd`).
-/

public section

open scoped Manifold ContDiff

variable {E F HX H X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace HX] {J : ModelWithCorners ℝ E HX} [TopologicalSpace X]
  [ChartedSpace HX X] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M]
  [ChartedSpace H M] {n : WithTop ℕ∞} {G : X × ℝ → M} {ε : ℝ}

/-- **Twisted periodizations.** Let `ψ` be a homeomorphism which is `C^n` with a `C^n` inverse,
and `G : X × ℝ → M` a `C^n` map with `G (y, t + 1) = ψ (G (y, t))` for `t` slightly below `0`.
Then the twisted periodization `(y, t) ↦ ψ^⌊t⌋ (G (y, fract t))` is `C^n`: near every point it is
`G` translated in `t` and followed by a power of `ψ`. -/
theorem ContMDiff.zpow_floor_comp_fract_snd {ψ : M ≃ₜ M} (hψ : ContMDiff I I n ψ)
    (hψ' : ContMDiff I I n ψ.symm) (hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n G) (hε : 0 < ε)
    (hper : ∀ y {t : ℝ}, -ε < t → t < 0 → G (y, t + 1) = ψ (G (y, t))) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n fun w : X × ℝ ↦ (ψ ^ ⌊w.2⌋) (G (w.1, Int.fract w.2)) := by
  -- The powers of `ψ` are those of the self-diffeomorphism `f`, whose homeomorphism is `ψ`.
  let f : M ≃ₘ^n⟮I, I⟯ M := ⟨ψ.toEquiv, hψ, hψ'⟩
  have hfψ : f.toHomeomorph = ψ := Homeomorph.ext fun _ ↦ rfl
  have hf (x : M) : f x = ψ x := by rw [← Diffeomorph.coe_toHomeomorph, hfψ]
  have hloc (z : X × ℝ) := TauCeti.apply_zpow_floor_fract_snd_eventuallyEq
    (ψ := Diffeomorph.toPerm f) hε (fun y _ h₁ h₂ ↦ by
      rw [Diffeomorph.toPerm_apply, Diffeomorph.coe_toEquiv, hf]
      exact hper y h₁ h₂) z
  simp_rw [← map_zpow, Diffeomorph.toPerm_apply, Diffeomorph.coe_toEquiv] at hloc
  simp only [← hfψ, ← Diffeomorph.toHomeomorph_zpow, Diffeomorph.coe_toHomeomorph]
  exact fun z ↦ (((f ^ ⌊z.2⌋).contMDiff.comp (hG.comp (contMDiff_fst.prodMk
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)))) z).congr_of_eventuallyEq
    (hloc z)

/-- The periodization `(y, t) ↦ G (y, fract t)` in the second coordinate of a `C^n` map `G` which
is periodic in its second coordinate near `0` is `C^n`. -/
theorem ContMDiff.comp_fract_snd (hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n G) (hε : 0 < ε)
    (hper : ∀ y {t : ℝ}, -ε < t → t < 0 → G (y, t + 1) = G (y, t)) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) I n fun w : X × ℝ ↦ G (w.1, Int.fract w.2) := by
  have h₁ : ⇑(1 : M ≃ₜ M) = id := funext Homeomorph.one_apply
  have h₁' : ⇑(1 : M ≃ₜ M).symm = id :=
    funext fun x ↦ by rw [← Homeomorph.inv_apply, inv_one, Homeomorph.one_apply, id]
  simpa using zpow_floor_comp_fract_snd (ψ := 1) (h₁ ▸ contMDiff_id) (h₁' ▸ contMDiff_id) hG hε
    fun y _ ht₁ ht₂ ↦ (hper y ht₁ ht₂).trans (Homeomorph.one_apply _).symm
