/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Hom.Basic
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.Order.OrderEmbedding

/-!
# Homeomorphisms of the strip deviating the verticals

A homeomorphism `F` of the strip `ℝ × Y`, where `Y` is a linear order with a least element,
*deviates the verticals to the right* when it preserves the bottom line `y = ⊥` and maps every
vertical to an arc along which the first coordinate increases, while `F⁻¹` maps every vertical to an
arc along which it decreases (`TauCeti.DeviatesRight`). This is the topological twist condition of
A. Fathi's proof of Birkhoff's theorem on invariant regions, for a strip which need not have an
upper boundary line.

## Main definitions

* `TauCeti.stripReflection Y`: the reflection `(x, y) ↦ (-x, y)` of the strip.
* `TauCeti.DeviatesRight F`: `F` deviates the verticals to the right.

## Main results

* `TauCeti.deviatesRight_of_strictMono`: for a homeomorphism commuting with a nonzero deck
  translation `(x, y) ↦ (x + ℓ, y)`, the condition on `F⁻¹` follows from the condition on `F`.
* `TauCeti.deviatesRight_symm_of_strictAnti`: if the first coordinate decreases along the images of
  the verticals under `F`, then `F⁻¹` deviates them to the right.
* `TauCeti.DeviatesRight.symm_conj_stripReflection`: conjugating `F⁻¹` by the reflection gives a
  homeomorphism that deviates the verticals to the right again.
* `TauCeti.DeviatesRight.snd_lt_snd`: where the images of two verticals meet a common vertical, the
  image of the left one passes above the image of the right one.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103-104, 1983, Appendice au Chapitre I (A. Fathi), Théorème de Birkhoff.
-/

public section

open Function Set

namespace TauCeti

section Reflection

variable {Y : Type*} [TopologicalSpace Y]

/-- The reflection `(x, y) ↦ (-x, y)` of the strip `ℝ × Y`. -/
def stripReflection (Y : Type*) [TopologicalSpace Y] : ℝ × Y ≃ₜ ℝ × Y :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl Y)

@[simp]
theorem stripReflection_apply (p : ℝ × Y) : stripReflection Y p = (-p.1, p.2) := (rfl)

@[simp]
theorem stripReflection_symm : (stripReflection Y).symm = stripReflection Y :=
  Homeomorph.ext fun p ↦ by rw [Homeomorph.symm_apply_eq]; simp

/-- The reflection is an involution. -/
theorem preimage_preimage_stripReflection (U : Set (ℝ × Y)) :
    stripReflection Y ⁻¹' (stripReflection Y ⁻¹' U) = U := by
  ext p
  simp

end Reflection

variable {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderBot Y] {F : ℝ × Y ≃ₜ ℝ × Y}

/-- A homeomorphism `F` of the strip `ℝ × Y` **deviates the verticals to the right**: it preserves
the bottom line, the first coordinate increases along the image under `F` of every vertical, and it
decreases along the image of every vertical under `F⁻¹`. -/
structure DeviatesRight (F : ℝ × Y ≃ₜ ℝ × Y) : Prop where
  /-- `F` maps the bottom line into itself. -/
  snd_apply_bot (x : ℝ) : (F (x, ⊥)).2 = ⊥
  /-- `F⁻¹` maps the bottom line into itself. -/
  snd_symm_apply_bot (x : ℝ) : (F.symm (x, ⊥)).2 = ⊥
  /-- `F` maps verticals to arcs going to the right. -/
  strictMono_fst_apply (x : ℝ) : StrictMono fun y ↦ (F (x, y)).1
  /-- `F⁻¹` maps verticals to arcs going to the left. -/
  strictAnti_fst_symm_apply (x : ℝ) : StrictAnti fun y ↦ (F.symm (x, y)).1

/-- If `F` deviates the verticals to the right, so does the conjugate of `F⁻¹` by the reflection
`(x, y) ↦ (-x, y)`. -/
theorem DeviatesRight.symm_conj_stripReflection (hF : DeviatesRight F) :
    DeviatesRight ((stripReflection Y).trans (F.symm.trans (stripReflection Y))) where
  snd_apply_bot x := by simpa using hF.snd_symm_apply_bot (-x)
  snd_symm_apply_bot x := by simpa using hF.snd_apply_bot (-x)
  strictMono_fst_apply x y y' h := by
    simpa using hF.strictAnti_fst_symm_apply (-x) h
  strictAnti_fst_symm_apply x y y' h := by
    simpa using hF.strictMono_fst_apply (-x) h

/-- **Order of the images of verticals.** If the images of two verticals under `F` meet a common
vertical, the image of the left one passes above. -/
theorem DeviatesRight.snd_lt_snd (hF : DeviatesRight F) {p q : ℝ × Y} (hpq : p.1 < q.1)
    (h : (F p).1 = (F q).1) : (F q).2 < (F p).2 := by
  have h' := (hF.strictAnti_fst_symm_apply (F p).1).lt_iff_gt (a := (F p).2) (b := (F q).2)
  have hq : ((F p).1, (F q).2) = F q := Prod.ext h rfl
  simp only [Prod.mk.eta, hq, F.symm_apply_apply] at h'
  exact h'.1 hpq

variable [OrderTopology Y] {j : Y ↪o ℝ} {ℓ : ℝ}

omit [OrderTopology Y] in
/-- The preimage of a point of the vertical at `x` above the bottom line is on the left of the
preimage of the point of the bottom line. -/
private theorem fst_symm_apply_lt_of_strictMono (hℓ : ℓ ≠ 0)
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hbot : ∀ x, (F (x, ⊥)).2 = ⊥) (hmono : ∀ x, StrictMono fun y ↦ (F (x, y)).1) (x : ℝ) {y : Y}
    (hy : ⊥ < y) : (F.symm (x, y)).1 < (F.symm (x, ⊥)).1 := by
  set u := (F.symm (x, ⊥)).1
  have hu : F (u, ⊥) = (x, ⊥) := by
    rw [← F.apply_symm_apply (x, ⊥)]
    exact congrArg F (Prod.ext rfl (snd_symm_apply_of_mapsTo_line hℓ hd hbot x).symm)
  by_contra hle
  rw [not_lt] at hle
  -- No point of the vertical through `u` is sent to height `y` on or to the left of `x`.
  have key : ∀ (t : ℝ) (s : Y), t ≤ x → F (u, s) ≠ (t, y) := by
    intro t s ht hs
    rcases (bot_le : ⊥ ≤ s).eq_or_lt with rfl | h
    · exact hy.ne (congrArg Prod.snd (hu.symm.trans hs))
    · have := hmono u h
      simp only [hu, hs] at this
      linarith
  obtain ⟨k, hk⟩ := exists_lt_zsmul hℓ ((F.symm (x, y)).1 - u)
  rw [zsmul_eq_mul] at hk
  have hshift := apply_add_int_mul_of_apply_add (symm_apply_add_of_apply_add hd) (-k) x y
  push_cast at hshift
  obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (show x + -k * ℓ ≤ x by linarith)
    (show Continuous fun t : ℝ ↦ (F.symm (t, y)).1 by fun_prop).continuousOn
    (show u ∈ Icc (F.symm (x + -k * ℓ, y)).1 (F.symm (x, y)).1 by
      rw [hshift]
      exact ⟨by simp only; linarith, hle⟩)
  refine key t (F.symm (t, y)).2 ht.2 ?_
  rw [← htu, Prod.mk.eta, F.apply_symm_apply]

/-- For a homeomorphism of the strip commuting with a nonzero deck translation and preserving the
bottom line, it suffices that the first coordinate increases along the image of every vertical: then
it decreases along the images of the verticals under the inverse. -/
theorem deviatesRight_of_strictMono (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hbot : ∀ x, (F (x, ⊥)).2 = ⊥) (hmono : ∀ x, StrictMono fun y ↦ (F (x, y)).1) :
    DeviatesRight F := by
  have hbot' := snd_symm_apply_of_mapsTo_line hℓ hd hbot
  refine ⟨hbot, hbot', hmono, fun x y₁ y₂ hy ↦ ?_⟩
  -- The first coordinate `g` of `F⁻¹` is injective on the vertical at `x`.
  set g : Y → ℝ := fun y ↦ (F.symm (x, y)).1
  have hg : Continuous g := by fun_prop
  have hinj : Injective g := by
    intro z z' h
    have hFx (w : Y) : (F (g w, (F.symm (x, w)).2)).1 = x := by
      simp [g]
    have h2 : (F.symm (x, z)).2 = (F.symm (x, z')).2 :=
      (hmono (g z)).injective ((hFx z).trans (by simpa only [h] using (hFx z').symm))
    simpa using F.symm.injective (Prod.ext h h2)
  have hlt (y : Y) (hy : ⊥ < y) : g y < g ⊥ := fst_symm_apply_lt_of_strictMono hℓ hd hbot hmono x hy
  -- An injective continuous function on `[⊥, y₁]` with a value `g y₂` between its end values
  -- takes it there.
  rcases (bot_le : ⊥ ≤ y₁).eq_or_lt with rfl | hy₁
  · exact hlt y₂ hy
  refine lt_of_not_ge fun hle ↦ ?_
  obtain ⟨z, hz, h⟩ := (j.isPreconnected_of_ordConnected hj
    (ordConnected_Icc (a := ⊥) (b := y₁))).intermediate_value ⟨bot_le, le_rfl⟩ ⟨le_rfl, bot_le⟩
    hg.continuousOn ⟨hle, (hlt y₂ (hy₁.trans hy)).le⟩
  exact (hz.2.trans_lt hy).ne (hinj h)

/-- If the first coordinate decreases along the image of every vertical under `F`, then `F⁻¹`
deviates the verticals to the right. -/
theorem deviatesRight_symm_of_strictAnti (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hd : ∀ p : ℝ × Y, F (p.1 + ℓ, p.2) = ((F p).1 + ℓ, (F p).2))
    (hbot : ∀ x, (F (x, ⊥)).2 = ⊥) (hanti : ∀ x, StrictAnti fun y ↦ (F (x, y)).1) :
    DeviatesRight F.symm := by
  -- The conjugate of `F` by the reflection commutes with the deck translation by `-ℓ`.
  have h : DeviatesRight ((stripReflection Y).trans (F.trans (stripReflection Y))) := by
    refine deviatesRight_of_strictMono hj (neg_ne_zero.2 hℓ) (fun p ↦ ?_) (fun x ↦ ?_)
      fun x y y' hy ↦ ?_
    · have h := hd (-p.1, p.2)
      simp only [Homeomorph.trans_apply, stripReflection_apply, neg_add, neg_neg] at h ⊢
      rw [h]
      exact Prod.ext (neg_add _ _) rfl
    · simpa using hbot (-x)
    · simpa using hanti (-x) hy
  refine ⟨fun x ↦ ?_, hbot, fun x y y' hy ↦ ?_, hanti⟩
  · simpa using h.snd_symm_apply_bot (-x)
  · simpa using h.strictAnti_fst_symm_apply (-x) hy

end TauCeti
