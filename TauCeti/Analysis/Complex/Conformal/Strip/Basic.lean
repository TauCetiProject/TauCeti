/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Order.Filter.Tendsto

/-!
# Maps on the closed strip

The closed strip `ℝ × [0, 1] = {z | 0 ≤ z.im ≤ 1}` is the closure of the open strip
`ℝ × (0, 1) = {z | 0 < z.im < 1}`, so an identity between maps continuous on the closed strip
extends from the open strip to the closed strip.

The real translations `z ↦ z + c` preserve each horizontal line and each horizontal strip, while
the reflection `z ↦ i - z` preserves the open and the closed strip and exchanges both its two
boundary lines and its two ends.

## Main results

* `TauCeti.eqOn_add_closedStrip_of_eqOn_strip`: two maps continuous on the closed strip which
  differ by a real translation on the open strip differ by that translation on the closed strip.
* `TauCeti.tendsto_comap_re_inf_principal`: a self-map of a set `S` acting on real parts by a map
  `g` with `g → l'` along `l` sends the end `comap re l` of `S` to the end `comap re l'`.
* `TauCeti.image_add_ofReal_setOf_im_eq`, `TauCeti.bijOn_add_ofReal_setOf_im_mem`: a real
  translation preserves each horizontal line and each horizontal strip.
* `TauCeti.bijOn_I_sub_strip`, `TauCeti.bijOn_I_sub_closedStrip`: the reflection `z ↦ i - z`
  is a bijection of the open and of the closed strip.
* `TauCeti.image_I_sub_setOf_im_eq`: the reflection `z ↦ i - z` maps the line `z.im = a` onto
  the line `z.im = 1 - a`.
-/

public section

open Complex Filter Set

namespace TauCeti

/-- Two maps `u` and `v`, continuous on the closed strip `0 ≤ z.im ≤ 1`, with `u z = v (z + c)` for
a real `c` on the open strip `0 < z.im < 1`, satisfy `u z = v (z + c)` on the closed strip. -/
theorem eqOn_add_closedStrip_of_eqOn_strip {u v : ℂ → ℂ} {c : ℝ}
    (huc : ContinuousOn u {z | z.im ∈ Icc 0 1}) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (h : EqOn u (fun z => v (z + c)) {z | z.im ∈ Ioo 0 1}) :
    EqOn u (fun z => v (z + c)) {z | z.im ∈ Icc 0 1} := by
  have hclosure : {z : ℂ | z.im ∈ Icc 0 1} ⊆ closure {z : ℂ | z.im ∈ Ioo 0 1} := by
    simp only [← mem_preimage, ofPred_mem_eq]
    rw [closure_preimage_im, closure_Ioo zero_ne_one]
  refine h.of_subset_closure huc ?_ (fun z hz => Ioo_subset_Icc_self hz) hclosure
  exact hvc.comp (continuous_id.add continuous_const).continuousOn fun z hz => by simpa using hz

/-- A map `φ` of `ℂ` sending `S` into itself and acting on real parts by `g`, that is,
`(φ z).re = g z.re`, sends the end `comap re l ⊓ 𝓟 S` of `S` to the end `comap re l' ⊓ 𝓟 S`
whenever `g` tends to `l'` along `l`. -/
theorem tendsto_comap_re_inf_principal {φ : ℂ → ℂ} {g : ℝ → ℝ} (hφ : ∀ z, (φ z).re = g z.re)
    {S : Set ℂ} (hS : MapsTo φ S S) {l l' : Filter ℝ} (hg : Tendsto g l l') :
    Tendsto φ (comap re l ⊓ 𝓟 S) (comap re l' ⊓ 𝓟 S) :=
  Tendsto.inf_principal_of_mapsTo (tendsto_comap_iff.mpr (by
    simpa [Function.comp_def, hφ] using hg.comp (tendsto_comap.mono_left inf_le_left))) hS

/-- A real translation `z ↦ z + c` maps each horizontal line `z.im = a` onto itself. -/
theorem image_add_ofReal_setOf_im_eq (c a : ℝ) :
    (fun z : ℂ => z + c) '' {z | z.im = a} = {z | z.im = a} := by
  ext z
  refine ⟨?_, fun hz => ⟨z - c, by simpa using hz, by simp⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa using hz

/-- A real translation `z ↦ z + c` is a bijection of every horizontal strip `{z | z.im ∈ S}`. -/
theorem bijOn_add_ofReal_setOf_im_mem (c : ℝ) (S : Set ℝ) :
    BijOn (fun z : ℂ => z + c) {z | z.im ∈ S} {z | z.im ∈ S} :=
  ⟨fun z hz => by simpa using hz, (add_left_injective _).injOn,
    fun w hw => ⟨w - c, by simpa using hw, by simp⟩⟩

/-- The reflection `z ↦ i - z` is a bijection of every horizontal strip `{z | z.im ∈ S}` with `S`
symmetric about `1 / 2`. -/
theorem bijOn_I_sub_setOf_im_mem {S : Set ℝ} (hS : ∀ t ∈ S, 1 - t ∈ S) :
    BijOn (fun z : ℂ => I - z) {z | z.im ∈ S} {z | z.im ∈ S} :=
  ⟨fun z hz => by simpa using hS _ hz, (sub_right_injective).injOn,
    fun w hw => ⟨I - w, by simpa using hS _ hw, sub_sub_cancel _ _⟩⟩

/-- The reflection `z ↦ i - z` is a bijection of the open strip `0 < z.im < 1`. -/
theorem bijOn_I_sub_strip :
    BijOn (fun z : ℂ => I - z) {z | z.im ∈ Ioo 0 1} {z | z.im ∈ Ioo 0 1} :=
  bijOn_I_sub_setOf_im_mem fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The reflection `z ↦ i - z` is a bijection of the closed strip `0 ≤ z.im ≤ 1`. -/
theorem bijOn_I_sub_closedStrip :
    BijOn (fun z : ℂ => I - z) {z | z.im ∈ Icc 0 1} {z | z.im ∈ Icc 0 1} :=
  bijOn_I_sub_setOf_im_mem fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The reflection `z ↦ i - z` maps the horizontal line `z.im = a` onto the line `z.im = 1 - a`;
in particular it exchanges the two boundary lines of the strip. -/
theorem image_I_sub_setOf_im_eq (a : ℝ) :
    (fun z : ℂ => I - z) '' {z | z.im = a} = {z | z.im = 1 - a} := by
  ext w
  refine ⟨?_, fun hw => ⟨I - w, by simp_all, sub_sub_cancel _ _⟩⟩
  rintro ⟨z, hz, rfl⟩
  simp_all

end TauCeti
