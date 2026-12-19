/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.Defs
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Periodic extension of smooth functions from a strip

A function `Cⁿ` on the closed strip `ℝ × [a, b]` and `1`-periodic in `x` there is the restriction
of a function `Cⁿ` on the plane and `1`-periodic in `x` everywhere
(`TauCeti.exists_contDiff_periodic_eqOn_univ_prod_Icc`). Seeley's extension across the two
boundary lines (`TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_prod_Icc`) is periodic in `x`
over the heights `y ∈ [a, b]`, so it agrees there with its periodization
(`TauCeti.exists_contDiff_eqOn_prod_univ_of_periodic`). The same holds for a family of such
functions depending smoothly on a parameter in a normed space `E`, such as the time of an isotopy
(`TauCeti.exists_contDiff_periodic_eqOn_univ_prod_univ_prod_Icc`).
-/

public section

open Set

namespace TauCeti

/-- **Periodic extension from the strip, with a parameter.** A function on `E × (ℝ × ℝ)` which is
`Cⁿ` on `E × (ℝ × [a, b])` and `1`-periodic in `x` there is the restriction of a function `Cⁿ`
everywhere and `1`-periodic in `x` everywhere. -/
theorem exists_contDiff_periodic_eqOn_univ_prod_univ_prod_Icc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ∞} {f : E × (ℝ × ℝ) → F} {a b : ℝ}
    (hf : ContDiffOn ℝ n f (univ ×ˢ (univ ×ˢ Icc a b)))
    (hper : ∀ e x, ∀ y ∈ Icc a b, f (e, (x + 1, y)) = f (e, (x, y))) :
    ∃ g : E × (ℝ × ℝ) → F, ContDiff ℝ n g ∧ (∀ e x y, g (e, (x + 1, y)) = g (e, (x, y))) ∧
      EqOn g f (univ ×ˢ (univ ×ˢ Icc a b)) := by
  -- Seeley's extension across the boundary hyperplanes, with the height coordinate last.
  have hσ : ContDiff ℝ n fun z : (E × ℝ) × ℝ ↦ (z.1.1, (z.1.2, z.2)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  obtain ⟨g, hg, hgf⟩ := HalfSpaceExtension.exists_contDiff_eqOn_prod_Icc
    (hf.comp hσ.contDiffOn fun z hz ↦ ⟨mem_univ _, mem_univ _, hz.2⟩)
  -- With the coordinate `x` moved last, `g` is periodic in it over the heights `y ∈ [a, b]`.
  have hτ : ContDiff ℝ n fun z : (E × ℝ) × ℝ ↦ ((z.1.1, z.2), z.1.2) :=
    (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  obtain ⟨g', hg', hg'g, hg'per⟩ := exists_contDiff_eqOn_prod_univ_of_periodic (hg.comp hτ)
    (s := univ ×ˢ Icc a b) fun z hz x ↦ by
      simp only [Function.comp_apply]
      rw [hgf ⟨mem_univ _, hz.2⟩, hgf ⟨mem_univ _, hz.2⟩]
      exact hper z.1 x z.2 hz.2
  have hρ : ContDiff ℝ n fun z : E × (ℝ × ℝ) ↦ ((z.1, z.2.2), z.2.1) :=
    (contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst
  refine ⟨fun z ↦ g' ((z.1, z.2.2), z.2.1), hg'.comp hρ, fun e x y ↦ hg'per (e, y) x,
    fun z hz ↦ ?_⟩
  simp only
  rw [hg'g ⟨⟨mem_univ _, hz.2.2⟩, mem_univ _⟩, Function.comp_apply]
  exact hgf ⟨mem_univ _, hz.2.2⟩

/-- **Periodic extension from the strip.** A function `Cⁿ` on the closed strip `ℝ × [a, b]` and
`1`-periodic in `x` there is the restriction of a function `Cⁿ` on the whole plane and `1`-periodic
in `x` everywhere. -/
theorem exists_contDiff_periodic_eqOn_univ_prod_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ∞} {f : ℝ × ℝ → F} {a b : ℝ}
    (hf : ContDiffOn ℝ n f (univ ×ˢ Icc a b))
    (hper : ∀ x, ∀ y ∈ Icc a b, f (x + 1, y) = f (x, y)) :
    ∃ g : ℝ × ℝ → F, ContDiff ℝ n g ∧ (∀ x y, g (x + 1, y) = g (x, y)) ∧
      EqOn g f (univ ×ˢ Icc a b) := by
  -- The case of a function not depending on a parameter in `ℝ`.
  obtain ⟨g, hg, hgper, hgf⟩ := exists_contDiff_periodic_eqOn_univ_prod_univ_prod_Icc
    (E := ℝ) (f := fun z ↦ f z.2) (hf.comp contDiff_snd.contDiffOn fun z hz ↦ hz.2)
    fun _ x y hy ↦ hper x y hy
  exact ⟨fun p ↦ g (0, p), hg.comp (contDiff_const.prodMk contDiff_id), fun x y ↦ hgper 0 x y,
    fun p hp ↦ hgf ⟨mem_univ _, hp⟩⟩

end TauCeti
