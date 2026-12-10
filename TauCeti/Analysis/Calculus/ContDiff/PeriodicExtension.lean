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
(`TauCeti.exists_contDiff_eqOn_prod_univ_of_periodic`).
-/

public section

open Set

namespace TauCeti

/-- **Periodic extension from the strip.** A function `Cⁿ` on the closed strip `ℝ × [a, b]` and
`1`-periodic in `x` there is the restriction of a function `Cⁿ` on the whole plane and `1`-periodic
in `x` everywhere. -/
theorem exists_contDiff_periodic_eqOn_univ_prod_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ∞} {f : ℝ × ℝ → F} {a b : ℝ}
    (hf : ContDiffOn ℝ n f (univ ×ˢ Icc a b))
    (hper : ∀ x, ∀ y ∈ Icc a b, f (x + 1, y) = f (x, y)) :
    ∃ g : ℝ × ℝ → F, ContDiff ℝ n g ∧ (∀ x y, g (x + 1, y) = g (x, y)) ∧
      EqOn g f (univ ×ˢ Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := HalfSpaceExtension.exists_contDiff_eqOn_prod_Icc hf
  -- With the coordinates exchanged, `g` is periodic in the second one over `y ∈ [a, b]`.
  have hswap : ContDiff ℝ n fun z : ℝ × ℝ ↦ (z.2, z.1) := contDiff_snd.prodMk contDiff_fst
  obtain ⟨g', hg', hg'g, hg'per⟩ := exists_contDiff_eqOn_prod_univ_of_periodic (hg.comp hswap)
    (s := Icc a b) fun y hy x ↦ by
      simp only [Function.comp_apply]
      rw [hgf ⟨mem_univ _, hy⟩, hgf ⟨mem_univ _, hy⟩, hper x y hy]
  refine ⟨fun p ↦ g' (p.2, p.1), hg'.comp hswap, fun x y ↦ hg'per y x, fun p hp ↦ ?_⟩
  simp only
  rw [hg'g ⟨hp.2, mem_univ _⟩, Function.comp_apply]
  exact hgf hp

end TauCeti
