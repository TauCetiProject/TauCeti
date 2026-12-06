/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Smoothness of line maps on manifolds

Two maps `f₁ f₂ : M → V` from a manifold into a normed space and a scalar map `c : M → 𝕜` give the
point `x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)` on the segment from `f₁ x` to `f₂ x`. It is
`C^n` wherever `f₁`, `f₂` and `c` are: at a point within a set, at a point, on a set, and
globally. Composing with a retraction `R : V → M` which is `C^n` near the segments, through
`ContMDiffOn.comp_contMDiff` or `ContMDiffAt.comp`, makes the retracted straight homotopy from
`R ∘ f₁` to `R ∘ f₂` as smooth as its data.

## Main results

* `ContMDiffWithinAt.lineMap`, `ContMDiffAt.lineMap`, `ContMDiffOn.lineMap`, `ContMDiff.lineMap`:
  `C^n` regularity of `x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)`.

## Formal sources

These lemmas are the manifold versions of `ContDiffWithinAt.lineMap` and its siblings in
`Mathlib.Analysis.Calculus.AddTorsor.AffineMap`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {f₁ f₂ : M → V} {c : M → 𝕜} {s : Set M} {x : M} {n : ℕ∞ω}

/-- The point `AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends `C^n`-smoothly on `x` within `s` at
`x` when `f₁`, `f₂` and `c` do. -/
theorem ContMDiffWithinAt.lineMap (h₁ : ContMDiffWithinAt I 𝓘(𝕜, V) n f₁ s x)
    (h₂ : ContMDiffWithinAt I 𝓘(𝕜, V) n f₂ s x) (hc : ContMDiffWithinAt I 𝓘(𝕜) n c s x) :
    ContMDiffWithinAt I 𝓘(𝕜, V) n (fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)) s x :=
  (contDiff_fst.lineMap (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd) :
    ContDiff 𝕜 n fun p : V × V × 𝕜 ↦ AffineMap.lineMap p.1 p.2.1 p.2.2).comp_contMDiffWithinAt
      (h₁.prodMk_space (h₂.prodMk_space hc))

/-- The point `AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends `C^n`-smoothly on `x` at `x` when
`f₁`, `f₂` and `c` do. -/
nonrec theorem ContMDiffAt.lineMap (h₁ : ContMDiffAt I 𝓘(𝕜, V) n f₁ x)
    (h₂ : ContMDiffAt I 𝓘(𝕜, V) n f₂ x) (hc : ContMDiffAt I 𝓘(𝕜) n c x) :
    ContMDiffAt I 𝓘(𝕜, V) n (fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)) x :=
  h₁.lineMap h₂ hc

/-- The point `AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends `C^n`-smoothly on `x` on `s` when
`f₁`, `f₂` and `c` do. -/
theorem ContMDiffOn.lineMap (h₁ : ContMDiffOn I 𝓘(𝕜, V) n f₁ s)
    (h₂ : ContMDiffOn I 𝓘(𝕜, V) n f₂ s) (hc : ContMDiffOn I 𝓘(𝕜) n c s) :
    ContMDiffOn I 𝓘(𝕜, V) n (fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x)) s :=
  fun x hx ↦ (h₁ x hx).lineMap (h₂ x hx) (hc x hx)

/-- The point `AffineMap.lineMap (f₁ x) (f₂ x) (c x)` depends `C^n`-smoothly on `x` when `f₁`,
`f₂` and `c` do. -/
theorem ContMDiff.lineMap (h₁ : ContMDiff I 𝓘(𝕜, V) n f₁) (h₂ : ContMDiff I 𝓘(𝕜, V) n f₂)
    (hc : ContMDiff I 𝓘(𝕜) n c) :
    ContMDiff I 𝓘(𝕜, V) n fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) (c x) :=
  fun x ↦ (h₁ x).lineMap (h₂ x) (hc x)

end
