/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.LinearCombination

/-!
# Sections of the convex hull of two parallel sets

Embed sets `s` and `t` at two distinct heights `a` and `b` in `E × 𝕜`.
The section of their convex join at height `(1 - r) * a + r * b` is the
Minkowski interpolation `(1 - r) • s + r • t`, for `0 ≤ r ≤ 1`.
If the sets are nonempty and convex, the same formula computes the section
of their convex hull. In particular, placing the sets at heights zero and
one realizes Minkowski interpolation as horizontal sections of one convex set.

This construction is used in the proof of Ehrhard's inequality: convexity
after Gaussian symmetrisation of the interpolating body gives concavity
of the Gaussian quantiles of its sections.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. **53**
  (1983), 281–301, proof of Théorème 3.2.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable {𝕜 E : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- Sections of the convex join of two sets at distinct heights are their Minkowski
interpolations. No convexity or nonemptiness of either set is required. -/
theorem preimage_mk_convexJoin_prod_singleton {a b r : 𝕜} (hab : a ≠ b)
    (hr : r ∈ Icc (0 : 𝕜) 1) (s t : Set E) :
    (fun x ↦ (x, (1 - r) * a + r * b)) ⁻¹'
      convexJoin 𝕜 (s ×ˢ {a}) (t ×ˢ {b}) = (1 - r) • s + r • t := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨y, c⟩, ⟨hy, hc⟩, ⟨z, d⟩, ⟨hz, hd⟩, hseg⟩ := mem_convexJoin.mp hx
    simp only [mem_singleton_iff] at hc hd
    subst c d
    rw [segment_eq_image] at hseg
    obtain ⟨u, _, heq⟩ := hseg
    have hheight : (1 - u) * a + u * b = (1 - r) * a + r * b :=
      congrArg Prod.snd heq
    have hur : u = r := by
      apply (mul_left_injective₀ (sub_ne_zero.mpr hab))
      linear_combination -hheight
    subst u
    exact mem_add.mpr ⟨_, mem_smul_set.mpr ⟨y, hy, rfl⟩,
      _, mem_smul_set.mpr ⟨z, hz, rfl⟩, congrArg Prod.fst heq⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    apply mem_convexJoin.mpr
    refine ⟨(y, a), ⟨hy, rfl⟩, (z, b), ⟨hz, rfl⟩, ?_⟩
    rw [segment_eq_image]
    exact ⟨r, hr, by ext <;> simp⟩

end TauCeti

namespace Convex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {s t : Set E}

/-- The horizontal sections of the convex hull of two nonempty convex sets at distinct
heights are their Minkowski interpolations, including both endpoint sections. -/
theorem preimage_mk_convexHull_prod_singleton_union (hs : Convex 𝕜 s) (ht : Convex 𝕜 t)
    (hs₀ : s.Nonempty) (ht₀ : t.Nonempty) {a b r : 𝕜} (hab : a ≠ b)
    (hr : r ∈ Icc (0 : 𝕜) 1) :
    (fun x ↦ (x, (1 - r) * a + r * b)) ⁻¹'
      convexHull 𝕜 (s ×ˢ {a} ∪ t ×ˢ {b}) = (1 - r) • s + r • t := by
  rw [(hs.prod (convex_singleton a)).convexHull_union (ht.prod (convex_singleton b))
    (hs₀.prod (singleton_nonempty a)) (ht₀.prod (singleton_nonempty b))]
  exact TauCeti.preimage_mk_convexJoin_prod_singleton hab hr s t

end Convex
