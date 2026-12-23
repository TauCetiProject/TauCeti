/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.Conjugate.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.EffectiveDomain.Intrinsic
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.FenchelRockafellar.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic

/-!
# Fenchel–Rockafellar duality under the relative-interior qualification

Let `f : E → EReal` and `g : F → EReal` have convex real epigraphs, let `A : E →L[ℝ] F`, and let
`F` be finite-dimensional. If some `x₀` in the relative interior `intrinsicInterior ℝ` of the
effective domain `{x | f x ≠ ⊤}` has `A x₀` in the relative interior of `{y | g y ≠ ⊤}`, then the
primal value `⨅ x, f x + g (A x)` equals the dual value `⨆ u, -f⋆(-(u ∘ A)) - g⋆(u)`, and the
dual supremum is attained (trivially so when the primal value is `⊥`). Neither function needs to
be continuous anywhere, so `g` may be the indicator of a set with empty interior, such as a point,
which the continuity qualification of `TauCeti.Analysis.Convex.FenchelRockafellar.Basic` excludes.
The space `E` may have infinite dimension, and there is no hypothesis on the value `⊥`.

The dual solution is a subgradient at `0` of the value function `v y = ⨅ x, f x + g (A x + y)`,
which exists because `0` is in the relative interior of the domain of `v`. To see this, use that
relative interior points are those beyond which every segment of the domain can be prolonged: if
`f x` and `g (A x + y)` are finite, then the segment from `(x, A x + y)` to `(x₀, A x₀)` can be
prolonged in the product of the domains of `f` and `g`, and the linear map `(x, z) ↦ z - A x` sends
it to a prolongation of the segment from `y` to `0` in the domain of `v`.

## Main results

* `TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_topDualPairing_flip_sub_of_intrinsicInterior` and
  `TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior`: dual attainment, for
  the evaluation pairing and for the inner product.
* `TauCeti.fenchelRockafellar_topDualPairing_flip_of_intrinsicInterior` and
  `TauCeti.fenchelRockafellar_of_intrinsicInterior`: **Fenchel–Rockafellar duality** under the
  relative-interior qualification, for the evaluation pairing and for the inner product, where
  `u ∘ A` becomes the adjoint `A† u`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Corollary 31.2.1.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., Springer,
  2006, Theorem 3.3.5, p. 52.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions*, Cambridge University Press, 2010,
  Theorem 2.3.4, p. 46.
-/

public section

namespace TauCeti

open Set

section Normed

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → EReal} {g : F → EReal}

/-- Under the relative-interior qualification, `0` is in the relative interior of the domain of the
value function `y ↦ ⨅ x, f x + g (A x + y)`. -/
private lemma zero_mem_intrinsicInterior_setOf_iInf_add_ne_top
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (hbf : ∀ x, f x ≠ ⊥) (hbg : ∀ y, g y ≠ ⊥) (A : E →L[ℝ] F) {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hAx₀ : A x₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    (0 : F) ∈ intrinsicInterior ℝ {y | ⨅ x, (f x + g (A x + y)) ≠ ⊤} := by
  have hmem (y : F) : y ∈ {y | ⨅ x, (f x + g (A x + y)) ≠ ⊤} ↔
      ∃ x, f x ≠ ⊤ ∧ g (A x + y) ≠ ⊤ := by
    simp [iInf_eq_top, EReal.add_eq_top_iff, hbf, hbg, not_or]
  have hconv := convex_setOf_ne_top (f := fun y ↦ ⨅ x, f x + g (A x + y))
    (convex_epigraph_iInf_add_comp_add hf hg hbg (A : E →ₗ[ℝ] F))
  refine (hconv.mem_intrinsicInterior_iff_forall_exists_mem_openSegment
    ⟨0, (hmem 0).2 ⟨x₀, intrinsicInterior_subset hx₀, ?_⟩⟩).2 fun y hy ↦ ?_
  · simpa using intrinsicInterior_subset hAx₀
  obtain ⟨x, hx, hxy⟩ := (hmem y).1 hy
  -- Prolong the segment from `(x, A x + y)` to `(x₀, A x₀)` in the product of the domains, and
  -- apply `(x, z) ↦ z - A x`.
  have hri : (x₀, A x₀) ∈ intrinsicInterior ℝ ({x | f x ≠ ⊤} ×ˢ {y | g y ≠ ⊤}) := by
    rw [intrinsicInterior_prod_eq]
    exact ⟨hx₀, hAx₀⟩
  obtain ⟨⟨x', z'⟩, ⟨hx', hz'⟩, hseg⟩ := exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hri
    (subset_affineSpan ℝ _ (show (x, A x + y) ∈ _ from ⟨hx, hxy⟩))
  refine ⟨z' - A x', (hmem _).2 ⟨x', hx', by simpa using hz'⟩, ?_⟩
  let L : E × F →ᵃ[ℝ] F :=
    (LinearMap.snd ℝ E F - (A : E →ₗ[ℝ] F) ∘ₗ LinearMap.fst ℝ E F).toAffineMap
  have h := mem_image_of_mem L hseg
  rw [image_openSegment] at h
  simpa [L] using h

/-- **Dual attainment under the relative-interior qualification**, for the evaluation pairing. Let
`f : E → EReal` and `g : F → EReal` have convex real epigraphs, with `F` a finite-dimensional real
normed space, and let `A : E →L[ℝ] F`. If some `x₀` in the relative interior of the effective
domain of `f` has `A x₀` in the relative interior of the effective domain of `g`, then the primal
value `⨅ x, f x + g (A x)` equals the dual objective `-f⋆(-(u ∘ A)) - g⋆(u)` at some
`u : StrongDual ℝ F`. -/
theorem exists_iInf_add_eq_neg_fenchelConjugate_topDualPairing_flip_sub_of_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    ∃ u : StrongDual ℝ F, (⨅ x, f x + g (A x)) =
      -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g u := by
  obtain ⟨x₀, hx₀, hAx₀⟩ := hri
  -- If the primal value is `⊥`, every dual value is `⊥` by weak duality.
  rcases eq_or_ne (⨅ x, f x + g (A x)) ⊥ with hp | hp
  · exact ⟨0, le_antisymm (hp.trans_le bot_le)
      (le_iInf (neg_fenchelConjugate_sub_fenchelConjugate_le f g A 0))⟩
  -- Otherwise neither function takes the value `⊥`: for `g` this would force `g (A x₀) = ⊥`.
  have hb (x : E) : f x + g (A x) ≠ ⊥ := fun h ↦ hp (le_bot_iff.1 ((iInf_le _ x).trans h.le))
  have hbf (x : E) : f x ≠ ⊥ := (EReal.add_ne_bot_iff.1 (hb x)).1
  have hbg (y : F) : g y ≠ ⊥ := fun hy ↦
    (EReal.add_ne_bot_iff.1 (hb x₀)).2 (hg.apply_eq_bot_of_mem_intrinsicInterior hy hAx₀)
  obtain ⟨u, hu⟩ := nonempty_subdifferential_topDualPairing_of_mem_intrinsicInterior
    (convex_epigraph_iInf_add_comp_add hf hg hbg (A : E →ₗ[ℝ] F)) (by simpa using hp)
    (zero_mem_intrinsicInterior_setOf_iInf_add_ne_top hf hg hbf hbg A hx₀ hAx₀)
  exact ⟨u, iInf_add_eq_neg_fenchelConjugate_sub_of_mem_subdifferential hu⟩

/-- **Fenchel–Rockafellar duality under the relative-interior qualification**, for the evaluation
pairing. Let `f : E → EReal` and `g : F → EReal` have convex real epigraphs, with `F` a
finite-dimensional real normed space, and let `A : E →L[ℝ] F`. If some `x₀` in the relative
interior of the effective domain of `f` has `A x₀` in the relative interior of the effective domain
of `g`, then `⨅ x, f x + g (A x) = ⨆ u, -f⋆(-(u ∘ A)) - g⋆(u)`, and if this common value is not
`⊥` the supremum is attained. -/
theorem fenchelRockafellar_topDualPairing_flip_of_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    (⨅ x, f x + g (A x)) = (⨆ u : StrongDual ℝ F,
        -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
          fenchelConjugate (topDualPairing ℝ F).flip g u) ∧
      ((⨅ x, f x + g (A x)) ≠ ⊥ → ∃ u : StrongDual ℝ F, (⨅ x, f x + g (A x)) =
        -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
          fenchelConjugate (topDualPairing ℝ F).flip g u) := by
  obtain ⟨u, hu⟩ :=
    exists_iInf_add_eq_neg_fenchelConjugate_topDualPairing_flip_sub_of_intrinsicInterior hf hg A hri
  exact ⟨le_antisymm (hu.trans_le (le_iSup_of_le u le_rfl))
    (iSup_neg_fenchelConjugate_sub_fenchelConjugate_le_iInf f g A), fun _ ↦ ⟨u, hu⟩⟩

end Normed

section InnerProduct

open ContinuousLinearMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → EReal} {g : F → EReal}

/-- The dual objective for the evaluation pairing at `innerSL ℝ u` is the dual objective for the
inner product at `u`. -/
private lemma neg_fenchelConjugate_innerSL_sub (A : E →L[ℝ] F) (u : F) :
    -fenchelConjugate (topDualPairing ℝ E).flip f (-((innerSL ℝ u).comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g (innerSL ℝ u) =
      -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u := by
  rw [innerSL_apply_comp, ← map_neg, fenchelConjugate_topDualPairing_flip_innerSL,
    fenchelConjugate_topDualPairing_flip_innerSL]

/-- **Dual attainment under the relative-interior qualification.** Let `f : E → EReal` and
`g : F → EReal` have convex real epigraphs, with `E` a real Hilbert space and `F` a
finite-dimensional real inner product space, and let `A : E →L[ℝ] F`. If some `x₀` in the relative
interior of the effective domain of `f` has `A x₀` in the relative interior of the effective domain
of `g`, then the primal value `⨅ x, f x + g (A x)` equals the dual objective `-f⋆(-A† u) - g⋆(u)`
at some `u : F`. -/
theorem exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    ∃ u : F, (⨅ x, f x + g (A x)) =
      -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u := by
  obtain ⟨φ, hφ⟩ :=
    exists_iInf_add_eq_neg_fenchelConjugate_topDualPairing_flip_sub_of_intrinsicInterior hf hg A hri
  obtain ⟨u, rfl⟩ : ∃ u, innerSL ℝ u = φ := ⟨(toDual ℝ F).symm φ, by ext; simp⟩
  exact ⟨u, hφ.trans (neg_fenchelConjugate_innerSL_sub A u)⟩

/-- **Fenchel–Rockafellar duality under the relative-interior qualification.** Let
`f : E → EReal` and `g : F → EReal` have convex real epigraphs, with `E` a real Hilbert space and
`F` a finite-dimensional real inner product space, and let `A : E →L[ℝ] F`. If some `x₀` in the
relative interior of the effective domain of `f` has `A x₀` in the relative interior of the
effective domain of `g`, then `⨅ x, f x + g (A x) = ⨆ u, -f⋆(-A† u) - g⋆(u)`, and if this common
value is not `⊥` the supremum is attained. -/
theorem fenchelRockafellar_of_intrinsicInterior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤}) :
    (⨅ x, f x + g (A x)) = (⨆ u : F,
        -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u) ∧
      ((⨅ x, f x + g (A x)) ≠ ⊥ → ∃ u : F, (⨅ x, f x + g (A x)) =
        -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u) := by
  obtain ⟨u, hu⟩ := exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior hf hg A hri
  refine ⟨le_antisymm (hu.trans_le (le_iSup_of_le u le_rfl)) (iSup_le fun w ↦ ?_), fun _ ↦ ⟨u, hu⟩⟩
  rw [← neg_fenchelConjugate_innerSL_sub]
  exact le_iInf (neg_fenchelConjugate_sub_fenchelConjugate_le f g A (innerSL ℝ w))

end InnerProduct

end TauCeti
