/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.FenchelRockafellar

import TauCeti.Analysis.Convex.Conjugate.InnerProduct
import TauCeti.Analysis.Convex.EffectiveDomain.Intrinsic
import TauCeti.Analysis.Convex.EpigraphOperations
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.InnerProductSpace.Adjoint.Functional

/-!
# Fenchel–Rockafellar duality under the relative-interior qualification

Let `E` be a real topological vector space, `F` a finite-dimensional real normed space,
`A : E →L[ℝ] F`, and let `f : E → EReal` and `g : F → EReal` have convex real epigraphs. If some
point `x₀` of the relative interior `intrinsicInterior ℝ` of `{x | f x ≠ ⊤}` has `A x₀` in the
relative interior of `{z | g z ≠ ⊤}`, then the primal value `⨅ x, f x + g (A x)` equals the dual
objective `-f⋆(-(u ∘ A)) - g⋆(u)` at some `u : StrongDual ℝ F`, so there is no duality gap and the
dual supremum is attained. On inner product spaces, `E` complete and `F` finite-dimensional, this is
the Fenchel–Rockafellar theorem with the adjoint: `⨅ x, f x + g (A x) = ⨆ u, -f⋆(-(A† u)) - g⋆(u)`,
the supremum being attained.

No continuity of `g` is assumed, and the effective domains may have empty interior. Nor is there a
hypothesis on the value `⊥`: if the primal value is not `⊥`, then `f` never takes the value `⊥`,
and neither does `g`, since a function with convex real epigraph that takes the value `⊥` is `⊥` on
the relative interior of its effective domain, in particular at `A x₀`.

The proof is the one under a continuity qualification
(`TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt`), with a different reason
for the existence of a subgradient of the value function `v y = ⨅ x, f x + g (A x + y)` at `0`.
If the primal value `v 0` is `⊥`, every dual point is a solution by weak duality. Otherwise neither
`f` nor `g` takes the value `⊥`, so the effective domain of `v` is `dom g - A (dom f)`. Its
relative interior is `ri (dom g) - ri (A (dom f))` by Rockafellar's theorem on the relative
interior of a difference of convex sets in `F`, and `ri (A (dom f))` contains `A (ri (dom f))`
because `F` is finite-dimensional; so it contains `A x₀ - A x₀ = 0`. Neither finite-dimensionality
of `E` nor of the affine span of `dom f` is needed. A function with convex real epigraph on a
finite-dimensional space has a subgradient at every relative-interior point of its effective domain
where it is not `⊥`, and a subgradient of `v` at `0` is a dual solution.

## Main results

* `Convex.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior`: dual attainment
  under the relative-interior qualification, for the evaluation pairings.
* `Convex.fenchelRockafellar_topDualPairing_flip_of_intrinsicInterior`: **Fenchel–Rockafellar
  duality** under the relative-interior qualification, for the evaluation pairings.
* `Convex.fenchelRockafellar_of_intrinsicInterior`: **Fenchel–Rockafellar duality** under the
  relative-interior qualification, on inner product spaces.

## References

* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed., Springer,
  2006, Theorem 3.3.5, p. 52.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions*, Cambridge University Press, 2010,
  Theorem 2.3.4, p. 46.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Corollary 31.2.1.

The value-function argument is that of `TauCeti.Analysis.Convex.FenchelRockafellar`, which is
adapted from `CKMA/Analysis/Convex/Duality/FenchelRockafellar.lean` of the project
[lean-CKMA](https://github.com/bjbraams/lean-CKMA).
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

section Normed

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Dual attainment under the relative-interior qualification.** Let `E` be a real topological
vector space and `F` a finite-dimensional real normed space, let `f : E → EReal` and `g : F → EReal`
have convex real epigraphs, and let `A : E →L[ℝ] F`. If `x₀` lies in the relative interior of the
effective domain of `f` and `A x₀` in the relative interior of the effective domain of `g`, then the
primal value `⨅ x, f x + g (A x)` equals the dual objective `-f⋆(-(u ∘ A)) - g⋆(u)` at some
`u : StrongDual ℝ F`. -/
theorem _root_.Convex.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior
    {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : A x₀ ∈ intrinsicInterior ℝ {z | g z ≠ ⊤}) :
    ∃ u : StrongDual ℝ F, (⨅ x, f x + g (A x)) =
      -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g u := by
  set p := ⨅ x, f x + g (A x)
  -- If `p = ⊥`, every dual value is `⊥` by weak duality.
  rcases eq_or_ne p ⊥ with hp | hp
  · exact ⟨0, le_antisymm ((le_of_eq hp).trans bot_le)
      (le_iInf (neg_fenchelConjugate_sub_fenchelConjugate_le f g A 0))⟩
  -- As `p ≠ ⊥`, neither `f` nor `g` takes the value `⊥`: a function with convex real epigraph
  -- taking the value `⊥` is `⊥` on the relative interior of its effective domain.
  have hbf (x : E) : f x ≠ ⊥ := (EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot hp (iInf_le _ x))).1
  have hbg (z : F) : g z ≠ ⊥ := fun h ↦
    (EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot hp (iInf_le _ x₀))).2
      (hg.apply_eq_bot_of_mem_intrinsicInterior h hgx₀)
  -- `0` is a relative-interior point of the effective domain `dom g - A (dom f)` of the value
  -- function, whose relative interior is `ri (dom g) - ri (A (dom f))` and contains
  -- `A x₀ - A x₀`, as `A (ri (dom f)) ⊆ ri (A (dom f))`.
  have h0 : (0 : F) ∈ intrinsicInterior ℝ {y | ⨅ x, f x + g (A x + y) ≠ ⊤} := by
    rw [setOf_iInf_add_comp_add_ne_top A hbf hbg, ← ContinuousLinearMap.coe_coe,
      (convex_setOf_ne_top hg).intrinsicInterior_sub
        ((convex_setOf_ne_top hf).linear_image (A : E →ₗ[ℝ] F))]
    exact ⟨A x₀, hgx₀, A x₀, (A : E →ₗ[ℝ] F).toAffineMap.image_intrinsicInterior_subset _
      ⟨x₀, hfx₀, rfl⟩, sub_self _⟩
  obtain ⟨u, hu⟩ := nonempty_subdifferential_topDualPairing_of_mem_intrinsicInterior
    (hf.convex_epigraph_iInf_add_comp_add hg (A : E →ₗ[ℝ] F)) (by simpa using hp) h0
  exact ⟨u, iInf_add_eq_neg_fenchelConjugate_sub_of_mem_subdifferential hu⟩

/-- **Fenchel–Rockafellar duality under the relative-interior qualification**, for the evaluation
pairings. Let `E` be a real topological vector space and `F` a finite-dimensional real normed space,
let `f : E → EReal` and `g : F → EReal` have convex real epigraphs, and let `A : E →L[ℝ] F`. If `x₀`
lies in the relative interior of the effective domain of `f` and `A x₀` in the relative interior of
the effective domain of `g`, then `⨅ x, f x + g (A x) = ⨆ u, -f⋆(-(u ∘ A)) - g⋆(u)`, and the
supremum is attained. -/
theorem _root_.Convex.fenchelRockafellar_topDualPairing_flip_of_intrinsicInterior
    {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : A x₀ ∈ intrinsicInterior ℝ {z | g z ≠ ⊤}) :
    (⨅ x, f x + g (A x)) = (⨆ u : StrongDual ℝ F,
        -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
          fenchelConjugate (topDualPairing ℝ F).flip g u) ∧
      ∃ u : StrongDual ℝ F, (⨅ x, f x + g (A x)) =
        -fenchelConjugate (topDualPairing ℝ E).flip f (-(u.comp A)) -
          fenchelConjugate (topDualPairing ℝ F).flip g u := by
  obtain ⟨u, hu⟩ :=
    hf.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior hg A hfx₀ hgx₀
  exact ⟨le_antisymm (hu.trans_le (le_iSup_of_le u le_rfl))
    (iSup_neg_fenchelConjugate_sub_fenchelConjugate_le_iInf f g A), u, hu⟩

end Normed

section InnerProduct

open InnerProductSpace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On inner product spaces, the dual objective for the evaluation pairings at the functional
`⟪u, ·⟫` is the dual objective for the inner products at `u`, with the adjoint of `A`. -/
private lemma dual_toDual_eq (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (u : F) :
    -fenchelConjugate (topDualPairing ℝ E).flip f (-((toDual ℝ F u).comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g (toDual ℝ F u) =
      -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u := by
  rw [toDual_comp_eq_toDual_adjoint, ← map_neg, fenchelConjugate_topDualPairing_flip_toDual,
    fenchelConjugate_topDualPairing_flip_toDual]

/-- **Fenchel–Rockafellar duality under the relative-interior qualification.** Let `E` be a real
Hilbert space and `F` a finite-dimensional real inner product space, let `f : E → EReal` and
`g : F → EReal` have convex real epigraphs, and let `A : E →L[ℝ] F`. If `x₀` lies in the relative
interior of the effective domain of `f` and `A x₀` in the relative interior of the effective domain
of `g`, then `⨅ x, f x + g (A x) = ⨆ u, -f⋆(-(A† u)) - g⋆(u)`, with conjugates for the inner
products and `A†` the adjoint of `A`, and the supremum is attained. -/
theorem _root_.Convex.fenchelRockafellar_of_intrinsicInterior {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : A x₀ ∈ intrinsicInterior ℝ {z | g z ≠ ⊤}) :
    (⨅ x, f x + g (A x)) = (⨆ u : F,
        -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u) ∧
      ∃ u : F, (⨅ x, f x + g (A x)) =
        -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u := by
  -- Every functional on `F` is `⟪u, ·⟫` for some `u`.
  have h := hf.fenchelRockafellar_topDualPairing_flip_of_intrinsicInterior hg A hfx₀ hgx₀
  rw [← (toDual ℝ F).surjective.iSup_comp, (toDual ℝ F).surjective.exists] at h
  simpa only [dual_toDual_eq] using h

end InnerProduct

end TauCeti
