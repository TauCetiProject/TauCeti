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
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Intrinsic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.InnerProductSpace.Adjoint.Functional

/-!
# Fenchel–Rockafellar duality under the relative-interior qualification

Let `E` and `F` be finite-dimensional real normed spaces, `A : E →L[ℝ] F`, and let `f : E → EReal`
and `g : F → EReal` have convex real epigraphs. If some point `x₀` of the relative interior
`intrinsicInterior ℝ` of the effective domain `{x | f x ≠ ⊤}` has `A x₀` in the relative interior of
`{z | g z ≠ ⊤}`, then the primal value `⨅ x, f x + g (A x)` equals the dual objective
`-f⋆(-(u ∘ A)) - g⋆(u)` at some `u : StrongDual ℝ F`, so there is no duality gap and the dual
supremum is attained. On finite-dimensional inner product spaces this is the Fenchel–Rockafellar
theorem with the adjoint: `⨅ x, f x + g (A x) = ⨆ u, -f⋆(-(A† u)) - g⋆(u)`, the supremum being
attained when the common value is not `⊥`.

No continuity of `g` is assumed, and the effective domains may have empty interior. Nor is there a
hypothesis on the value `⊥`: if the primal value is not `⊥`, then `f` never takes the value `⊥`,
and neither does `g`, since a function with convex real epigraph that takes the value `⊥` is `⊥` on
the relative interior of its effective domain, in particular at `A x₀`.

The proof is the one under a continuity qualification
(`TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt`), with a different reason
for the existence of a subgradient of the value function `v y = ⨅ x, f x + g (A x + y)` at `0`.
The effective domain of `v` is `dom g - A (dom f)`, whose relative interior is
`ri (dom g) - A (ri (dom f))` by Rockafellar's theorems on the relative interior of a linear image
and of a difference of convex sets; it contains `A x₀ - A x₀ = 0`. A function with convex real
epigraph on a finite-dimensional space has a subgradient at every relative-interior point of its
effective domain where it is not `⊥`, and a subgradient of `v` at `0` is a dual solution.

## Main results

* `TauCeti.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior`: dual attainment
  under the relative-interior qualification, for the evaluation pairings.
* `TauCeti.fenchelRockafellar_of_intrinsicInterior`: **Fenchel–Rockafellar duality** under the
  relative-interior qualification, on finite-dimensional inner product spaces.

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

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- If neither `f` nor `g` takes the value `⊥`, the effective domain of the value function
`y ↦ ⨅ x, f x + g (A x + y)` is `dom g - A (dom f)`. -/
private lemma setOf_iInf_add_comp_add_ne_top {f : E → EReal} {g : F → EReal} (A : E →L[ℝ] F)
    (hbf : ∀ x, f x ≠ ⊥) (hbg : ∀ z, g z ≠ ⊥) :
    {y | ⨅ x, f x + g (A x + y) ≠ ⊤} = {z | g z ≠ ⊤} - A '' {x | f x ≠ ⊤} := by
  ext y
  simp only [ne_eq, iInf_eq_top, not_forall, mem_ofPred_eq, mem_sub, mem_image]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hfx, hgx⟩ := (EReal.add_ne_top_iff_ne_top₂ (hbf x) (hbg _)).1 hx
    exact ⟨A x + y, hgx, A x, ⟨x, hfx, rfl⟩, add_sub_cancel_left _ _⟩
  · rintro ⟨z, hz, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, (EReal.add_ne_top_iff_ne_top₂ (hbf x) (hbg _)).2 ⟨hx, ?_⟩⟩
    rwa [add_sub_cancel]

/-- **Dual attainment under the relative-interior qualification.** Let `E` and `F` be
finite-dimensional real normed spaces, let `f : E → EReal` and `g : F → EReal` have convex real
epigraphs, and let `A : E →L[ℝ] F`. If `x₀` lies in the relative interior of the effective domain
of `f` and `A x₀` in the relative interior of the effective domain of `g`, then the primal value
`⨅ x, f x + g (A x)` equals the dual objective `-f⋆(-(u ∘ A)) - g⋆(u)` at some
`u : StrongDual ℝ F`. -/
theorem exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior {f : E → EReal}
    {g : F → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2}) (A : E →L[ℝ] F) {x₀ : E}
    (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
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
  have hbf (x : E) : f x ≠ ⊥ := fun h ↦ hp (le_bot_iff.1 ((iInf_le _ x).trans (by simp [h])))
  have hbg (z : F) : g z ≠ ⊥ := fun h ↦ hp (le_bot_iff.1 ((iInf_le _ x₀).trans
    (by simp [hg.apply_eq_bot_of_mem_intrinsicInterior h hgx₀])))
  -- `0` is a relative-interior point of the effective domain `dom g - A (dom f)` of the value
  -- function, whose relative interior is `ri (dom g) - A (ri (dom f))`.
  have h0 : (0 : F) ∈ intrinsicInterior ℝ {y | ⨅ x, f x + g (A x + y) ≠ ⊤} := by
    rw [setOf_iInf_add_comp_add_ne_top A hbf hbg, ← ContinuousLinearMap.coe_coe,
      (convex_setOf_ne_top hg).intrinsicInterior_sub
        ((convex_setOf_ne_top hf).linear_image (A : E →ₗ[ℝ] F)),
      LinearMap.intrinsicInterior_image _ (convex_setOf_ne_top hf)]
    exact ⟨A x₀, hgx₀, A x₀, ⟨x₀, hfx₀, rfl⟩, sub_self _⟩
  obtain ⟨u, hu⟩ := nonempty_subdifferential_topDualPairing_of_mem_intrinsicInterior
    (convex_epigraph_iInf_add_comp_add hf hg hbg (A : E →ₗ[ℝ] F)) (by simpa using hp) h0
  exact ⟨u, iInf_add_eq_neg_fenchelConjugate_sub_of_mem_subdifferential hu⟩

end Normed

section InnerProduct

open InnerProductSpace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On inner product spaces, the dual objective for the evaluation pairings at the functional
`⟪u, ·⟫` is the dual objective for the inner products at `u`, with the adjoint of `A`. -/
private lemma dual_toDual_eq (f : E → EReal) (g : F → EReal) (A : E →L[ℝ] F) (u : F) :
    -fenchelConjugate (topDualPairing ℝ E).flip f (-((toDual ℝ F u).comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g (toDual ℝ F u) =
      -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u := by
  rw [toDual_comp_eq_toDual_adjoint, ← map_neg, fenchelConjugate_topDualPairing_flip_toDual,
    fenchelConjugate_topDualPairing_flip_toDual]

/-- **Fenchel–Rockafellar duality under the relative-interior qualification.** Let `E` and `F` be
finite-dimensional real inner product spaces, let `f : E → EReal` and `g : F → EReal` have convex
real epigraphs, and let `A : E →L[ℝ] F`. If `x₀` lies in the relative interior of the effective
domain of `f` and `A x₀` in the relative interior of the effective domain of `g`, then
`⨅ x, f x + g (A x) = ⨆ u, -f⋆(-(A† u)) - g⋆(u)`, with conjugates for the inner products and `A†`
the adjoint of `A`; and if this common value is not `⊥`, the supremum is attained. -/
theorem fenchelRockafellar_of_intrinsicInterior {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : A x₀ ∈ intrinsicInterior ℝ {z | g z ≠ ⊤}) :
    (⨅ x, f x + g (A x)) = (⨆ u : F,
        -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u) ∧
      ((⨅ x, f x + g (A x)) ≠ ⊥ → ∃ u : F, (⨅ x, f x + g (A x)) =
        -fenchelConjugate (innerₗ E) f (-(adjoint A u)) - fenchelConjugate (innerₗ F) g u) := by
  obtain ⟨φ, hφ⟩ :=
    exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior hf hg A hfx₀ hgx₀
  -- The dual solution `φ` is `⟪u, ·⟫` for `u = (toDual ℝ F).symm φ`.
  have hu : (⨅ x, f x + g (A x)) =
      -fenchelConjugate (innerₗ E) f (-(adjoint A ((toDual ℝ F).symm φ))) -
        fenchelConjugate (innerₗ F) g ((toDual ℝ F).symm φ) := by
    rw [← dual_toDual_eq, LinearIsometryEquiv.apply_symm_apply, hφ]
  refine ⟨le_antisymm (hu.trans_le (le_iSup_of_le _ le_rfl)) (iSup_le fun u ↦ ?_), fun _ ↦ ⟨_, hu⟩⟩
  rw [← dual_toDual_eq]
  exact le_iInf (neg_fenchelConjugate_sub_fenchelConjugate_le f g A _)

end InnerProduct

end TauCeti
