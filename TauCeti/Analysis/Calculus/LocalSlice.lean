/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Local slices from the inverse function theorem

Let `X` and `Y` be real or complex Banach spaces and `f : X × Y → Y` a `C^n` map, `1 ≤ n`, thought
of as moving the points `a` of `Y` by small parameters `ξ` of `X`: `a ↦ f (ξ, a)`. Suppose that
`f` has derivative `(ξ, b) ↦ T ξ + b` at `(0, a₀)`, so that `T ξ` is the velocity of `a₀` in the
direction `ξ`. If the range of `T` has a closed complement `S`, then `a₀ + S` is a local slice: for
a closed complement `N` of the kernel of `T`, the map

`N × S → Y`, `(ξ, b) ↦ f (ξ, a₀ + b)`,

is a local `C^n` diffeomorphism at `(0, 0)`. If moreover `a ↦ f (-ξ, a)` is a left inverse of
`a ↦ f (ξ, a)`, then every `a` near `a₀` is moved into `a₀ + S` by a small `ξ(a) ∈ N`, which is
unique and is a `C^n` function of `a`.

If `f` is the action of a Lie group, read in the exponential chart, `T` is the infinitesimal action
at `a₀` and its kernel the Lie algebra of the stabilizer of `a₀`. The map `f` is not required to
come from a group action, so the statement applies when the group itself has not been given a
manifold structure.

## Main results

* `ContDiff.exists_openPartialHomeomorph_slice`: the local diffeomorphism.
* `ContDiff.exists_contDiffAt_sub_mem_slice`: moving points into the slice.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (the implicit function theorem for slices of the action of the gauge group).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {n : ℕ∞ω}
  {f : X × Y → Y} {T : X →L[𝕜] Y} {a₀ : Y} {N : Submodule 𝕜 X} {S : Submodule 𝕜 Y}

/-- A complement of the kernel of an operator, mapped by the operator, together with a complement of
its range is identified with the target. -/
private theorem ContinuousLinearMap.exists_continuousLinearEquiv_coprod (hN : N.IsTopCompl T.ker)
    (hS : T.range.IsTopCompl S) :
    ∃ e : (N × S) ≃L[𝕜] Y, (e : (N × S) →L[𝕜] Y) = (T ∘L N.subtypeL).coprod S.subtypeL := by
  have := hN.isClosed.completeSpace_coe
  have := hS.isClosed'.completeSpace_coe
  have hker : (T ∘L N.subtypeL).ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun ξ h ↦ Subtype.ext ?_
    exact Submodule.disjoint_def.1 hN.isCompl.disjoint ξ ξ.property h
  have hrange : (T ∘L N.subtypeL).range = T.range := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨ξ, hξ, k, hk, rfl⟩ := Submodule.mem_sup.1 (hN.isCompl.sup_eq_top ▸ Submodule.mem_top :
      x ∈ N ⊔ T.ker)
    have hk : T k = 0 := hk
    exact ⟨⟨ξ, hξ⟩, by simp [hk]⟩
  exact ⟨(T ∘L N.subtypeL).coprodSubtypeLEquivOfIsCompl (hrange ▸ hS.isCompl) hker,
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

namespace ContDiff

/-- **Local slices.** Let `f : X × Y → Y` be `C^n`, `1 ≤ n`, with derivative `(ξ, b) ↦ T ξ + b` at
`(0, a₀)`. If `N` is a topological complement of the kernel of `T` and `S` a topological
complement of its range, then `(ξ, b) ↦ f (ξ, a₀ + b)` restricts to a `C^n` diffeomorphism from a
neighbourhood of `0` in `N × S` onto an open set of `Y`, which contains `f (0, a₀)`. -/
theorem exists_openPartialHomeomorph_slice (hf : ContDiff 𝕜 n f) (hn : n ≠ 0)
    (hf' : HasFDerivAt f (T.coprod (.id 𝕜 Y)) (0, a₀)) (hN : N.IsTopCompl T.ker)
    (hS : T.range.IsTopCompl S) :
    ∃ e : OpenPartialHomeomorph (N × S) Y, 0 ∈ e.source ∧ (∀ p, e p = f (p.1, a₀ + p.2)) ∧
      ContDiffOn 𝕜 n e e.source ∧ ContDiffOn 𝕜 n e.symm e.target := by
  have := hN.isClosed.completeSpace_coe
  have := hS.isClosed'.completeSpace_coe
  obtain ⟨L, hL⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_coprod hN hS
  set g : N × S → Y := fun p ↦ f (p.1, a₀ + p.2)
  have hg : ContDiff 𝕜 n g := hf.comp ((N.subtypeL.contDiff.comp contDiff_fst).prodMk
    (contDiff_const.add (S.subtypeL.contDiff.comp contDiff_snd)))
  have hg' : HasFDerivAt g (L : (N × S) →L[𝕜] Y) 0 := by
    have hι : HasFDerivAt (fun p : N × S ↦ ((p.1 : X), a₀ + (p.2 : Y)))
        (N.subtypeL.prodMap S.subtypeL) 0 :=
      ((N.subtypeL ∘L .fst 𝕜 N S).hasFDerivAt).prodMk
        ((S.subtypeL ∘L .snd 𝕜 N S).hasFDerivAt.const_add a₀)
    rw [show ((0 : X), a₀) = (((0 : N × S).1 : X), a₀ + ((0 : N × S).2 : Y)) by simp] at hf'
    refine (HasFDerivAt.comp (g := f) (0 : N × S) hf' hι).congr_fderiv ?_
    rw [hL]
    ext p <;> simp
  have hs := hg.contDiffAt.hasStrictFDerivAt hg' hn
  exact ⟨hs.toOpenPartialHomeomorph g, hs.mem_toOpenPartialHomeomorph_source, fun _ ↦ rfl,
    hg.contDiffOn, hs.contDiffOn_toOpenPartialHomeomorph_symm hg.contDiffOn⟩

/-- **Moving points into a local slice.** In the situation of
`ContDiff.exists_openPartialHomeomorph_slice`, suppose that `f (0, a₀) = a₀` and that
`a ↦ f (-ξ, a)` is a left inverse of `a ↦ f (ξ, a)`. Then there is a function `ξ` with values in
`N`, of class `C^n` at `a₀` with `ξ a₀ = 0`, such that `f (ξ a, a)` lies in the slice `a₀ + S` for
all `a` near `a₀`. For `(ζ, a)` near `(0, a₀)` it is the only `ζ ∈ N` with this property. -/
theorem exists_contDiffAt_sub_mem_slice (hf : ContDiff 𝕜 n f) (hn : n ≠ 0)
    (hf' : HasFDerivAt f (T.coprod (.id 𝕜 Y)) (0, a₀)) (h₀ : f (0, a₀) = a₀)
    (hneg : ∀ ξ a, f (-ξ, f (ξ, a)) = a) (hN : N.IsTopCompl T.ker) (hS : T.range.IsTopCompl S) :
    ∃ ξ : Y → N, ξ a₀ = 0 ∧ ContDiffAt 𝕜 n ξ a₀ ∧ (∀ᶠ a in 𝓝 a₀, f (ξ a, a) - a₀ ∈ S) ∧
      ∀ᶠ p : N × Y in 𝓝 (0, a₀), f (p.1, p.2) - a₀ ∈ S → p.1 = ξ p.2 := by
  obtain ⟨e, h0, he, -, hsymm⟩ := hf.exists_openPartialHomeomorph_slice hn hf' hN hS
  have he0 : e 0 = a₀ := by simp [he, h₀]
  have ht : a₀ ∈ e.target := he0 ▸ e.map_source h0
  have hsymm0 : e.symm a₀ = 0 := by rw [← he0, e.left_inv h0]
  refine ⟨fun a ↦ -(e.symm a).1, by simp [hsymm0],
    ((contDiff_fst.contDiffAt).comp a₀ (hsymm.contDiffAt (e.open_target.mem_nhds ht))).neg, ?_, ?_⟩
  · filter_upwards [e.open_target.mem_nhds ht] with a ha
    -- `a = f (ζ, a₀ + b)` for `(ζ, b) = e.symm a`.
    have h := (he (e.symm a)).symm.trans (e.right_inv ha)
    nth_rw 2 [← h]
    simp [hneg]
  · have hc : Tendsto (fun p : N × Y ↦ (-p.1, f (p.1, p.2) - a₀)) (𝓝 (0, a₀)) (𝓝 (0, 0)) := by
      have h : Continuous fun p : N × Y ↦ (-p.1, f (p.1, p.2) - a₀) :=
        continuous_fst.neg.prodMk ((hf.continuous.comp
          ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).sub
            continuous_const)
      simpa [h₀] using h.tendsto (0, a₀)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds h0)
    filter_upwards [hc (Metric.ball_mem_nhds _ hε)] with p hp hmem
    -- The pair `(-ζ, b)`, `b` the point of the slice, is the preimage of `a` under the chart.
    have hsrc : (-p.1, (⟨_, hmem⟩ : S)) ∈ e.source := hball (by
      simpa [Prod.dist_eq, Subtype.dist_eq] using hp)
    have hval : e (-p.1, ⟨_, hmem⟩) = p.2 := by simp [he, hneg]
    rw [← hval, e.left_inv hsrc, neg_neg]

end ContDiff
