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
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Fredholm.TransverseSubspace

/-!
# Local slices from the inverse function theorem

Let `X` and `Y` be real or complex Banach spaces and `f : X × Y → Y` a map which is `C^n`, `1 ≤ n`,
near `(0, a₀)`, thought of as moving the points `a` of `Y` by small parameters `ξ` of `X`:
`a ↦ f (ξ, a)`. Suppose that `f` has derivative `(ξ, b) ↦ T ξ + b` at `(0, a₀)`, so that `T ξ` is
the velocity of `a₀` in the direction `ξ`. If the range of `T` has a closed complement `S`, then
`a₀ + S` is a local slice: for a closed complement `N` of the kernel of `T`, the map

`N × S → Y`, `(ξ, b) ↦ f (ξ, a₀ + b)`,

is a local `C^n` diffeomorphism at `(0, 0)`. If moreover `f (0, a₀) = a₀` and
`f (-ξ, f (ξ, a)) = a` for `(ξ, a)` near `(0, a₀)`, then every `a` near `a₀` is moved into `a₀ + S`
by a small `ξ(a) ∈ N`, which is unique and of class `C^n` at `a₀`.

If `f` is the action of a Lie group, read in the exponential chart, `T` is the infinitesimal action
at `a₀` and its kernel the Lie algebra of the stabilizer of `a₀`. The map `f` is not required to
come from a group action, so the statement applies when the group itself has not been given a
manifold structure.

## Main results

* `ContDiffOn.exists_openPartialHomeomorph_slice`: the local diffeomorphism.
* `ContDiffOn.exists_contDiffAt_sub_mem_slice`: moving points into the slice.
* `ContDiffOn.exists_openPartialHomeomorph_slice_of_injective`,
  `ContDiffOn.exists_contDiffAt_sub_mem_slice_of_injective`: the same for injective `T`, without a
  complement `N`.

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
  {f : X × Y → Y} {U : Set (X × Y)} {T : X →L[𝕜] Y} {a₀ : Y} {N : Submodule 𝕜 X}
  {S : Submodule 𝕜 Y}

namespace ContDiffOn

/-- **Local slices.** Let `f : X × Y → Y` be `C^n`, `1 ≤ n`, on an open set `U` containing
`(0, a₀)`, with derivative `(ξ, b) ↦ T ξ + b` at `(0, a₀)`. If `N` is a topological complement of
the kernel of `T` and `S` a topological complement of its range, then `(ξ, b) ↦ f (ξ, a₀ + b)`
restricts to a `C^n` diffeomorphism from a neighbourhood of `0` in `N × S` onto an open set of `Y`,
which contains `f (0, a₀)`. -/
theorem exists_openPartialHomeomorph_slice (hf : ContDiffOn 𝕜 n f U) (hU : IsOpen U)
    (h₀U : (0, a₀) ∈ U) (hn : n ≠ 0) (hf' : HasFDerivAt f (T.coprod (.id 𝕜 Y)) (0, a₀))
    (hN : N.IsTopCompl T.ker) (hS : T.range.IsTopCompl S) :
    ∃ e : OpenPartialHomeomorph (N × S) Y, 0 ∈ e.source ∧ (∀ p, e p = f (p.1, a₀ + p.2)) ∧
      ContDiffOn 𝕜 n e e.source ∧ ContDiffOn 𝕜 n e.symm e.target := by
  have := hN.isClosed.completeSpace_coe
  have := hS.isClosed'.completeSpace_coe
  obtain ⟨L, hL⟩ := ContinuousLinearMap.isInvertible_comp_subtypeL_coprod_of_isTopCompl hN hS
  set ι : N × S → X × Y := fun p ↦ (p.1, a₀ + p.2)
  have hι : ContDiff 𝕜 n ι := (N.subtypeL.contDiff.comp contDiff_fst).prodMk
    (contDiff_const.add (S.subtypeL.contDiff.comp contDiff_snd))
  have hι0 : ι 0 = (0, a₀) := by simp [ι]
  have hg : ContDiffOn 𝕜 n (f ∘ ι) (ι ⁻¹' U) := hf.comp hι.contDiffOn fun _ h ↦ h
  have hg' : HasFDerivAt (f ∘ ι) (L : (N × S) →L[𝕜] Y) 0 := by
    have hι' : HasFDerivAt ι (N.subtypeL.prodMap S.subtypeL) 0 :=
      ((N.subtypeL ∘L .fst 𝕜 N S).hasFDerivAt).prodMk
        ((S.subtypeL ∘L .snd 𝕜 N S).hasFDerivAt.const_add a₀)
    rw [← hι0] at hf'
    refine (hf'.comp 0 hι').congr_fderiv ?_
    rw [hL]
    ext p <;> simp
  obtain ⟨e, he, h0, hsub, hsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hg
    (hU.preimage hι.continuous) (by rwa [Set.mem_preimage, hι0])
    (ENat.one_le_iff_ne_zero_withTop.2 hn) hg'.fderiv.symm
  exact ⟨e, h0, fun p ↦ congrFun he p, he ▸ hg.mono hsub, hsymm⟩

/-- **Moving points into a local slice.** In the situation of
`ContDiffOn.exists_openPartialHomeomorph_slice`, suppose that `f (0, a₀) = a₀` and that
`f (-ξ, f (ξ, a)) = a` for `(ξ, a)` near `(0, a₀)`. Then there is a function `ξ` with values in
`N`, of class `C^n` at `a₀` with `ξ a₀ = 0`, such that `f (ξ a, a)` lies in the slice `a₀ + S` for
all `a` near `a₀`. For `(ζ, a)` near `(0, a₀)` it is the only `ζ ∈ N` with this property. -/
theorem exists_contDiffAt_sub_mem_slice (hf : ContDiffOn 𝕜 n f U) (hU : IsOpen U)
    (h₀U : (0, a₀) ∈ U) (hn : n ≠ 0) (hf' : HasFDerivAt f (T.coprod (.id 𝕜 Y)) (0, a₀))
    (h₀ : f (0, a₀) = a₀) (hneg : ∀ᶠ p in 𝓝 ((0 : X), a₀), f (-p.1, f p) = p.2)
    (hN : N.IsTopCompl T.ker) (hS : T.range.IsTopCompl S) :
    ∃ ξ : Y → N, ξ a₀ = 0 ∧ ContDiffAt 𝕜 n ξ a₀ ∧ (∀ᶠ a in 𝓝 a₀, f (ξ a, a) - a₀ ∈ S) ∧
      ∀ᶠ p : N × Y in 𝓝 (0, a₀), f (p.1, p.2) - a₀ ∈ S → p.1 = ξ p.2 := by
  obtain ⟨e, h0, he, -, hsymm⟩ := hf.exists_openPartialHomeomorph_slice hU h₀U hn hf' hN hS
  have he0 : e 0 = a₀ := by simp [he, h₀]
  have ht : a₀ ∈ e.target := he0 ▸ e.map_source h0
  have hsymm0 : e.symm a₀ = 0 := by rw [← he0, e.left_inv h0]
  refine ⟨fun a ↦ -(e.symm a).1, by simp [hsymm0],
    ((contDiff_fst.contDiffAt).comp a₀ (hsymm.contDiffAt (e.open_target.mem_nhds ht))).neg, ?_, ?_⟩
  · -- `a = f (ζ, a₀ + b)` for `(ζ, b) = e.symm a`, which is close to `(0, 0)`.
    have hc : Tendsto (fun a ↦ (((e.symm a).1 : X), a₀ + ((e.symm a).2 : Y))) (𝓝 a₀)
        (𝓝 (0, a₀)) := by
      have h : Continuous fun p : N × S ↦ ((p.1 : X), a₀ + (p.2 : Y)) := by fun_prop
      simpa [hsymm0, Function.comp_def] using
        (h.tendsto (e.symm a₀)).comp (e.symm.continuousAt ht)
    filter_upwards [e.open_target.mem_nhds ht, hc.eventually hneg] with a ha hna
    rw [← he, e.right_inv ha] at hna
    simp [hna]
  · have hι : Tendsto (fun p : N × Y ↦ ((p.1 : X), p.2)) (𝓝 (0, a₀)) (𝓝 (0, a₀)) := by
      have h : Continuous fun p : N × Y ↦ ((p.1 : X), p.2) := by fun_prop
      simpa using h.tendsto (0, a₀)
    have hc : Tendsto (fun p : N × Y ↦ (-p.1, f (p.1, p.2) - a₀)) (𝓝 (0, a₀)) (𝓝 (0, 0)) := by
      have h := ((hf.contDiffAt (hU.mem_nhds h₀U)).continuousAt.tendsto.comp hι).sub_const a₀
      have h' : Tendsto (fun p : N × Y ↦ -p.1) (𝓝 (0, a₀)) (𝓝 0) := by
        have hn : Continuous fun p : N × Y ↦ -p.1 := by fun_prop
        simpa using hn.tendsto (0, a₀)
      rw [h₀, sub_self] at h
      exact h'.prodMk_nhds h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds h0)
    filter_upwards [hc (Metric.ball_mem_nhds _ hε), hι.eventually hneg] with p hp hnp hmem
    -- The pair `(-ζ, b)`, `b` the point of the slice, is the preimage of `a` under the chart.
    have hsrc : (-p.1, (⟨_, hmem⟩ : S)) ∈ e.source := hball (by
      simpa [Prod.dist_eq, Subtype.dist_eq] using hp)
    have hval : e (-p.1, ⟨_, hmem⟩) = p.2 := by simp [he, hnp]
    rw [← hval, e.left_inv hsrc, neg_neg]

/-- **Local slices for a locally free action.** If in the situation of
`ContDiffOn.exists_openPartialHomeomorph_slice` the map `T` is injective, no complement of its
kernel is needed: `(ξ, b) ↦ f (ξ, a₀ + b)` is a local `C^n` diffeomorphism from `X × S` to `Y`. -/
theorem exists_openPartialHomeomorph_slice_of_injective (hf : ContDiffOn 𝕜 n f U) (hU : IsOpen U)
    (h₀U : (0, a₀) ∈ U) (hn : n ≠ 0) (hf' : HasFDerivAt f (T.coprod (.id 𝕜 Y)) (0, a₀))
    (hT : Function.Injective T) (hS : T.range.IsTopCompl S) :
    ∃ e : OpenPartialHomeomorph (X × S) Y, 0 ∈ e.source ∧ (∀ p, e p = f (p.1, a₀ + p.2)) ∧
      ContDiffOn 𝕜 n e e.source ∧ ContDiffOn 𝕜 n e.symm e.target := by
  have hN : (⊤ : Submodule 𝕜 X).IsTopCompl T.ker := by
    rw [LinearMap.ker_eq_bot.2 hT]
    exact Submodule.isTopCompl_top_bot
  obtain ⟨e, h0, he, hc, hc'⟩ := hf.exists_openPartialHomeomorph_slice hU h₀U hn hf' hN hS
  let L : (X × S) ≃L[𝕜] (⊤ : Submodule 𝕜 X) × S :=
    Submodule.topContEquiv.symm.prodCongr (.refl 𝕜 S)
  have hL (x : X) : ((Submodule.topContEquiv.symm x : (⊤ : Submodule 𝕜 X)) : X) = x := by
    rw [← ContinuousLinearEquiv.coe_symm_toLinearEquiv, Submodule.topEquiv_symm_apply_coe]
  refine ⟨L.toHomeomorph.transOpenPartialHomeomorph e, ?_, fun p ↦ by simp [L, he, hL], ?_, ?_⟩
  · simpa using h0
  · exact hc.comp L.contDiff.contDiffOn fun _ h ↦ h
  · exact L.symm.contDiff.comp_contDiffOn hc'

/-- **Moving points into a local slice for a locally free action.** If in the situation of
`ContDiffOn.exists_contDiffAt_sub_mem_slice` the map `T` is injective, then every `a` near `a₀` is
moved into `a₀ + S` by a `ξ(a) ∈ X` which is of class `C^n` at `a₀` and the only small element of
`X` with this property. -/
theorem exists_contDiffAt_sub_mem_slice_of_injective (hf : ContDiffOn 𝕜 n f U) (hU : IsOpen U)
    (h₀U : (0, a₀) ∈ U) (hn : n ≠ 0) (hf' : HasFDerivAt f (T.coprod (.id 𝕜 Y)) (0, a₀))
    (h₀ : f (0, a₀) = a₀) (hneg : ∀ᶠ p in 𝓝 ((0 : X), a₀), f (-p.1, f p) = p.2)
    (hT : Function.Injective T) (hS : T.range.IsTopCompl S) :
    ∃ ξ : Y → X, ξ a₀ = 0 ∧ ContDiffAt 𝕜 n ξ a₀ ∧ (∀ᶠ a in 𝓝 a₀, f (ξ a, a) - a₀ ∈ S) ∧
      ∀ᶠ p : X × Y in 𝓝 (0, a₀), f (p.1, p.2) - a₀ ∈ S → p.1 = ξ p.2 := by
  have hN : (⊤ : Submodule 𝕜 X).IsTopCompl T.ker := by
    rw [LinearMap.ker_eq_bot.2 hT]
    exact Submodule.isTopCompl_top_bot
  obtain ⟨ξ, h0, hξ, hmem, huniq⟩ :=
    hf.exists_contDiffAt_sub_mem_slice hU h₀U hn hf' h₀ hneg hN hS
  have hξ' : ContDiffAt 𝕜 n (fun a ↦ (ξ a : X)) a₀ := by
    simpa [Function.comp_def] using hξ.continuousLinearMap_comp (⊤ : Submodule 𝕜 X).subtypeL
  refine ⟨fun a ↦ ξ a, by simp [h0], hξ', hmem, ?_⟩
  have hι : Continuous fun p : X × Y ↦
      ((⟨p.1, Submodule.mem_top⟩ : (⊤ : Submodule 𝕜 X)), p.2) := by
    fun_prop
  filter_upwards [(hι.tendsto (0, a₀)).eventually huniq] with p hp h
  exact congrArg Subtype.val (hp h)

end ContDiffOn
