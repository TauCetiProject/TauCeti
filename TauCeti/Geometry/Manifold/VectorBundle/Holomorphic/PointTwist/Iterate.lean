/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Basic

/-!
# Iterated point twists of a holomorphic vector bundle

For a vector bundle `E` on a complex curve `X` and a point `x`, the bundles
`E(x), E(2x), E(3x), …` are obtained by twisting `E` repeatedly at `x`
(`TauCeti.pointTwistCore`). Their holomorphic sections are the sections of `E` with a pole of order
at most `1, 2, 3, …` at `x`. In the Riemann–Roch argument for an arbitrary holomorphic line bundle
`L` this is the staircase `L(n x)`, along which `h⁰ - h¹` rises by one at every step.

The coordinate core `TauCeti.iteratedPointTwistCore F E x n` is that of `E((n + 1) x)`: the first
twist is applied to `E` itself, and every further one to the core already built, so that each
stage is again a coordinate core carrying all the bundle instances.

A vector of `E((n + 1) x)` is read as a vector of `E` by `TauCeti.iteratedPointTwistDiv`, the
composite of the `n + 1` maps `TauCeti.pointTwistDiv`. Off `x` this reading is injective and
preserves smoothness of sections, and in the charts at `x` it divides coordinates by the
`(n + 1)`-th power of the centred chart coordinate. So a holomorphic section of `E((n + 1) x)`
reads as a section of `E` with a pole of order at most `n + 1` at `x`.

## Main definitions

* `TauCeti.iteratedPointTwistCore`: the coordinate core of `E((n + 1) x)`.
* `TauCeti.iteratedPointTwistDiv`: reading a vector of `E((n + 1) x)` as a vector of `E`.

## Main results

* `TauCeti.iteratedPointTwistCore.isContMDiff`: the iterated twists of a `C^n` bundle are `C^n`;
  for `n = ω` over `𝓘(ℂ)` they are holomorphic.
* `TauCeti.pointTwistCoord_pow_smul_trivializationAt_iteratedPointTwistDiv`: in the charts at `x`,
  the reading divides coordinates by the `(n + 1)`-th power of the centred chart coordinate.
* `TauCeti.exists_contMDiff_iteratedPointTwist_of_pole`: a section with a pole of order at most
  `m + 1` lifts to a section of `E((m + 1) x)`.
* `TauCeti.contMDiffAt_iteratedPointTwistDiv_section`: off `x`, the reading of a `C^n` section is
  `C^n`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : X → Type*) [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- The coordinate core of the iterated point twist `E((n + 1) x)`: the point twist `E(x)` for
`n = 0`, and the point twist at `x` of the previous stage for `n + 1`. -/
def iteratedPointTwistCore (x : X) : ℕ → VectorBundleCore ℂ X F (X × Bool)
  | 0 => pointTwistCore F E x
  | n + 1 => pointTwistCore F (iteratedPointTwistCore x n).Fiber x

/-- The first iterated point twist is the point twist `E(x)`. -/
theorem iteratedPointTwistCore_zero (x : X) :
    iteratedPointTwistCore F E x 0 = pointTwistCore F E x :=
  (rfl)

/-- Each further iterated point twist is the point twist of the previous stage. -/
theorem iteratedPointTwistCore_succ (x : X) (n : ℕ) :
    iteratedPointTwistCore F E x (n + 1) =
      pointTwistCore F (iteratedPointTwistCore F E x n).Fiber x :=
  (rfl)

/-- The chart of `E((n + 1) x)` at `x` lies over the part of the chart disc of `x` in the base set
of the chart of `E` at `x`. -/
theorem iteratedPointTwistCore_trivializationAt_baseSet (x : X) (n : ℕ) :
    (trivializationAt F (iteratedPointTwistCore F E x n).Fiber x).baseSet =
      (trivializationAt F E x).baseSet ∩ (chartAt ℂ x).source := by
  induction n with
  | zero =>
    rw [iteratedPointTwistCore_zero, signedPointTwistCore_trivializationAt_self,
      signedPointTwistCore_localTriv_baseSet, pointTwistBaseSet_true]
  | succ n ih =>
    rw [iteratedPointTwistCore_succ, signedPointTwistCore_trivializationAt_self,
      signedPointTwistCore_localTriv_baseSet, ih, pointTwistBaseSet_true, Set.inter_assoc,
      Set.inter_self]

/-! ### Reading the iterated twists as sections of `E` -/

/-- Reading a vector of the iterated point twist `E((n + 1) x)` as a vector of `E`: the composite
of the `n + 1` maps `TauCeti.pointTwistDiv`, one for each twist. Off `x` it is injective
(`TauCeti.iteratedPointTwistDiv_injective`), and in the charts at `x` it divides coordinates by the
`(n + 1)`-th power of the centred chart coordinate
(`TauCeti.pointTwistCoord_pow_smul_trivializationAt_iteratedPointTwistDiv`). -/
def iteratedPointTwistDiv (x : X) : ℕ → (z : X) → F →L[ℂ] E z
  | 0, z => pointTwistDiv F E x z
  | n + 1, z => iteratedPointTwistDiv x n z ∘L
      pointTwistDiv F (iteratedPointTwistCore F E x n).Fiber x z

/-- For `E(x)`, the reading is `TauCeti.pointTwistDiv`. -/
@[simp]
theorem iteratedPointTwistDiv_zero (x z : X) :
    iteratedPointTwistDiv F E x 0 z = pointTwistDiv F E x z :=
  (rfl)

/-- For `E((n + 2) x)`, the reading first reads a vector of the last twist as a vector of
`E((n + 1) x)`. -/
@[simp]
theorem iteratedPointTwistDiv_succ_apply (x : X) (n : ℕ) (z : X) (w : F) :
    iteratedPointTwistDiv F E x (n + 1) z w = iteratedPointTwistDiv F E x n z
      (pointTwistDiv F (iteratedPointTwistCore F E x n).Fiber x z w) :=
  (rfl)

variable {F E}

/-- Off `x`, reading a vector of `E((n + 1) x)` as a vector of `E` is bijective. -/
theorem iteratedPointTwistDiv_bijective {x z : X} (h : z ≠ x) (n : ℕ) :
    Function.Bijective (iteratedPointTwistDiv F E x n z) := by
  induction n with
  | zero => exact pointTwistDiv_bijective_of_ne h
  | succ n ih => exact ih.comp (pointTwistDiv_bijective_of_ne h)

/-- Off `x`, reading a vector of `E((n + 1) x)` as a vector of `E` is injective. -/
theorem iteratedPointTwistDiv_injective {x z : X} (h : z ≠ x) (n : ℕ) :
    Function.Injective (iteratedPointTwistDiv F E x n z) :=
  (iteratedPointTwistDiv_bijective h n).1

/-- Off `x`, in the charts at `x`, a vector of `E((n + 1) x)` reads as the `(n + 1)`-th power of
the centred chart coordinate times its image under `TauCeti.iteratedPointTwistDiv`. -/
theorem pointTwistCoord_pow_smul_trivializationAt_iteratedPointTwistDiv {x z : X} {n : ℕ}
    (hz : z ∈ (trivializationAt F (iteratedPointTwistCore F E x n).Fiber x).baseSet) (hzx : z ≠ x)
    (w : F) :
    pointTwistCoord x z ^ (n + 1) •
        (trivializationAt F E x ⟨z, iteratedPointTwistDiv F E x n z w⟩).2 =
      (trivializationAt F (iteratedPointTwistCore F E x n).Fiber x ⟨z, w⟩).2 := by
  induction n generalizing w with
  | zero =>
    rw [iteratedPointTwistCore_trivializationAt_baseSet] at hz
    rw [zero_add, pow_one]
    exact pointTwistCoord_smul_trivializationAt_pointTwistDiv hz.1 hzx w
  | succ n ih =>
    have hz' : z ∈ (trivializationAt F (iteratedPointTwistCore F E x n).Fiber x).baseSet := by
      rw [iteratedPointTwistCore_trivializationAt_baseSet] at hz ⊢
      exact hz
    rw [pow_succ', mul_smul]
    exact (congrArg (pointTwistCoord x z • ·)
      (ih hz' (pointTwistDiv F (iteratedPointTwistCore F E x n).Fiber x z w))).trans
        (pointTwistCoord_smul_trivializationAt_pointTwistDiv hz' hzx w)

variable {n : ℕ∞ω}

/-- Away from the twisting point the reading preserves and reflects regularity. -/
theorem contMDiffAt_iteratedPointTwist_section_iff_of_ne {x z₀ : X} (h : z₀ ≠ x) {m : ℕ}
    {τ : ∀ z, (iteratedPointTwistCore F E x m).Fiber z} :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n (fun z ↦ TotalSpace.mk' F z (τ z)) z₀ ↔
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n
      (fun z ↦ TotalSpace.mk' F z (iteratedPointTwistDiv F E x m z (τ z))) z₀ := by
  induction m with
  | zero => exact contMDiffAt_pointTwist_section_iff_of_ne h
  | succ m ih => exact (contMDiffAt_pointTwist_section_iff_of_ne h).trans ih

/-- Off `x`, reading a section of `E((m + 1) x)` as a section of `E` preserves smoothness:
`TauCeti.iteratedPointTwistDiv` of a section that is `C^n` at `z₀ ≠ x` is `C^n` at `z₀`. -/
theorem contMDiffAt_iteratedPointTwistDiv_section {x z₀ : X} (h : z₀ ≠ x) {m : ℕ}
    {τ : ∀ z, (iteratedPointTwistCore F E x m).Fiber z}
    (hτ : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n (fun z ↦ TotalSpace.mk' F z (τ z)) z₀) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n
      (fun z ↦ TotalSpace.mk' F z (iteratedPointTwistDiv F E x m z (τ z))) z₀ :=
  (contMDiffAt_iteratedPointTwist_section_iff_of_ne h).1 hτ

/-- A section smooth off `x` with pole of order at most `m + 1` lifts to a smooth section of
`E((m + 1) x)`. The pole bound asks only that the product with the corresponding power of the
centred coordinate extend smoothly across `x`. The original value at `x` is immaterial. -/
theorem exists_contMDiff_iteratedPointTwist_of_pole {x : X} {m : ℕ} {σ ρ : ∀ z, E z}
    (hσ : ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n (fun z ↦ TotalSpace.mk' F z (σ z)) {x}ᶜ)
    (hρ : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n (fun z ↦ TotalSpace.mk' F z (ρ z)) x)
    (hρσ : ∀ᶠ z in 𝓝[≠] x, ρ z = pointTwistCoord x z ^ (m + 1) • σ z) :
    ∃ τ : ∀ z, (iteratedPointTwistCore F E x m).Fiber z,
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) n (fun z ↦ TotalSpace.mk' F z (τ z)) ∧
      ∀ z, z ≠ x → iteratedPointTwistDiv F E x m z (τ z) = σ z := by
  classical
  have : T1Space X := ChartedSpace.t1Space ℂ X
  let T := iteratedPointTwistCore F E x m
  let e := trivializationAt F E x
  let τ : ∀ z, T.Fiber z := fun z ↦ if h : z = x then (e ⟨x, ρ x⟩).2
    else ((iteratedPointTwistDiv_bijective (F := F) (E := E) h m).2 (σ z)).choose
  have ht (z : X) (h : z ≠ x) : iteratedPointTwistDiv F E x m z (τ z) = σ z := by
    rw [show τ z = _ from dite_eq_right h]
    exact ((iteratedPointTwistDiv_bijective h m).2 (σ z)).choose_spec
  refine ⟨τ, fun z ↦ ?_, ht⟩
  by_cases hz : z = x
  · subst z
    rw [contMDiffAt_section_iff] at hρ ⊢
    refine hρ.congr_of_eventuallyEq ?_
    rw [EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
    constructor
    · filter_upwards [hρσ, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((trivializationAt F T.Fiber x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F T.Fiber x))] with z he hn hb
      have hz : z ≠ x := hn
      refine (pointTwistCoord_pow_smul_trivializationAt_iteratedPointTwistDiv hb hz
        (τ z)).symm.trans ?_
      rw [ht z hz, he]
      unfold T at hb
      rw [iteratedPointTwistCore_trivializationAt_baseSet] at hb
      rw [← (trivializationAt F E x).continuousLinearMapAt_apply_of_mem ℂ hb.1, ← map_smul,
        (trivializationAt F E x).continuousLinearMapAt_apply_of_mem ℂ hb.1]
    · change (trivializationAt F T.Fiber x ⟨x, τ x⟩).2 = (e ⟨x, ρ x⟩).2
      rw [show τ x = _ from dite_eq_left rfl]
      exact (congrArg Prod.snd (T.localTrivAt_apply_mk x (e ⟨x, ρ x⟩).2) :
        _ = ((x, (e ⟨x, ρ x⟩).2) : X × F).2)
  · apply (contMDiffAt_iteratedPointTwist_section_iff_of_ne hz).2
    refine (hσ.contMDiffAt (isOpen_compl_singleton.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    rw [ht y hy]

variable [IsManifold 𝓘(ℂ) n X] [ContMDiffVectorBundle n F E 𝓘(ℂ)]

/-- **The iterated point twists of a holomorphic bundle are holomorphic.** The coordinate changes
of `E((m + 1) x)` are `C^n` over `𝓘(ℂ)` when those of `E` are, since point twists of `C^n` bundles
are `C^n` (`TauCeti.signedPointTwistCore.isContMDiff`). -/
instance iteratedPointTwistCore.isContMDiff (x : X) (m : ℕ) :
    (iteratedPointTwistCore F E x m).IsContMDiff 𝓘(ℂ) n := by
  induction m with
  | zero => exact signedPointTwistCore.isContMDiff x true
  | succ m ih =>
    rw [iteratedPointTwistCore_succ]
    exact signedPointTwistCore.isContMDiff (E := (iteratedPointTwistCore F E x m).Fiber) x true

end TauCeti
