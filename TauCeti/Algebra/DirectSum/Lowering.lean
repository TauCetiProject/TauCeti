/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Data.Finsupp.Order

/-!
# Additive maps which lower degrees

Let `ℳ` and `𝓝` be internal decompositions with index types `κ` and `ι`, and let `σ : ι → κ`. This
file is about additive maps `g` which carry `ℳ (σ i)` into `𝓝 i` for every `i`, and vanish on the
summands `ℳ k` with `k` outside the range of `σ`. Such a map commutes with the homogeneous
projections: the component of `g x` in degree `i` is `g` of the component of `x` in degree `σ i`.
This is the counterpart of `DirectSum.map_decompose_shift`, where the reindexing goes from the
degrees of the source to those of the target and every summand of the source is carried along.

The main example is a map which lowers a multidegree in `I →₀ ℕ` by a unit vector `single i 1`, and
vanishes in the multidegrees `ν` with `ν i = 0`, such as a derivative with respect to the `i`th
variable. The `n`th iterate of such a map vanishes in multidegree `ν` for `n > ν i`.

## Main results

* `DirectSum.decompose_map_of_comap`: the components of `g x`, for a general reindexing `σ`.
* `DirectSum.decompose_map_of_lower`: the case of a map lowering a multidegree by `single i 1`.
* `DirectSum.iterate_eq_zero_of_mem_of_lower`: the vanishing of the iterates of such a map.
-/

public section

namespace DirectSum

/-- Let `g` be an additive map which carries the summand `ℳ (σ i)` of one internal decomposition
into the summand `𝓝 i` of another for every `i`, and vanishes on the summands `ℳ k` with `k` outside
the range of `σ`. Then the component of `g x` in degree `i` is `g` of the component of `x` in degree
`σ i`. The map `σ` need not be injective. -/
theorem decompose_map_of_comap {ι κ M N S T F : Type*}
    [DecidableEq ι] [DecidableEq κ] [AddCommMonoid M] [AddCommMonoid N]
    [SetLike S M] [AddSubmonoidClass S M] [SetLike T N] [AddSubmonoidClass T N]
    [FunLike F M N] [AddMonoidHomClass F M N]
    (ℳ : κ → S) [Decomposition ℳ] (𝓝 : ι → T) [Decomposition 𝓝] (g : F) (σ : ι → κ)
    (hg : ∀ i x, x ∈ ℳ (σ i) → g x ∈ 𝓝 i) (hg0 : ∀ k ∉ Set.range σ, ∀ x ∈ ℳ k, g x = 0)
    (i : ι) (x : M) :
    (decompose 𝓝 (g x) i : N) = g (decompose ℳ x (σ i)) := by
  induction x using Decomposition.inductionOn ℳ with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous k x =>
    by_cases hk : k = σ i
    · subst hk
      rw [decompose_of_mem_same ℳ x.property, decompose_of_mem_same 𝓝 (hg i _ x.property)]
    · rw [decompose_of_mem_ne ℳ x.property hk, map_zero]
      by_cases h : k ∈ Set.range σ
      · obtain ⟨j, rfl⟩ := h
        exact decompose_of_mem_ne 𝓝 (hg j _ x.property) (ne_of_apply_ne σ hk)
      · simp [hg0 k h _ x.property]

variable {I M S F : Type*} [SetLike S M] [FunLike F M M] {i : I}

/-- If an additive map lowers the multidegree by `single i 1`, and vanishes in the multidegrees `ν`
with `ν i = 0`, then the component of `g x` in multidegree `ν` is `g` of the component of `x` in
multidegree `ν + single i 1`. -/
theorem decompose_map_of_lower [DecidableEq I] [AddCommMonoid M] [AddSubmonoidClass S M]
    [AddMonoidHomClass F M M] (ℳ : (I →₀ ℕ) → S) [Decomposition ℳ] (g : F)
    (hg : ∀ ν x, x ∈ ℳ (ν + Finsupp.single i 1) → g x ∈ ℳ ν)
    (hg0 : ∀ ν x, ν i = 0 → x ∈ ℳ ν → g x = 0) (ν : I →₀ ℕ) (x : M) :
    (decompose ℳ (g x) ν : M) = g (decompose ℳ x (ν + Finsupp.single i 1)) := by
  refine decompose_map_of_comap ℳ ℳ g (· + Finsupp.single i 1) hg (fun μ hμ x hx => ?_) ν x
  refine hg0 μ x (by_contra fun h => hμ ⟨μ - Finsupp.single i 1, ?_⟩) hx
  exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))

/-- If a map preserving `0` lowers the multidegree by `single i 1`, and vanishes in the multidegrees
`ν` with `ν i = 0`, then its `n`th iterate vanishes in multidegree `ν` for `n > ν i`. -/
theorem iterate_eq_zero_of_mem_of_lower [Zero M] [ZeroHomClass F M M] (ℳ : (I →₀ ℕ) → S) (g : F)
    (hg : ∀ ν x, x ∈ ℳ (ν + Finsupp.single i 1) → g x ∈ ℳ ν)
    (hg0 : ∀ ν x, ν i = 0 → x ∈ ℳ ν → g x = 0) {n : ℕ} {ν : I →₀ ℕ} (hn : ν i < n) {x : M}
    (hx : x ∈ ℳ ν) : g^[n] x = 0 := by
  induction n generalizing ν x with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : ν i = 0
    · rw [hg0 ν x h0 hx, iterate_map_zero]
    · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
        ⟨ν - Finsupp.single i 1, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))).symm⟩
      exact ih (by simpa using hn) (hg μ x hx)

end DirectSum
