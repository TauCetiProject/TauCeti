/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Fejér monotone sequences converge weakly

A sequence `x` in a Hilbert space is *Fejér monotone* with respect to a set `C` if
`‖x (n + 1) - c‖ ≤ ‖x n - c‖` for every `c ∈ C` and every `n`. If `C` is nonempty and contains
every weak sequential cluster point of `x`, then `x` converges weakly to a point of `C`. This is
the convergence principle behind the Krasnosel'skii–Mann, proximal point and Douglas–Rachford
iterations.

Weak convergence of `x` to `z` is stated as convergence of `toWeakSpace 𝕜 E ∘ x` to
`toWeakSpace 𝕜 E z` in Mathlib's weak topology `WeakSpace 𝕜 E`.

## Main results

* `TauCeti.eq_of_tendsto_toWeakSpace_of_tendsto_norm_sub`: if a family `x` in an inner product
  space converges weakly to `z₁` along a filter `l₁` and to `z₂` along a filter `l₂`, both finer
  than `l`, and `‖x i - z₁‖` and `‖x i - z₂‖` converge along `l`, then `z₁ = z₂`.
* `TauCeti.exists_tendsto_toWeakSpace_of_tendsto_norm_sub`: a sequence in a Hilbert space such
  that `‖x n - c‖` converges for every point `c` of a nonempty set `C` containing all its weak
  sequential cluster points converges weakly to a point of `C`.
* `TauCeti.exists_weakTendsto_of_fejer`: a sequence in a Hilbert space that is Fejér monotone with
  respect to a nonempty set `C` containing all its weak sequential cluster points converges
  weakly to a point of `C`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017: Lemma 2.47, p. 38, and
  Theorem 5.5, p. 92.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace TauCeti

/-- Nonnegative errors bounded by the decrease in squared distance to a point are summable. -/
theorem summable_of_norm_sub_sq_add_le {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    {p : E} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∀ n, ‖x (n + 1) - p‖ ^ 2 + a n ≤ ‖x n - p‖ ^ 2) : Summable a := by
  refine summable_of_sum_range_le (c := ‖x 0 - p‖ ^ 2) ha fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, a k
      ≤ ∑ k ∈ Finset.range n, (‖x k - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ le_sub_iff_add_le'.mpr (h k)
    _ = ‖x 0 - p‖ ^ 2 - ‖x n - p‖ ^ 2 := Finset.sum_range_sub' (fun k ↦ ‖x k - p‖ ^ 2) n
    _ ≤ ‖x 0 - p‖ ^ 2 := sub_le_self _ (sq_nonneg _)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If a family `x` in an inner product space converges weakly to `z₁` along a filter `l₁` and to
`z₂` along a filter `l₂`, where `l₁` and `l₂` are nontrivial and finer than `l`, and if
`‖x i - z₁‖` and `‖x i - z₂‖` converge along `l`, then `z₁ = z₂`. For sequences: two weak
sequential cluster points `z₁`, `z₂` such that the distances to `z₁` and to `z₂` converge
coincide. -/
theorem eq_of_tendsto_toWeakSpace_of_tendsto_norm_sub {ι : Type*} {l l₁ l₂ : Filter ι} [l₁.NeBot]
    [l₂.NeBot] (hl₁ : l₁ ≤ l) (hl₂ : l₂ ≤ l) {x : ι → E} {z₁ z₂ : E} {a₁ a₂ : ℝ}
    (hx₁ : Tendsto (fun i ↦ toWeakSpace 𝕜 E (x i)) l₁ (𝓝 (toWeakSpace 𝕜 E z₁)))
    (hx₂ : Tendsto (fun i ↦ toWeakSpace 𝕜 E (x i)) l₂ (𝓝 (toWeakSpace 𝕜 E z₂)))
    (hz₁ : Tendsto (fun i ↦ ‖x i - z₁‖) l (𝓝 a₁)) (hz₂ : Tendsto (fun i ↦ ‖x i - z₂‖) l (𝓝 a₂)) :
    z₁ = z₂ := by
  -- The pairing with `z₁ - z₂` is an affine combination of the two squared distances.
  have hpair : ∀ y : E, RCLike.re ⟪z₁ - z₂, y⟫_𝕜 =
      (‖y - z₂‖ ^ 2 - ‖y - z₁‖ ^ 2 - ‖z₂‖ ^ 2 + ‖z₁‖ ^ 2) / 2 := fun y ↦ by
    rw [@norm_sub_sq 𝕜, @norm_sub_sq 𝕜, inner_sub_left, map_sub, ← inner_conj_symm y z₁,
      ← inner_conj_symm y z₂, RCLike.conj_re, RCLike.conj_re]
    ring
  have hlim : Tendsto (fun i ↦ RCLike.re ⟪z₁ - z₂, x i⟫_𝕜) l
      (𝓝 ((a₂ ^ 2 - a₁ ^ 2 - ‖z₂‖ ^ 2 + ‖z₁‖ ^ 2) / 2)) := by
    simp only [hpair]
    exact ((((hz₂.pow 2).sub (hz₁.pow 2)).sub_const _).add_const _).div_const _
  have hweak : ∀ {l' : Filter ι} {z : E},
      Tendsto (fun i ↦ toWeakSpace 𝕜 E (x i)) l' (𝓝 (toWeakSpace 𝕜 E z)) →
      Tendsto (fun i ↦ RCLike.re ⟪z₁ - z₂, x i⟫_𝕜) l' (𝓝 (RCLike.re ⟪z₁ - z₂, z⟫_𝕜)) := fun h ↦
    tendsto_toWeakSpace_iff_forall_re_eval_tendsto.1 h (innerSL 𝕜 (z₁ - z₂))
  have h₁ := tendsto_nhds_unique (hweak hx₁) (hlim.mono_left hl₁)
  have h₂ := tendsto_nhds_unique (hweak hx₂) (hlim.mono_left hl₂)
  have hzero : ‖z₁ - z₂‖ ^ 2 = 0 := by
    rw [← @inner_self_eq_norm_sq 𝕜, inner_sub_right, map_sub, h₁, h₂, sub_self]
  exact sub_eq_zero.1 (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hzero))

variable [CompleteSpace E]

/-- Let `x` be a sequence in a Hilbert space and `C` a nonempty set such that `‖x n - c‖`
converges for every `c ∈ C` and every weak sequential cluster point of `x` lies in `C`. Then `x`
converges weakly to a point of `C`. -/
theorem exists_tendsto_toWeakSpace_of_tendsto_norm_sub {C : Set E} (hC : C.Nonempty) {x : ℕ → E}
    (hnorm : ∀ c ∈ C, ∃ a : ℝ, Tendsto (fun n ↦ ‖x n - c‖) atTop (𝓝 a))
    (hclu : ∀ (φ : ℕ → ℕ) (z : E), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (x (φ n))) atTop (𝓝 (toWeakSpace 𝕜 E z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E z)) := by
  have hsurj := surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := 𝕜) (F := E)
  -- The sequence is bounded, since its distance to a point of `C` converges.
  obtain ⟨c, hc⟩ := hC
  obtain ⟨a, ha⟩ := hnorm c hc
  have hbdd : Bornology.IsBounded (range x) := by
    obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ ha))
    refine isBounded_iff_forall_norm_le.2 ⟨R + ‖c‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := hR _ ⟨n, rfl⟩
    rw [norm_norm] at h
    linarith [norm_le_norm_sub_add (x n) c]
  obtain ⟨z, φ, hφ, hz⟩ := tendsto_subseq_toWeakSpace_of_isBounded hsurj hbdd
  have hzC : z ∈ C := hclu φ z hφ hz
  refine ⟨z, hzC, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  -- Every subsequence has a further subsequence converging weakly, and its limit is `z`.
  obtain ⟨χ, -, hχ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨z', ψ, hψ, hz'⟩ := tendsto_subseq_toWeakSpace_of_isBounded hsurj
    (hbdd.subset (range_comp_subset_range (ns ∘ χ) x))
  have hz'C : z' ∈ C := hclu (ns ∘ χ ∘ ψ) z' (hχ.comp hψ) hz'
  obtain ⟨a₁, ha₁⟩ := hnorm z' hz'C
  obtain ⟨a₂, ha₂⟩ := hnorm z hzC
  have heq : z' = z := eq_of_tendsto_toWeakSpace_of_tendsto_norm_sub (𝕜 := 𝕜)
    (l₁ := map (ns ∘ χ ∘ ψ) atTop) (l₂ := map φ atTop) (hχ.comp hψ).tendsto_atTop
    hφ.tendsto_atTop (tendsto_map'_iff.2 hz') (tendsto_map'_iff.2 hz) ha₁ ha₂
  exact ⟨χ ∘ ψ, heq ▸ hz'⟩

/-- **Fejér monotone sequences converge weakly.** Let `x` be a sequence in a Hilbert space that is
Fejér monotone with respect to a nonempty set `C`, that is `‖x (n + 1) - c‖ ≤ ‖x n - c‖` for all
`c ∈ C` and all `n`. If every weak sequential cluster point of `x` lies in `C`, then `x` converges
weakly to a point of `C`. -/
theorem exists_weakTendsto_of_fejer {C : Set E} (hC : C.Nonempty) {x : ℕ → E}
    (hfej : ∀ c ∈ C, ∀ n, ‖x (n + 1) - c‖ ≤ ‖x n - c‖)
    (hclu : ∀ (φ : ℕ → ℕ) (z : E), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (x (φ n))) atTop (𝓝 (toWeakSpace 𝕜 E z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E z)) :=
  exists_tendsto_toWeakSpace_of_tendsto_norm_sub hC (fun c hc ↦ ⟨_, tendsto_atTop_ciInf
    (antitone_nat_of_succ_le (hfej c hc)) ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _⟩⟩) hclu

end TauCeti
