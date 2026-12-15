/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# The `ε`-subdifferential

Let `E` and `F` be real vector spaces paired by `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` and let `f : E → EReal`.
For `ε ≥ 0`, a point `y : F` is an *`ε`-subgradient* of `f` at `x` when `f x` is finite and
`f x + B (x' - x) y - ε ≤ f x'` for every `x'`; these form the *`ε`-subdifferential*
`epsSubdifferential B ε f x`. At `ε = 0` it is the subdifferential, it grows with `ε`, and it is
empty wherever `f` is infinite.

## Main definitions

* `TauCeti.epsSubdifferential B ε f x`: the `ε`-subdifferential of `f` at `x`.

## Main results

* `TauCeti.epsSubdifferential_zero`: the `0`-subdifferential is the subdifferential.
* `TauCeti.epsSubdifferential_mono`: the `ε`-subdifferential grows with `ε`.
* `TauCeti.epsSubdifferential_eq_empty_of_eq_bot`, `TauCeti.epsSubdifferential_eq_empty_of_eq_top`:
  it is empty where `f` takes the value `⊥` or `⊤`.
* `TauCeti.epsSubdifferential_nonempty`: on a locally convex space, a lower semicontinuous convex
  function has, for every `ε > 0`, an `ε`-subgradient in the continuous dual at each point where
  it is finite.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren der mathematischen Wissenschaften 306, Springer, 1993, Chapter XI, Definition 1.1.1,
  p. 92.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The `ε`-subdifferential of `f : E → EReal` at `x` with respect to the pairing `B`: the set
of `y : F` such that `f x` is finite and `f x + B (x' - x) y - ε ≤ f x'` for every `x'`. -/
def epsSubdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (ε : ℝ) (f : E → EReal) (x : E) : Set F :=
  {y | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x'}

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {ε ε' : ℝ} {f : E → EReal} {x : E} {y : F}

/-- The defining condition for an `ε`-subgradient. -/
@[simp]
theorem mem_epsSubdifferential_iff :
    y ∈ epsSubdifferential B ε f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x' :=
  Iff.rfl

/-- A function has an `ε`-subgradient at `x` only if it does not take the value `⊥` there. -/
theorem ne_bot_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B ε f x) : f x ≠ ⊥ :=
  h.1

/-- A function has an `ε`-subgradient at `x` only if it does not take the value `⊤` there. -/
theorem ne_top_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B ε f x) : f x ≠ ⊤ :=
  h.2.1

/-- The `ε`-subgradient inequality. -/
theorem add_le_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B ε f x) (x' : E) :
    f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x' :=
  h.2.2 x'

/-- A function with an `ε`-subgradient somewhere never takes the value `⊥`: the affine minorant
through the `ε`-subgradient is real everywhere. -/
theorem apply_ne_bot_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B ε f x) (x' : E) :
    f x' ≠ ⊥ := by
  intro hx'
  have h' := add_le_of_mem_epsSubdifferential B h x'
  rw [hx', le_bot_iff, EReal.add_eq_bot_iff] at h'
  exact h'.elim (ne_bot_of_mem_epsSubdifferential B h) (EReal.coe_ne_bot _)

/-- An `ε`-subgradient exists only for `0 ≤ ε`. -/
theorem nonneg_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B ε f x) : 0 ≤ ε := by
  have h' := add_le_of_mem_epsSubdifferential B h x
  rw [← EReal.coe_toReal (ne_top_of_mem_epsSubdifferential B h)
    (ne_bot_of_mem_epsSubdifferential B h), ← EReal.coe_add, EReal.coe_le_coe_iff, sub_self,
    map_zero, LinearMap.zero_apply] at h'
  linarith

/-- The `ε`-subdifferential is empty where the function takes the value `⊥`. -/
theorem epsSubdifferential_eq_empty_of_eq_bot (h : f x = ⊥) : epsSubdifferential B ε f x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ ne_bot_of_mem_epsSubdifferential B hy h

/-- The `ε`-subdifferential is empty where the function takes the value `⊤`. -/
theorem epsSubdifferential_eq_empty_of_eq_top (h : f x = ⊤) : epsSubdifferential B ε f x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ ne_top_of_mem_epsSubdifferential B hy h

/-- The `0`-subdifferential is the subdifferential. -/
@[simp]
theorem epsSubdifferential_zero : epsSubdifferential B 0 f x = subdifferential B f x := by
  ext y
  simp

/-- The `ε`-subdifferential grows with `ε`. -/
@[gcongr]
theorem epsSubdifferential_mono (h : ε ≤ ε') :
    epsSubdifferential B ε f x ⊆ epsSubdifferential B ε' f x := fun _ hy ↦
  ⟨hy.1, hy.2.1, fun x' ↦ (add_le_add_right (EReal.coe_le_coe_iff.2 (by linarith)) _).trans
    (hy.2.2 x')⟩

/-- For `ε ≥ 0`, every subgradient is an `ε`-subgradient. -/
theorem subdifferential_subset_epsSubdifferential (h : 0 ≤ ε) :
    subdifferential B f x ⊆ epsSubdifferential B ε f x :=
  by simpa using epsSubdifferential_mono B (f := f) (x := x) h

/-- Let `E` be a locally convex space, paired with its continuous dual `StrongDual ℝ E` by the
canonical pairing `(topDualPairing ℝ E).flip`. A lower semicontinuous convex function `f` on `E` has
an `ε`-subgradient in `StrongDual ℝ E` at each point where it is finite, for every `ε > 0`. -/
theorem epsSubdifferential_nonempty [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {x : E}
    (hxbot : f x ≠ ⊥) (hx : f x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    (epsSubdifferential (topDualPairing ℝ E).flip ε f x).Nonempty := by
  -- If `f v = ⊥`, then `f = ⊥` on the segment from `v` to `x`, hence at `x` by semicontinuity.
  have hbot (v : E) : f v ≠ ⊥ := fun hv ↦ by
    have hc : Tendsto (fun t : ℝ ↦ x + t • (v - x)) (𝓝[>] 0) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ ↦ x + t • (v - x)).tendsto' 0 x (by simp))
    obtain ⟨t, ht, ht0, ht1⟩ := ((hc.eventually (hlsc x ⊥ (bot_lt_iff_ne_bot.2 hxbot))).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ht.ne' (hf.apply_add_smul_eq_bot_of_convex_epigraph (EReal.le_coe_toReal hx)
      (by simpa using hv) ht0 (t := 1) ht1.le)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x = a := ⟨_, (EReal.coe_toReal hx hxbot).symm⟩
  have ht : ((a - ε : ℝ) : EReal) < f x := by
    rw [ha, EReal.coe_lt_coe_iff]
    exact sub_lt_self _ hε
  obtain ⟨ℓ, c, hle, heq⟩ := exists_affine_le_of_lt hf hlsc hbot ht
  refine ⟨ℓ, (mem_epsSubdifferential_iff _).2 ⟨hxbot, hx, fun w ↦ le_trans ?_ (hle w)⟩⟩
  rw [ha, ← EReal.coe_add, EReal.coe_le_coe_iff, LinearMap.flip_apply, topDualPairing_apply,
    map_sub]
  linarith

end TauCeti
