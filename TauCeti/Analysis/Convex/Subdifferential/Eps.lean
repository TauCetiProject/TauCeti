/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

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
* `TauCeti.mem_epsSubdifferential_iff_of_mem_subdifferential`: a subgradient of `f` at `x` is an
  `ε`-subgradient at `z` exactly when `f z` exceeds the affine minorant it defines by at most `ε`.
* `TauCeti.exists_mem_epsSubdifferential_of_forall_add_le`: for `ε > 0`, the slope of an affine
  minorant of a function that is finite somewhere is an `ε`-subgradient at some point.
* `Convex.epsSubdifferential_nonempty`: on a locally convex space, a lower semicontinuous convex
  function has, for every `ε > 0`, an `ε`-subgradient in the continuous dual at each point where
  it is finite.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren der mathematischen Wissenschaften 306, Springer, 1993, Chapter XI, Definition 1.1.1,
  p. 92, and §4.2 for the transport of subgradients to nearby points.
-/

public section

open Set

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

/-- **Transporting subgradients.** A subgradient `y` of `f` at `x` is an `ε`-subgradient of `f` at
`z` exactly when the value at `z` of the affine minorant `f x + B (· - x) y` is within `ε` of
`f z`. -/
theorem mem_epsSubdifferential_iff_of_mem_subdifferential {z : E}
    (h : y ∈ subdifferential B f x) :
    y ∈ epsSubdifferential B ε f z ↔ f z ≤ f x + ((B (z - x) y + ε : ℝ) : EReal) := by
  have hbot := apply_ne_bot_of_mem_subdifferential B h
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x = a :=
    ⟨_, (EReal.coe_toReal (ne_top_of_mem_subdifferential B h) (hbot x)).symm⟩
  have hsub (w : E) : B (w - x) y = B (w - z) y + B (z - x) y := by
    rw [← LinearMap.add_apply, ← map_add, sub_add_sub_cancel]
  rw [ha, ← EReal.coe_add]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b : ℝ, f z = b :=
      ⟨_, (EReal.coe_toReal (ne_top_of_mem_epsSubdifferential B hz) (hbot z)).symm⟩
    have hx := add_le_of_mem_epsSubdifferential B hz x
    have h0 := hsub x
    rw [sub_self, map_zero, LinearMap.zero_apply] at h0
    rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    rw [hb, EReal.coe_le_coe_iff]
    linarith
  · have htop : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hz
    obtain ⟨b, hb⟩ : ∃ b : ℝ, f z = b := ⟨_, (EReal.coe_toReal htop (hbot z)).symm⟩
    refine (mem_epsSubdifferential_iff B).2 ⟨hbot z, htop, fun w ↦ ?_⟩
    refine le_trans ?_ (add_le_of_mem_subdifferential B h w)
    rw [hb, EReal.coe_le_coe_iff] at hz
    rw [ha, hb, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsub w]
    linarith

/-- If the affine function `B · y + c` lies below `f`, and `f` is finite somewhere, then for every
`ε > 0` its slope `y` is an `ε`-subgradient of `f` at some point. -/
theorem exists_mem_epsSubdifferential_of_forall_add_le {c : ℝ}
    (hle : ∀ x, ((B x y + c : ℝ) : EReal) ≤ f x) (hdom : ∃ x, f x ≠ ⊤) (hε : 0 < ε) :
    ∃ x, y ∈ epsSubdifferential B ε f x := by
  have hbot (x : E) : f x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle x)
  -- An `ε`-minimizer of `f - B · y` on the effective domain has the required property.
  set S : Set ℝ := (fun x ↦ (f x).toReal - B x y) '' {x | f x ≠ ⊤}
  have hS : BddBelow S := by
    refine ⟨c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hle x
    rw [← EReal.coe_toReal hx (hbot x), EReal.coe_le_coe_iff] at h
    exact le_sub_iff_add_le'.2 h
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (Set.Nonempty.image _ hdom : S.Nonempty) hε
  refine ⟨x, (mem_epsSubdifferential_iff B).2 ⟨hbot x, hx, fun w ↦ ?_⟩⟩
  rcases eq_or_ne (f w) ⊤ with hw | hw
  · exact hw ▸ le_top
  have h : sInf S ≤ (f w).toReal - B w y := csInf_le hS ⟨w, hw, rfl⟩
  rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hw (hbot w), ← EReal.coe_add,
    EReal.coe_le_coe_iff, map_sub, LinearMap.sub_apply]
  linarith

/-- Let `E` be a locally convex space, paired with its continuous dual `StrongDual ℝ E` by the
canonical pairing `(topDualPairing ℝ E).flip`. A lower semicontinuous convex function `f` on `E` has
an `ε`-subgradient in `StrongDual ℝ E` at each point where it is finite, for every `ε > 0`. -/
theorem _root_.Convex.epsSubdifferential_nonempty [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) {x : E}
    (hxbot : f x ≠ ⊥) (hx : f x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    (epsSubdifferential (topDualPairing ℝ E).flip ε f x).Nonempty := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x = a := ⟨_, (EReal.coe_toReal hx hxbot).symm⟩
  have ht : ((a - ε : ℝ) : EReal) < f x := by
    rw [ha, EReal.coe_lt_coe_iff]
    exact sub_lt_self _ hε
  obtain ⟨ℓ, c, hle, heq⟩ := exists_affine_le_of_lt hf hlsc
    (hf.apply_ne_bot_of_lowerSemicontinuousAt (hlsc x) hxbot hx) ht
  refine ⟨ℓ, (mem_epsSubdifferential_iff _).2 ⟨hxbot, hx, fun w ↦ le_trans ?_ (hle w)⟩⟩
  rw [ha, ← EReal.coe_add, EReal.coe_le_coe_iff, LinearMap.flip_apply, topDualPairing_apply,
    map_sub]
  linarith

end TauCeti
