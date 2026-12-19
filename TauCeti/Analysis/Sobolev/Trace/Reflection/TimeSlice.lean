/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Finite reflection across an initial time slice

A relatively open subset of the future half-space need not contain a uniform slab around
its initial data. Below the initial time we can nevertheless extend a function wherever
all the samples in the reflection formula belong to its domain.

* `TauCeti.HalfSpaceExtension.timeReflection` translates Hestenes' finite reflection
  `TauCeti.HalfSpaceExtension.halfSpaceReflection` to the slice at time `t₀`. The order `k`
  uses `k + 1` samples, so even the continuous extension uses one sample.
* `TauCeti.HalfSpaceExtension.timeReflectionDomain` records exactly the points where those
  samples are available. It is open for relatively open data, and the reflection on it
  is independent of the input outside the data.
* `ContDiffOn.timeReflection` gives joint regularity in time and space up to order `k`
  throughout this open set, including across the initial slice.

## References

* M. R. Hestenes, *Extension of the range of a differentiable function*,
  Duke Math. J. 8 (1941), 183–192.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti.HalfSpaceExtension

variable {E F : Type*} {t₀ : ℝ} {k : ℕ} {D W : Set (ℝ × E)} {p : ℝ × E}

/-! ### Domain of the reflection -/

/-- The domain sampled by order-`k` reflection from `D` across time `t₀`. Each sampling map
folds time about `t₀`, leaving it fixed above the slice and sending `t₀ - s` to
`t₀ + s / (j + 1)` below the slice. -/
def timeReflectionDomain (t₀ : ℝ) (k : ℕ) (D : Set (ℝ × E)) : Set (ℝ × E) :=
  {p | ∀ j : Fin (k + 1), (max p.1 (t₀ + higherReflectionNode j * (p.1 - t₀)), p.2) ∈ D}

/-- Membership requires every folded point to lie in the data domain. -/
theorem mem_timeReflectionDomain_iff :
    p ∈ timeReflectionDomain t₀ k D ↔
      ∀ j : Fin (k + 1), (max p.1 (t₀ + higherReflectionNode j * (p.1 - t₀)), p.2) ∈ D :=
  Iff.rfl

/-- At or after the initial time the domain is unchanged. -/
@[simp]
theorem mem_timeReflectionDomain_of_le (hp : t₀ ≤ p.1) :
    p ∈ timeReflectionDomain t₀ k D ↔ p ∈ D := by
  have h (j : Fin (k + 1)) : t₀ + higherReflectionNode j * (p.1 - t₀) ≤ p.1 :=
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (higherReflectionNode_neg j).le (sub_nonneg.mpr hp))).trans hp
  simp [mem_timeReflectionDomain_iff, max_eq_left (h _)]

/-- Each reflection node sends a time strictly before the slice to one strictly after it. -/
theorem lt_add_higherReflectionNode_mul (j : Fin k) {s : ℝ} (hs : s < t₀) :
    t₀ < t₀ + higherReflectionNode j * (s - t₀) :=
  lt_add_of_pos_right t₀ (mul_pos_of_neg_of_neg (higherReflectionNode_neg j) (sub_neg.mpr hs))

/-- Before the initial time the domain is determined by the reflected samples. -/
@[simp]
theorem mem_timeReflectionDomain_of_lt (hp : p.1 < t₀) :
    p ∈ timeReflectionDomain t₀ k D ↔
      ∀ j : Fin (k + 1), (t₀ + higherReflectionNode j * (p.1 - t₀), p.2) ∈ D := by
  have h (j : Fin (k + 1)) : p.1 ≤ t₀ + higherReflectionNode j * (p.1 - t₀) :=
    (hp.trans (lt_add_higherReflectionNode_mul j hp)).le
  simp only [mem_timeReflectionDomain_iff, max_eq_right (h _)]

/-- Reflection adds no new points in the future half-space. -/
theorem timeReflectionDomain_inter_Ici_prod (hD : D ⊆ Ici t₀ ×ˢ univ) (k : ℕ) :
    timeReflectionDomain t₀ k D ∩ (Ici t₀ ×ˢ univ) = D := by
  ext p
  exact ⟨fun hp ↦ (mem_timeReflectionDomain_of_le hp.2.1).mp hp.1,
    fun hp ↦ ⟨(mem_timeReflectionDomain_of_le (hD hp).1).mpr hp, hD hp⟩⟩

/-- The full sampling domain is open whenever the original domain is relatively open in
the closed future half-space. -/
theorem isOpen_timeReflectionDomain [TopologicalSpace E] (t₀ : ℝ) (k : ℕ) (hW : IsOpen W) :
    IsOpen (timeReflectionDomain t₀ k ((Ici t₀ ×ˢ univ) ∩ W)) := by
  let T (j : Fin (k + 1)) (p : ℝ × E) :=
    (max p.1 (t₀ + higherReflectionNode j * (p.1 - t₀)), p.2)
  have hT (j : Fin (k + 1)) (p : ℝ × E) : T j p ∈ Ici t₀ ×ˢ univ := by
    refine ⟨?_, mem_univ _⟩
    rcases le_or_gt t₀ p.1 with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (lt_add_higherReflectionNode_mul j h).le
  have heq : timeReflectionDomain t₀ k ((Ici t₀ ×ˢ univ) ∩ W) = ⋂ j, T j ⁻¹' W := by
    ext p
    simp only [mem_timeReflectionDomain_iff, mem_iInter, mem_preimage]
    exact ⟨fun h j ↦ (h j).2, fun h j ↦ ⟨hT j p, h j⟩⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ hW.preimage (by unfold T; fun_prop)

/-! ### Reflection of functions -/

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × E → F}

/-- The order-`k` reflection of `f` across time `t₀`, using the `k + 1` Vandermonde weights
that match derivatives of orders zero through `k`. -/
def timeReflection (t₀ : ℝ) (k : ℕ) (f : ℝ × E → F) (p : ℝ × E) : F :=
  halfSpaceReflection (k + 1) (fun q ↦ f (t₀ + q.1, q.2)) (p.1 - t₀, p.2)

/-- In coordinates centred at the initial time, this is the standard half-space reflection. -/
theorem timeReflection_eq_halfSpaceReflection (t₀ : ℝ) (k : ℕ) (f : ℝ × E → F) :
    timeReflection t₀ k f = fun p ↦
      halfSpaceReflection (k + 1) (fun q ↦ f (t₀ + q.1, q.2)) (p.1 - t₀, p.2) :=
  (rfl)

/-- On each time line, reflection is the translated one-variable higher reflection. -/
theorem timeReflection_apply (t₀ : ℝ) (k : ℕ) (f : ℝ × E → F) (p : ℝ × E) :
    timeReflection t₀ k f p =
      higherReflection (k + 1) (fun t ↦ f (t₀ + t, p.2)) (p.1 - t₀) :=
  halfSpaceReflection_apply (k + 1) (fun q ↦ f (t₀ + q.1, q.2)) (p.1 - t₀, p.2)

/-- Time reflection is additive in the input. -/
theorem timeReflection_add (t₀ : ℝ) (k : ℕ) (f g : ℝ × E → F) :
    timeReflection t₀ k (f + g) = timeReflection t₀ k f + timeReflection t₀ k g := by
  funext p
  exact congrFun (halfSpaceReflection_add (k + 1) (fun q ↦ f (t₀ + q.1, q.2))
    (fun q ↦ g (t₀ + q.1, q.2))) (p.1 - t₀, p.2)

/-- Time reflection commutes with real scalar multiplication. -/
theorem timeReflection_smul (t₀ : ℝ) (k : ℕ) (c : ℝ) (f : ℝ × E → F) :
    timeReflection t₀ k (c • f) = c • timeReflection t₀ k f := by
  funext p
  exact congrFun (halfSpaceReflection_smul (k + 1) c (fun q ↦ f (t₀ + q.1, q.2)))
    (p.1 - t₀, p.2)

/-- Reflection agrees with the input throughout the future half-space. -/
@[simp]
theorem timeReflection_of_le (k : ℕ) (f : ℝ × E → F) (hp : t₀ ≤ p.1) :
    timeReflection t₀ k f p = f p := by
  simp [timeReflection_apply, sub_nonneg.mpr hp]

/-- The finite sampling formula at earlier times. -/
@[simp]
theorem timeReflection_of_lt (k : ℕ) (f : ℝ × E → F) (hp : p.1 < t₀) :
    timeReflection t₀ k f p = ∑ j : Fin (k + 1), higherReflectionCoeff (k + 1) j •
      f (t₀ + higherReflectionNode j * (p.1 - t₀), p.2) := by
  simp only [timeReflection_apply, higherReflection_of_neg _ _ (sub_neg.mpr hp),
    higherReflectionLower_apply]

/-- The extension depends only on values on the data domain. -/
theorem _root_.Set.EqOn.timeReflection (h : EqOn f g D) (t₀ : ℝ) (k : ℕ) :
    EqOn (timeReflection t₀ k f) (timeReflection t₀ k g) (timeReflectionDomain t₀ k D) := by
  intro p hp
  rcases le_or_gt t₀ p.1 with ht | ht
  · simpa only [timeReflection_of_le _ _ ht] using h ((mem_timeReflectionDomain_of_le ht).mp hp)
  · rw [timeReflection_of_lt _ _ ht, timeReflection_of_lt _ _ ht]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg (_ • ·) (h ((mem_timeReflectionDomain_of_lt ht).mp hp j))

/-- Constant data are their own reflection at every order. -/
@[simp]
theorem timeReflection_const (t₀ : ℝ) (k : ℕ) (c : F) :
    timeReflection t₀ k (fun _ : ℝ × E ↦ c) = fun _ ↦ c := by
  funext p
  rcases le_or_gt t₀ p.1 with ht | ht
  · exact timeReflection_of_le _ _ ht
  · rw [timeReflection_of_lt _ _ ht, ← Finset.sum_smul, sum_higherReflectionCoeff
      (Nat.succ_pos k), one_smul]

/-- Order zero is even reflection about the initial time. -/
theorem timeReflection_zero (t₀ : ℝ) (f : ℝ × E → F) (p : ℝ × E) :
    timeReflection t₀ 0 f p = f (t₀ + |p.1 - t₀|, p.2) := by
  rw [timeReflection_apply, higherReflection_one]

/-- The two samples in the first-order extension have weights `-3` and `4`. -/
theorem timeReflection_one_of_lt (f : ℝ × E → F) (hp : p.1 < t₀) :
    timeReflection t₀ 1 f p = (-3 : ℝ) • f (t₀ + (t₀ - p.1), p.2) +
      (4 : ℝ) • f (t₀ + (t₀ - p.1) / 2, p.2) := by
  simp only [timeReflection_apply, higherReflection_of_neg _ _ (sub_neg.mpr hp),
    one_add_one_eq_two, higherReflectionLower_two, neg_sub]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Even reflection of the time coordinate fails to be differentiable anywhere on the
initial slice, even though its input is smooth. -/
theorem not_differentiableAt_timeReflection_zero_fst (t₀ : ℝ) (x : E) :
    ¬ DifferentiableAt ℝ (timeReflection t₀ 0 Prod.fst) (t₀, x) := by
  intro h
  have ht : DifferentiableAt ℝ (fun s : ℝ ↦ (t₀ + s, x)) 0 := by fun_prop
  have hg : DifferentiableAt ℝ (fun s : ℝ ↦ timeReflection t₀ 0 Prod.fst (t₀ + s, x)) 0 :=
    DifferentiableAt.comp (g := timeReflection t₀ 0 (Prod.fst : ℝ × E → ℝ)) _
      (by simpa using h) ht
  apply not_differentiableAt_abs_zero
  simpa [timeReflection_zero] using hg.sub_const t₀

variable [HasContDiffBump (ℝ × E)]

/-- Joint regularity at the translated boundary, from the local half-space theorem. -/
private theorem contDiffAt_timeReflection_boundary {n : ℕ} (hn : n ≤ k) (hW : IsOpen W)
    (hf : ContDiffOn ℝ n f ((Ici t₀ ×ˢ univ) ∩ W)) {x : E} (hx : (t₀, x) ∈ W) :
    ContDiffAt ℝ n (timeReflection t₀ k f) (t₀, x) := by
  let shift (q : ℝ × E) := (t₀ + q.1, q.2)
  have hs : ContDiff ℝ n shift := by unfold shift; fun_prop
  have hfs : ContDiffOn ℝ n (f ∘ shift) (upperHalfSpace E ∩ shift ⁻¹' W) := by
    refine hf.comp hs.contDiffOn fun q hq ↦ ⟨⟨?_, mem_univ _⟩, hq.2⟩
    exact le_add_of_nonneg_right (mem_upperHalfSpace.mp hq.1)
  have hb := contDiffAt_halfSpaceReflection_boundary (Nat.lt_succ_of_le hn) _
    (hW.preimage hs.continuous) hfs x (by simpa [shift] using hx)
  have ht : ContDiffAt ℝ n (fun q : ℝ × E ↦ (q.1 - t₀, q.2)) (t₀, x) := by fun_prop
  rw [timeReflection_eq_halfSpaceReflection, ← contDiffWithinAt_univ]
  exact hb.comp_contDiffWithinAt_of_eq _ ht.contDiffWithinAt (by simp)

/-- A function of class `Cⁿ` on a relatively open part of the future half-space extends
by order-`k` reflection, for `n ≤ k`, to a `Cⁿ` function on the entire sampling domain. -/
theorem _root_.ContDiffOn.timeReflection {n : ℕ}
    (hf : ContDiffOn ℝ n f ((Ici t₀ ×ˢ univ) ∩ W)) (hW : IsOpen W) (hn : n ≤ k) :
    ContDiffOn ℝ n (timeReflection t₀ k f)
      (timeReflectionDomain t₀ k ((Ici t₀ ×ˢ univ) ∩ W)) := by
  apply (isOpen_timeReflectionDomain t₀ k hW).contDiffOn_iff.mpr
  intro p hp
  have hlocal (q : ℝ × E) (ht : t₀ < q.1) (hq : q ∈ W) : ContDiffAt ℝ n f q :=
    hf.contDiffAt (inter_mem (prod_mem_nhds (Ici_mem_nhds ht) univ_mem) (hW.mem_nhds hq))
  rcases lt_trichotomy p.1 t₀ with ht | ht | ht
  · have hs : ContDiffAt ℝ n (fun q : ℝ × E ↦ ∑ j : Fin (k + 1),
        higherReflectionCoeff (k + 1) j •
          f (t₀ + higherReflectionNode j * (q.1 - t₀), q.2)) p := by
      refine ContDiffAt.sum fun j _ ↦ ContDiffAt.const_smul _ ?_
      have hj := (mem_timeReflectionDomain_of_lt ht).mp hp j
      exact (hlocal _ (lt_add_higherReflectionNode_mul j ht) hj.2).fun_comp p
        (f := fun q ↦ (t₀ + higherReflectionNode j * (q.1 - t₀), q.2)) (by fun_prop)
    apply hs.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds ht] with q hq
    exact timeReflection_of_lt _ _ hq
  · obtain ⟨t, x⟩ := p
    subst t₀
    exact contDiffAt_timeReflection_boundary hn hW hf
      ((mem_timeReflectionDomain_of_le le_rfl).mp hp).2
  · apply (hlocal p ht ((mem_timeReflectionDomain_of_le ht.le).mp hp).2).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with q hq
    exact timeReflection_of_le _ _ hq.le

/-- If the first component of a `Cᵏ` field is positive on the original domain, it remains
positive after reflection on an open set with exactly the same future part. -/
theorem _root_.IsOpen.exists_open_timeReflection (hW : IsOpen W) {κ : ℝ × E → ℝ × F}
    (hκ : ContDiffOn ℝ k κ ((Ici t₀ ×ˢ univ) ∩ W))
    (hc : ∀ p ∈ (Ici t₀ ×ˢ univ) ∩ W, 0 < (κ p).1) :
    ∃ Ω ⊆ timeReflectionDomain t₀ k ((Ici t₀ ×ˢ univ) ∩ W), IsOpen Ω ∧
      Ω ∩ (Ici t₀ ×ˢ univ) = (Ici t₀ ×ˢ univ) ∩ W ∧
      ContDiffOn ℝ k (timeReflection t₀ k κ) Ω ∧
      ∀ p ∈ Ω, 0 < (timeReflection t₀ k κ p).1 := by
  have hr := hκ.timeReflection hW le_rfl
  refine ⟨_, inter_subset_left, hr.continuousOn.fst.isOpen_inter_preimage
    (isOpen_timeReflectionDomain t₀ k hW) isOpen_Ioi, ?_, hr.mono inter_subset_left,
    fun _ hp ↦ hp.2⟩
  rw [inter_right_comm, timeReflectionDomain_inter_Ici_prod inter_subset_left]
  refine inter_eq_self_of_subset_left fun p hp ↦ ?_
  exact mem_Ioi.mpr (by simpa only [timeReflection_of_le _ _ hp.1.1] using hc p hp)

end TauCeti.HalfSpaceExtension
