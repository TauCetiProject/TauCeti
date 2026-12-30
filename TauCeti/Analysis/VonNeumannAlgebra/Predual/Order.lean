/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Predual
import TauCeti.Analysis.CStarAlgebra.State.Nonneg
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian

/-!
# The order of a C⋆-algebra with a predual

Let `A` be a unital C⋆-algebra with a predual `P`. No representation of `A` on a Hilbert space is
used, and nothing is assumed about the multiplication and the weak-⋆ topology.

* The nonnegative elements are weak-⋆ closed (`LinearIsometryEquiv.isClosed_setOf_nonneg`), so
  weak-⋆ limits respect the order (`Submodule.IsPredual.le_of_tendsto_of_tendsto`).
* A nonempty directed set that is bounded above has a least upper bound
  (`WStarAlgebra.exists_isLUB_of_directedOn`).
* A monotone net converges weak-⋆ to its least upper bound, so the functionals in a predual are
  normal (`Submodule.IsPredual.tendsto_atTop_isLUB`). Conversely, a weak-⋆ limit of a monotone net
  is its least upper bound (`Submodule.IsPredual.isLUB_of_tendsto_atTop`).

As in `TauCeti.Analysis.Normed.Module.Predual.Basic`, weak-⋆ convergence is pointwise convergence on
the functionals in `P`.

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971, Lemmas 1.7.1 and 1.7.4, for the
  closedness of the positive cone and the least upper bounds of bounded increasing directed sets.
-/

public section

open Filter Metric NormedSpace Set Topology WeakDual
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A]

/-- **The positive cone is weak-⋆ closed.** If a unital C⋆-algebra is identified with the dual of a
Banach space, then its nonnegative elements form a weak-⋆ closed set. -/
theorem LinearIsometryEquiv.isClosed_setOf_nonneg [PartialOrder A] [StarOrderedRing A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (e : StrongDual ℂ E ≃ₗᵢ[ℂ] A) : IsClosed {Φ : WeakDual ℂ E | 0 ≤ e (toStrongDual Φ)} := by
  have hconv : Convex ℝ {Φ : WeakDual ℂ E | 0 ≤ e (toStrongDual Φ)} := by
    intro Φ hΦ Ψ hΨ a b ha hb _
    have h : toStrongDual (a • Φ + b • Ψ) =
        (a : ℂ) • toStrongDual Φ + (b : ℂ) • toStrongDual Ψ := by ext; simp
    rw [mem_ofPred_eq, h, map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
    exact add_nonneg (smul_nonneg ha hΦ) (smul_nonneg hb hΨ)
  refine hconv.isClosed_iff_forall_isClosed_inter_closedBall.2 fun r ↦ ?_
  -- In a ball, the nonnegative elements form an intersection of closed balls.
  have h : {Φ : WeakDual ℂ E | 0 ≤ e (toStrongDual Φ)} ∩ toStrongDual ⁻¹' closedBall 0 r =
      (⋂ t : ℝ, toStrongDual ⁻¹' closedBall
        (e.symm (algebraMap ℂ A ((r / 2 : ℝ) + t * Complex.I))) √((r / 2) ^ 2 + t ^ 2)) ∩
        toStrongDual ⁻¹' closedBall 0 r := by
    ext Φ
    refine and_congr_left fun hΦ ↦ ?_
    rw [mem_preimage, mem_closedBall_zero_iff, ← e.norm_map] at hΦ
    simp only [mem_iInter, mem_preimage, mem_closedBall, dist_eq_norm, mem_ofPred_eq]
    rw [TauCeti.nonneg_iff_forall_norm_sub_algebraMap_le (s := r / 2) (by linarith)]
    refine forall_congr' fun t ↦ ?_
    rw [← e.norm_map (_ - _), map_sub, e.apply_symm_apply]
  rw [h]
  exact (isClosed_iInter fun t ↦ isClosed_closedBall _ _).inter (isClosed_closedBall _ _)

namespace Submodule.IsPredual

variable [PartialOrder A] [StarOrderedRing A] {P : Submodule ℂ (StrongDual ℂ A)}

section Net

variable {α : Type*} {l : Filter α} {v w : α → A} {a b : A}

/-- Weak-⋆ limits respect the order. No bound on the nets is needed. -/
theorem le_of_tendsto_of_tendsto (hP : P.IsPredual) [l.NeBot]
    (hv : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ a)))
    (hw : ∀ φ ∈ P, Tendsto (fun i ↦ φ (w i)) l (𝓝 (φ b))) (h : ∀ᶠ i in l, v i ≤ w i) : a ≤ b := by
  have : CompleteSpace P := hP.isClosed.completeSpace_coe
  let e := hP.linearIsometryEquiv
  have ht : Tendsto (fun i ↦ (e (w i - v i)).toWeakDual) l (𝓝 (e (b - a)).toWeakDual) := by
    refine WeakDual.tendsto_iff_forall_eval_tendsto.2 fun φ ↦ ?_
    simpa [e] using (hw φ φ.property).sub (hv φ φ.property)
  have := e.symm.isClosed_setOf_nonneg.mem_of_tendsto ht (h.mono fun i hi ↦ by
    simpa [e] using hi)
  simpa [e] using this

end Net

section Monotone

variable {ι : Type*} [Preorder ι] {v : ι → A} {a : A}

/-- A weak-⋆ limit of a monotone net along a filter finer than `atTop` is a least upper bound. -/
private theorem isLUB_of_tendsto_of_le (hP : P.IsPredual) (hv : Monotone v) {l : Filter ι}
    [l.NeBot] (hl : l ≤ atTop) (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) l (𝓝 (φ a))) :
    IsLUB (range v) a := by
  refine ⟨forall_mem_range.2 fun i ↦ ?_, fun b hb ↦ ?_⟩
  · exact hP.le_of_tendsto_of_tendsto (fun φ _ ↦ tendsto_const_nhds) h
      (hl ((eventually_ge_atTop i).mono fun j hj ↦ hv hj))
  · exact hP.le_of_tendsto_of_tendsto h (fun φ _ ↦ tendsto_const_nhds)
      (.of_forall fun i ↦ hb ⟨i, rfl⟩)

/-- If a monotone net converges weak-⋆, then its limit is its least upper bound. -/
theorem isLUB_of_tendsto_atTop (hP : P.IsPredual) [IsDirectedOrder ι] [Nonempty ι]
    (hv : Monotone v) (h : ∀ φ ∈ P, Tendsto (fun i ↦ φ (v i)) atTop (𝓝 (φ a))) :
    IsLUB (range v) a :=
  hP.isLUB_of_tendsto_of_le hv le_rfl h

/-- A weak-⋆ cluster point of a monotone net is a least upper bound. -/
private theorem isLUB_of_mapClusterPt (hP : P.IsPredual) (hv : Monotone v)
    (h : MapClusterPt (fun φ : P ↦ (φ : StrongDual ℂ A) a) atTop
      fun i (φ : P) ↦ (φ : StrongDual ℂ A) (v i)) : IsLUB (range v) a := by
  obtain ⟨U, hU, hUv⟩ := mapClusterPt_iff_ultrafilter.1 h
  exact hP.isLUB_of_tendsto_of_le hv hU fun φ hφ ↦ tendsto_pi_nhds.1 hUv ⟨φ, hφ⟩

private theorem eventually_norm_le [Nonempty ι] (hv : Monotone v) (hb : BddAbove (range v)) :
    ∃ r, ∀ᶠ i in atTop, ‖v i‖ ≤ r := by
  obtain ⟨b, hb⟩ := hb
  let i₀ := Classical.arbitrary ι
  refine ⟨‖b - v i₀‖ + ‖v i₀‖, (eventually_ge_atTop i₀).mono fun i hi ↦ ?_⟩
  refine (norm_le_norm_sub_add _ (v i₀)).trans (add_le_add_left ?_ _)
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_sub_right (hb ⟨i, rfl⟩) _)
    (sub_nonneg.2 (hv hi))

/-- **Functionals in a predual are normal.** A monotone net with a least upper bound converges to it
on every functional in a predual. -/
theorem tendsto_atTop_isLUB (hP : P.IsPredual) (hv : Monotone v) (ha : IsLUB (range v) a)
    {φ : StrongDual ℂ A} (hφ : φ ∈ P) : Tendsto (fun i ↦ φ (v i)) atTop (𝓝 (φ a)) := by
  cases isEmpty_or_nonempty ι
  · exact tendsto_of_isEmpty
  obtain ⟨r, hr⟩ := eventually_norm_le hv ha.bddAbove
  exact hP.tendsto_nhds_of_unique_mapClusterPt hr
    (fun b hb ↦ (hP.isLUB_of_mapClusterPt hv hb).unique ha) hφ

end Monotone

end Submodule.IsPredual

/-- In a W⋆-algebra, a nonempty directed set that is bounded above has a least upper bound. -/
theorem WStarAlgebra.exists_isLUB_of_directedOn [WStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {s : Set A} (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s)
    (hb : BddAbove s) : ∃ a, IsLUB s a := by
  obtain ⟨P, hP⟩ := WStarAlgebra.exists_isPredual A
  have := hs.to_subtype
  have : IsDirectedOrder s := ⟨hd.directed_val⟩
  have hv : Monotone (Subtype.val : s → A) := Subtype.val_monotone (· ∈ s)
  obtain ⟨r, hr⟩ := Submodule.IsPredual.eventually_norm_le hv (by simpa using hb)
  obtain ⟨a, -, ha⟩ := hP.exists_mapClusterPt hr
  exact ⟨a, by simpa using hP.isLUB_of_mapClusterPt hv ha⟩
