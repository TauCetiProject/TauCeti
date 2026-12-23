/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

/-!
# Regularity of a covariant derivative from its connection form

A covariant derivative whose connection form in a trivialization is `C^k` on an open set is itself
of class `C^k` there
(`Bundle.Trivialization.HasLocalConnectionForm.contMDiffCovariantDerivativeOn`). The base and the
fibre may be infinite-dimensional.
-/

public section

open Bundle Filter FiberBundle Set TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 1 M]

namespace Bundle.Trivialization

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e]
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {A : RoughForm I M (F →L[ℝ] F) 1} {u : Set M}

/-- **Regularity from the connection form.** An operation on sections whose local connection form
is `C^k` on an open set is a `C^k` covariant derivative there. The fibre may be
infinite-dimensional. -/
theorem HasLocalConnectionForm.contMDiffCovariantDerivativeOn {k : ℕ∞ω}
    [ContMDiffVectorBundle (k + 1) F V I] (h : e.HasLocalConnectionForm D A u) (hu : IsOpen u)
    (hA : ∀ x ∈ u, A.IsContMDiffAt k x) :
    ContMDiffCovariantDerivativeOn F k D u where
  contMDiff {σ} hσ x hx := by
    have : ContMDiffVectorBundle k F V I := .of_le (n := k + 1) le_self_add
    have : ContMDiffVectorBundle 1 F V I := .of_le (n := k + 1) le_add_self
    have hk : k + 1 ≠ 0 := by simp
    have hs (y : M) (hy : y ∈ u) :
        ContMDiffAt I 𝓘(ℝ, F) (k + 1) (fun z ↦ (e ⟨z, σ z⟩).2) y :=
      (e.contMDiffAt_section_iff (h.subset_baseSet hy)).1 ((hσ y hy).contMDiffAt (hu.mem_nhds hy))
    let L (y : M) : (F →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (e ⟨y, σ y⟩).2
    have hL : ContMDiffAt I 𝓘(ℝ, (F →L[ℝ] F) →L[ℝ] F) k L x :=
      (ContinuousLinearMap.apply ℝ F).contMDiff.contMDiffAt.comp x
        ((hs x hx).of_le le_self_add)
    have hcoord := (hs x hx).contMDiffAt_totalSpaceMk_mvfderiv.add_section
      ((hA x hx).contMDiffAt_comp_evalL hL)
    refine (((e.contMDiffAt_symmL (n := k) (h.subset_baseSet hx)).clm_bundle_comp
      (b := id) (V₂ := fun _ : M ↦ F) hcoord).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hu.mem_nhds hx] with y hy
    have hye := h.subset_baseSet hy
    refine congrArg (TotalSpace.mk' _ y) (ContinuousLinearMap.ext fun v ↦ ?_)
    have hy' := h.apply_eq hy
      ((e.mdifferentiableAt_section_iff I σ hye).2 ((hs y hy).mdifferentiableAt hk)) v
    rw [← e.symm_apply_apply_mk hye (D σ y v), hy', ContinuousLinearMap.comp_apply,
      e.symmL_apply (R := ℝ) hye]
    exact congrArg (fun w ↦ e.symm y (_ + w)) (by simp [L])

end Bundle.Trivialization
