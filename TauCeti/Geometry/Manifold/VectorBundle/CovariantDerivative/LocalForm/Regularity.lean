/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Regularity of a covariant derivative from its connection form

A covariant derivative whose connection form in a trivialization is `C^k` on an open set is itself
of class `C^k` there (`TauCeti.HasLocalConnectionForm.contMDiffCovariantDerivativeOn`). The base and
the fibre may be infinite-dimensional.
-/

public section

open Bundle Filter FiberBundle Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 1 M]

namespace TauCeti

/-- The covector field attached to a one-form. -/
private def toHom {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : RoughForm I M G 1)
    (x : M) : TangentSpace I x →L[ℝ] G :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) G (0 : Fin 1)).symm (φ x)

omit [IsManifold I 1 M] in
private theorem toHom_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : RoughForm I M G 1) (x : M) (v : TangentSpace I x) : toHom φ x v = φ x ![v] := by
  have hv : (fun _ : Fin 1 ↦ v) = ![v] := by ext i; fin_cases i; rfl
  simp [toHom, ← hv]

/-- Composing the values of a `C^n` one-form with a `C^n` family of linear maps gives a `C^n`
section of the bundle of linear maps on the tangent spaces. -/
private theorem contMDiffAt_comp_toHom {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ∞ω} {φ : RoughForm I M G 1} {L : M → G →L[ℝ] F} {x : M}
    (hφ : φ.IsContMDiffAt n x)
    (hL : ContMDiffAt I 𝓘(ℝ, G →L[ℝ] F) n L x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] F) y (L y ∘L toHom φ y)) x := by
  have h : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] G)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] G)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] Trivial M G y) y (toHom φ y)) x := by
    refine contMDiffAt_ofSubsingleton_iff.1 (hφ.congr_of_eventuallyEq (.of_forall fun y ↦ ?_))
    exact congrArg (TotalSpace.mk' _ y) (Equiv.apply_symm_apply _ (φ y))
  rw [contMDiffAt_hom_bundle] at h ⊢
  refine ⟨contMDiffAt_id, (hL.clm_comp h.2).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)⟩
  simp [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_assoc]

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
    [ContMDiffVectorBundle (k + 1) F V I] (h : HasLocalConnectionForm e D A u) (hu : IsOpen u)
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
      (contMDiffAt_comp_toHom (hA x hx) hL)
    refine (((e.contMDiffAt_symmL (n := k) (h.subset_baseSet hx)).clm_bundle_comp
      (b := id) (V₂ := fun _ : M ↦ F) hcoord).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hu.mem_nhds hx] with y hy
    have hye := h.subset_baseSet hy
    refine congrArg (TotalSpace.mk' _ y) (ContinuousLinearMap.ext fun v ↦ ?_)
    have hy' := h.apply_eq hy
      ((e.mdifferentiableAt_section_iff I σ hye).2 ((hs y hy).mdifferentiableAt hk)) v
    rw [← e.symm_apply_apply_mk hye (D σ y v), hy', ContinuousLinearMap.comp_apply,
      e.symmL_apply (R := ℝ) hye]
    exact congrArg (fun w ↦ e.symm y (_ + w)) (by simp [L, toHom_apply])

end TauCeti
