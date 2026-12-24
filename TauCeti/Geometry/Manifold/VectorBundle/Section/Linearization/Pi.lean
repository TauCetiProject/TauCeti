/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.VectorBundle.Pi
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# The linearization of a section of a direct sum

Let `E = ⨁ₖ Eₖ` be a finite direct sum of vector bundles over a manifold `M`. A family of sections
`sₖ` of `Eₖ` is a section of `E`. It is differentiable where the `sₖ` are, and its linearization
(`TauCeti.sectionLinearization`) is the family of the linearizations of the `sₖ`.

## Main results

* `TauCeti.mdifferentiableAt_section_pi`: a family of differentiable sections is a differentiable
  section of the direct sum.
* `TauCeti.sectionLinearization_pi_apply`: its linearization is computed componentwise.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti

variable {𝕜 EM HM M ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  {F : ι → Type*} [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace 𝕜 (F k)]
  {E : ι → M → Type*} [∀ k, TopologicalSpace (TotalSpace (F k) (E k))]
  [∀ k x, AddCommGroup (E k x)] [∀ k x, Module 𝕜 (E k x)] [∀ k x, TopologicalSpace (E k x)]
  [∀ k, FiberBundle (F k) (E k)] [∀ k, VectorBundle 𝕜 (F k) (E k)]
  {s : ∀ k x, E k x} {x : M}

omit [∀ k x, Module 𝕜 (E k x)] [∀ k, VectorBundle 𝕜 (F k) (E k)] in
/-- A family of sections which are differentiable at `x` is a section of the direct sum which is
differentiable at `x`. -/
theorem mdifferentiableAt_section_pi
    (hs : ∀ k, MDifferentiableAt IM (IM.prod 𝓘(𝕜, F k))
      (fun y ↦ TotalSpace.mk' (F k) y (s k y)) x) :
    MDifferentiableAt IM (IM.prod 𝓘(𝕜, ∀ k, F k))
      (fun y ↦ TotalSpace.mk' (∀ k, F k) (E := fun y ↦ ∀ k, E k y) y (fun k ↦ s k y)) x := by
  rw [mdifferentiableAt_totalSpace_iff]
  exact ⟨mdifferentiableAt_id, mdifferentiableAt_pi_space.2 fun k ↦
    ((mdifferentiableAt_totalSpace_iff _ _).1 (hs k)).2⟩

/-- **The linearization of a section of a direct sum is computed componentwise.** -/
theorem sectionLinearization_pi_apply
    (hs : ∀ k, MDifferentiableAt IM (IM.prod 𝓘(𝕜, F k)) (fun y ↦ TotalSpace.mk' (F k) y (s k y)) x)
    (v : TangentSpace IM x) (k : ι) :
    sectionLinearization (F := ∀ k, F k) (E := fun y ↦ ∀ k, E k y) IM id (fun y k ↦ s k y) x v k =
      sectionLinearization (F := F k) IM id (s k) x v := by
  have hx (k : ι) := mem_baseSet_trivializationAt (F k) (E k) x
  have hd := ((mdifferentiableAt_totalSpace_iff _ _).1 (mdifferentiableAt_section_pi hs)).2
  -- The component `k` of the derivative of the fibre coordinates is the derivative of the fibre
  -- coordinate of `s k`.
  have h := DFunLike.congr_fun ((ContinuousLinearMap.proj (R := 𝕜) (φ := F) k).hasMFDerivAt.comp x
    hd.hasMFDerivAt).mfderiv v
  rw [sectionLinearization_def, sectionLinearization_def]
  -- The preferred trivialization of the direct sum at `x` is the product of those of the summands,
  -- so its inverse is computed componentwise.
  have hsymm (w : ∀ k, F k) :
      (trivializationAt (∀ k, F k) (fun y ↦ ∀ k, E k y) x).symm x w =
        fun k ↦ (trivializationAt (F k) (E k) x).symm x (w k) :=
    TotalSpace.mk_injective x
      ((Trivialization.mk_symm _ (mem_baseSet_trivializationAt _ _ x) w).trans
        (Trivialization.pi_symm_apply (fun k ↦ trivializationAt (F k) (E k) x) x w))
  refine (congrFun (((trivializationAt (∀ k, F k) (fun y ↦ ∀ k, E k y) x).symmL_apply (R := 𝕜)
    (mem_baseSet_trivializationAt _ _ x) _).trans (hsymm _)) k).trans (Eq.trans ?_
      ((trivializationAt (F k) (E k) x).symmL_apply (R := 𝕜) (hx k) _).symm)
  exact congrArg ((trivializationAt (F k) (E k) x).symm x) h.symm

end TauCeti
