/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.DifferentialForm.FrameTopology

/-!
# The `C^∞` topology on the flat connection forms

Let `P → B` be a smooth principal `G`-bundle. This file puts on the flat connection forms on `P`
(`TauCeti.PrincipalBundle.flatConnectionForms`) the topology induced from the compact derivative
topology `ContMDiffSection.frameTopology` of a system of frames of the smooth `𝔤`-valued one-forms
on the total space (`TauCeti.PrincipalBundle.flatConnectionFormsFrameTopology`). When the domains of
the frames cover the total space, this is the `C^∞` topology, of uniform convergence of all
derivatives on compact sets, and the value `A(v)` of a flat connection form on a tangent vector is
jointly continuous in the form `A` and the vector `v`
(`TauCeti.PrincipalBundle.continuous_flatConnectionForms_apply_frameTopology`), which is what
continuity of holonomy in the connection needs.

## Main definitions

* `TauCeti.PrincipalBundle.flatConnectionFormsFrameTopology`: the topology on the flat connection
  forms induced from the compact derivative topology of a system of frames; the `C^∞` topology when
  the frame domains cover the total space.

## Main results

* `TauCeti.PrincipalBundle.continuous_flatConnectionForms_apply_frameTopology`: evaluation of flat
  connection forms on tangent vectors is jointly continuous for the `C^∞` topology given by frames
  whose domains cover the total space.
-/

public section

noncomputable section

open Bundle Manifold Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG}

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {ι : Type*}
  (e : ι → Trivialization ((EB × EG) [⋀^Fin 1]→L[ℝ] EG)
    (π ((EB × EG) [⋀^Fin 1]→L[ℝ] EG) fun x : ManifoldTotalSpace G P ↦
      TangentSpace (IB.prod IG) x [⋀^Fin 1]→L[ℝ] Trivial (ManifoldTotalSpace G P) EG x))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens (ManifoldTotalSpace G P)) (hU : ∀ i, (U i : Set _) ⊆ (e i).baseSet)

/-- The topology on the flat connection forms induced from the compact derivative topology
`ContMDiffSection.frameTopology` on the smooth `𝔤`-valued one-forms on the total space, for frames
`e i` of the bundle of one-forms over open sets `U i`. When the `U i` cover the total space, this is
the **`C^∞` topology on the flat connection forms**, of uniform convergence of all derivatives on
compact sets. -/
@[instance_reducible]
def flatConnectionFormsFrameTopology : TopologicalSpace (flatConnectionForms G P IB IG hβ) :=
  .induced (fun A ↦ (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).toContMDiffSection)
    (ContMDiffSection.frameTopology e U hU)

omit [FiniteDimensional ℝ EB] in
/-- The topology `TauCeti.PrincipalBundle.flatConnectionFormsFrameTopology` on the flat connection
forms is induced from the compact derivative topology on smooth sections. -/
theorem flatConnectionFormsFrameTopology_eq_induced :
    flatConnectionFormsFrameTopology hβ e U hU =
      .induced (fun A : flatConnectionForms G P IB IG hβ ↦
        (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).toContMDiffSection)
        (ContMDiffSection.frameTopology e U hU) :=
  (rfl)

/-- For the `C^∞` topology given by frames covering the total space, the value of a flat connection
form on a tangent vector is jointly continuous in both. -/
theorem continuous_flatConnectionForms_apply_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := flatConnectionFormsFrameTopology hβ e U hU
    Continuous fun q : flatConnectionForms G P IB IG hβ ×
        TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
      (q.1 : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val q.2.proj ![q.2.snd] := by
  let _ := ContMDiffSection.frameTopology (I := IB.prod IG) (n := ∞) e U hU
  let _ := flatConnectionFormsFrameTopology hβ e U hU
  have : LocallyCompactSpace (EB × EG) := by
    have := FiniteDimensional.proper_real (EB × EG)
    infer_instance
  refine SmoothForm.continuous_apply_of_continuous_frameTopology e U hU hcover
    (φ := fun q : flatConnectionForms G P IB IG hβ ×
      TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦ q.1)
    ((continuous_induced_dom (f := fun A : flatConnectionForms G P IB IG hβ ↦
      (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).toContMDiffSection)).comp
        continuous_fst)
    ((FiberBundle.continuous_proj (EB × EG) (TangentSpace (IB.prod IG))).comp continuous_snd)
    fun j ↦ ?_
  simpa [Subsingleton.elim j 0] using continuous_snd

end TauCeti.PrincipalBundle
