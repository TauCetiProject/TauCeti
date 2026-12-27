/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Related
import TauCeti.Geometry.Manifold.Flow.TimeDependent.TimeSlab.Related

/-!
# Time-dependent flows on open submanifolds

Let `X` be a time-dependent vector field on a manifold `M` and `U` an open subset of `M`. The
tangent spaces of `U` are those of `M`, so `X` restricts to a time-dependent vector field on `U`,
with the same values. This file compares the two flows.

* A time-dependent field jointly `C^n` on `ℝ × U` restricts to a jointly
  `C^n` field on `U` (`ContMDiffOn.contMDiff_timeDependentField_opens`). Conversely, a field
  which on `U` is a jointly `C^n` field of `U`, for times in an open set, is jointly `C^n` there
  (`TauCeti.contMDiffAt_timeDependentField_of_opens`); this glues local constructions.
* Wherever the restricted flow is defined, so is the ambient flow, without any regularity
  assumptions (`TauCeti.mem_timeDependentFlowDomain_of_restrict_opens`).
* On a Hausdorff `C¹` manifold, both comparisons are on the domain of the restricted flow.
  Values agree if `X` is jointly `C¹` near the time segment over `U`
  (`ContMDiffOn.timeDependentFlowOf_restrict_opens`). For a complete model, boundaryless `U`
  and `X` jointly `C¹` on the product of a neighborhood of the time segment with `U`, the
  differentials agree as well
  (`ContMDiffOn.mfderiv_timeDependentFlowOf_restrict_opens_apply`).

So local computations with a flow, for instance with forms only defined on `U`, may be carried out
on the open submanifold `U` and then transferred to `M`.
-/

public section

noncomputable section

open Set Filter Bundle TopologicalSpace
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {U : Opens M}

section Flow

variable {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ} {y : U}

/-- Membership in the domain of the restricted flow implies membership in that of the ambient
flow, without any regularity assumptions on the field. -/
theorem mem_timeDependentFlowDomain_of_restrict_opens
    (h : ((s, t), y) ∈ timeDependentFlowDomain (I := I) (M := U) (fun u z ↦ X u z)) :
    ((s, t), (y : M)) ∈ timeDependentFlowDomain X :=
  (contMDiff_subtypeVal.mdifferentiable one_ne_zero).mem_timeDependentFlowDomain
    (fun _ z ↦ Manifold.mfderiv_subtype_val_apply z _) h

variable [T2Space M] [IsManifold I 1 M]

/-- Restricting the field to `U` preserves values when ambient membership implies restricted
membership. This includes the case when neither flow is defined. Pointwise `C¹` regularity
at the points of `U` between the two times suffices. -/
theorem timeDependentFlowOf_restrict_opens_of_mem_imp
    (hX : ∀ u ∈ uIcc s t, ∀ z : U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (u, (z : M)))
    (h : ((s, t), (y : M)) ∈ timeDependentFlowDomain X →
      ((s, t), y) ∈ timeDependentFlowDomain (I := I) (M := U) (fun u z ↦ X u z)) :
    (timeDependentFlowOf (I := I) (M := U) (fun u z ↦ X u z) s t y : M) =
      timeDependentFlowOf X s t y :=
  (contMDiff_subtypeVal.mdifferentiable one_ne_zero).apply_timeDependentFlowOf_of_mem_imp
    hX (fun _ z ↦ Manifold.mfderiv_subtype_val_apply z _) h

/-- **The flow of a restriction to an open submanifold is the ambient flow** wherever the
restricted flow is defined. Only regularity near `U` at times between `s` and `t` is needed. -/
theorem _root_.ContMDiffOn.timeDependentFlowOf_restrict_opens {W : Set (ℝ × M)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) W)
    (hW : ∀ u ∈ uIcc s t, ∀ z : U, W ∈ 𝓝 (u, (z : M)))
    (h : ((s, t), y) ∈ timeDependentFlowDomain (I := I) (M := U) (fun u z ↦ X u z)) :
    (timeDependentFlowOf (I := I) (M := U) (fun u z ↦ X u z) s t y : M) =
      timeDependentFlowOf X s t y :=
  timeDependentFlowOf_restrict_opens_of_mem_imp (fun u hu z ↦ hX.contMDiffAt (hW u hu z))
    fun _ ↦ h

/-- **The differential of the flow of a restriction to an open submanifold is that of the ambient
flow.** If the flow of the restriction of `X` to an open submanifold `U` runs from `(s, y)` up to
time `t`, their differentials at `y` agree under the tangent-space identification, provided `X`
is jointly `C¹` on `J × U` for a neighborhood `J` of the segment between `s` and `t`. -/
theorem _root_.ContMDiffOn.mfderiv_timeDependentFlowOf_restrict_opens_apply [CompleteSpace E]
    [BoundarylessManifold I U] {J : Set ℝ}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (J ×ˢ (U : Set M)))
    (hJ : ∀ u ∈ uIcc s t, J ∈ 𝓝 u)
    (h : ((s, t), y) ∈ timeDependentFlowDomain (I := I) (M := U) (fun u z ↦ X u z)) (v : E) :
    mfderiv I I (timeDependentFlowOf X s t) y v =
      mfderiv I I (timeDependentFlowOf (I := I) (M := U) (fun u z ↦ X u z) s t) y v := by
  -- Read the domain on an open time slab where the restricted field is regular.
  let K : Opens ℝ := ⟨interior J, isOpen_interior⟩
  have hK : uIcc s t ⊆ K := fun u hu ↦ mem_interior_iff_mem_nhds.mpr (hJ u hu)
  let s' : K := ⟨s, hK left_mem_uIcc⟩
  let t' : K := ⟨t, hK right_mem_uIcc⟩
  let Y (u : ℝ) (z : U) : TangentSpace I z := X u z
  have hdom (z : U) : (t', s', z) ∈ timeDependentFlowDomainOn (fun u : K ↦ Y u) ↔
      ((s, t), z) ∈ timeDependentFlowDomain Y := by
    refine (mem_timeDependentFlowDomainOn_comp_inclusion_iff
      (X := fun u : (⊤ : Opens ℝ) ↦ Y u) (s := s') (t := t') le_top).trans ?_
    rw [and_iff_left hK, mem_timeDependentFlowDomainOn_top_iff]
  have hY : ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : K × U ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I U)) := fun p ↦
    Manifold.contMDiffAt_tangentBundle_opens_iff.2
      ((hX.contMDiffAt (prod_mem_nhds (mem_interior_iff_mem_nhds.mp p.1.property)
        (U.isOpen.mem_nhds p.2.property))).comp p
        (contMDiff_subtypeVal.prodMap contMDiff_subtypeVal).contMDiffAt)
  -- Near `y`, flowing in `U` and then including into `M` is including and then flowing in `M`.
  have heq : timeDependentFlowOf X s t ∘ Subtype.val =ᶠ[𝓝 y]
      Subtype.val ∘ timeDependentFlowOf (I := I) (M := U) (fun u z ↦ X u z) s t := by
    filter_upwards [((isOpen_timeDependentFlowDomainOn (X := fun u : K ↦ Y u) hY).preimage
      (by fun_prop : Continuous fun z : U ↦ (t', s', z))).mem_nhds ((hdom y).2 h)] with z hz
    exact (hX.timeDependentFlowOf_restrict_opens
      (fun u hu z ↦ prod_mem_nhds (hJ u hu) (U.isOpen.mem_nhds z.property)) ((hdom z).1 hz)).symm
  -- The three differentials are read in the model space `E`, which is every tangent space.
  have h₁ : (mfderiv I I (timeDependentFlowOf X s t) y v : E) =
      mfderiv I I (timeDependentFlowOf X s t ∘ Subtype.val) y v :=
    (Manifold.mfderiv_comp_subtype_val_apply v).symm
  have h₂ : (mfderiv I I (timeDependentFlowOf X s t ∘ Subtype.val) y v : E) =
      mfderiv I I (Subtype.val ∘ timeDependentFlowOf (I := I) (M := U) (fun u z ↦ X u z) s t)
        y v := by
    rw [heq.mfderiv_eq]
    -- `tangentSpaceCast` between the tangent spaces at the two equal values is the identity.
    rfl
  exact h₁.trans (h₂.trans (Manifold.mfderiv_subtype_val_comp_apply v))

end Flow

end TauCeti
