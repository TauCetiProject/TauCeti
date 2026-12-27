/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Related

/-!
# Time-dependent flows on open submanifolds

Let `X` be a time-dependent vector field on a manifold `M` and `U` an open subset of `M`. The
tangent spaces of `U` are those of `M`, so `X` restricts to a time-dependent vector field on `U`,
with the same values. This file compares the two.

* A time-dependent field jointly `C^n` on `ℝ × U` restricts to a jointly
  `C^n` field on `U` (`ContMDiffOn.contMDiff_timeDependentField_opens`). Conversely, a field
  which on `U` is a jointly `C^n` field of `U`, for times in an open set, is jointly `C^n` there
  (`TauCeti.contMDiffAt_timeDependentField_of_opens`); this glues local constructions.
* Wherever the restricted flow is defined, so is the ambient flow, without any regularity
  assumptions (`TauCeti.mem_timeDependentFlowDomain_of_restrict_opens`).
* On a Hausdorff `C¹` manifold, values agree if `X` is jointly `C¹` near the time segment
  over `U` (`ContMDiffOn.timeDependentFlowOf_restrict_opens`). For a complete model,
  boundaryless `U` and `X` jointly `C¹` on `ℝ × U`, the differentials agree as well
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

section Regularity

variable [IsManifold I 1 M]

/-- **A time-dependent vector field jointly `C^n` on `ℝ × U` restricts to a jointly `C^n` field
on the open submanifold `U`.** -/
theorem _root_.ContMDiffOn.contMDiff_timeDependentField_opens {n : ℕ∞ω}
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (univ ×ˢ (U : Set M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × U ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I U)) := fun p ↦
  Manifold.contMDiffAt_tangentBundle_opens_iff.2
    ((hX.contMDiffAt (prod_mem_nhds univ_mem (U.isOpen.mem_nhds p.2.property))).comp p
      (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)).contMDiffAt)

/-- **A time-dependent vector field is `C^n` where it agrees with a `C^n` field on an open
submanifold.** If, for times in an open set `T`, the time-dependent field `X` on `M` is on `U` the
time-dependent field `Y` of the open submanifold `U` read in `M`, and `Y` is jointly `C^n` on
`T × U`, then `X` is jointly `C^n` at every point of `T × U`. -/
theorem contMDiffAt_timeDependentField_of_opens {n : ℕ∞ω} {X : ℝ → (x : M) → TangentSpace I x}
    {Y : ℝ → (x : U) → TangentSpace I x} {T : Set ℝ} (hT : IsOpen T)
    (hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun q : ℝ × U ↦ (⟨q.2, Y q.1 q.2⟩ : TangentBundle I U)) (T ×ˢ univ))
    (hXY : ∀ t ∈ T, ∀ x : U, X t x = mfderiv I I (Subtype.val : U → M) x (Y t x))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (t₀, x₀) := by
  -- On the open set `T × U`, the field `X` is `Y` pushed forward to `M`.
  let W : Opens (ℝ × M) := ⟨T ×ˢ U, hT.prod U.isOpen⟩
  let e : W → ℝ × U := fun q ↦ (q.val.1, ⟨q.val.2, q.property.2⟩)
  have he : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) n e :=
    (contMDiff_fst.comp contMDiff_subtypeVal).prodMk
      ((TauCeti.ContMDiff.subtypeVal_comp_iff U (fun q : W ↦ (⟨q.val.2, q.property.2⟩ : U))).1
        (contMDiff_snd.comp contMDiff_subtypeVal))
  have heq : (fun q : W ↦ (⟨q.val.2, X q.val.1 q.val.2⟩ : TangentBundle I M)) =
      tangentMap I I (Subtype.val : U → M) ∘
        (fun q : ℝ × U ↦ (⟨q.2, Y q.1 q.2⟩ : TangentBundle I U)) ∘ e := by
    funext q
    simp only [Function.comp_apply, tangentMap, e]
    rw [hXY _ q.property.1 ⟨q.val.2, q.property.2⟩]
  refine contMDiffAt_subtype_iff (U := W) (x := ⟨(t₀, x₀), ht₀, hx₀⟩) |>.1 ?_
  rw [heq]
  exact (((contMDiff_subtypeVal (n := ω)).contMDiff_tangentMap le_top).contMDiffAt).comp _
    ((hY.contMDiffAt (x := e ⟨(t₀, x₀), ht₀, hx₀⟩)
      (prod_mem_nhds (hT.mem_nhds ht₀) univ_mem)).comp _ he.contMDiffAt)

end Regularity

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
time `t`, then its differential at `y` is the differential at `y` of the flow of `X`, the tangent
spaces of `U` and `M` being the same. -/
theorem _root_.ContMDiffOn.mfderiv_timeDependentFlowOf_restrict_opens_apply [CompleteSpace E]
    [BoundarylessManifold I U]
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (univ ×ˢ (U : Set M)))
    (h : ((s, t), y) ∈ timeDependentFlowDomain (I := I) (M := U) (fun u z ↦ X u z)) (v : E) :
    mfderiv I I (timeDependentFlowOf X s t) y v =
      mfderiv I I (timeDependentFlowOf (I := I) (M := U) (fun u z ↦ X u z) s t) y v := by
  have hXU := hX.contMDiff_timeDependentField_opens
  -- Near `y`, flowing in `U` and then including into `M` is including and then flowing in `M`.
  have heq : timeDependentFlowOf X s t ∘ Subtype.val =ᶠ[𝓝 y]
      Subtype.val ∘ timeDependentFlowOf (I := I) (M := U) (fun u z ↦ X u z) s t := by
    filter_upwards [((isOpen_timeDependentFlowDomain hXU).preimage
      (by fun_prop : Continuous fun z : U ↦ ((s, t), z))).mem_nhds h] with z hz
    exact (hX.timeDependentFlowOf_restrict_opens
      (fun _ _ z ↦ prod_mem_nhds univ_mem (U.isOpen.mem_nhds z.property)) hz).symm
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
