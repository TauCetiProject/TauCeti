/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Moser
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# The Moser vector field and the Moser isotopy

Let `σ` be a smooth two-form on `ℝ × M` with slices `σ_t = ι_t^* σ`, and let `α` be a smooth
one-form on `ℝ × M` with slices `α_t`. The **Moser vector field**
`TauCeti.SmoothTwoForm.moserVectorField σ α` is `X_t = (σ_t♭)⁻¹ (-α_t)`: wherever `σ_t` is
nondegenerate it is the unique solution of Moser's equation `ι_{X_t} σ_t = -α_t`
(`TauCeti.SmoothTwoForm.eq_moserVectorField_iff`). It vanishes exactly where `α_t` does, and it
depends smoothly on `(t, x)` when every slice `σ_t` is nondegenerate
(`TauCeti.SmoothTwoForm.contMDiff_moserVectorField`).

On a compact manifold without boundary its time-dependent flow is defined for all times, and the
flow from time `s` to time `t` is a diffeomorphism, the **Moser isotopy**
`TauCeti.SmoothTwoForm.moserDiffeomorph`. When the slices `σ_t` are closed and the `α_t` are
primitives of their velocity, `ι_t^* L_{∂_t} σ = dα_t`, it pulls `σ_t` back to `σ_s`
(`TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph`). Unlike the existence statements of
`TauCeti.Geometry.Symplectic.Manifold.Moser`, the isotopy here is a definite function of the data
`(σ, α)`: in particular it is the identity when `α = 0`
(`TauCeti.SmoothTwoForm.moserDiffeomorph_zero`), and more generally it fixes every point at
which `α_t` vanishes for all `t`.

## Main definitions

* `TauCeti.SmoothTwoForm.moserVectorField`: the Moser vector field `(σ_t♭)⁻¹ (-α_t)`.
* `TauCeti.SmoothTwoForm.moserDiffeomorph`: on a compact manifold, its flow from `s` to `t`.

## Main results

* `TauCeti.SmoothTwoForm.eq_moserVectorField_iff`: the Moser vector field is the unique solution
  of Moser's equation.
* `TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph`: the Moser isotopy pulls `σ_t` back to `σ_s`.
* `TauCeti.SmoothTwoForm.moserDiffeomorph_apply_of_forall_eq_zero`,
  `TauCeti.SmoothTwoForm.moserDiffeomorph_zero`: it fixes the common zeros of the `α_t`, and it is
  the identity for `α = 0`.

## References

* J. Moser, *On the volume elements on a manifold*, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy).
-/

public section

noncomputable section

open Bundle Set Function
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The Moser vector field -/

section Field

variable (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
  (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)

/-- The **Moser vector field** of a family of two-forms `σ_t = ι_t^* σ` and a family of one-forms
`α_t = ι_t^* α`, both represented by forms on `ℝ × M`: at time `t` it is `(σ_t♭)⁻¹ (-α_t)`. Where
`σ_t` is nondegenerate it is the unique solution of Moser's equation `ι_{X_t} σ_t = -α_t`
(`TauCeti.SmoothTwoForm.eq_moserVectorField_iff`). The inverse is
`ContinuousLinearMap.inverse`, so the field is zero wherever the flat map of `σ_t` is not
invertible. -/
def moserVectorField (t : ℝ) (x : M) : TangentSpace I x :=
  (flat (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) x).inverse
    (-SmoothForm.degreeOneEquiv
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) x)

/-- The formula for the Moser vector field. -/
theorem moserVectorField_def (t : ℝ) (x : M) :
    moserVectorField σ α t x =
      (flat (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) x).inverse
        (-SmoothForm.degreeOneEquiv
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) x) :=
  (rfl)

/-- The Moser vector field of the zero family of one-forms is zero. -/
@[simp]
theorem moserVectorField_zero : moserVectorField σ 0 = 0 := by
  funext t x
  simp [moserVectorField_def]

variable [FiniteDimensional ℝ E] {σ α} {t : ℝ}

/-- Where the slice `σ_t` is nondegenerate, the Moser vector field at time `t` is the vector field
`(σ_t♭)⁻¹ (-α_t)` of `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv`. -/
theorem moserVectorField_eq_interiorEquiv_symm
    (hσ : IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (x : M) :
    moserVectorField σ α t x = hσ.interiorEquiv.symm
      (-SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α) x := by
  simp [moserVectorField_def]

/-- **Moser's equation.** Where the slice `σ_t` is nondegenerate, the Moser vector field solves
`ι_{X_t} σ_t = -α_t`. -/
theorem interior_moserVectorField
    (hσ : IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ)) :
    RoughForm.interior (moserVectorField σ α t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val =
      -(SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val := by
  rw [funext (moserVectorField_eq_interiorEquiv_symm (α := α) hσ),
    IsNondegenerate.interior_interiorEquiv_symm, Submodule.coe_neg]

/-- **Uniqueness of the solution of Moser's equation.** Where the slice `σ_t` is nondegenerate, a
vector field `Y` solves `ι_Y σ_t = -α_t` exactly when it is the Moser vector field at time `t`. -/
theorem eq_moserVectorField_iff
    (hσ : IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    {Y : (x : M) → TangentSpace I x} :
    RoughForm.interior Y
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val =
      -(SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val ↔
      Y = moserVectorField σ α t :=
  ⟨fun h ↦ hσ.interior_injective (h.trans (interior_moserVectorField hσ).symm),
    fun h ↦ h ▸ interior_moserVectorField hσ⟩

/-- Where the slice `σ_t` is nondegenerate, the Moser vector field at time `t` vanishes exactly
where `α_t` does. -/
theorem moserVectorField_eq_zero_iff
    (hσ : IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (x : M) :
    moserVectorField σ α t x = 0 ↔
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x = 0 := by
  rw [moserVectorField_eq_interiorEquiv_symm hσ, hσ.interiorEquiv_symm_apply_eq_zero_iff,
    Submodule.coe_neg, Pi.neg_apply, neg_eq_zero]

/-- If every slice `σ_t` is nondegenerate, the Moser vector field depends smoothly on `(t, x)`. -/
theorem contMDiff_moserVectorField (hσ : ∀ t,
      IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, moserVectorField σ α p.1 p.2⟩ : TangentBundle I M)) := by
  simpa only [moserVectorField_eq_interiorEquiv_symm (hσ _), map_neg] using
    contMDiff_interiorEquiv_symm_mpullback_prodMk σ hσ (-α)

end Field

/-! ### The Moser isotopy -/

section Isotopy

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  {σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2}

/-- **Moser's isotopy lemma for the Moser vector field.** Let the slices `σ_t` be symplectic and
the `α_t` primitives of their velocity, `ι_t^* L_{∂_t} σ = dα_t`. If the suspension of the Moser
vector field is complete, its time-dependent flow `φ_{s,t}` pulls `σ_t` back to `σ_s`. -/
theorem mpullback_timeDependentFlowOf_moserVectorField
    {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1} (hσ : ∀ t, IsSymplectic
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (hα : ∀ t, TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val)
    (hc : IsCompleteVectorField (timeDependentSuspensionField (moserVectorField σ α))) (s t : ℝ) :
    TauCeti.mpullback I I (timeDependentFlowOf (moserVectorField σ α) s t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val =
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ).val :=
  mpullback_timeDependentFlowOf_eq σ α hσ hα
    (fun t ↦ interior_moserVectorField (hσ t).isNondegenerate) hc s t

variable [CompactSpace M]
  (hσ : ∀ t,
    IsNondegenerate (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
  (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
include hσ

/-- On a compact manifold, the Moser vector field of a family of nondegenerate two-forms has a
complete suspension: its time-dependent flow is defined for all times. -/
theorem isCompleteVectorField_timeDependentSuspensionField_moserVectorField :
    IsCompleteVectorField (timeDependentSuspensionField (moserVectorField σ α)) :=
  isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
    ((contMDiff_moserVectorField hσ).of_le (by simp))

/-- **The Moser isotopy.** On a compact manifold without boundary, the time-dependent flow of the
Moser vector field `(σ_t♭)⁻¹ (-α_t)` of a family of nondegenerate two-forms `σ_t` and a family of
one-forms `α_t`, from time `s` to time `t`, as a diffeomorphism. When the `σ_t` are closed and the
`α_t` are primitives of their velocity, it pulls `σ_t` back to `σ_s`
(`TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph`). -/
def moserDiffeomorph (s t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  timeDependentFlowDiffeomorph
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α) le_top
    (contMDiff_moserVectorField hσ) s t

/-- The Moser isotopy is the time-dependent flow of the Moser vector field. -/
theorem moserDiffeomorph_apply (s t : ℝ) (x : M) :
    moserDiffeomorph hσ α s t x = timeDependentFlowOf (moserVectorField σ α) s t x :=
  timeDependentFlowDiffeomorph_apply _ _ _ s t x

/-- The Moser isotopy depends smoothly on both times and the point. -/
theorem contMDiff_moserDiffeomorph :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun p : (ℝ × ℝ) × M ↦ moserDiffeomorph hσ α p.1.1 p.1.2 p.2) := by
  simp only [moserDiffeomorph_apply]
  exact contMDiff_timeDependentFlowOf
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α) le_top
    (contMDiff_moserVectorField hσ)

/-- The Moser isotopy from a time to itself is the identity. -/
@[simp]
theorem moserDiffeomorph_self (s : ℝ) : moserDiffeomorph hσ α s s = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun x ↦ by rw [moserDiffeomorph_apply, timeDependentFlowOf_self]; rfl

/-- The Moser isotopy composes: flowing from `r` to `s` and then from `s` to `t` is flowing from
`r` to `t`. -/
@[simp]
theorem moserDiffeomorph_moserDiffeomorph (r s t : ℝ) (x : M) :
    moserDiffeomorph hσ α s t (moserDiffeomorph hσ α r s x) = moserDiffeomorph hσ α r t x := by
  simp only [moserDiffeomorph_apply]
  exact timeDependentFlowOf_trans
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α)
    ((contMDiff_moserVectorField hσ).of_le (by simp)) r s t x

/-- The inverse of the Moser isotopy from `s` to `t` is the Moser isotopy from `t` to `s`. -/
@[simp]
theorem moserDiffeomorph_symm (s t : ℝ) :
    (moserDiffeomorph hσ α s t).symm = moserDiffeomorph hσ α t s :=
  Diffeomorph.ext fun x ↦
    (timeDependentFlowDiffeomorph_symm_apply _ _ _ s t x).trans
      (moserDiffeomorph_apply hσ α t s x).symm

/-- The Moser isotopy fixes every point at which `α_u` vanishes for all `u`. -/
theorem moserDiffeomorph_apply_of_forall_eq_zero {x : M}
    (hx : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x = 0)
    (s t : ℝ) : moserDiffeomorph hσ α s t x = x := by
  rw [moserDiffeomorph_apply]
  exact timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((contMDiff_moserVectorField hσ).of_le (by simp))
    (fun u ↦ (moserVectorField_eq_zero_iff (hσ u) x).2 (hx u)) s t

/-- The Moser isotopy of the zero family of one-forms is the identity. -/
@[simp]
theorem moserDiffeomorph_zero (s t : ℝ) : moserDiffeomorph hσ 0 s t = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun _ ↦ moserDiffeomorph_apply_of_forall_eq_zero hσ 0 (fun _ ↦ by simp) s t

variable {α}

/-- **Moser's theorem for the Moser isotopy.** Let the slices `σ_t` be closed and nondegenerate,
and the `α_t` primitives of their velocity, `ι_t^* L_{∂_t} σ = dα_t`. Then the Moser isotopy
`φ_{s,t}` pulls `σ_t` back to `σ_s`. -/
theorem mpullback_moserDiffeomorph
    (hcl : ∀ t, SmoothForm.IsClosed
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (hα : ∀ t, TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val)
    (s t : ℝ) :
    SmoothForm.mpullback (moserDiffeomorph hσ α s t) (moserDiffeomorph hσ α s t).contMDiff
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) =
      SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ := by
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, funext (moserDiffeomorph_apply hσ α s t)]
  exact mpullback_timeDependentFlowOf_moserVectorField (fun u ↦ ⟨hcl u, hσ u⟩) hα
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α) s t

end Isotopy

end SmoothTwoForm

end TauCeti
