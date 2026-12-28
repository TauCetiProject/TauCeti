/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
public import TauCeti.Geometry.Symplectic.Manifold.Family
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Moser's stability theorem

A smooth family of two-forms on a manifold `M` is a smooth two-form `σ` on `ℝ × M`, whose slice
at time `t` is the form `σ_t = ι_t^* σ` on `M`, pulled back along the inclusion `ι_t : x ↦ (t, x)`.
Its velocity is the slice `ι_t^* L_{∂_t} σ` of the Lie derivative along the time coordinate field
(`TauCeti.hasDerivAt_mpullback_prodMk`). Let every `σ_t` be symplectic, and let the family be
*exact* in time: there is a smooth family of one-forms `α_t` with `ι_t^* L_{∂_t} σ = dα_t`.

**Moser's trick** solves `ι_{X_t} σ_t = -α_t` for a time-dependent vector field, the
**Moser vector field** `X_t = (σ_t♭)⁻¹ (-α_t)` (`TauCeti.SmoothTwoForm.moserVectorField`), by
inverting the flat maps of the slices (`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv`).
Where `σ_t` is nondegenerate it is the unique solution
(`TauCeti.SmoothTwoForm.eq_moserVectorField_iff`). Two facts make it work.

* The vector field `X_t` depends smoothly on `(t, x)`, because the flat maps of the slices and
  their inverses do (`TauCeti.SmoothTwoForm.contMDiff_interiorEquiv_symm_mpullback_prodMk`).
* For a single symplectic form `τ` on `M`, Cartan's formula gives `L_X τ = d(ι_X τ)`; so the
  field `X = (τ♭)⁻¹ β` has `L_X τ = dβ`
  (`TauCeti.SmoothTwoForm.IsSymplectic.mlieDerivForm_interiorEquiv_symm`). Hence the rate
  `ι_t^* L_{∂_t} σ + L_{X_t} σ_t = dα_t - dα_t` vanishes.

By Moser's principle for families of forms
(`TauCeti.mpullback_timeDependentFlowOf_mpullback_prodMk_eq`), the time-dependent flow `φ_{s,t}`
of any vector field with `ι_{X_t} σ_t = -α_t` then satisfies `φ_{s,t}^* σ_t = σ_s`, as soon as
its suspension is complete (`TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_eq`). Without
completeness, the flow of the Moser vector field still pulls `σ_t` back to `σ_s` at every point
where it is defined, and the field vanishes exactly where `α_t` does
(`TauCeti.SmoothTwoForm.exists_contMDiff_mpullback_timeDependentFlowOf_apply_eq`).

The suspension is complete when every `α_t` vanishes outside one fixed compact set, since `X_t`
vanishes where `α_t` does. This gives **Moser's stability theorem** with support control
(`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_eq_of_isCompact`): there is an isotopy `ψ_t`,
jointly smooth in `(t, x)`, with `ψ_0 = id` and `ψ_t^* σ_t = σ_0`, which fixes every point at
which `α_t` vanishes for all `t`, and in particular every point outside the compact set. On a
compact manifold no support condition is needed, and the flow of the Moser vector field is the
Moser isotopy of `TauCeti.Geometry.Symplectic.Manifold.Moser.Isotopy`.

The families are parametrized by the whole real line, and the primitives `α_t` are part of the
data. Equality of the de Rham classes of the slices alone does not provide them: it is the
exactness of the velocity which the theorem uses.

## Main definitions

* `TauCeti.SmoothTwoForm.moserVectorField`: the Moser vector field `(σ_t♭)⁻¹ (-α_t)`.

## Main results

* `TauCeti.SmoothTwoForm.eq_moserVectorField_iff`: the Moser vector field is the unique solution
  of Moser's equation.
* `TauCeti.SmoothTwoForm.mpullback_timeDependentFlowOf_eq`: a complete Moser flow pulls `σ_t`
  back to `σ_s`.
* `TauCeti.SmoothTwoForm.exists_contMDiff_mpullback_timeDependentFlowOf_apply_eq`: the flow of
  the Moser vector field pulls `σ_t` back to `σ_s` wherever it is defined.
* `TauCeti.SmoothTwoForm.exists_isotopy_mpullback_eq_of_isCompact`: Moser's stability theorem for
  primitives supported in a fixed compact set.

## References

* J. Moser, *On the volume elements on a manifold*, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy and Moser stability).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 7 (Moser's theorems and Moser's trick).

## Acknowledgements

The isotopy assembly here (completeness of the suspension, the flow diffeomorphisms
`TauCeti.timeDependentFlowDiffeomorph`, and Moser's principle for families of forms) follows the
same skeleton as the Gray stability proof for contact forms in Tau Ceti pull request
https://github.com/TauCetiProject/TauCeti/pull/35119.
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

/-! ### Moser's stability theorem -/

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **Moser's lemma along the domain of the flow.** Let `σ` be a smooth two-form on `ℝ × M` whose
slices `σ_t = ι_t^* σ` are symplectic, and let `α` be a smooth one-form on `ℝ × M` whose slices are
primitives of the velocity, `ι_t^* L_{∂_t} σ = dα_t`. Then the Moser field, the solution `X` of
Moser's equation `ι_{X_t} σ_t = -α_t`, is a smooth time-dependent vector field which vanishes
exactly where `α_t` does, and its time-dependent flow `φ_{s,t}` pulls `σ_t` back to `σ_s` at every
point `x` where `φ_{s,t} x` is defined: `(φ_{s,t}^* σ_t)ₓ = (σ_s)ₓ`. No completeness of the flow
is assumed. -/
theorem exists_contMDiff_mpullback_timeDependentFlowOf_apply_eq
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2) (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hσ : ∀ t, IsSymplectic
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (hα : ∀ t, TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val) :
    ∃ X : ℝ → (x : M) → TangentSpace I x,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) ∧
      (∀ t, RoughForm.interior (X t)
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val =
        -(SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val) ∧
      (∀ t x, X t x = 0 ↔
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x = 0) ∧
      ∀ s t x, ((s, t), x) ∈ timeDependentFlowDomain X →
        TauCeti.mpullback I I (timeDependentFlowOf X s t)
            (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val x =
          (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ).val x := by
  -- The Moser vector field `X_t = (σ_t♭)⁻¹ (-α_t)`.
  have hX := contMDiff_moserVectorField (α := α) fun t ↦ (hσ t).isNondegenerate
  refine ⟨moserVectorField σ α, hX, fun t ↦ interior_moserVectorField (hσ t).isNondegenerate,
    fun t ↦ moserVectorField_eq_zero_iff (hσ t).isNondegenerate, fun s t x hx ↦ ?_⟩
  -- The rate `ι_t^* L_{∂_t} σ + L_{X_t} σ_t = dα_t - dα_t` vanishes.
  have hL (t : ℝ) : TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) +
      mlieDerivForm (moserVectorField σ α t)
        (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) σ.val) = 0 := by
    have h := (hσ t).mlieDerivForm_interiorEquiv_symm
      (-SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α)
    rw [← funext (moserVectorField_eq_interiorEquiv_symm (hσ t).isNondegenerate),
      Submodule.coe_neg, mextDeriv_neg, SmoothForm.coe_mpullback _ _ σ] at h
    rw [hα t, h, add_neg_cancel]
  simp only [SmoothForm.coe_mpullback]
  exact mpullback_timeDependentFlowOf_mpullback_prodMk_apply_eq_of_mem (hX.of_le (by simp))
    (σ.contMDiff.of_le (by simp)) hL hx

/-- **Moser's isotopy lemma.** Let `σ` be a smooth two-form on `ℝ × M` whose slices
`σ_t = ι_t^* σ` are symplectic, and let `α` be a smooth one-form on `ℝ × M` whose slices are
primitives of the velocity, `ι_t^* L_{∂_t} σ = dα_t`. If a time-dependent vector field `X` solves
Moser's equation `ι_{X_t} σ_t = -α_t` and its suspension is complete, then its time-dependent flow
`φ_{s,t}` pulls `σ_t` back to `σ_s`, for all times `s` and `t`. -/
theorem mpullback_timeDependentFlowOf_eq (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hσ : ∀ t, IsSymplectic
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (hα : ∀ t, TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val)
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ∀ t, RoughForm.interior (X t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val =
      -(SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val)
    (hc : IsCompleteVectorField (timeDependentSuspensionField X)) (s t : ℝ) :
    TauCeti.mpullback I I (timeDependentFlowOf X s t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ).val =
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ).val := by
  -- Moser's equation determines `X_t`, so `X` is the Moser field.
  obtain ⟨X', -, hX'σ, -, hflow⟩ :=
    exists_contMDiff_mpullback_timeDependentFlowOf_apply_eq σ α hσ hα
  obtain rfl : X = X' := funext fun t ↦ (hσ t).isNondegenerate.interior_injective (by
    beta_reduce
    rw [hX t, hX'σ t])
  funext x
  exact hflow s t x ((timeDependentFlowDomain_eq_univ hc).symm ▸ mem_univ _)

/-- **Moser's stability theorem**, with support control. Let `σ` be a smooth two-form on `ℝ × M`
whose slices `σ_t = ι_t^* σ` are symplectic, and let `α` be a smooth one-form on `ℝ × M` whose
slices are primitives of the velocity, `ι_t^* L_{∂_t} σ = dα_t`, and all vanish outside a fixed
compact set `K`. Then there is an isotopy `ψ_t` of `M`, jointly smooth in `(t, x)`, with
`ψ_0 = id` and `ψ_t^* σ_t = σ_0` for every `t`, which fixes every point at which `α_t` vanishes
for all `t`. In particular it fixes every point outside `K`. -/
theorem exists_isotopy_mpullback_eq_of_isCompact (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hσ : ∀ t, IsSymplectic
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (hα : ∀ t, TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val)
    {K : Set M} (hK : IsCompact K) (hαK : ∀ t, ∀ x ∉ K,
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x = 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧
      (∀ t x, (∀ u,
        (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x = 0) →
        ψ t x = x) ∧
      ∀ t, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) =
        SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) σ := by
  -- The Moser vector field `X_t = (σ_t♭)⁻¹ (-α_t)` vanishes exactly where `α_t` does, so
  -- outside `K`.
  obtain ⟨X, hX, -, hX0, hXσ⟩ := exists_contMDiff_mpullback_timeDependentFlowOf_apply_eq σ α hσ hα
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hc : IsCompleteVectorField (timeDependentSuspensionField X) :=
    isCompleteVectorField_timeDependentSuspensionField hX₁ hK fun u y hy ↦ (hX0 u y).2 (hαK u y hy)
  refine ⟨fun t ↦ timeDependentFlowDiffeomorph hc (n := ⊤) le_top hX 0 t, ?_, fun x ↦ ?_,
    fun t x hx ↦ ?_, fun t ↦ Subtype.ext ?_⟩
  · simp only [timeDependentFlowDiffeomorph_apply]
    exact (contMDiff_timeDependentFlowOf hc (n := ⊤) le_top hX).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  · rw [timeDependentFlowDiffeomorph_apply]
    exact timeDependentFlowOf_self X 0 x
  · rw [timeDependentFlowDiffeomorph_apply]
    exact timeDependentFlowOf_eq_self_of_forall_eq_zero
      (fun _ ↦ hX₁.contMDiffAt) (fun u ↦ (hX0 u x).2 (hx u)) 0 t
  · have hψ : ⇑(timeDependentFlowDiffeomorph hc (n := ⊤) le_top hX 0 t) =
        timeDependentFlowOf X 0 t :=
      funext (timeDependentFlowDiffeomorph_apply hc le_top hX 0 t)
    rw [SmoothForm.coe_mpullback _ _
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ), hψ]
    funext x
    exact hXσ 0 t x ((timeDependentFlowDomain_eq_univ hc).symm ▸ mem_univ _)

end SmoothTwoForm

end TauCeti
