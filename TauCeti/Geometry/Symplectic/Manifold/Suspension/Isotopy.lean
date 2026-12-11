/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus.Isotopy
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.MappingTorus
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Basic

/-!
# Symplectic suspensions of isotopic symplectomorphisms

Let `φ, ψ : M ≃ₘ⟮I, I⟯ M` preserve a two-form `σ`, and let `Φ` be a diffeotopy of `M` through
diffeomorphisms preserving `σ`, with `ψ ∘ Φ₁ = φ`, for instance a Hamiltonian isotopy of a
symplectic surface. The diffeotopy induces a diffeomorphism `G : Y_φ ≃ Y_ψ`, `[t, x] ↦ [t, g_t x]`,
over the circle (`TauCeti.SmoothMappingTorus.congrDiffeotopy`), and with it the diffeomorphism
`id × G` of the symplectic suspensions `X_φ = (ℝ / ℤ)_s × Y_φ` and `X_ψ = (ℝ / ℤ)_s × Y_ψ`. This
file compares the suspension form `Ω_ψ = ds ∧ dt + σ_v` of `ψ`, pulled back along `id × G`, with
the suspension form `Ω_φ` of `φ`, and joins them by symplectic forms on the fixed manifold `X_φ`.

**The pulled back form.** Since `G` lies over the circle, `id × G` pulls `Ω_ψ` back to
`ds ∧ dt + G^* σ_v` (`TauCeti.SmoothMappingTorus.mpullback_prodMap_congrDiffeotopy_suspensionForm`).
The two-form `G^* σ_v` on `Y_φ` restricts to `σ` on every fibre, like the fiber form of `σ` on
`Y_φ`, but it need not equal that fiber form: the two differ by terms containing `dt`. So `id × G`
is in general not a symplectomorphism from `Ω_φ` to `Ω_ψ`.

**A criterion.** For any two-form `τ` on `Y_φ`, the form `ds ∧ dt + τ` on `X_φ` is closed exactly
when `τ` is (`TauCeti.SmoothMappingTorus.isClosed_wedge_timeForm_add_mpullback_snd_iff`), and it is
nondegenerate exactly when `τ` restricts to a nondegenerate form on every fibre of `Y_φ`
(`TauCeti.SmoothMappingTorus.isNondegenerate_wedge_timeForm_add_mpullback_snd_iff`).

**The isotopy of forms.** For every real `s` the two-form

`Ω_s = Ω_φ + s (G^* σ_v - σ_v)`

on `X_φ`, with the difference pulled back from `Y_φ`
(`TauCeti.SmoothMappingTorus.suspensionIsotopyForm`), is `ds ∧ dt + τ_s` for a two-form
`τ_s = (1 - s) σ_v + s G^* σ_v` on `Y_φ` restricting to `σ` on every fibre. By the criterion, `Ω_s`
is closed exactly when `σ` is
(`TauCeti.SmoothMappingTorus.isClosed_suspensionIsotopyForm_iff`), nondegenerate exactly when `σ`
is (`TauCeti.SmoothMappingTorus.isNondegenerate_suspensionIsotopyForm_iff`), and so symplectic
exactly when `σ` is (`TauCeti.SmoothMappingTorus.isSymplectic_suspensionIsotopyForm_iff`). It
starts at `Ω_0 = Ω_φ` (`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_zero`) and ends at
`Ω_1 = (id × G)^* Ω_ψ` (`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_one`). So a perturbation
of the monodromy through an isotopy of symplectomorphisms is realized, after the diffeomorphism
`id × G`, as an affine path of symplectic forms on the fixed suspension `X_φ`.

**Hamiltonian isotopies.** When `Φ` is a Hamiltonian diffeotopy, `G^* σ_v - σ_v` is exact, so the
forms `Ω_s` all have one de Rham class
(`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_sub_suspensionIsotopyForm_mem_exactForms`): the
path stays in a single cohomology class, that of `Ω_φ`.

## Main definitions

* `TauCeti.SmoothMappingTorus.suspensionIsotopyForm`: the forms `Ω_s = Ω_φ + s (G^* σ_v - σ_v)`
  on `X_φ`.

## Main results

* `TauCeti.SmoothMappingTorus.mpullback_prodMap_congrDiffeotopy_suspensionForm`:
  `(id × G)^* Ω_ψ = ds ∧ dt + G^* σ_v`.
* `TauCeti.SmoothMappingTorus.suspensionIsotopyForm_zero`,
  `TauCeti.SmoothMappingTorus.suspensionIsotopyForm_one`: `Ω_0 = Ω_φ` and `Ω_1 = (id × G)^* Ω_ψ`.
* `TauCeti.SmoothMappingTorus.isSymplectic_suspensionIsotopyForm_iff`: every `Ω_s` is symplectic
  exactly when `σ` is.
* `TauCeti.SmoothMappingTorus.suspensionIsotopyForm_sub_suspensionIsotopyForm_mem_exactForms`: along
  a Hamiltonian isotopy, the forms `Ω_s` differ by exact forms.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354 (the form `ds ∧ dt + ω_φ` on `ℝ × Y_φ`).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 6.3 (symplectic mapping tori).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ ψ : M ≃ₘ⟮I, I⟯ M} {Φ : Diffeotopy I ∞ M} (hΦ : ψ * Φ.final = φ) {σ : SmoothTwoForm I M}
  {hφ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ}

include hΦ in
/-- The diffeomorphism `(θ, [t, x]) ↦ (θ, [t, g_t x])` of symplectic suspensions induced by a
diffeotopy `Φ` with `ψ ∘ Φ₁ = φ` pulls the form `Ω = ds ∧ dt + σ_v` of `ψ` back to
`ds ∧ dt + G^* σ_v`, where `G` is the induced diffeomorphism of mapping tori. -/
theorem mpullback_prodMap_congrDiffeotopy_suspensionForm :
    SmoothForm.mpullback (Prod.map id (congrDiffeotopy Φ hΦ le_rfl))
        (contMDiff_id.prodMap (congrDiffeotopy Φ hΦ le_rfl).contMDiff) (suspensionForm ψ σ hψ) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd
          (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
            (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ)) := by
  have hm := (congrDiffeotopy Φ hΦ le_rfl).contMDiff
  rw [suspensionForm_def, map_add, SmoothForm.mpullback_prodMap_mpullback_snd contMDiff_id hm]
  -- The wedge `ds ∧ dt` has degree `1 + 1`, which `rw` does not match with the degree `2` of `Ω`.
  refine congrArg (· + _) ((SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd (k := 1) (l := 1)
    contMDiff_id hm _ _).trans ?_)
  rw [SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_congrDiffeotopy_timeForm]

variable (Φ σ hφ hψ) in
/-- The two-forms `Ω_s = Ω_φ + s (G^* σ_v - σ_v)` on `(ℝ / ℤ) × Y_φ`, `s ∈ ℝ`, joining the
suspension form `Ω_φ` of `φ` (at `s = 0`) to the pullback of the suspension form `Ω_ψ` of `ψ` along
the diffeomorphism `id × G` induced by a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ` (at `s = 1`). Here `σ_v`
is the fiber form of `σ` on `Y_φ` and `G^* σ_v` the pullback of the fiber form of `σ` on `Y_ψ`.
When `σ` is symplectic and preserved by every time slice of `Φ`, all of them are symplectic
(`TauCeti.SmoothMappingTorus.isSymplectic_suspensionIsotopyForm_iff`). -/
def suspensionIsotopyForm (s : ℝ) :
    SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) :=
  suspensionForm φ σ hφ + s • SmoothForm.mpullback Prod.snd contMDiff_snd
    (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl) (congrDiffeotopy Φ hΦ le_rfl).contMDiff
      (fiberForm ψ σ hψ) - fiberForm φ σ hφ)

/-- The form `Ω_s` is `Ω_φ + s (G^* σ_v - σ_v)`. -/
theorem suspensionIsotopyForm_def (s : ℝ) :
    suspensionIsotopyForm Φ hΦ σ hφ hψ s =
      suspensionForm φ σ hφ + s • SmoothForm.mpullback Prod.snd contMDiff_snd
        (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
          (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ) - fiberForm φ σ hφ) :=
  (rfl)

/-- At `s = 0` the form `Ω_s` is the suspension form `Ω_φ` of `φ`. -/
@[simp]
theorem suspensionIsotopyForm_zero :
    suspensionIsotopyForm Φ hΦ σ hφ hψ 0 = suspensionForm φ σ hφ := by
  rw [suspensionIsotopyForm_def, zero_smul, add_zero]

/-- At `s = 1` the form `Ω_s` is the pullback of the suspension form `Ω_ψ` of `ψ` along the
diffeomorphism `id × G` of symplectic suspensions induced by the diffeotopy. -/
@[simp]
theorem suspensionIsotopyForm_one :
    suspensionIsotopyForm Φ hΦ σ hφ hψ 1 =
      SmoothForm.mpullback (Prod.map id (congrDiffeotopy Φ hΦ le_rfl))
        (contMDiff_id.prodMap (congrDiffeotopy Φ hΦ le_rfl).contMDiff) (suspensionForm ψ σ hψ) := by
  rw [suspensionIsotopyForm_def, one_smul, mpullback_prodMap_congrDiffeotopy_suspensionForm,
    suspensionForm_def, map_sub, add_add_sub_cancel]

/-- The form `Ω_s` is `ds ∧ dt + τ_s` for the two-form `τ_s = σ_v + s (G^* σ_v - σ_v)` on `Y_φ`. -/
private theorem suspensionIsotopyForm_eq_wedge_add (s : ℝ) :
    suspensionIsotopyForm Φ hΦ σ hφ hψ s =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd
          (fiberForm φ σ hφ + s • (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
            (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ) - fiberForm φ σ hφ)) := by
  rw [suspensionIsotopyForm_def, suspensionForm_def, map_add, map_smul, add_assoc]

/-- The form `Ω_s` is closed exactly when `σ` is. -/
@[simp]
theorem isClosed_suspensionIsotopyForm_iff (s : ℝ) :
    (suspensionIsotopyForm Φ hΦ σ hφ hψ s).IsClosed ↔ σ.IsClosed := by
  rw [suspensionIsotopyForm_eq_wedge_add, isClosed_wedge_timeForm_add_mpullback_snd_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- On the fibre over `0`, both `σ_v` and `G^* σ_v` restrict to `σ`.
    have h₀ := h.mpullback (mk φ 0) (contMDiff_mk φ 0)
    simpa only [map_add, map_smul, map_sub, mpullback_mk_zero_mpullback_congrDiffeotopy,
      mpullback_mk_fiberForm, sub_self, smul_zero, add_zero] using h₀
  · have hφv : (fiberForm φ σ hφ).IsClosed := isClosed_fiberForm_iff.2 h
    exact hφv.add ((((isClosed_fiberForm_iff.2 h).mpullback _ _).sub hφv).smul s)

/-- **Along a Hamiltonian isotopy the forms `Ω_s` are cohomologous.** If `Φ` is a Hamiltonian
diffeotopy of `(M, σ)`, then `G^* σ_v - σ_v` is exact on `Y_φ`
(`TauCeti.SmoothMappingTorus.mpullback_congrDiffeotopy_fiberForm_sub_mem_exactForms`), so any two of
the forms `Ω_s = Ω_φ + s (G^* σ_v - σ_v)` differ by an exact form: all of them, and in particular
`Ω_φ = Ω_0` and `(id × G)^* Ω_ψ = Ω_1`, have the same de Rham class. -/
theorem suspensionIsotopyForm_sub_suspensionIsotopyForm_mem_exactForms (hH : Φ.IsHamiltonian σ)
    (s s' : ℝ) :
    suspensionIsotopyForm Φ hΦ σ hφ hψ s - suspensionIsotopyForm Φ hΦ σ hφ hψ s' ∈
      exactForms (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) 2 := by
  have hD := mpullback_congrDiffeotopy_fiberForm_sub_mem_exactForms hΦ hH hφ hψ
  rw [exactForms_succ] at hD ⊢
  obtain ⟨γ, hγ⟩ := hD
  have hX : SmoothForm.mpullback (Prod.snd : UnitAddCircle × SmoothMappingTorus φ → _) contMDiff_snd
      (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl) (congrDiffeotopy Φ hΦ le_rfl).contMDiff
        (fiberForm ψ σ hψ) - fiberForm φ σ hφ) ∈
        LinearMap.range (mextDerivₗ (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (F := ℝ) 1) :=
    ⟨SmoothForm.mpullback Prod.snd contMDiff_snd γ, by rw [SmoothForm.mextDerivₗ_mpullback, hγ]⟩
  rw [suspensionIsotopyForm_def, suspensionIsotopyForm_def, add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ s hX) (Submodule.smul_mem _ s' hX)

variable (hΦσ : ∀ s, SmoothForm.mpullback (Φ.timeSlice s) (Φ.timeSlice s).contMDiff σ = σ)
include hΦσ

/-- If every time slice of the diffeotopy preserves `σ`, then the form `Ω_s` is nondegenerate
exactly when `σ` is. -/
theorem isNondegenerate_suspensionIsotopyForm_iff (s : ℝ) :
    (suspensionIsotopyForm Φ hΦ σ hφ hψ s).IsNondegenerate ↔ σ.IsNondegenerate := by
  rw [suspensionIsotopyForm_eq_wedge_add, isNondegenerate_wedge_timeForm_add_mpullback_snd_iff]
  -- On every fibre, both `σ_v` and `G^* σ_v` restrict to `σ`.
  simp only [map_add, map_smul, map_sub, mpullback_mk_fiberForm,
    mpullback_mk_mpullback_congrDiffeotopy_fiberForm hΦ hψ hΦσ, sub_self, smul_zero, add_zero,
    forall_const]

/-- If every time slice of the diffeotopy preserves `σ`, then the form `Ω_s` is symplectic exactly
when `σ` is. So a diffeotopy through symplectomorphisms of `(M, σ)` joins the suspension form of
`φ` to the pullback of the suspension form of `ψ` along `id × G` by symplectic forms on
`(ℝ / ℤ) × Y_φ`. -/
theorem isSymplectic_suspensionIsotopyForm_iff (s : ℝ) :
    (suspensionIsotopyForm Φ hΦ σ hφ hψ s).IsSymplectic ↔ σ.IsSymplectic :=
  ⟨fun h ↦ ⟨(isClosed_suspensionIsotopyForm_iff hΦ s).1 h.isClosed,
      (isNondegenerate_suspensionIsotopyForm_iff hΦ hΦσ s).1 h.isNondegenerate⟩,
    fun h ↦ ⟨(isClosed_suspensionIsotopyForm_iff hΦ s).2 h.isClosed,
      (isNondegenerate_suspensionIsotopyForm_iff hΦ hΦσ s).2 h.isNondegenerate⟩⟩

end TauCeti.SmoothMappingTorus
