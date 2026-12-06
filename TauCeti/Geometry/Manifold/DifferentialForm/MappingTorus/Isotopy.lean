/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Isotopy

/-!
# Forms under the diffeomorphism of mapping tori induced by an isotopy

Let `φ, ψ : M ≃ₘ⟮I, I⟯ M` be diffeomorphisms and let `Φ` be a diffeotopy of `M` with
`ψ ∘ Φ₁ = φ`. The induced diffeomorphism `G : Y_φ ≃ Y_ψ`, `[t, x] ↦ [t, g_t x]`
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`), is built from the equivariant family
`g_t = ψ ^ (-⌊t⌋) ∘ Φ_(c (t - ⌊t⌋)) ∘ φ ^ ⌊t⌋` (`TauCeti.SmoothMappingTorus.diffeotopyFamily`).
This file records how `G` acts on the time form and on fiber forms.

* `G` lies over the circle, so it pulls the time form of `Y_ψ` back to the time form of `Y_φ`
  (`TauCeti.SmoothMappingTorus.mpullback_congrDiffeotopy_timeForm`).
* If `ψ` and every time slice `Φ_s` preserve a form `σ`, then so do `φ = ψ ∘ Φ₁` and every member
  `g_t` of the family (`TauCeti.SmoothMappingTorus.mpullback_diffeotopyFamily_eq_self`).
  Since `G` maps the fibre over `t` to the fibre over `t` by `g_t`, the pullback `G^* σ_v` of the
  fiber form of `σ` on `Y_ψ` restricts to `σ` on every fibre `x ↦ [t, x]` of `Y_φ`
  (`TauCeti.SmoothMappingTorus.mpullback_mk_mpullback_congrDiffeotopy_fiberForm`), like the fiber
  form of `σ` on `Y_φ` itself.

On the fibre over `0`, where `G` is the identity, this holds with no hypothesis on the diffeotopy
(`TauCeti.SmoothMappingTorus.mpullback_mk_zero_mpullback_congrDiffeotopy`).

Unlike the maps of mapping tori induced by conjugacies
(`TauCeti.SmoothMappingTorus.mpullback_map_fiberForm`), `G` need not pull the fiber form of `σ`
on `Y_ψ` back to the fiber form of `σ` on `Y_φ`, even when every `g_t` preserves `σ`: the pullback
of `G^* σ_v` to `ℝ × M` is the pullback of `σ` along `(t, x) ↦ g_t x`, which has terms containing
`dt` coming from the time derivative of the family `g_t`.

## Main results

* `TauCeti.SmoothMappingTorus.mpullback_diffeotopyFamily_eq_self`: the members of the family built
  from a diffeotopy through diffeomorphisms preserving `σ` preserve `σ`.
* `TauCeti.SmoothMappingTorus.mpullback_congrDiffeotopy_timeForm`: `G^* dt = dt`.
* `TauCeti.SmoothMappingTorus.mpullback_mk_zero_mpullback_congrDiffeotopy`: on the fibre over `0`,
  pulling back along `G` changes nothing.
* `TauCeti.SmoothMappingTorus.mpullback_mk_mpullback_congrDiffeotopy_fiberForm`: `G^* σ_v`
  restricts to `σ` on every fibre.

## References

* Morris W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 8 (isotopy).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {φ ψ : M ≃ₘ⟮I, I⟯ M} {Φ : Diffeotopy I ∞ M} {σ : SmoothForm I M F k}

/-- If `ψ` and every time slice `Φ_s` of a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ` preserve a form `σ`,
then every member `g_t = ψ ^ (-⌊t⌋) ∘ Φ_(c (t - ⌊t⌋)) ∘ φ ^ ⌊t⌋` of the family built from `Φ`
preserves `σ`. In particular `φ = ψ ∘ Φ₁` preserves `σ`. -/
theorem mpullback_diffeotopyFamily_eq_self (hΦ : ψ * Φ.final = φ)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ)
    (hΦσ : ∀ s, SmoothForm.mpullback (Φ.timeSlice s) (Φ.timeSlice s).contMDiff σ = σ) (t : ℝ) :
    SmoothForm.mpullback (diffeotopyFamily φ ψ Φ t) (diffeotopyFamily φ ψ Φ t).contMDiff σ = σ := by
  simp only [← SmoothForm.mem_diffeomorphStabilizer] at hψ hΦσ ⊢
  have hφ : φ ∈ SmoothForm.diffeomorphStabilizer σ := by
    rw [← hΦ, Diffeotopy.final_def]
    exact Subgroup.mul_mem _ hψ (hΦσ 1)
  rw [diffeotopyFamily_def]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hψ _) (hΦσ _))
    (Subgroup.zpow_mem _ hφ _)

variable [T2Space M] [LocallyCompactSpace M]

/-- The diffeomorphism `[t, x] ↦ [t, g_t x]` of mapping tori induced by a diffeotopy pulls the
time form back to the time form, since it lies over the circle. -/
@[simp]
theorem mpullback_congrDiffeotopy_timeForm (hΦ : ψ * Φ.final = φ) :
    SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl) (congrDiffeotopy Φ hΦ le_rfl).contMDiff
        (timeForm ψ) =
      timeForm φ := by
  have hcomp : proj ψ ∘ congrDiffeotopy Φ hΦ le_rfl = proj φ :=
    funext (proj_congrDiffeotopy hΦ le_rfl)
  rw [timeForm_def, timeForm_def, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [hcomp]

/-- The diffeomorphism `[t, x] ↦ [t, g_t x]` of mapping tori induced by a diffeotopy is the
identity on the fibre over `0`, so a form pulled back along it restricts on the fibre `x ↦ [0, x]`
of `Y_φ` as the form itself restricts on the fibre `x ↦ [0, x]` of `Y_ψ`. -/
@[simp]
theorem mpullback_mk_zero_mpullback_congrDiffeotopy (hΦ : ψ * Φ.final = φ)
    (β : SmoothForm (𝓘(ℝ).prod I) (SmoothMappingTorus ψ) F k) :
    SmoothForm.mpullback (mk φ 0) (contMDiff_mk φ 0)
        (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
          (congrDiffeotopy Φ hΦ le_rfl).contMDiff β) =
      SmoothForm.mpullback (mk ψ 0) (contMDiff_mk ψ 0) β := by
  have hcomp : congrDiffeotopy Φ hΦ le_rfl ∘ mk φ 0 = mk ψ 0 :=
    funext (congrDiffeotopy_mk_zero hΦ le_rfl)
  rw [SmoothForm.mpullback_mpullback]
  simp only [hcomp]

/-- If `ψ` and every time slice `Φ_s` of a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ` preserve a form `σ`,
then the pullback of the fiber form of `σ` on `Y_ψ` along the induced diffeomorphism
`[t, x] ↦ [t, g_t x]` restricts to `σ` on every fibre `x ↦ [t, x]` of `Y_φ`. -/
theorem mpullback_mk_mpullback_congrDiffeotopy_fiberForm (hΦ : ψ * Φ.final = φ)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ)
    (hΦσ : ∀ s, SmoothForm.mpullback (Φ.timeSlice s) (Φ.timeSlice s).contMDiff σ = σ) (t : ℝ) :
    SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t)
        (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
          (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ)) =
      σ := by
  have hcomp : congrDiffeotopy Φ hΦ le_rfl ∘ mk φ t = mk ψ t ∘ diffeotopyFamily φ ψ Φ t :=
    funext (congrDiffeotopy_mk hΦ le_rfl t)
  rw [SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_mk φ t)
      (congrDiffeotopy Φ hΦ le_rfl).contMDiff (diffeotopyFamily φ ψ Φ t).contMDiff
      (contMDiff_mk ψ t) hcomp,
    mpullback_mk_fiberForm]
  exact mpullback_diffeotopyFamily_eq_self hΦ hψ hΦσ t

end TauCeti.SmoothMappingTorus
