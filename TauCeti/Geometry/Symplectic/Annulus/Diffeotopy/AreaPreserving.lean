/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus.Boundary
import TauCeti.Geometry.Symplectic.Annulus.Strip.AreaPreserving
import TauCeti.Geometry.Symplectic.Annulus.Strip.Projection
import TauCeti.Geometry.Symplectic.Annulus.Strip.TwoForm

/-!
# Area-preserving isotopies of the closed annulus

Let `σ` be an area form, that is, a nondegenerate smooth two-form, on the closed annulus
`A = [0, 1] × ℝ/ℤ` (`TauCeti.Annulus`). A smooth diffeomorphism `f` of `A` which preserves `σ` and
maps the boundary circle `{0} × ℝ/ℤ` into itself, hence each boundary circle into itself, is
isotopic to the identity through diffeomorphisms preserving `σ`
(`TauCeti.exists_diffeotopy_annulus_final_eq_and_mpullback_eq_iff`). Both conditions are also
necessary, since every stage of a diffeotopy of `A` maps each boundary circle into itself.

No isotopy from `f` to the identity is assumed to be given, Hamiltonian or otherwise. The isotopy
which is constructed may rotate the boundary circles.

For the proof, read `σ` on the strip `ℝ × [0, 1]` as `ρ dx ∧ dy` with `ρ` nowhere zero
(`TauCeti.stripDensity`), and let `F` be a lift of `f`. Since `ρ (F p) det DF_p = ρ p` and `ρ` has
constant sign, `F` has positive Jacobian determinant. It therefore increases along the boundary
line `y = 0` and commutes with the deck translation `(x, y) ↦ (x + 1, y)`, rather than
carrying it to its inverse. So `F` is joined to the identity by an isotopy of lifts preserving
`ρ dx ∧ dy` (`TauCeti.exists_isotopy_strip_mul_det_fderiv_eq`), which descends to `A`.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
* Charles Conley and Eduard Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {σ : SmoothTwoForm ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus}

/-- The nontrivial direction of
`TauCeti.exists_diffeotopy_annulus_final_eq_and_mpullback_eq_iff`, for a two-form with positive
density on the strip. -/
private theorem exists_diffeotopy_mpullback_eq_of_stripDensity_pos
    (hpos : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < stripDensity σ p)
    {f : Diff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ∞} (h₀ : ∀ θ, (f (0, θ)).1 = 0)
    (hf : SmoothForm.mpullback f f.contMDiff σ = σ) :
    ∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ Annulus, Φ.final = f ∧
      ∀ t, SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff σ = σ := by
  have h₁ : ∀ θ, (f (1, θ)).1 = 1 := by
    rw [← Diffeomorph.coe_toHomeomorph] at h₀ ⊢
    exact fst_apply_annulus_one_of_forall_fst_apply_annulus_zero h₀
  obtain ⟨F, hF, hFS, hinj, -, hFf, d, hd1, hd⟩ := exists_strip_lift (by simp) f
  have hFd : DifferentiableOn ℝ F (univ ×ˢ Icc 0 1) := hF.differentiableOn (by simp)
  have hdet := (mpullback_eq_self_iff_stripDensity_mul_det f.contMDiff hFd hFS hFf).1 hf
  have hF₀ (x : ℝ) : (F (x, 0)).2 = 0 := by simpa using snd_apply_mk_coe_of_lift hFS hFf h₀ x
  -- The lift has positive Jacobian determinant, so it commutes with the deck translation.
  obtain rfl : d = 1 := by
    have hmem (x : ℝ) : ((x, 0) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by simp
    have hlt := strictMono_fst_apply_mk_zero_of_det_fderivWithin_pos hFS hF₀
      (fun x ↦ pos_of_mul_pos_right ((hdet _ (hmem x)).symm ▸ hpos _ (hmem x))
        (hpos _ (hFS (hmem x))).le) (zero_lt_one (α := ℝ))
    have hd0 := congrArg Prod.fst (hd _ (hmem 0))
    simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.fst_add] at hd0
    have : 0 < d := by exact_mod_cast (by linarith : (0 : ℝ) < d)
    omega
  obtain ⟨H, hH, hH0, hH1, hHS, hHdet⟩ := exists_isotopy_strip_mul_det_fderiv_eq
    contDiffOn_stripDensity
    (fun x y hy ↦ by simpa using stripDensity_add_one (σ := σ) (p := (x, y)) ⟨mem_univ _, hy⟩)
    (fun x y hy ↦ hpos _ ⟨mem_univ _, hy⟩) hF (by simpa using hd) hFS hinj hF₀
    (fun x ↦ by simpa using snd_apply_mk_coe_of_lift hFS hFf h₁ x) hdet
  obtain ⟨Φ, hΦf, hΦ⟩ := exists_diffeotopy_final_eq_of_isStripDiffeomorph (n := ⊤) le_top hFf
    (by simpa using hH) hHS (hH0 ▸ eqOn_refl _ _) hH1
  refine ⟨Φ, DFunLike.coe_injective hΦf, fun t ↦ ?_⟩
  have hHt (p : ℝ × ℝ) : DifferentiableAt ℝ (H t) p :=
    (hH.comp ((contDiff_const (c := (t : ℝ))).prodMk contDiff_id)).differentiable (by simp) p
  refine (mpullback_eq_self_iff_stripDensity_mul_det _
    (fun p _ ↦ (hHt p).differentiableWithinAt) (hHS t).mapsTo fun p hp ↦ ?_).2 fun p hp ↦ ?_
  · rw [Diffeotopy.timeSlice_apply, hΦ t p hp]
  · rw [(hHt p).fderivWithin (uniqueDiffOn_univ_prod_Icc_zero_one p hp)]
    exact hHdet t p hp

/-- **Area-preserving diffeomorphisms of the closed annulus isotopic to the identity.** For an area
form `σ` on the closed annulus `[0, 1] × ℝ/ℤ`, a smooth diffeomorphism `f` is the final map of a
diffeotopy starting at the identity all of whose stages preserve `σ` exactly when `f` preserves `σ`
and maps the boundary circle `{0} × ℝ/ℤ` into itself, hence also the other one
(`TauCeti.fst_apply_annulus_one_of_forall_fst_apply_annulus_zero`). -/
theorem exists_diffeotopy_annulus_final_eq_and_mpullback_eq_iff (hσ : σ.IsNondegenerate)
    {f : Diff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ∞} :
    (∃ Φ : Diffeotopy ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ Annulus, Φ.final = f ∧
      ∀ t, SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff σ = σ) ↔
      (∀ θ, (f (0, θ)).1 = 0) ∧ SmoothForm.mpullback f f.contMDiff σ = σ := by
  refine ⟨?_, fun ⟨h₀, hf⟩ ↦ ?_⟩
  · rintro ⟨Φ, rfl, hΦ⟩
    rw [Φ.final_def]
    exact ⟨fun θ ↦ by rw [Φ.timeSlice_apply, Φ.fst_apply_annulus_zero], hΦ 1⟩
  obtain hpos | hneg := hσ.stripDensity_pos_or_neg
  · exact exists_diffeotopy_mpullback_eq_of_stripDensity_pos hpos h₀ hf
  · -- Replace `σ` by `-σ`, which the same maps preserve.
    obtain ⟨Φ, hΦf, hΦ⟩ := exists_diffeotopy_mpullback_eq_of_stripDensity_pos (σ := -σ)
      (fun p hp ↦ by simpa using hneg p hp) h₀ (by rw [map_neg, hf])
    exact ⟨Φ, hΦf, fun t ↦ neg_injective (by rw [← map_neg, hΦ t])⟩

end TauCeti
