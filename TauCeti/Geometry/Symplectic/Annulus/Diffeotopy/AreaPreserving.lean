/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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

/-- Let `F` map the strip into itself and the line `y = 0` into itself, with positive Jacobian
determinant along that line. Then `F` is increasing along the line: if `F (x + 1, 0)` and
`F (x, 0)` differ by `d` for every `x`, then `d > 0`. -/
private theorem pos_of_forall_det_fderivWithin_pos {F : ℝ × ℝ → ℝ × ℝ}
    (hF : DifferentiableOn ℝ F (univ ×ˢ Icc 0 1))
    (hFS : MapsTo F (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (h₀ : ∀ x : ℝ, (F (x, 0)).2 = 0)
    (hdet : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderivWithin ℝ F (univ ×ˢ Icc 0 1) p).det) {d : ℝ}
    (hd : ∀ x : ℝ, F ((x, 0) + (1, 0)) = F (x, 0) + (d, 0)) : 0 < d := by
  have hmem (x : ℝ) : ((x, 0) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by simp
  have hderiv (x : ℝ) : ∃ a, 0 < a ∧ HasDerivAt (fun x ↦ (F (x, 0)).1) a x := by
    have hx := (hF _ (hmem x)).hasFDerivWithinAt
    set A := fderivWithin ℝ F (univ ×ˢ Icc 0 1) (x, 0) with hA
    have hline : HasDerivAt (fun x ↦ F (x, 0)) (A (1, 0)) x :=
      hx.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0)) (.of_forall hmem)
    -- The line `y = 0` is invariant, so the differential preserves the horizontal direction.
    have h10 : (A (1, 0)).2 = 0 := by
      have h : HasDerivAt (fun x ↦ (F (x, 0)).2) (A (1, 0)).2 x := hline.snd
      simp only [h₀] at h
      exact h.unique (hasDerivAt_const x 0)
    -- The strip lies above the line `y = 0`, so the inward normal does not point downwards.
    have h01 : 0 ≤ (A (0, 1)).2 := by
      have hmin : IsLocalMinOn (fun p ↦ (F p).2) (univ ×ˢ Icc 0 1) (x, 0) :=
        IsMinOn.isLocalMinOn fun p hp ↦ by simpa [h₀] using (hFS hp).2.1
      refine hmin.hasFDerivWithinAt_nonneg hx.snd (mem_posTangentConeAt_of_segment_subset ?_)
      exact (convex_univ.prod (convex_Icc 0 1)).segment_subset (hmem x) (by simp)
    have hpos := hdet _ (hmem x)
    rw [← hA, ContinuousLinearMap.det, LinearMap.det_finTwoProd] at hpos
    simp only [ContinuousLinearMap.coe_coe, h10, zero_mul, sub_zero] at hpos
    exact ⟨_, pos_of_mul_pos_left hpos h01, hline.fst⟩
  choose a ha hFa using hderiv
  have h := strictMono_of_deriv_pos (fun x ↦ (hFa x).deriv.symm ▸ ha x) (zero_lt_one (α := ℝ))
  have h1 := congrArg Prod.fst (hd 0)
  simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.fst_add] at h1
  linarith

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
  have hline {x : ℝ} {y : unitInterval} (hy : ∀ θ, (f (y, θ)).1 = y) : (F (x, y)).2 = y := by
    have hp : ((x, y) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, y.property⟩
    rw [← coe_fst_stripToAnnulus (hFS hp), hFf _ hp, stripToAnnulus_mk_coe, hy]
  have hF₀ (x : ℝ) : (F (x, 0)).2 = 0 := by simpa using hline (x := x) h₀
  -- The lift has positive Jacobian determinant, so it commutes with the deck translation.
  obtain rfl : d = 1 := by
    have hd0 : (0 : ℝ) < d := pos_of_forall_det_fderivWithin_pos hFd hFS hF₀
      (fun p hp ↦ pos_of_mul_pos_right ((hdet p hp).symm ▸ hpos p hp) (hpos _ (hFS hp)).le)
      fun x ↦ hd _ (by simp)
    have : 0 < d := by exact_mod_cast hd0
    omega
  obtain ⟨H, hH, hH0, hH1, hHS, hHdet⟩ := exists_isotopy_strip_mul_det_fderiv_eq
    contDiffOn_stripDensity
    (fun x y hy ↦ by simpa using stripDensity_add_one (σ := σ) (p := (x, y)) ⟨mem_univ _, hy⟩)
    (fun x y hy ↦ hpos _ ⟨mem_univ _, hy⟩) hF (by simpa using hd) hFS hinj hF₀
    (fun x ↦ by simpa using hline (x := x) h₁) hdet
  obtain ⟨Φ, hΦ⟩ := exists_diffeotopy_of_isStripDiffeomorph (n := ⊤) le_top (by simpa using hH) hHS
    (hH0 ▸ eqOn_refl _ _)
  refine ⟨Φ, DFunLike.ext _ _ fun a ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
    rw [Diffeotopy.final_apply, hΦ 1 p hp, Icc.coe_one, hH1 hp, hFf p hp]
  · have hHt (p : ℝ × ℝ) : DifferentiableAt ℝ (H t) p :=
      (hH.comp ((contDiff_const (c := (t : ℝ))).prodMk contDiff_id)).differentiable (by simp) p
    refine (mpullback_eq_self_iff_stripDensity_mul_det _
      (fun p _ ↦ (hHt p).differentiableWithinAt) (hHS t).mapsTo fun p hp ↦ ?_).2 fun p hp ↦ ?_
    · rw [Diffeotopy.timeSlice_apply, hΦ t p hp]
    · rw [(hHt p).fderivWithin (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one p hp)]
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
