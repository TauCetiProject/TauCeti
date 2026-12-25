/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Symplectic.Annulus.Strip.Diffeomorph
public import TauCeti.Geometry.Symplectic.Annulus.PoincareBirkhoffLift
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Stage
import TauCeti.Geometry.Symplectic.Annulus.Collar.Reduction
import TauCeti.Geometry.Symplectic.Annulus.PlaneIsotopy
import TauCeti.Geometry.Symplectic.Annulus.Exp.Chart
import TauCeti.Geometry.Symplectic.Annulus.Exp.Isotopy

/-!
# Reducing the isotopy problem for the closed annulus to the plane

Let `f` be a lift to the strip `ℝ × [0, 1]` of a diffeomorphism of the closed annulus preserving
orientation and each boundary circle. This file reduces the construction of an isotopy from the
identity to `f`, through such lifts, to an isotopy problem for diffeomorphisms of the plane.

First, `f` is isotopic to a diffeomorphism `g` of the plane which is the identity off the open
strip (`TauCeti.exists_isotopy_strip_diffeomorph_plane`): this undoes the boundary interpolation,
normalizes the map near both boundary lines
(`TauCeti.exists_isotopy_stripBoundaryInterpolation_comp_eq_self_on_strip_collars`), and extends
the result by the identity (`TauCeti.IsStripDiffeomorph.exists_diffeomorph_eqOn`). Through the
exponential covering `(x, y) ↦ exp (2 π i (x + i y))` the map `g` becomes a diffeomorphism `φ` of
the plane equal to the identity off the annulus `exp (-2 π) < |w| < 1`. Every isotopy from the
identity to `φ` which is stationary far from the origin and norm-preserving near the origin then
transfers back to the strip (`TauCeti.exists_diffeomorph_plane_forall_isotopy`).

For a Poincaré–Birkhoff lift `F`, an isotopy of the plane from the identity to the diffeomorphism
`φ` obtained from `F` therefore gives two fixed points of `F`
(`TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy_plane`).

## Main results

* `TauCeti.exists_isotopy_strip_diffeomorph_plane`: every lift is isotopic to such an extension.
* `TauCeti.exists_diffeomorph_plane_forall_isotopy`: the reduction of the isotopy problem for the
  closed annulus to the plane.
* `TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy_plane`: the strict annulus
  fixed-point theorem from an isotopy of the plane.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Complex Function Set Topology
open scoped ContDiff Manifold Real

namespace TauCeti

variable {n : ℕ∞} {f : ℝ × ℝ → ℝ × ℝ}

/-- **Every lift is isotopic to a diffeomorphism supported in the open strip.** Let `f` be a
`C^(n + 1)` map of the strip `S = ℝ × [0, 1]` into itself, `1 ≤ n`, injective with invertible
differential, commuting with the deck translation and preserving each boundary line. Then there
are a `C^n` diffeomorphism `g` of the plane, commuting with the deck translations and equal to the
identity off the open strip, and a jointly `C^n` family `C t` of maps of the plane from `C 0 = g`
to a map `C 1` equal to `f` on `S`, such that every `C t`, `t ∈ [0, 1]`, restricts to a lift of a
diffeomorphism of the closed annulus preserving each boundary circle. -/
theorem exists_isotopy_strip_diffeomorph_plane (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ (n + 1) f (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, f (p + (1, 0)) = f p + (1, 0))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderivWithin ℝ f (univ ×ˢ Icc 0 1) p).IsInvertible)
    (h₀ : ∀ x : ℝ, (f (x, 0)).2 = 0) (h₁ : ∀ x : ℝ, (f (x, 1)).2 = 1) :
    ∃ (g : (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)) (C : ℝ → ℝ × ℝ → ℝ × ℝ),
      (∀ p : ℝ × ℝ, p.2 ∉ Ioo 0 1 → g p = p) ∧
      (∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) ∧
      (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ C q.1 q.2) ∧ C 0 = g ∧ EqOn (C 1) f (univ ×ˢ Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsStripDiffeomorph (C t) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨b₀, hb₀⟩ := exists_circleDeg1Lift_forall_apply_mk_eq m0 hf.continuousOn hinj hdeck h₀
  obtain ⟨b₁, hb₁⟩ := exists_circleDeg1Lift_forall_apply_mk_eq m1 hf.continuousOn hinj hdeck h₁
  have hb₀c := contDiff_of_forall_apply_mk_eq m0 hf hb₀
  have hb₁c := contDiff_of_forall_apply_mk_eq m1 hf hb₁
  obtain ⟨H, δ, hδ, hHc, hH0, hH, hH1⟩ :=
    exists_isotopy_stripBoundaryInterpolation_comp_eq_self_on_strip_collars hn hf hdeck hmaps hinj
      hinv hb₀ hb₁ one_pos
  have hHt (t : ℝ) : ContDiff ℝ n (H t) := hHc.comp (contDiff_const.prodMk contDiff_id)
  have hHS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsStripDiffeomorph (H t) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := hH t ht
    exact ⟨⟨h₁, h₄.mapsTo, h₄.injOn, h₅⟩, h₄.surjOn, by simp [h₂], by simp [h₃]⟩
  have hB : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ stripBoundaryInterpolation b₀ b₁ q.1 q.2 :=
    (contDiff_stripBoundaryInterpolation b₀ b₁ hb₀c hb₁c).of_le le_self_add
  have hBt (t : ℝ) : ContDiff ℝ n (stripBoundaryInterpolation b₀ b₁ t) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨g, hgS, hg, hgdeck⟩ := (hHS 1 m1).exists_diffeomorph_eqOn hn (hHt 1) hδ hH1
  have hgc : ContDiff ℝ n g := g.contMDiff.contDiff
  -- The difference `g - H 1` vanishes on the strip.
  have hC (t : ℝ) (p : ℝ × ℝ) (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      stripBoundaryInterpolation b₀ b₁ t (H (1 - t) p) + (g p - H 1 p) =
        stripBoundaryInterpolation b₀ b₁ t (H (1 - t) p) := by rw [hgS hp, sub_self, add_zero]
  refine ⟨g, fun t p ↦ stripBoundaryInterpolation b₀ b₁ t (H (1 - t) p) + (g p - H 1 p), hg,
    hgdeck, ?_, funext fun p ↦ by simp, fun p hp ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hB.comp (contDiff_fst.prodMk
      (hHc.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)))).add
      ((hgc.comp contDiff_snd).sub ((hHt 1).comp contDiff_snd))
  · exact (hC 1 p hp).trans (by rw [sub_self, hH0 p hp])
  · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
    have hBS := IsStripDiffeomorph.stripBoundaryInterpolation (hb₀c.differentiable (by simp))
      (hb₁c.differentiable (by simp))
      (fun x ↦ deriv_pos_of_forall_apply_mk_eq b₀.monotone (hinv _ ⟨mem_univ x, m0⟩) hb₀)
      (fun x ↦ deriv_pos_of_forall_apply_mk_eq b₁.monotone (hinv _ ⟨mem_univ x, m1⟩) hb₁) ht
    have hBd := (hBt t).differentiable hn0
    have hHd := (hHt (1 - t)).differentiable hn0
    have hBH := hBS.comp (hHS _ ht') hBd hHd
    refine hBH.congr (hBd.comp hHd) ((hBd.comp hHd).add
      ((hgc.differentiable hn0).sub ((hHt 1).differentiable hn0))) (fun p k ↦ ?_) (hC t)
    have h := hBH.add_int p k
    simp only [comp_apply] at h
    beta_reduce
    rw [h, hgdeck, (hHS 1 m1).add_int]
    abel

/-- **The isotopy problem for the closed annulus reduces to the plane.** Let `f` be a `C^(n + 1)`
map of the strip `S = ℝ × [0, 1]` into itself, `1 ≤ n`, injective with invertible differential,
commuting with the deck translation and preserving each boundary line. Then there is a `C^n`
diffeomorphism `φ` of the plane, equal to the identity off the annulus `exp (-2 π) < |w| < 1`, with
the following property. Let `k t` be `C^m` diffeomorphisms of the plane, `1 ≤ m ≤ n`, jointly `C^m`
in `(t, w)`, with `k 0 = id` and `k 1 = φ`, such that for `t ∈ [0, 1]` the map `k t` is the identity
at the points of norm at least `r` and preserves the norm at the points of norm at most `ε`, for
some `ε > 0`. Then there are maps `F t` of `ℝ × ℝ`, jointly `C^m` in `(t, p)`, with `F 0 = id` and
`F 1 = f` on `S`, each of which restricts to a lift of a diffeomorphism of the closed annulus
preserving each boundary circle. -/
theorem exists_diffeomorph_plane_forall_isotopy (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ (n + 1) f (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, f (p + (1, 0)) = f p + (1, 0))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderivWithin ℝ f (univ ×ˢ Icc 0 1) p).IsInvertible)
    (h₀ : ∀ x : ℝ, (f (x, 0)).2 = 0) (h₁ : ∀ x : ℝ, (f (x, 1)).2 = 1) :
    ∃ φ : ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ w, ‖w‖ ≤ Real.exp (-(2 * π)) → φ w = w) ∧ (∀ w, 1 ≤ ‖w‖ → φ w = w) ∧
      ∀ (m : ℕ∞) (k : ℝ → ℂ ≃ₘ^m⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (r ε : ℝ), 1 ≤ m → m ≤ n →
        (ContDiff ℝ m fun q : ℝ × ℂ ↦ k q.1 q.2) → (∀ w, k 0 w = w) → (∀ w, k 1 w = φ w) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ w, r ≤ ‖w‖ → k t w = w) → 0 < ε →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ ε → ‖k t w‖ = ‖w‖) →
        ∃ F : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ m fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) ∧ F 0 = id ∧
          EqOn (F 1) f (univ ×ˢ Icc 0 1) ∧ ∀ t, IsStripDiffeomorph (F t) := by
  obtain ⟨g, C, hg, hgdeck, hCc, hC0, hC1, hC⟩ :=
    exists_isotopy_strip_diffeomorph_plane hn hf hdeck hmaps hinj hinv h₀ h₁
  obtain ⟨φ, hφ, hφ0⟩ := exists_diffeomorph_stripExp_eq (by exact_mod_cast hn) g hgdeck (b := 1)
    fun p hp ↦ hg p fun h ↦ h.2.not_ge hp
  refine ⟨φ, by simpa using hφ0, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := exists_stripExp_eq (norm_pos_iff.1 (one_pos.trans_le hw))
    have hp : p.2 ≤ 0 := exp_le_norm_stripExp_iff.1 (by simpa using hw)
    rw [hφ, hg p fun h ↦ hp.not_gt h.1]
  · intro m k r ε hm hmn hk hk0 hk1 hr hε hkε
    have hmn' : (m : WithTop ℕ∞) ≤ n := by exact_mod_cast hmn
    obtain ⟨A, hAc, hA0, hA1, hA⟩ := exists_isotopy_strip_of_isotopy_plane hm g.continuous hg hk
      hk0 (fun p ↦ (hk1 _).trans (hφ p)) hr hε hkε
    have hCc' := hCc.of_le hmn'
    obtain ⟨F, hFc, hF0, hF1, hF⟩ := exists_contDiff_join_three (Q := IsStripDiffeomorph)
      (C := fun _ ↦ C 1) hAc hCc' (hCc'.comp (contDiff_const.prodMk contDiff_snd))
      (hA1.trans hC0.symm) rfl (fun s _ ↦ hA s) hC (fun _ _ ↦ hC 1 (right_mem_Icc.2 zero_le_one))
    exact ⟨F, hFc, hF0.trans hA0, hF1 ▸ hC1, hF⟩

/-- **The strict annulus fixed-point theorem from an isotopy of the plane.** For a
Poincaré–Birkhoff lift `F` there is a smooth diffeomorphism `φ` of the plane, equal to the identity
off the annulus `exp (-2 π) < |w| < 1`, such that `F` has two fixed points in `[0, 1) × (0, 1)`,
distinct points of the annulus, as soon as there are `C^m` diffeomorphisms `k t` of the plane,
`5 ≤ m`, jointly `C^m` in `(t, w)`, from `k 0 = id` to `k 1 = φ`, which for `t ∈ [0, 1]` are the
identity far from the origin and preserve the norm near the origin. The maps `k t` need not
preserve an area form or the annulus. -/
theorem IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy_plane {ρ : ℝ × ℝ → ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsPoincareBirkhoffLift ρ F) :
    ∃ φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ w, ‖w‖ ≤ Real.exp (-(2 * π)) → φ w = w) ∧ (∀ w, 1 ≤ ‖w‖ → φ w = w) ∧
      ∀ (m : ℕ∞) (k : ℝ → ℂ ≃ₘ^m⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (r ε : ℝ), 5 ≤ m →
        (ContDiff ℝ m fun q : ℝ × ℂ ↦ k q.1 q.2) → (∀ w, k 0 w = w) → (∀ w, k 1 w = φ w) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ w, r ≤ ‖w‖ → k t w = w) → 0 < ε →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ ε → ‖k t w‖ = ‖w‖) →
        ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          p ≠ q ∧ F p = p ∧ F q = q := by
  have hS := hF.subset_source
  have hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      (fderivWithin ℝ F (univ ×ˢ Icc 0 1) p).IsInvertible := fun p hp ↦ by
    have hd := (F.differentiableAt_and_differentiableAt_symm_of_contDiffOn hF.contDiffOn
      hF.contDiffOn_symm (by simp) (hS hp)).1
    rw [hd.fderivWithin ((uniqueDiffOn_univ (E := ℝ)).prod uniqueDiffOn_Icc_zero_one p hp)]
    exact F.isInvertible_fderiv_of_contDiffOn hF.contDiffOn hF.contDiffOn_symm (by simp) (hS hp)
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := TauCeti.exists_diffeomorph_plane_forall_isotopy (n := ⊤) le_top
    (by simpa using hF.contDiffOn.mono hS) hF.add_fst hF.mapsTo (F.injOn.mono hS) hinv
    hF.snd_apply_mk_zero hF.snd_apply_mk_one
  refine ⟨φ, hφ0, hφ1, fun m k r ε hm hk hk0 hk1 hr hε hkε ↦ ?_⟩
  obtain ⟨H, hHc, hH0, hH1, hH⟩ :=
    hφ m k r ε ((by norm_num : (1 : ℕ∞) ≤ 5).trans hm) le_top hk hk0 hk1 hr hε hkε
  exact hF.exists_ne_fixedPoints_of_isotopy_strip (H := H) (hHc.of_le (WithTop.coe_le_coe.2 hm))
    (fun t _ p _ ↦ by simpa using (hH t).add_int p 1) (fun t _ ↦ (hH t).bijOn)
    (fun t _ x ↦ ⟨(hH t).snd_mk_zero x, (hH t).snd_mk_one x⟩) (fun t _ ↦ (hH t).isInvertible)
    (fun p _ ↦ congrFun hH0 p) hH1

end TauCeti
