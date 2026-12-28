/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Strip.Projection
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Symplectic.Manifold.Surface
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Two-forms on the closed annulus, read on the strip

Let `π : S → A`, `(x, y) ↦ (y, [x])`, be the projection of the strip `S = ℝ × [0, 1]` onto the
closed annulus `A = [0, 1] × ℝ/ℤ` (`TauCeti.stripToAnnulus`). A smooth two-form `σ` on `A` pulls
back to `ρ dx ∧ dy` for a function `ρ` on `S`, its density `TauCeti.stripDensity σ`. This file
translates statements about two-forms on the surface with boundary `A` into calculus in the plane:

* the density is smooth on `S`, up to its boundary (`TauCeti.contDiffOn_stripDensity`), and
  `1`-periodic in `x` (`TauCeti.stripDensity_add_one`);
* it determines `σ` (`TauCeti.eqOn_stripDensity_iff`);
* it vanishes nowhere on `S` exactly when `σ` is nondegenerate, that is, an area form
  (`TauCeti.SmoothTwoForm.isNondegenerate_iff_forall_stripDensity_ne_zero`), and then it has
  constant sign (`TauCeti.SmoothTwoForm.IsNondegenerate.stripDensity_pos_or_neg`);
* a map `g` of `A` with a lift `G` to `S` satisfies `g^* σ = σ` exactly when
  `ρ (G p) det DG_p = ρ p` for all `p ∈ S`
  (`TauCeti.mpullback_eq_self_iff_stripDensity_mul_det`).
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

private theorem uniqueDiffOn_strip : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

private theorem mdifferentiableWithinAt_stripToAnnulus {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) p :=
  contMDiffOn_stripToAnnulus.mdifferentiableOn one_ne_zero p hp

/-- Two two-forms at the image of a point `p` of the strip agree as soon as their pullbacks to the
tangent space of the strip at `p` agree on the standard basis. -/
private theorem ext_stripToAnnulus {α β : RoughForm ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ℝ 2} {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1)
    (h : mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) α p
        ![(1, 0), (0, 1)] =
      mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) β p
        ![(1, 0), (0, 1)]) :
    α (stripToAnnulus p) = β (stripToAnnulus p) := by
  have hb : ⇑(Module.Basis.finTwoProd ℝ) = ![(1, 0), (0, 1)] := by
    ext i <;> fin_cases i <;> simp
  have hform : mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) α p =
      mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) β p :=
    (Module.Basis.finTwoProd ℝ).ext_topForm (by rw [hb]; exact h)
  ext v
  choose w hw using fun i ↦ (isInvertible_mfderivWithin_stripToAnnulus hp).surjective (v i)
  have h' := DFunLike.congr_fun hform w
  rw [mpullbackWithin_apply, mpullbackWithin_apply] at h'
  simpa only [hw] using h'

/-- The density `ρ` of a two-form `σ` on the closed annulus, read on the strip `ℝ × [0, 1]`: the
pullback of `σ` along the projection `(x, y) ↦ (y, [x])` is `ρ dx ∧ dy` on the strip. Off the strip
the value has no meaning; it is only used on the strip. -/
def stripDensity (σ : SmoothTwoForm ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus) (p : ℝ × ℝ) : ℝ :=
  mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) σ.val p
    ![(1, 0), (0, 1)]

variable {σ : SmoothTwoForm ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus}

/-- The defining formula of the density. -/
theorem stripDensity_def (σ : SmoothTwoForm ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus) (p : ℝ × ℝ) :
    stripDensity σ p =
      mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) σ.val p
        ![(1, 0), (0, 1)] :=
  (rfl)

/-- The density of `-σ` is the negative of the density of `σ`. -/
@[simp]
theorem stripDensity_neg (σ : SmoothTwoForm ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus) (p : ℝ × ℝ) :
    stripDensity (-σ) p = -stripDensity σ p := by
  rw [stripDensity_def, stripDensity_def, Submodule.coe_neg, map_neg, Pi.neg_apply,
    neg_apply]

/-- A smooth two-form on the closed annulus is determined by its density on the strip. -/
theorem eqOn_stripDensity_iff {τ : SmoothTwoForm ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus} :
    EqOn (stripDensity σ) (stripDensity τ) (univ ×ˢ Icc 0 1) ↔ σ = τ := by
  refine ⟨fun h ↦ Subtype.ext (funext fun a ↦ ?_), fun h ↦ h ▸ eqOn_refl _ _⟩
  obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
  exact ext_stripToAnnulus hp (h hp)

/-- The density of a smooth two-form is smooth on the strip, up to its boundary. -/
theorem contDiffOn_stripDensity : ContDiffOn ℝ ∞ (stripDensity σ) (univ ×ˢ Icc 0 1) := fun p hp ↦ by
  have h := RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    ((σ.contMDiff (stripToAnnulus p)).contMDiffWithinAt (s := univ) |>.mpullbackWithin_form
      (contMDiffOn_stripToAnnulus (n := ∞) p hp) (by simp) (mapsTo_univ _ _) hp
      uniqueDiffOn_strip.uniqueMDiffOn)
  exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![(1, 0), (0, 1)]).contDiff.contDiffAt
    |>.comp_contDiffWithinAt p h

/-- Along a map `L` of the strip into itself, the pullback of `σ` along the composite of `L` with
the projection has density `ρ (L p) det DL_p`. -/
theorem mpullbackWithin_stripToAnnulus_comp_apply {L : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (hL : DifferentiableWithinAt ℝ L (univ ×ˢ Icc 0 1) p)
    (hLS : MapsTo L (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) :
    mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) (stripToAnnulus ∘ L) (univ ×ˢ Icc 0 1) σ.val p
        ![(1, 0), (0, 1)] =
      stripDensity σ (L p) * (fderivWithin ℝ L (univ ×ˢ Icc 0 1) p).det := by
  rw [mpullbackWithin_comp_apply_of_hasFDerivWithinAt hL.hasFDerivWithinAt
    (mdifferentiableWithinAt_stripToAnnulus (hLS hp)) hLS (uniqueDiffOn_strip p hp),
    stripDensity_def]
  -- The tangent space of the plane at `L p` is `ℝ × ℝ` by definition.
  let ψ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
    mpullbackWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod 𝓘(ℝ)) stripToAnnulus (univ ×ˢ Icc 0 1) σ.val (L p)
  have h := congr($(ψ.compContinuousLinearMap_eq_det_smul (Module.Basis.finTwoProd ℝ)
    (fderivWithin ℝ L (univ ×ˢ Icc 0 1) p)) ![(1, 0), (0, 1)])
  exact h.trans (mul_comm _ _)

/-- The density is `1`-periodic along the strip. -/
theorem stripDensity_add_one {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    stripDensity σ (p + (1, 0)) = stripDensity σ p := by
  have hT : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q + (1, 0)) (.id ℝ (ℝ × ℝ)) (univ ×ˢ Icc 0 1) p :=
    (hasFDerivWithinAt_id p _).add_const _
  have h := mpullbackWithin_stripToAnnulus_comp_apply (σ := σ) hp hT.differentiableWithinAt
    fun q hq ↦ by simpa using hq
  rw [hT.fderivWithin (uniqueDiffOn_strip p hp), ContinuousLinearMap.det_id, mul_one] at h
  have hπ : stripToAnnulus ∘ (fun q : ℝ × ℝ ↦ q + (1, 0)) = stripToAnnulus :=
    funext stripToAnnulus_add_one
  rw [← h, stripDensity_def, hπ]

/-- **Pulling a two-form back to itself, on the strip.** Let `g` be a smooth map of the annulus and
let `G` be a lift of `g` to the strip. Then `g^* σ = σ` exactly when the density `ρ` of `σ`
satisfies `ρ (G p) det DG_p = ρ p` at every point `p` of the strip. -/
theorem mpullback_eq_self_iff_stripDensity_mul_det {g : Annulus → Annulus}
    (hg : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ g) {G : ℝ × ℝ → ℝ × ℝ}
    (hG : DifferentiableOn ℝ G (univ ×ˢ Icc 0 1))
    (hGS : MapsTo G (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hGg : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripToAnnulus (G p) = g (stripToAnnulus p)) :
    SmoothForm.mpullback g hg σ = σ ↔ ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      stripDensity σ (G p) * (fderivWithin ℝ G (univ ×ˢ Icc 0 1) p).det = stripDensity σ p := by
  -- The density of `g^* σ`.
  have key {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      stripDensity (SmoothForm.mpullback g hg σ) p =
        stripDensity σ (G p) * (fderivWithin ℝ G (univ ×ˢ Icc 0 1) p).det := by
    have h := mpullbackWithin_comp_at (t := univ) (mdifferentiableWithinAt_stripToAnnulus hp)
      (hg.mdifferentiable (by simp) (stripToAnnulus p)).mdifferentiableWithinAt (mapsTo_univ _ _)
      (uniqueDiffOn_strip p hp).uniqueMDiffWithinAt σ.val
    rw [← mpullbackWithin_congr (f := stripToAnnulus ∘ G) (g := g ∘ stripToAnnulus) hGg hp,
      mpullbackWithin_univ] at h
    rw [← mpullbackWithin_stripToAnnulus_comp_apply hp (hG p hp) hGS, h, stripDensity_def,
      SmoothForm.coe_mpullback]
  exact ⟨fun h p hp ↦ by rw [← key hp, h],
    fun h ↦ eqOn_stripDensity_iff.1 fun p hp ↦ (key hp).trans (h p hp)⟩

namespace SmoothTwoForm

/-- A smooth two-form on the closed annulus is an area form exactly when its density vanishes
nowhere on the strip. -/
theorem isNondegenerate_iff_forall_stripDensity_ne_zero :
    σ.IsNondegenerate ↔ ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripDensity σ p ≠ 0 := by
  rw [isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two (by simp)]
  refine ⟨fun hσ p hp h ↦ hσ (stripToAnnulus p) (ext_stripToAnnulus (β := 0) hp ?_),
    fun hσ a h ↦ ?_⟩
  · rw [← stripDensity_def, h, map_zero]
    simp
  · obtain ⟨p, hp, rfl⟩ := surjOn_stripToAnnulus (mem_univ a)
    refine hσ p hp ?_
    rw [stripDensity_def, mpullbackWithin_apply, h, zero_apply]

namespace IsNondegenerate

/-- The density of an area form vanishes nowhere on the strip. -/
theorem stripDensity_ne_zero (hσ : σ.IsNondegenerate) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) : stripDensity σ p ≠ 0 :=
  isNondegenerate_iff_forall_stripDensity_ne_zero.1 hσ p hp

/-- The density of an area form is positive on the whole strip or negative on the whole strip. -/
theorem stripDensity_pos_or_neg (hσ : σ.IsNondegenerate) :
    (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < stripDensity σ p) ∨
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, stripDensity σ p < 0 := by
  have hS : IsPreconnected ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    isPreconnected_univ.prod isPreconnected_Icc
  have hc := (contDiffOn_stripDensity (σ := σ)).continuousOn
  by_contra! h
  obtain ⟨⟨p, hp, hpσ⟩, q, hq, hqσ⟩ := h
  obtain ⟨r, hr, hr0⟩ := hS.intermediate_value hp hq hc ⟨hpσ, hqσ⟩
  exact hσ.stripDensity_ne_zero hr hr0

end IsNondegenerate

end SmoothTwoForm

end TauCeti
