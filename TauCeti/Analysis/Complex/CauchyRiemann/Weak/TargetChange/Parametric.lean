/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.TargetChange
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ContDiff.Slice
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The weak Cauchy–Riemann equation in coordinates depending on the real parameter

A local diffeomorphism `e : ℝ × W → ℝ × V` preserving the first coordinate gives a family
of target parametrizations `e_s : W → V`. For a weak solution `u` in `V`, its coordinate
expression is `w(z) = e_{Re z}⁻¹(u z)`. The endomorphism field is pulled back by the slice
`e_{Re z}`. The new inhomogeneous term is the sum of the transported old term and the partial
derivative of the inverse in the real parameter. The derivative in the imaginary direction
does not differentiate the parameter.

This is the change of coordinates used in boundary bootstrapping with a domain-dependent
almost complex structure. The coefficients have joint regularity on arbitrary subsets of the
chart domain, including sets reaching the axis of a half-disc.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff

namespace OpenPartialHomeomorph

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : OpenPartialHomeomorph (ℝ × W) (ℝ × V)}

/-- Inhomogeneous term in the coordinates `w(z) = e_{Re z}⁻¹(u z)` of a parameter-preserving
local diffeomorphism `e`. The derivative of the inverse is applied to `(1, η(z, u))`, so its
spatial and parameter contributions are both included. -/
def pullbackCauchyRiemannTerm (e : OpenPartialHomeomorph (ℝ × W) (ℝ × V))
    (η : ℂ → V → V) (z : ℂ) (w : W) : W :=
  (fderiv ℝ e.symm (e (z.re, w)) (1, η z (e (z.re, w)).2)).2

/-- The transformed forcing is the spatial component of the inverse derivative applied to
unit parameter velocity and the original forcing. -/
theorem pullbackCauchyRiemannTerm_def (e : OpenPartialHomeomorph (ℝ × W) (ℝ × V))
    (η : ℂ → V → V) (z : ℂ) (w : W) :
    e.pullbackCauchyRiemannTerm η z w =
      (fderiv ℝ e.symm (e (z.re, w)) (1, η z (e (z.re, w)).2)).2 := (rfl)

/-- The inhomogeneous term in real-parameter coordinates loses at most one derivative. The
regularity set can meet the boundary of the half-plane. -/
theorem contDiffOn_pullbackCauchyRiemannTerm {ℓ n : ℕ∞ω} {S : Set (ℂ × W)} {T : Set (ℂ × V)}
    {η : ℂ → V → V} (he : ContDiffOn ℝ n e e.source)
    (hes : ContDiffOn ℝ ℓ e.symm e.target) (hn : n + 1 ≤ ℓ)
    (hS : MapsTo (fun q : ℂ × W ↦ (q.1.re, q.2)) S e.source)
    (hT : MapsTo (fun q : ℂ × W ↦ (q.1, (e (q.1.re, q.2)).2)) S T)
    (hη : ContDiffOn ℝ n (fun q : ℂ × V ↦ η q.1 q.2) T) :
    ContDiffOn ℝ n (fun q : ℂ × W ↦ e.pullbackCauchyRiemannTerm η q.1 q.2) S := by
  have he' := he.comp
    ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn hS
  have hη' := hη.comp (contDiffOn_fst.prodMk he'.snd) hT
  exact (((hes.fderiv_of_isOpen e.open_target hn).comp he'
    (e.mapsTo.comp hS)).clm_apply (contDiffOn_const.prodMk hη')).snd

/-- The endomorphism field pulled back by slices at the real part of the domain variable loses
at most one derivative jointly in the domain variable and the new target variable. -/
theorem contDiffOn_pullbackEnd_slice_re {ℓ n : ℕ∞ω}
    {S : Set (ℂ × W)} {T : Set (ℂ × V)} {J : ℂ → V → V →L[ℝ] V}
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    (he : ContDiffOn ℝ ℓ e e.source) (hes : ContDiffOn ℝ ℓ e.symm e.target) (hn : n + 1 ≤ ℓ)
    (hS : MapsTo (fun q : ℂ × W ↦ (q.1.re, q.2)) S e.source)
    (hT : MapsTo (fun q : ℂ × W ↦ (q.1, (e (q.1.re, q.2)).2)) S T)
    (hJ : ContDiffOn ℝ n (fun q : ℂ × V ↦ J q.1 q.2) T) :
    ContDiffOn ℝ n (fun q : ℂ × W ↦ (e.slice hfst q.1.re).pullbackEnd (J q.1) q.2) S := by
  have hre : ContDiff ℝ n (fun q : ℂ × W ↦ (q.1.re, q.2)) :=
    (Complex.reCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have he' := (he.of_le (le_self_add.trans hn)).comp hre.contDiffOn hS
  have hJ' := hJ.comp (contDiffOn_fst.prodMk he'.snd) hT
  have hf :
      ContDiffOn ℝ n (fun q : ℝ × W ↦ fderiv ℝ (fun w ↦ (e (q.1, w)).2) q.2) e.source :=
    fun q hq ↦ ((he.snd.contDiffAt (e.open_source.mem_nhds hq)).fderiv_slice
      hn).contDiffWithinAt
  have hfs : ContDiffOn ℝ n
      (fun q : ℝ × V ↦ fderiv ℝ (fun v ↦ (e.symm (q.1, v)).2) q.2) e.target :=
    fun q hq ↦ ((hes.snd.contDiffAt (e.open_target.mem_nhds hq)).fderiv_slice
      hn).contDiffWithinAt
  refine ((hfs.comp he' (e.mapsTo.comp hS)).clm_comp
    (hJ'.clm_comp (hf.comp hre.contDiffOn hS))).congr ?_
  intro q hq
  -- Apply the slice formulas as equalities of functions under the Fréchet derivative.
  have hslice : (e.slice hfst q.1.re : W → V) = fun w ↦ (e (q.1.re, w)).2 :=
    funext (slice_apply e hfst q.1.re)
  have hsliceSymm : ((e.slice hfst q.1.re).symm : V → W) = fun v ↦ (e.symm (q.1.re, v)).2 :=
    funext (slice_symm_apply e hfst q.1.re)
  rw [pullbackEnd_def, slice_apply, hsliceSymm, hslice]
  have hqf : (e (q.1.re, q.2)).1 = q.1.re := hfst _ (hS hq)
  simp only [Function.comp_apply, hqf]

end OpenPartialHomeomorph

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ENNReal} {U : Set ℂ}
  {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
  {e : OpenPartialHomeomorph (ℝ × W) (ℝ × V)}

/-- The weak equation in a family of target coordinates indexed by the real part of the domain
variable. This form applies to half-discs and uses the spatial slice of `e` for the endomorphism
field, and the full inverse derivative for the inhomogeneous term. -/
theorem IsWeakCauchyRiemannOn.slice_symm_comp_re [CompleteSpace W]
    (h : IsWeakCauchyRiemannOn p U J η u)
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    (hu : ∀ z ∈ U, (z.re, u z) ∈ e.target) :
    IsWeakCauchyRiemannOn p U (fun z ↦ (e.slice hfst z.re).pullbackEnd (J z))
      (e.pullbackCauchyRiemannTerm η) (fun z ↦ (e.symm (z.re, u z)).2) := by
  let L : ℂ × V →L[ℝ] ℝ × V := Complex.reCLM.prodMap (ContinuousLinearMap.id ℝ V)
  let Φ : ℂ × V → W := fun q ↦ (e.symm (L q)).2
  have hΦ : ContDiffOn ℝ 1 Φ (L ⁻¹' e.target) :=
    (hes.comp L.contDiff.contDiffOn (mapsTo_preimage L e.target)).snd
  have hd {q : ℂ × V} (hq : L q ∈ e.target) :
      ∀ v, fderiv ℝ Φ q v = (fderiv ℝ e.symm (L q) (L v)).2 := by
    intro v
    have hs := (hes.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hq)
    -- Write the graph chart as a composition to use the derivative chain rule.
    change fderiv ℝ (fun x ↦ ((e.symm ∘ L) x).2) q v = _
    rw [((hs.hasFDerivAt.comp q L.hasFDerivAt).snd).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
  refine h.contDiffOn_comp_graph_of_intertwine (e.open_target.preimage L.continuous) hΦ hu ?_ ?_
  · refine (ae_restrict_iff' measurableSet_interior).2 (.of_forall fun z hz ↦ ?_)
    have hz' := hu z (interior_subset hz)
    let σ := e.slice hfst z.re
    have hzσ : u z ∈ σ.target := (e.mem_slice_target hfst z.re).2 hz'
    have hσscoe : (σ.symm : V → W) = fun v ↦ (e.symm (z.re, v)).2 :=
      funext (e.slice_symm_apply hfst z.re)
    have hs := (hes.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hz')
    have hσ's := (e.contDiffOn_slice_symm hes hfst z.re).differentiableOn one_ne_zero
    have hσs := (e.contDiffOn_slice he hfst z.re).differentiableOn one_ne_zero
    have hσ' := hσ's.differentiableAt (σ.open_target.mem_nhds hzσ)
    have hσ := hσs.differentiableAt (σ.open_source.mem_nhds (σ.map_target hzσ))
    have hD : (fderiv ℝ Φ (z, u z)).comp (ContinuousLinearMap.inr ℝ ℂ V) =
        fderiv ℝ σ.symm (u z) := by
      ext v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hd hz',
        hσscoe, fderiv_slice_right hs.snd, hs.hasFDerivAt.snd.fderiv]
      simp [L]
    rw [hD]
    simpa only [σ, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.slice_symm_apply,
      Φ, L, ContinuousLinearMap.coe_prodMap', Prod.map_apply, ContinuousLinearMap.id_apply,
      reCLM_apply] using σ.symm.symm_pullbackEnd_comp_fderiv (J z) (σ.symm_source ▸ hzσ) hσ' hσ
  · refine (ae_restrict_iff' measurableSet_interior).2 (.of_forall fun z hz ↦ ?_)
    have hz' := hu z (interior_subset hz)
    have heσ : e (z.re, Φ (z, u z)) = (z.re, u z) := by
      -- At the graph point, L replaces the complex coordinate with its real part.
      change e (z.re, (e.symm (z.re, u z)).2) = _
      have hf : (e.symm (z.re, u z)).1 = z.re := e.fst_symm_of_fst_eq hfst hz'
      have hp : (z.re, (e.symm (z.re, u z)).2) = e.symm (z.re, u z) := Prod.ext hf.symm rfl
      rw [hp, e.right_inv hz']
    rw [OpenPartialHomeomorph.pullbackCauchyRiemannTerm_def, heσ, hd hz', hd hz', hd hz']
    simp only [L, ContinuousLinearMap.coe_prodMap', Prod.map_apply, reCLM_apply,
      ContinuousLinearMap.id_apply, one_re, I_re, Prod.mk_zero_zero, map_zero,
      Prod.snd_zero, add_zero]
    rw [← Prod.snd_add, ← map_add, Prod.mk_add_mk, zero_add, add_zero]

end TauCeti
