/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.LineBundle
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.MeromorphicSection

/-!
# Meromorphic reference sections of the automorphy line bundle

Let `Γ ≤ PSL(2, ℝ)` be discrete with compact compactified quotient `X(Γ)`, let `Γ' ≤ SL(2, ℝ)`
have image `Γ`, and let `k` be even or `-1 ∉ Γ'`. Write `π τ` for the image of `τ ∈ ℍ` in `X(Γ)`.
The weight-`k` automorphy line bundle (`Subgroup.CompactifiedQuotient.automorphyBundleCore`) is a
holomorphic line bundle on the compact Riemann surface `X(Γ)`, so for every point `p` it has a
nonzero holomorphic section over `X(Γ) \ {p}` that is meromorphic at `p`
(`TauCeti.RiemannSurface.exists_ne_zero_meromorphicAt_trivializationAt`). Its local automorphic
form (`Subgroup.CompactifiedQuotient.automorphyBundleSectionsEquiv`) is a nonzero function
`r : ℍ → ℂ`, a local weight-`k` automorphic form over `X(Γ) \ {p}`, whose coefficient in the frame
chosen about every point `y` is meromorphic at `y`; in particular `r` is meromorphic on `ℍ`. This
is a meromorphic reference section of the weight-`k` automorphy sheaf. No square root of a
weight-two section is assumed: the section comes from the Riemann–Roch staircase of the line
bundle itself, so odd weights are covered whenever `-1 ∉ Γ'`.

## Main results

* `Subgroup.CompactifiedQuotient.meromorphicAt_of_meromorphicAt_automorphyCoeff`: a local
  automorphic form whose coefficient in the frame chosen about `π τ` is meromorphic at `π τ` is
  meromorphic at `τ`.
* `Subgroup.CompactifiedQuotient.exists_ne_zero_isAutomorphySection_compl_singleton`: the
  meromorphic reference section.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §§3.5–3.6.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§16, 29.
-/

public noncomputable section

open Filter MulAction TopologicalSpace Topology UpperHalfPlane
open scoped Manifold MatrixGroups

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] {Γ' : _root_.Subgroup SL(2, ℝ)} {k : ℤ}
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hk : -1 ∈ Γ' → Even k) {U : Opens Γ.CompactifiedQuotient} {G : ℍ → ℂ}

/-- **Meromorphy on `ℍ`.** A local automorphic form whose coefficient in the frame chosen about
`π τ` is meromorphic at `π τ` is meromorphic at `τ`: near `τ` it is that coefficient, pulled back
along the holomorphic projection `π`, times the frame. -/
theorem meromorphicAt_of_meromorphicAt_automorphyCoeff
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G) {τ : ℍ}
    (h : TauCeti.RiemannSurface.MeromorphicAt
      (automorphyCoeff hΓ hk hG (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)))
      (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) :
    TauCeti.RiemannSurface.MeromorphicAt G τ := by
  set y : Γ.CompactifiedQuotient := ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)
  have hπ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun σ : ℍ ↦
      (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient) :=
    mdifferentiable_ofQuotient.comp (mdifferentiable_quotientMk Γ)
  have hW : (fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)) ⁻¹'
      automorphyFrameDomain hΓ hk y ∈ 𝓝 τ :=
    hπ.continuous.continuousAt.preimage_mem_nhds
      ((automorphyFrameDomain hΓ hk y).isOpen.mem_nhds (mem_automorphyFrameDomain hΓ hk y))
  have hF : TauCeti.RiemannSurface.MeromorphicAt (automorphyFrameAt hΓ hk y) τ :=
    TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt
      (Filter.mem_of_superset hW fun σ hσ ↦
        (isAutomorphyFrame_automorphyFrameAt hΓ hk y).isAutomorphySection.mdifferentiableAt σ hσ)
  refine ((TauCeti.RiemannSurface.MeromorphicAt.comp (x := τ)
    (φ := fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient))
    h (.of_forall hπ)).mul hF).congr ?_
  filter_upwards [nhdsWithin_le_nhds hW] with σ hσ
  exact (eq_automorphyCoeff_mul hΓ hk hG hσ).symm

variable [CompactSpace Γ.CompactifiedQuotient]

/-- **A meromorphic reference section of the automorphy line bundle.** If `X(Γ)` is compact, then
for every point `p` there is a nonzero local weight-`k` automorphic form `r` over `X(Γ) \ {p}` whose
coefficient in the frame chosen about every point `y` is meromorphic at `y`; in particular `r` is
meromorphic on `ℍ`. It is the local automorphic form of a nonzero holomorphic section of the
automorphy line bundle over `X(Γ) \ {p}` that is meromorphic at `p`
(`TauCeti.RiemannSurface.exists_ne_zero_meromorphicAt_trivializationAt`). No parity condition
beyond `hk` is needed, so this applies to every odd `k` when `-1 ∉ Γ'`. -/
theorem exists_ne_zero_isAutomorphySection_compl_singleton (p : Γ.CompactifiedQuotient) :
    ∃ (r : ℍ → ℂ) (hr : IsAutomorphySection Γ' k {p}ᶜ r), r ≠ 0 ∧
      (∀ y, TauCeti.RiemannSurface.MeromorphicAt
        (automorphyCoeff (U := ⟨{p}ᶜ, isOpen_compl_singleton⟩) hΓ hk hr y) y) ∧
      ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt r τ := by
  have := TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one
    (V := (automorphyBundleCore hΓ hk).Fiber) (Module.finrank_self ℂ)
  obtain ⟨s, hs, hp⟩ := TauCeti.RiemannSurface.exists_ne_zero_meromorphicAt_trivializationAt
    (F := ℂ) (V := (automorphyBundleCore hΓ hk).Fiber) p
  have hr := mem_automorphySections_iff.mp (automorphyBundleSectionsEquiv hΓ hk _ s).property
  have hcoeff (y : Γ.CompactifiedQuotient) :
      TauCeti.RiemannSurface.MeromorphicAt (automorphyCoeff hΓ hk hr y) y := by
    by_cases hy : y = p
    · subst hy
      exact hp.congr (.of_forall fun z ↦
        trivializationAt_extendSectionByZero_eq_automorphyCoeff hΓ hk s y z)
    · refine TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt ?_
      filter_upwards [((⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens Γ.CompactifiedQuotient) ⊓
        automorphyFrameDomain hΓ hk y).isOpen.mem_nhds
          ⟨hy, mem_automorphyFrameDomain hΓ hk y⟩] with z hz
      exact mdifferentiableAt_automorphyCoeff hΓ hk hr hz.1 hz.2
  refine ⟨_, hr, fun h ↦ hs ((LinearEquiv.map_eq_zero_iff
    (automorphyBundleSectionsEquiv hΓ hk _)).1 (Subtype.ext h)), hcoeff,
    fun τ ↦ meromorphicAt_of_meromorphicAt_automorphyCoeff hΓ hk hr (hcoeff _)⟩

end Subgroup.CompactifiedQuotient
