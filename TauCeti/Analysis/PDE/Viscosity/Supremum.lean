/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Viscosity.Basic
public import TauCeti.Topology.Semicontinuity.Envelope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.LocalExtr.ContactStability
import TauCeti.Data.Real.Supremum

/-!
# Suprema of viscosity subsolutions

Let `Ω` be an open set in a finite-dimensional real normed space and let `F` be lower
semicontinuous on `Ω × ℝ × V*`. If `(vᵢ)` is a nonempty family of upper semicontinuous viscosity
subsolutions of `F = 0` in `Ω` that is locally uniformly bounded above on `Ω`, then the upper
semicontinuous envelope `(sup_i vᵢ)*` of its supremum on `Ω` is a viscosity subsolution of
`F = 0` in `Ω`. Dually, for `F` upper semicontinuous, the lower semicontinuous envelope of the
infimum of a nonempty family of lower semicontinuous supersolutions, locally uniformly bounded
below, is a supersolution. This is the first step of Perron's method.

The proof uses `IsLocalMax.exists_perturbed_isLocalMax`. If `φ` touches `u = (sup_i vᵢ)*` from
above at `x`, `TauCeti.exists_seq_upperEnvelope_iSup_sub_lt` gives approximate maximizers: points
`zₙ → x` and members `iₙ` with `vᵢₙ(zₙ) > u(x) - ε` eventually, for every `ε > 0`. Since every
`vᵢ` lies below `u` on `Ω`, the contact lemma gives a test function `ψ` with `Dψ(x) = Dφ(x)` and
points `yₙ → x` with `vᵢₙ(yₙ) → u(x)` at which `ψ` touches `vᵢₙ` from above, so
`F(yₙ, vᵢₙ(yₙ), Dψ(yₙ)) ≤ 0` passes to the limit `F(x, u(x), Dφ(x)) ≤ 0` by lower semicontinuity
of `F`.

## Main statements

* `IsOpen.isViscositySubsolution_upperEnvelope_iSup`: the upper semicontinuous envelope of the
  supremum of a nonempty, locally uniformly bounded above family of upper semicontinuous
  subsolutions is a subsolution.
* `IsOpen.isViscositySupersolution_lowerEnvelope_iInf`: the lower semicontinuous envelope of the
  infimum of a nonempty, locally uniformly bounded below family of lower semicontinuous
  supersolutions is a supersolution.

## Provenance

Adapted from `HamiltonJacobi.Perron.le_zero_of_limsup_ciSup_upper_contacts` and
`HamiltonJacobi.isSpatialViscositySubsolution_limsup_ciSup` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/Perron/Envelope.lean`, Apache-2.0. PDEAtlas treats a
continuous Hamiltonian `H(x, p)` independent of `u`; here the equation `F(x, u, Du) = 0` depends on
the value, only one-sided semicontinuity of `F` is assumed, and the compact maximization is
delegated to the perturbed-contact lemma.

## References

* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §4, Lemma 4.2.
* H. Ishii, *Perron's method for Hamilton–Jacobi equations*, Duke Math. J. 55 (1987), 369–384.
-/

public section

open Filter Set Metric TauCeti
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Sort*} {Ω : Set V}

/-- **Suprema of subsolutions** (Crandall–Ishii–Lions, Lemma 4.2). Let `Ω` be open and `F` lower
semicontinuous on `Ω × ℝ × V*`. If `(vᵢ)` is a nonempty family of functions upper semicontinuous on
`Ω` and viscosity subsolutions of `F = 0` in `Ω`, locally uniformly bounded above on `Ω`, then the
upper semicontinuous envelope on `Ω` of `x ↦ sup_i vᵢ(x)` is a viscosity subsolution of `F = 0` in
`Ω`. -/
theorem IsOpen.isViscositySubsolution_upperEnvelope_iSup [Nonempty ι] (hΩ : IsOpen Ω)
    {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : LowerSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ))
    {v : ι → V → ℝ} (hv : ∀ i, UpperSemicontinuousOn (v i) Ω)
    (hsub : ∀ i, IsViscositySubsolution F Ω (v i))
    (hb : ∀ x ∈ Ω, ∃ b, ∀ᶠ y in 𝓝 x, ∀ i, v i y ≤ b) :
    IsViscositySubsolution F Ω (Ω.upperEnvelope fun x ↦ ⨆ i, v i x) := by
  set u := Ω.upperEnvelope fun x ↦ ⨆ i, v i x
  have hvu (y : V) (hy : y ∈ Ω) (i : ι) : v i y ≤ u y := by
    obtain ⟨b, hb⟩ := hb y hy
    exact (le_ciSup ⟨b, forall_mem_range.2 hb.self_of_nhds⟩ i).trans <| le_upperEnvelope hy
      ⟨b, eventually_map.2 <| (hb.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ ciSup_le h⟩
  refine ⟨fun x hx φ hφ hmax ↦ ?_⟩
  obtain ⟨z, i, hz, hlower⟩ := exists_seq_upperEnvelope_iSup_sub_lt (v := v) hx
  obtain ⟨ψ, hψ, hψφ, y, hy, hvy, hev⟩ :=
    hmax.exists_perturbed_isLocalMax (hΩ.mem_nhds hx) (hφ.differentiableAt one_ne_zero)
      (.of_forall fun n ↦ hv (i n)) ⟨Ω, hΩ.mem_nhds hx, fun ε hε ↦ .of_forall fun n y hy ↦
        (hvu y hy (i n)).trans_lt (lt_add_of_pos_right _ hε)⟩
      (hz.mono_right nhdsWithin_le_nhds) hlower
  have hle : ∀ᶠ n in atTop, F (y n) (v (i n) (y n)) (fderiv ℝ ψ (y n)) ≤ 0 :=
    hev.mono fun n hn ↦ (hsub (i n)).le_zero hn.1 hψ.contDiffAt hn.2
  have hDψ := ((hψ.continuous_fderiv one_ne_zero).tendsto x).comp hy
  rw [hψφ] at hDψ
  have hq₀ : (x, u x, fderiv ℝ φ x) ∈ Ω ×ˢ (univ : Set (ℝ × (V →L[ℝ] ℝ))) := ⟨hx, mem_univ _⟩
  refine hF.frequently _ hq₀ 0 ?_
  rw [(hΩ.prod isOpen_univ).nhdsWithin_eq hq₀]
  exact (hy.prodMk_nhds (hvy.prodMk_nhds hDψ)).frequently hle.frequently

/-- **Infima of supersolutions** (Crandall–Ishii–Lions, Lemma 4.2). Let `Ω` be open and `F` upper
semicontinuous on `Ω × ℝ × V*`. If `(vᵢ)` is a nonempty family of functions lower semicontinuous on
`Ω` and viscosity supersolutions of `F = 0` in `Ω`, locally uniformly bounded below on `Ω`, then the
lower semicontinuous envelope on `Ω` of `x ↦ inf_i vᵢ(x)` is a viscosity supersolution of `F = 0`
in `Ω`. -/
theorem IsOpen.isViscositySupersolution_lowerEnvelope_iInf [Nonempty ι] (hΩ : IsOpen Ω)
    {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ}
    (hF : UpperSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ))
    {v : ι → V → ℝ} (hv : ∀ i, LowerSemicontinuousOn (v i) Ω)
    (hsup : ∀ i, IsViscositySupersolution F Ω (v i))
    (hb : ∀ x ∈ Ω, ∃ b, ∀ᶠ y in 𝓝 x, ∀ i, b ≤ v i y) :
    IsViscositySupersolution F Ω (Ω.lowerEnvelope fun x ↦ ⨅ i, v i x) := by
  -- Pass to `-vᵢ`, subsolutions of `-F(x, -r, -P) = 0`.
  let g : V × ℝ × (V →L[ℝ] ℝ) → V × ℝ × (V →L[ℝ] ℝ) := fun q ↦ (q.1, -q.2.1, -q.2.2)
  have hg : Continuous g := by fun_prop
  have hgm : MapsTo g (Ω ×ˢ univ) (Ω ×ˢ univ) := fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  have h := hΩ.isViscositySubsolution_upperEnvelope_iSup (v := fun i x ↦ -v i x)
    (hF.comp hg.continuousOn hgm).neg (fun i ↦ (hv i).neg)
    (fun i ↦ isViscositySubsolution_neg_iff.2 (hsup i)) fun x hx ↦
      let ⟨b, hb⟩ := hb x hx; ⟨-b, hb.mono fun y hy i ↦ neg_le_neg (hy i)⟩
  simp only [Real.iSup_neg] at h
  rw [← isViscositySubsolution_neg_iff]
  simpa only [← Pi.neg_def, Set.upperEnvelope_neg] using h
