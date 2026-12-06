/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
public import TauCeti.Analysis.Contour.Cycle.PrincipalValue
public import TauCeti.Analysis.Contour.HungerbuhlerWasem
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SingularPart
import TauCeti.Data.Finset.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# The Hungerbühler–Wasem generalized residue theorem for contour cycles

This file lifts HW Thm 3.3 from one parametrized closed curve to a finite formal integer cycle
`C` of them. For `f` holomorphic on `U ∖ S`, for a finite `S`, and meromorphic at each point of
`S` on the trace of `C`, a cycle in `U` that is **null-homologous** there, whose curves are
piecewise-`C¹` immersions rooted off `S` and satisfy the regularity conditions (A′) and (B),

`PV ∮_C f = 2πi · ∑_{s ∈ S} n_s(C) · Res_s f`,

each singularity weighted by the **generalized, non-integer** winding number of the cycle about
it — so the singularities may lie **on** `C`. This extends the single-curve form
(`TauCeti.Contour.hungerbuhlerWasem_residueTheorem`) to a cycle, the setting in which the paper
states it. More generally each curve may agree with a monotone or antitone absolutely continuous
reparametrization of such an immersion, so its speed may vanish, also on `S`: this covers piecewise
`C¹` curves that stop finitely often, with limiting directions, the regularity conditions then
being asked of their arclength parametrizations.

Just as for the classical residue theorem for cycles
(`TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous`), this is not the single-curve
theorem applied generator by generator. Null homology is asked of `C` alone: its generators may
each wind around the holes of `U`, and the point of allowing formal integer combinations is
precisely that a cycle can bound while its pieces do not. So the proof runs one rung lower down.
The singular parts of `f` at the points of `S` in `U` off the trace are split off first
(`DifferentiableOn.exists_sum_singularParts_off`); holomorphic on the trace, they integrate by the
classical residue theorem for cycles. What remains is meromorphic at every point of `S` in `U`,
so a polar-part decomposition `f = g + ∑_{s ∈ S} P_s` of it on `U` is fixed once, and the
null-homology-free splitting

`PV ∮_γ f = ∮_γ g + 2πi · ∑_{s ∈ S} n_s(γ) · Res_s f`

(`PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_eqOn_comp`)
is summed over the generators with their coefficients — the principal value being additive over
a cycle by construction (`TauCeti.Contour.Cycle.cauchyPV`). Only then is the analytic remainder
`g` discharged, by the homology Cauchy theorem for cycles
(`TauCeti.Contour.Cycle.homologyCauchyTheorem`), which does see the cancellations between
generators.

The remaining narrowings of the single-curve form are inherited unchanged: `S` is finite, `f` is
`MeromorphicAt` at each of its points on the trace of `C`, and each generator is rooted off `S`.

## Main results

* `TauCeti.Contour.Cycle.hasCauchyPV_analyticRemainder_add_residue_sum` — the residue sum splits
  off the cycle's principal value, before any null-homology hypothesis is used.
* `TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem_comp` — HW Thm 3.3 for a null-homologous
  cycle of reparametrized immersions, whose speed may vanish.
* `TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem` — HW Thm 3.3 for a null-homologous
  cycle of immersions.
* `TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem_of_simple_poles` — the unconditional
  regime, conditions (A′) and (B) being automatic at worst-simple poles on the trace.
* `TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On` — HW Thm 3.3 for
  a cycle of piecewise `C¹` curves that stop finitely often, with limiting directions; its
  simple-pole form is
  `TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles`.

## Provenance

No formal source is vendored: the statements are assembled here from this repository's
single-curve Hungerbühler–Wasem theory and its homology Cauchy theorem for cycles, which are
themselves migrated from the AINTLIB `LeanModularForms` development.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Thm 3.3 — there stated for a cycle.
-/

public section

open Complex Filter Set Topology

namespace TauCeti.Contour.Cycle

variable {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {C : Cycle}

/-- **The residue sum splits off a cycle's principal value.** For a fixed polar-part
decomposition of `f` on `U` at `S`, and a cycle in `U` whose curves are rooted off `S`, each curve
`γ` agreeing on `[[γ.a, γ.b]]` with `Γ γ ∘ θ γ` for a piecewise-`C¹` immersion `Γ γ` satisfying
conditions (A′) and (B) and an absolutely continuous, monotone or antitone `θ γ`, the Cauchy
principal value of `f` along the cycle exists and is the ordinary cycle integral of the analytic
remainder plus `2πi` times the winding-weighted residue sum. For `Γ γ = γ` and `θ γ = id` the
curves are themselves immersions; in general their speed may vanish, also on `S`.

Nothing is assumed about null-homology, of the cycle or of its generators: the identity is
summed from its single-curve form
(`PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_eqOn_comp`)
over the generators of the cycle, each of which may wind arbitrarily around the holes of `U`. -/
theorem hasCauchyPV_analyticRemainder_add_residue_sum (decomp : PolarPartDecomposition f S U)
    (hU : IsOpen U) (h_ord : ∀ s : S, decomp.order s = meromorphicPolarOrderAt f ↑s)
    (hSU : (S : Set ℂ) ⊆ U) (hCU : IsIn C U)
    (Γ : AbsolutelyContinuousClosedCurve → ℝ → ℂ) (θ : AbsolutelyContinuousClosedCurve → ℝ → ℝ)
    (hΓ : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (Γ γ) (θ γ γ.a) (θ γ γ.b))
    (hθ : ∀ γ ∈ FreeAddCommGroup.support C, AbsolutelyContinuousOnInterval (θ γ) γ.a γ.b)
    (horder : ∀ γ ∈ FreeAddCommGroup.support C,
      MonotoneOn (θ γ) (uIcc γ.a γ.b) ∨ AntitoneOn (θ γ) (uIcc γ.a γ.b))
    (hγΓ : ∀ γ ∈ FreeAddCommGroup.support C, EqOn (⇑γ) (Γ γ ∘ θ γ) (uIcc γ.a γ.b))
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime (Γ γ) (θ γ γ.a) (θ γ γ.b) f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB (Γ γ) (θ γ γ.a) (θ γ γ.b) f) :
    HasCauchyPV C f (integral decomp.analyticRemainder C
      + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  classical
  -- The single-curve splitting, applied to each generator in the canonical support.
  have hgen : ∀ γ ∈ FreeAddCommGroup.support C, TauCeti.Contour.HasCauchyPV (⇑γ) γ.a γ.b f
      ((∫ t in γ.a..γ.b, deriv (⇑γ) t • decomp.analyticRemainder (γ t))
        + 2 * (Real.pi : ℂ) * Complex.I *
            ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s * residue f s) := fun γ hγ ↦
    decomp.hasCauchyPV_analyticRemainder_add_residue_sum_of_eqOn_comp hU h_ord hSU (hΓ γ hγ)
      (hθ γ hγ) (horder γ hγ) (hγΓ γ hγ) γ.source_eq_target (hbase γ hγ)
      (hCU.mapsTo_of_mem_support hγ) (hA γ hγ) (hB γ hγ)
  have hval : (∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C •
        ((∫ t in γ.a..γ.b, deriv (⇑γ) t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I *
              ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s * residue f s))
      = integral decomp.analyticRemainder C
        + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s :=
    sum_support_smul_eq_integral_add_windingNumber_sum _ _ _ _ _
  rw [← hval]
  exact HasCauchyPV.of_generators hgen

/-- A function holomorphic off a point `s` off the trace of `C`, such as the singular part of a
Laurent expansion at `s`, integrates along `C` to `2πi · n_s(C) · Res_s q`. -/
private theorem integral_eq_of_analyticOnNhd_compl_singleton {q : ℂ → ℂ} {s : ℂ}
    (hs : s ∉ trace C) (hq : AnalyticOnNhd ℂ q {s}ᶜ) :
    integral q C = 2 * (Real.pi : ℂ) * Complex.I * (windingNumber s C * residue q s) := by
  -- The residue theorem for the one point `s`, in the plane, where every cycle is null-homologous.
  have h := classicalResidueTheorem_nullHomologous (S := {s}) (f := q) isOpen_univ
    (fun z hz ↦ (hq z (by simpa using hz.2)).differentiableAt.differentiableWithinAt)
    (isIn_iff.mpr (subset_univ _)) (fun s' hs' ↦ by simpa [Finset.mem_singleton.1 hs'] using hs)
    (isNullHomologous_univ C)
  rwa [Finset.sum_singleton, smul_eq_mul, smul_eq_mul] at h

/-- The Hungerbühler–Wasem theorem for a cycle, for `f` meromorphic at every point of `S` in `U`. -/
private theorem hungerbuhlerWasem_residueTheorem_of_meromorphicAt (hU : IsOpen U) (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s) (hCU : IsIn C U)
    (Γ : AbsolutelyContinuousClosedCurve → ℝ → ℂ) (θ : AbsolutelyContinuousClosedCurve → ℝ → ℝ)
    (hΓ : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (Γ γ) (θ γ γ.a) (θ γ γ.b))
    (hθ : ∀ γ ∈ FreeAddCommGroup.support C, AbsolutelyContinuousOnInterval (θ γ) γ.a γ.b)
    (horder : ∀ γ ∈ FreeAddCommGroup.support C,
      MonotoneOn (θ γ) (uIcc γ.a γ.b) ∨ AntitoneOn (θ γ) (uIcc γ.a γ.b))
    (hγΓ : ∀ γ ∈ FreeAddCommGroup.support C, EqOn (⇑γ) (Γ γ ∘ θ γ) (uIcc γ.a γ.b))
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime (Γ γ) (θ γ γ.a) (θ γ γ.b) f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB (Γ γ) (θ γ γ.a) (θ γ γ.b) f) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  classical
  -- A polar-part decomposition splits the residue sum off the principal value, and the analytic
  -- remainder integrates to `0` by the homology Cauchy theorem for cycles.
  -- Restrict to the singularities inside `U`; the others have winding number `0`.
  have hsub : S.filter (· ∈ U) ⊆ S := Finset.filter_subset _ _
  have hf' : DifferentiableOn ℂ f (U \ ((S.filter (· ∈ U) : Finset ℂ) : Set ℂ)) := by
    rwa [Finset.sdiff_coe_filter_mem_eq]
  have hmero' : ∀ s ∈ S.filter (· ∈ U), MeromorphicAt f s := fun s hs ↦
    hmero s (hsub hs) (Finset.mem_filter.mp hs).2
  have h := hasCauchyPV_analyticRemainder_add_residue_sum
    (PolarPartDecomposition.ofMeromorphic hf' hmero') hU
    (fun s ↦ PolarPartDecomposition.ofMeromorphic_order s)
    (fun s hs ↦ (Finset.mem_filter.mp hs).2) hCU Γ θ hΓ hθ horder hγΓ
    (fun γ hγ h ↦ hbase γ hγ (hsub h)) (fun γ hγ ↦ (hA γ hγ).mono hsub) hB
  have hsum : ∑ s ∈ S.filter (· ∈ U), windingNumber s C * residue f s =
      ∑ s ∈ S, windingNumber s C * residue f s :=
    Finset.sum_filter_mem_mul_eq S U fun s hsU ↦ isNullHomologous_iff.mp hnull s hsU
  rwa [homologyCauchyTheorem hU hCU
    (PolarPartDecomposition.ofMeromorphic hf' hmero').analyticRemainder_differentiableOn hnull,
    zero_add, hsum] at h

/-- **The Hungerbühler–Wasem theorem for a cycle of reparametrized immersions.** Let `U` be open,
`S` finite, `f` holomorphic on `U ∖ S` and meromorphic at each point of `S` on the trace of `C`,
a contour cycle in `U`, **null-homologous** in `U`, whose curves are rooted off `S`, each curve `γ`
agreeing on `[[γ.a, γ.b]]` with `Γ γ ∘ θ γ` for a piecewise-`C¹` immersion `Γ γ` satisfying
conditions (A′) and (B) and an absolutely continuous, monotone or antitone `θ γ`. Then
`PV ∮_C f = 2πi · ∑_{s ∈ S} n_s(C) · Res_s f`. The speed of the curves may vanish, also where
they meet `S`; for `Γ γ = γ` and `θ γ = id` this is `hungerbuhlerWasem_residueTheorem`. -/
theorem hungerbuhlerWasem_residueTheorem_comp (hU : IsOpen U) (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ trace C → MeromorphicAt f s) (hCU : IsIn C U)
    (Γ : AbsolutelyContinuousClosedCurve → ℝ → ℂ) (θ : AbsolutelyContinuousClosedCurve → ℝ → ℝ)
    (hΓ : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (Γ γ) (θ γ γ.a) (θ γ γ.b))
    (hθ : ∀ γ ∈ FreeAddCommGroup.support C, AbsolutelyContinuousOnInterval (θ γ) γ.a γ.b)
    (horder : ∀ γ ∈ FreeAddCommGroup.support C,
      MonotoneOn (θ γ) (uIcc γ.a γ.b) ∨ AntitoneOn (θ γ) (uIcc γ.a γ.b))
    (hγΓ : ∀ γ ∈ FreeAddCommGroup.support C, EqOn (⇑γ) (Γ γ ∘ θ γ) (uIcc γ.a γ.b))
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime (Γ γ) (θ γ γ.a) (θ γ γ.b) f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB (Γ γ) (θ γ γ.a) (θ γ γ.b) f) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  classical
  -- Split off the singular parts of `f` at the points of `S` in `U` off the trace.
  set T := S.filter fun s ↦ s ∈ U ∧ s ∉ trace C
  obtain ⟨q, hq, hFd, hFm, hQ, hres⟩ :=
    hf.exists_sum_singularParts_off hU (T := T) (fun s ↦ by simp [T]) fun s hs _ ↦ hmero s hs
  have hQγ : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ uIcc γ.a γ.b,
      AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) (γ t) :=
    fun γ hγ t ht ↦ hQ _ (mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)
  -- Each `Γ γ` runs along the trace of `γ`, since `θ γ` maps `[[γ.a, γ.b]]` onto its image
  -- interval.
  have hQΓ : ∀ γ ∈ FreeAddCommGroup.support C, ∀ u ∈ uIcc (θ γ γ.a) (θ γ γ.b),
      AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) (Γ γ u) := fun γ hγ u hu ↦ by
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (hθ γ hγ).continuousOn hu
    simpa only [hγΓ γ hγ ht, Function.comp_apply] using hQγ γ hγ t ht
  -- The theorem for meromorphic integrands applies to `f` minus those singular parts.
  have hF := hungerbuhlerWasem_residueTheorem_of_meromorphicAt hU S hFd hFm hCU Γ θ hΓ hθ horder
    hγΓ hbase hnull (fun γ hγ ↦ (hA γ hγ).sub_analyticAt fun u hu _ ↦ hQΓ γ hγ u hu)
    (fun γ hγ ↦ (hB γ hγ).sub_analyticAt (hQΓ γ hγ))
  -- The singular parts have no singularity on `C`, so their principal value is their integral.
  have hQint := hasCauchyPV_integral (C := C) (f := fun z ↦ ∑ s ∈ T, q s z) fun γ hγ ↦
    γ.intervalIntegrable_deriv.continuousOn_mul fun t ht ↦
      (hQγ γ hγ t ht).continuousAt.comp_continuousWithinAt (γ.continuousOn t ht)
  have hqC (s : ℂ) (hs : s ∈ T) (z : ℂ) (hz : z ∈ trace C) : AnalyticAt ℂ (q s) z :=
    hq s hs z fun h ↦ (Finset.mem_filter.1 hs).2.2 (mem_singleton_iff.1 h ▸ hz)
  convert hF.add_integrand hQint using 1
  · funext z
    ring
  · simp only [smul_eq_mul] at hres
    rw [integral_finsetSum fun s hs ↦ fun z hz ↦ (hqC s hs z hz).continuousAt.continuousWithinAt,
      Finset.sum_congr rfl fun s hs ↦ integral_eq_of_analyticOnNhd_compl_singleton
        (Finset.mem_filter.1 hs).2.2 (hq s hs),
      hres (fun s ↦ windingNumber s C) fun s hs ↦ isNullHomologous_iff.mp hnull s hs, mul_add,
      Finset.mul_sum, Finset.mul_sum]

/-- **The Hungerbühler–Wasem generalized residue theorem for a contour cycle** (HW Thm 3.3).
Let `U` be open, `S` finite, `f` holomorphic on `U ∖ S` and meromorphic at each point of
`S` on the trace of `C`, a contour cycle in `U`, **null-homologous** in `U`, whose curves are
piecewise-`C¹` immersions rooted off `S` and satisfy conditions (A′) and (B). The points of `S` in
`U` off the trace may be isolated singularities of any kind. Then the Cauchy
principal value of `f` along `C` exists and

`PV ∮_C f = 2πi · ∑_{s ∈ S} n_s(C) · Res_s f`,

each singularity weighted by the **generalized** winding number of `C` about it. The
singularities are allowed to lie **on** `C`, where those weights are in general not integers and
the contour integral only exists as a principal value.

Null-homology is asked of the cycle only, never of its generators, so the theorem covers the
combinations that make cycles worth having: a difference of two homologous loops around a hole of
`U`, neither of them null-homologous, is null-homologous. Its `S = ∅` case is the homology Cauchy
theorem for cycles
(`TauCeti.Contour.Cycle.homologyCauchyTheorem`), and its one-generator case is the single-curve
theorem `TauCeti.Contour.hungerbuhlerWasem_residueTheorem`. Where the trace of `C` avoids `S`
the principal value is an ordinary integral and the statement is the classical residue theorem
for cycles (`TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous`), which needs neither
immersions nor the conditions. Curves whose speed vanishes are covered by
`hungerbuhlerWasem_residueTheorem_comp` and `hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On`.
-/
theorem hungerbuhlerWasem_residueTheorem (hU : IsOpen U) (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ trace C → MeromorphicAt f s) (hCU : IsIn C U)
    (h_imm : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (⇑γ) γ.a γ.b)
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime (⇑γ) γ.a γ.b f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB (⇑γ) γ.a γ.b f) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) :=
  hungerbuhlerWasem_residueTheorem_comp hU S hf hmero hCU (fun γ ↦ ⇑γ) (fun _ ↦ id) h_imm
    (fun _ _ ↦ LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun _ _ ↦ .inl monotoneOn_id) (fun _ _ _ _ ↦ rfl) hbase hnull hA hB

/-- **The generalized residue theorem for a contour cycle with simple poles** — HW Thm 3.3's
unconditional regime for cycles. When every prescribed singularity on the trace of `C` is at worst
a simple pole, conditions (A′) and (B) hold automatically along each curve of the cycle
(`TauCeti.Contour.conditionAprime_of_simple_poles`,
`TauCeti.Contour.conditionB_of_simple_poles`), leaving no regularity hypotheses beyond the
immersions. This is the form the argument principle consumes, a logarithmic derivative having
only simple poles. Off the trace the singularities may be isolated singularities of any kind; none
is required to lie in `U`, and no hypothesis is imposed on `f` at those outside `U`: they carry
winding number zero by null-homology and drop out of the sum. -/
theorem hungerbuhlerWasem_residueTheorem_of_simple_poles (hU : IsOpen U) (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ trace C → MeromorphicAt f s) (hCU : IsIn C U)
    (h_imm : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (⇑γ) γ.a γ.b)
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (h_simple : ∀ s ∈ S, s ∈ trace C → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  have hγU : ∀ γ ∈ FreeAddCommGroup.support C, MapsTo γ (uIcc γ.a γ.b) U := fun _ hγ ↦
    hCU.mapsTo_of_mem_support hγ
  exact hungerbuhlerWasem_residueTheorem hU S hf hmero hCU h_imm hbase hnull
    (fun γ hγ ↦ conditionAprime_of_simple_poles (h_imm γ hγ) (by
        rcases le_total γ.a γ.b with h | h
        · rw [min_eq_left h]; exact hbase γ hγ
        · rw [min_eq_right h, ← γ.source_eq_target]; exact hbase γ hγ)
      (fun s hs htrace ↦ h_simple s hs (mem_trace_iff.mpr ⟨γ, hγ, htrace⟩)))
    (fun γ hγ ↦ conditionB_of_simple_poles hU (hγU γ hγ) hf
      (fun s hs htrace ↦ h_simple s hs (mem_trace_iff.mpr ⟨γ, hγ, htrace⟩)))

/-- **The Hungerbühler–Wasem theorem for a cycle whose curves stop.** Let each curve `γ` of the
cycle, parametrized with `γ.a ≤ γ.b`, be piecewise `C¹` with `deriv γ t = 0` for only finitely
many `t ∈ [γ.a, γ.b]`, among them every point where `γ` is not differentiable, at each of which
the unit tangent `‖γ'‖⁻¹ • γ'` has a limit from the right if `t < γ.b`, and from the left if
`γ.a < t`, and let its arclength parametrization `naturalParameterization γ (Icc γ.a γ.b) γ.a`
satisfy conditions (A′) and (B) on the length interval. Under the other hypotheses of
`hungerbuhlerWasem_residueTheorem`, `PV ∮_C f = 2πi · ∑_{s ∈ S} n_s(C) · Res_s f`. Its
one-generator case is `TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On`. -/
theorem hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On (hU : IsOpen U) (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ trace C → MeromorphicAt f s) (hCU : IsIn C U)
    (hab : ∀ γ ∈ FreeAddCommGroup.support C, γ.a ≤ γ.b)
    (hγ : ∀ γ ∈ FreeAddCommGroup.support C, IsPiecewiseC1On (⇑γ) γ.a γ.b)
    (hZ : ∀ γ ∈ FreeAddCommGroup.support C, {t ∈ Icc γ.a γ.b | deriv (⇑γ) t = 0}.Finite)
    (hright : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ Ico γ.a γ.b, deriv (⇑γ) t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv (⇑γ) t‖⁻¹ • deriv (⇑γ) t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ Ioc γ.a γ.b, deriv (⇑γ) t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv (⇑γ) t‖⁻¹ • deriv (⇑γ) t) (𝓝[<] t) (𝓝 v))
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime
      (naturalParameterization (⇑γ) (Icc γ.a γ.b) γ.a) 0
      (eVariationOn (⇑γ) (Icc γ.a γ.b)).toReal f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB
      (naturalParameterization (⇑γ) (Icc γ.a γ.b) γ.a) 0
      (eVariationOn (⇑γ) (Icc γ.a γ.b)).toReal f) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  -- Each curve is its arclength parametrization, an immersion, composed with its cumulative
  -- variation, which runs from `0` to the length.
  have hθa (γ : AbsolutelyContinuousClosedCurve) :
      variationOnFromTo (⇑γ) (Icc γ.a γ.b) γ.a γ.a = 0 := variationOnFromTo.self _ _ _
  have hθb (γ : AbsolutelyContinuousClosedCurve) :
      variationOnFromTo (⇑γ) (Icc γ.a γ.b) γ.a γ.b = (eVariationOn (⇑γ) (Icc γ.a γ.b)).toReal :=
    variationOnFromTo.eq_toReal_eVariationOn_Icc _ _ _
  have ha (γ) (hγC : γ ∈ FreeAddCommGroup.support C) : γ.a ∈ Icc γ.a γ.b :=
    left_mem_Icc.2 (hab γ hγC)
  have hlbv (γ) (hγC : γ ∈ FreeAddCommGroup.support C) :=
    (hγ γ hγC).boundedVariationOn_Icc.locallyBoundedVariationOn
  refine hungerbuhlerWasem_residueTheorem_comp hU S hf hmero hCU
    (fun γ ↦ naturalParameterization (⇑γ) (Icc γ.a γ.b) γ.a)
    (fun γ ↦ variationOnFromTo (⇑γ) (Icc γ.a γ.b) γ.a) (fun γ hγC ↦ ?_) (fun γ hγC ↦ ?_)
    (fun γ hγC ↦ .inl ?_) (fun γ hγC t ht ↦ ?_) hbase hnull (fun γ hγC ↦ ?_) (fun γ hγC ↦ ?_)
  · rw [hθa, hθb]
    exact (hγ γ hγC).isPwC1ImmersionOn_naturalParameterization (hZ γ hγC) (hright γ hγC)
      (hleft γ hγC)
  · simpa only [uIcc_of_le (hab γ hγC)] using
      (hγ γ hγC).absolutelyContinuousOnInterval.absolutelyContinuousOnInterval_variationOnFromTo
  · exact (variationOnFromTo.monotoneOn (hlbv γ hγC) (ha γ hγC)).mono
      (uIcc_of_le (hab γ hγC)).subset
  · exact ((hlbv γ hγC).naturalParameterization_variationOnFromTo (ha γ hγC)
      (uIcc_of_le (hab γ hγC) ▸ ht)).symm
  · rw [hθa, hθb]
    exact hA γ hγC
  · rw [hθa, hθb]
    exact hB γ hγC

/-- **The generalized residue theorem for a cycle with simple poles whose curves stop**: for `C`
as in `hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On`, when every prescribed singularity on
the trace of `C` is at worst a simple pole of `f`, conditions (A′) and (B) hold automatically along
the arclength parametrizations of its curves, leaving no regularity hypotheses beyond the
one-sided limits of the unit tangents where the curves stop. -/
theorem hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles (hU : IsOpen U)
    (S : Finset ℂ) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ trace C → MeromorphicAt f s) (hCU : IsIn C U)
    (hab : ∀ γ ∈ FreeAddCommGroup.support C, γ.a ≤ γ.b)
    (hγ : ∀ γ ∈ FreeAddCommGroup.support C, IsPiecewiseC1On (⇑γ) γ.a γ.b)
    (hZ : ∀ γ ∈ FreeAddCommGroup.support C, {t ∈ Icc γ.a γ.b | deriv (⇑γ) t = 0}.Finite)
    (hright : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ Ico γ.a γ.b, deriv (⇑γ) t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv (⇑γ) t‖⁻¹ • deriv (⇑γ) t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ Ioc γ.a γ.b, deriv (⇑γ) t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv (⇑γ) t‖⁻¹ • deriv (⇑γ) t) (𝓝[<] t) (𝓝 v))
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (h_simple : ∀ s ∈ S, s ∈ trace C → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  have h_simple' (γ) (hγC : γ ∈ FreeAddCommGroup.support C) (s) (hs : s ∈ S)
      (hsγ : s ∈ (⇑γ) '' uIcc γ.a γ.b) : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s :=
    h_simple s hs (mem_trace_iff.mpr ⟨γ, hγC, hsγ⟩)
  exact hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On hU S hf hmero hCU hab hγ hZ hright
    hleft hbase hnull
    (fun γ hγC ↦ (hγ γ hγC).conditionAprime_naturalParameterization_of_simple_poles (hab γ hγC)
      (hZ γ hγC) (hright γ hγC) (hleft γ hγC) (hbase γ hγC) (h_simple' γ hγC))
    (fun γ hγC ↦ BoundedVariationOn.conditionB_naturalParameterization_of_simple_poles
      (hγ γ hγC).boundedVariationOn_Icc (hγ γ hγC).continuousOn_Icc (hab γ hγC) hU
      (hCU.mapsTo_of_mem_support hγC) hf (h_simple' γ hγC))

end TauCeti.Contour.Cycle

end
