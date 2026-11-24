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
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Data.Finset.Basic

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
states it.

Just as for the classical residue theorem for cycles
(`TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous`), this is not the single-curve
theorem applied generator by generator. Null homology is asked of `C` alone: its generators may
each wind around the holes of `U`, and the point of allowing formal integer combinations is
precisely that a cycle can bound while its pieces do not. So the proof runs one rung lower down.
The singular parts of `f` at the points of `S` in `U` off the trace are split off first
(`DifferentiableOn.exists_sum_singularParts`); holomorphic on the trace, they integrate by the
classical residue theorem for cycles. What remains is meromorphic at every point of `S` in `U`,
so a polar-part decomposition `f = g + ∑_{s ∈ S} P_s` of it on `U` is fixed once, and the
null-homology-free splitting

`PV ∮_γ f = ∮_γ g + 2πi · ∑_{s ∈ S} n_s(γ) · Res_s f`

(`PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions`)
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
* `TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem` — HW Thm 3.3 for a null-homologous
  cycle.
* `TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem_of_simple_poles` — the unconditional
  regime, conditions (A′) and (B) being automatic at worst-simple poles on the trace.

## Provenance

No formal source is vendored: the statements are assembled here from this repository's
single-curve Hungerbühler–Wasem theory and its homology Cauchy theorem for cycles, which are
themselves migrated from the AINTLIB `LeanModularForms` development.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Thm 3.3 — there stated for a cycle.
-/

public section

open Complex Set

namespace TauCeti.Contour.Cycle

variable {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {C : Cycle}

/-- **The residue sum splits off a cycle's principal value.** For a fixed polar-part
decomposition of `f` on `U` at `S`, and a cycle in `U` whose curves are piecewise-`C¹`
immersions rooted off `S` and satisfying conditions (A′) and (B), the Cauchy principal value of
`f` along the cycle exists and is the ordinary cycle integral of the analytic remainder plus
`2πi` times the winding-weighted residue sum.

Nothing is assumed about null-homology, of the cycle or of its generators: the identity is
summed from its single-curve form
(`PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions`)
over the generators of the cycle, each of which may wind arbitrarily around the holes of `U`. -/
theorem hasCauchyPV_analyticRemainder_add_residue_sum (decomp : PolarPartDecomposition f S U)
    (hU : IsOpen U) (h_ord : ∀ s : S, decomp.order s = meromorphicPolarOrderAt f ↑s)
    (hSU : (S : Set ℂ) ⊆ U) (hCU : IsIn C U)
    (h_imm : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (⇑γ) γ.a γ.b)
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime (⇑γ) γ.a γ.b f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB (⇑γ) γ.a γ.b f) :
    HasCauchyPV C f (integral decomp.analyticRemainder C
      + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  classical
  -- The single-curve splitting, applied to each generator in the canonical support.
  have hgen : ∀ γ ∈ FreeAddCommGroup.support C, TauCeti.Contour.HasCauchyPV (⇑γ) γ.a γ.b f
      ((∫ t in γ.a..γ.b, deriv (⇑γ) t • decomp.analyticRemainder (γ t))
        + 2 * (Real.pi : ℂ) * Complex.I *
            ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s * residue f s) := fun γ hγ ↦
    decomp.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions hU h_ord hSU (h_imm γ hγ)
      γ.source_eq_target (hbase γ hγ)
      (hCU.mapsTo_of_mem_support hγ) (hA γ hγ)
      (hB γ hγ)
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
    (h_imm : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (⇑γ) γ.a γ.b)
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime (⇑γ) γ.a γ.b f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB (⇑γ) γ.a γ.b f) :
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
    (fun s hs ↦ (Finset.mem_filter.mp hs).2) hCU h_imm (fun γ hγ h ↦ hbase γ hγ (hsub h))
    (fun γ hγ ↦ (hA γ hγ).mono hsub) hB
  have hsum : ∑ s ∈ S.filter (· ∈ U), windingNumber s C * residue f s =
      ∑ s ∈ S, windingNumber s C * residue f s :=
    Finset.sum_filter_mem_mul_eq S U fun s hsU ↦ isNullHomologous_iff.mp hnull s hsU
  rwa [homologyCauchyTheorem hU hCU
    (PolarPartDecomposition.ofMeromorphic hf' hmero').analyticRemainder_differentiableOn hnull,
    zero_add, hsum] at h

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
immersions nor the conditions. -/
theorem hungerbuhlerWasem_residueTheorem (hU : IsOpen U) (S : Finset ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ trace C → MeromorphicAt f s) (hCU : IsIn C U)
    (h_imm : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (⇑γ) γ.a γ.b)
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U)
    (hA : ∀ γ ∈ FreeAddCommGroup.support C, ConditionAprime (⇑γ) γ.a γ.b f S)
    (hB : ∀ γ ∈ FreeAddCommGroup.support C, ConditionB (⇑γ) γ.a γ.b f) :
    HasCauchyPV C f
      (2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s) := by
  classical
  -- Split off the singular parts of `f` at the points of `S` in `U` off the trace.
  set T := S.filter fun s ↦ s ∈ U ∧ s ∉ trace C
  have hTS : ∀ s ∈ T, s ∈ S ∧ s ∈ U ∧ s ∉ trace C := fun s hs ↦ by
    simpa [T] using hs
  obtain ⟨q, hq, hFd, hFm, hres⟩ := hf.exists_sum_singularParts hU fun s hs ↦ (hTS s hs).2.1
  rw [union_eq_left.2 fun s hs ↦ Finset.mem_coe.2 (hTS s hs).1] at hFd
  have hqC : ∀ s ∈ T, ∀ z ∈ trace C, AnalyticAt ℂ (q s) z := fun s hs z hz ↦
    (hq s hs).1 z fun h ↦ (hTS s hs).2.2 (mem_singleton_iff.1 h ▸ hz)
  have hQ : ∀ z ∈ trace C, AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) z := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun s hs ↦ hqC s hs z hz
  have hQγ : ∀ γ ∈ FreeAddCommGroup.support C, ∀ t ∈ uIcc γ.a γ.b,
      AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) (γ t) :=
    fun γ hγ t ht ↦ hQ _ (mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)
  -- The theorem for meromorphic integrands applies to `f` minus those singular parts.
  have hF := hungerbuhlerWasem_residueTheorem_of_meromorphicAt hU S hFd
    (fun s hs hsU ↦ by
      by_cases hsT : s ∈ T
      · obtain ⟨g, hg, hfg⟩ := hFm s hsT
        exact hg.meromorphicAt.congr hfg.symm
      · have hst : s ∈ trace C := by
          by_contra hcon
          exact hsT (Finset.mem_filter.2 ⟨hs, hsU, hcon⟩)
        exact (hmero s hs hst).sub (hQ s hst).meromorphicAt)
    hCU h_imm hbase hnull (fun γ hγ ↦ (hA γ hγ).sub_analyticAt (hQγ γ hγ))
    (fun γ hγ ↦ (hB γ hγ).sub_analyticAt (hQγ γ hγ))
  -- The singular parts have no singularity on `C`, so their principal value is their integral.
  have hQint := hasCauchyPV_integral (C := C) (f := fun z ↦ ∑ s ∈ T, q s z) fun γ hγ ↦
    γ.intervalIntegrable_deriv.continuousOn_mul fun t ht ↦
      (hQγ γ hγ t ht).continuousAt.comp_continuousWithinAt (γ.continuousOn t ht)
  convert hF.add_integrand hQint using 1
  · funext z
    ring
  · rw [integral_finsetSum fun s hs ↦ fun z hz ↦ (hqC s hs z hz).continuousAt.continuousWithinAt,
      Finset.sum_congr rfl fun s hs ↦ integral_eq_of_analyticOnNhd_compl_singleton (hTS s hs).2.2
        (hq s hs).1, ← Finset.mul_sum, ← mul_add, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun s hs ↦ ?_)
    by_cases hsU : s ∈ U
    · rw [hres s hsU, mul_add, apply_ite (windingNumber s C * ·), mul_zero]
      congr 1
      exact if_congr (by simp [T, hs]) rfl rfl
    · rw [isNullHomologous_iff.mp hnull s hsU]
      simp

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

end TauCeti.Contour.Cycle

end
