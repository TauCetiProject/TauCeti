/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Analysis.Contour.Cycle.Trace
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant

/-!
# Winding numbers and trace-zero weights of contour cycles

The generalized winding number of a contour cycle takes a value at every point, by additive
extension from its closed absolutely continuous generators. Away from the cycle's trace, every
generator is in the classical regime: its principal value is an ordinary integral and its winding
number is an integer. On the trace the principal value need not exist, even for a Lipschitz
generator, and the value is then a junk value.
This file transfers that classical package to finite formal `ℤ`-combinations of curves.

The support formula is the bridge between the free-abelian-group definition and the single-curve
theory. It gives the ordinary contour-integral formula and integer-valuedness off the trace. It also
shows that the cycle winding number is locally constant on the trace complement, vanishes far from
the cycle, and hence vanishes on every unbounded connected component of the complement.

## Main results

* `TauCeti.Contour.Cycle.windingWeight` is the real index set to zero on the trace;
  `hasCompactSupport_windingWeight`, `windingWeight_sub_ae`, `indicator_windingWeight_eq_self`, and
  `tsupport_windingWeight_subset` characterize its support, additivity a.e., and restriction to a
  null-homology domain.
* `TauCeti.Contour.Cycle.windingNumber_eq_integral_of_not_mem_trace` identifies the winding number
  off the trace with the normalized ordinary cycle integral of the Cauchy kernel.
* `TauCeti.Contour.Cycle.exists_int_windingNumber_of_not_mem_trace` proves integer-valuedness off
  the trace.
* `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber` and
  `TauCeti.Contour.Cycle.windingNumber_eventuallyEq` prove local constancy on the trace complement,
  and `TauCeti.Contour.Cycle.windingOneOpen` packages the open set of points off the trace with
  winding number `1`.
* `TauCeti.Contour.Cycle.windingNumber_eq_zero_of_unbounded_component` proves vanishing on every
  unbounded component of the complement.

## References

* N. Hungerbühler and M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Section 2.
* L. Ahlfors, *Complex Analysis*, Chapter 4.
-/

public section

noncomputable section

open Bornology Complex MeasureTheory Set

open scoped Topology

namespace TauCeti.Contour.Cycle

/-- The winding number of a cycle is the coefficient-weighted sum of the winding numbers of the
curves in its canonical support. -/
theorem windingNumber_eq_sum_support (C : Cycle) (z : ℂ) :
    windingNumber z C =
      ∑ γ ∈ FreeAddCommGroup.support C,
        (FreeAddCommGroup.coeff γ C : ℂ) * TauCeti.Contour.windingNumber γ γ.a γ.b z := by
  conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of C]
  simp only [map_sum, map_zsmul, windingNumber_of, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]

/-- **A per-generator splitting resums to the cycle-level one.** Summing, over the generators of a
cycle and weighted by their coefficients, an integral of `g` plus `c` times a `w`-weighted sum of
that generator's winding numbers gives the cycle integral of `g` plus `c` times the `w`-weighted
sum of the *cycle's* winding numbers.

The scalar `c`, the integrand `g` and the weight `w` are all arbitrary; residue applications take
`c = 2πi`. At `S = ∅` both sides collapse to `integral g C`, and at `c = 0` to the same. -/
theorem sum_support_smul_eq_integral_add_windingNumber_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (g w : ℂ → E) (S : Finset ℂ) (C : Cycle) :
    ∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C •
        ((∫ t in γ.a..γ.b, deriv (⇑γ) t • g (γ t))
          + c • ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s • w s)
      = integral g C
        + c • ∑ s ∈ S, windingNumber s C • w s := by
  have hswap : ∀ γ : AbsolutelyContinuousClosedCurve,
      (FreeAddCommGroup.coeff γ C : ℂ) •
          (c • ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s • w s)
        = ∑ s ∈ S, c • ((FreeAddCommGroup.coeff γ C : ℂ) •
            (TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s • w s)) := fun γ ↦ by
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _
  calc
    ∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C •
          ((∫ t in γ.a..γ.b, deriv (⇑γ) t • g (γ t))
            + c • ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s • w s)
        = (∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C •
              (∫ t in γ.a..γ.b, deriv (⇑γ) t • g (γ t)))
            + ∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C •
                (c • ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s • w s) := by
          simp only [smul_add]
          exact Finset.sum_add_distrib
    _ = integral g C
          + c • ∑ s ∈ S, windingNumber s C • w s := by
          rw [← integral_eq_sum_support]
          refine congrArg _ ?_
          simp only [← Int.cast_smul_eq_zsmul ℂ]
          rw [Finset.sum_congr rfl fun γ _ ↦ hswap γ, Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [windingNumber_eq_sum_support, Finset.sum_smul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_smul]

/-- **Ordinary-integral formula off the trace.** At a point `z` outside a contour cycle's trace,
the generalized winding number is the normalized ordinary cycle integral of the Cauchy kernel
`w ↦ (w - z)⁻¹`. No principal value remains: every generator in the canonical support avoids
`z`. -/
theorem windingNumber_eq_integral_of_not_mem_trace (C : Cycle) {z : ℂ} (hz : z ∉ trace C) :
    windingNumber z C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * integral (fun w ↦ (w - z)⁻¹) C := by
  conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of C]
  conv_rhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of C]
  simp only [map_sum, map_zsmul, windingNumber_of, integral_of,
    ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hoff := avoids_of_mem_support hz hγ
  have hint := intervalIntegrable_inv_sub_mul_deriv γ.continuousOn hoff γ.intervalIntegrable_deriv
  have hwind := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    γ.continuousOn hoff hint
  rw [hwind]
  have hinter :
      (∫ t in γ.a..γ.b, deriv γ t * (γ t - z)⁻¹) =
        ∫ t in γ.a..γ.b, (γ t - z)⁻¹ * deriv γ t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_comm _ _
  rw [hinter]
  ring

/-- **Integer-valuedness off the trace.** The winding number of a contour cycle about a point
outside its trace is an integer. Each supported generator has an integer winding number there, and
the cycle value is their coefficient-weighted sum. -/
theorem exists_int_windingNumber_of_not_mem_trace (C : Cycle) {z : ℂ} (hz : z ∉ trace C) :
    ∃ n : ℤ, windingNumber z C = n := by
  classical
  have hgen : ∀ γ ∈ FreeAddCommGroup.support C,
      ∃ n : ℤ, TauCeti.Contour.windingNumber γ γ.a γ.b z = n := by
    intro γ hγ
    exact γ.absolutelyContinuousOnInterval.exists_int_windingNumber γ.source_eq_target
      fun ⟨t, ht, htz⟩ ↦ avoids_of_mem_support hz hγ t ht htz
  let n : AbsolutelyContinuousClosedCurve → ℤ := fun γ ↦
    if hγ : γ ∈ FreeAddCommGroup.support C then Classical.choose (hgen γ hγ) else 0
  have hn : ∀ γ ∈ FreeAddCommGroup.support C,
      TauCeti.Contour.windingNumber γ γ.a γ.b z = n γ := by
    intro γ hγ
    simpa only [n, dite_eq_left hγ] using Classical.choose_spec (hgen γ hγ)
  refine ⟨∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C * n γ, ?_⟩
  rw [windingNumber_eq_sum_support]
  push_cast
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [hn γ hγ]

/-- **Local constancy off the trace.** The winding number of a contour cycle, viewed as a function
on the complement of its trace, is locally constant. This is the finite-sum extension of local
constancy for the closed generator curves. -/
theorem isLocallyConstant_windingNumber (C : Cycle) :
    IsLocallyConstant (fun z : {z : ℂ // z ∉ trace C} ↦ windingNumber z C) := by
  classical
  have hterm : ∀ γ ∈ FreeAddCommGroup.support C,
      IsLocallyConstant (fun z : {z : ℂ // z ∉ trace C} ↦
        (FreeAddCommGroup.coeff γ C : ℂ) *
          TauCeti.Contour.windingNumber γ γ.a γ.b z) := by
    intro γ hγ
    let inclusion : {z : ℂ // z ∉ trace C} → {z : ℂ // z ∉ γ '' uIcc γ.a γ.b} :=
      fun z ↦ ⟨z, fun hz ↦ z.property (mem_trace_iff.mpr ⟨γ, hγ, hz⟩)⟩
    have hinclusion : Continuous inclusion := by fun_prop
    have hlocal :=
      γ.absolutelyContinuousOnInterval.isLocallyConstant_windingNumber γ.source_eq_target
    exact (IsLocallyConstant.const (FreeAddCommGroup.coeff γ C : ℂ)).mul
      (hlocal.comp_continuous hinclusion)
  have hsum_aux : ∀ (s : Finset AbsolutelyContinuousClosedCurve),
      s ⊆ FreeAddCommGroup.support C →
        IsLocallyConstant (fun z : {z : ℂ // z ∉ trace C} ↦
          ∑ γ ∈ s, (FreeAddCommGroup.coeff γ C : ℂ) *
            TauCeti.Contour.windingNumber γ γ.a γ.b z) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact IsLocallyConstant.const 0
    | @insert γ s hγs ih =>
        have hγC : γ ∈ FreeAddCommGroup.support C := hs (Finset.mem_insert_self γ s)
        have hsC : s ⊆ FreeAddCommGroup.support C := fun _ h ↦ hs (Finset.mem_insert_of_mem h)
        simpa only [Finset.sum_insert hγs] using
          (hterm γ hγC).comp₂ (ih hsC) (fun x y : ℂ ↦ x + y)
  have hsum := hsum_aux (FreeAddCommGroup.support C) Subset.rfl
  have heq : (fun z : {z : ℂ // z ∉ trace C} ↦ windingNumber z C) =
      fun z : {z : ℂ // z ∉ trace C} ↦ ∑ γ ∈ FreeAddCommGroup.support C,
        (FreeAddCommGroup.coeff γ C : ℂ) *
          TauCeti.Contour.windingNumber γ γ.a γ.b z := by
    funext z
    exact windingNumber_eq_sum_support C z
  rw [heq]
  exact hsum

/-- The open set of points off the trace of a cycle `C` around which `C` has winding number `1`. -/
def windingOneOpen (C : Cycle) : TopologicalSpace.Opens ℂ where
  carrier := Subtype.val '' {z : {z : ℂ // z ∉ trace C} | windingNumber z C = 1}
  is_open' := (isCompact_trace C).isClosed.isOpen_compl.isOpenMap_subtypeVal _
    ((isLocallyConstant_windingNumber C).isOpen_fiber 1)

/-- Membership in `windingOneOpen C` means avoiding `trace C` with winding number `1`. -/
@[simp]
theorem mem_windingOneOpen {C : Cycle} {z : ℂ} :
    z ∈ windingOneOpen C ↔ z ∉ trace C ∧ windingNumber z C = 1 := by
  constructor
  · rintro ⟨⟨z, hz⟩, hw, rfl⟩
    exact ⟨hz, hw⟩
  · rintro ⟨hz, hw⟩
    exact ⟨⟨z, hz⟩, hw, rfl⟩

/-- The winding number of a contour cycle is constant on each connected component of the
complement of its trace. -/
theorem windingNumber_eq_of_mem_connectedComponentIn {C : Cycle} {z₀ z₁ : ℂ}
    (hz₁ : z₁ ∈ connectedComponentIn (trace C)ᶜ z₀) :
    windingNumber z₁ C = windingNumber z₀ C := by
  have hz₀ : z₀ ∈ (trace C)ᶜ := by
    by_contra hz₀
    rw [connectedComponentIn_eq_empty hz₀] at hz₁
    exact hz₁
  rw [connectedComponentIn_eq_image hz₀] at hz₁
  obtain ⟨z₁, hz₁, rfl⟩ := hz₁
  exact (isLocallyConstant_windingNumber C).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hz₁ mem_connectedComponent

/-- The winding number of a contour cycle eventually vanishes along the cocompact filter. The
same eventual set also lies outside the cycle's trace. -/
theorem windingNumber_eventually_zero_cocompact (C : Cycle) :
    ∀ᶠ z in Filter.cocompact ℂ, z ∉ trace C ∧ windingNumber z C = 0 := by
  classical
  have hgen : ∀ γ ∈ FreeAddCommGroup.support C,
      ∀ᶠ z in Filter.cocompact ℂ,
        z ∉ γ '' uIcc γ.a γ.b ∧ TauCeti.Contour.windingNumber γ γ.a γ.b z = 0 := fun γ _ ↦
    γ.absolutelyContinuousOnInterval.windingNumber_eventually_zero_cocompact γ.source_eq_target
  filter_upwards [(Filter.eventually_all_finset (FreeAddCommGroup.support C)).mpr hgen]
    with z hz
  constructor
  · rw [mem_trace_iff]
    rintro ⟨γ, hγ, hzγ⟩
    exact (hz γ hγ).1 hzγ
  · rw [windingNumber_eq_sum_support]
    exact Finset.sum_eq_zero fun γ hγ ↦ by rw [(hz γ hγ).2, mul_zero]

/-- **Vanishing on an unbounded component.** If the connected component of a point in the
complement of a contour cycle's trace is unbounded, then the cycle has winding number zero about
that point. -/
theorem windingNumber_eq_zero_of_unbounded_component {C : Cycle} {z : ℂ}
    (hcomp : ¬IsBounded (connectedComponentIn (trace C)ᶜ z)) : windingNumber z C = 0 := by
  obtain ⟨K, hK_compact, hK_good⟩ :=
    Filter.mem_cocompact.mp (windingNumber_eventually_zero_cocompact C)
  have hnot_subset : ¬connectedComponentIn (trace C)ᶜ z ⊆ K :=
    fun hsubset ↦ hcomp (hK_compact.isBounded.subset hsubset)
  obtain ⟨z', hz'_comp, hz'_notK⟩ := Set.not_subset.mp hnot_subset
  have hz'_zero : windingNumber z' C = 0 := (hK_good hz'_notK).2
  exact (windingNumber_eq_of_mem_connectedComponentIn hz'_comp).symm.trans hz'_zero

/-- The real cycle index off its trace, and zero on the trace. -/
def windingWeight (C : Contour.Cycle) : ℂ → ℝ :=
  (trace C)ᶜ.indicator (fun z ↦ (windingNumber z C).re)

/-- The canonical cycle weight vanishes on the trace. -/
@[simp]
theorem windingWeight_eq_zero_of_mem (C : Contour.Cycle) {z : ℂ} (hz : z ∈ trace C) :
    C.windingWeight z = 0 :=
  indicator_of_notMem (not_not.mpr hz) _

/-- Off the trace, the weight is the real part of the existing cycle index. -/
@[simp]
theorem windingWeight_eq_of_notMem (C : Contour.Cycle) {z : ℂ} (hz : z ∉ trace C) :
    C.windingWeight z = (windingNumber z C).re :=
  indicator_of_mem hz _

/-- Almost everywhere, the trace-zero winding weight of `C - D` equals
`C.windingWeight - D.windingWeight`. -/
theorem windingWeight_sub_ae (C D : Cycle) :
    (C - D).windingWeight =ᵐ[volume] C.windingWeight - D.windingWeight := by
  have hae (E : Cycle) : ∀ᵐ z ∂volume, z ∉ trace E :=
    compl_mem_ae_iff.mpr (E.addHaar_trace_eq_zero volume)
  filter_upwards [hae C, hae D] with z hzC hzD
  have hzCD : z ∉ trace (C - D) := fun h ↦ (trace_sub_subset C D h).elim hzC hzD
  rw [windingWeight_eq_of_notMem _ hzCD, Pi.sub_apply,
    windingWeight_eq_of_notMem _ hzC, windingWeight_eq_of_notMem _ hzD, map_sub, Complex.sub_re]

/-- The actual real cycle index, set to zero on its trace, has compact support. -/
theorem hasCompactSupport_windingWeight (C : Contour.Cycle) :
    HasCompactSupport C.windingWeight := by
  obtain ⟨K, hK, hz⟩ := Filter.mem_cocompact.mp
    (Contour.Cycle.windingNumber_eventually_zero_cocompact C)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro z hnonzero
  by_contra hzK
  have he : C.windingWeight z = 0 := by
    rw [C.windingWeight_eq_of_notMem (hz hzK).1, (hz hzK).2, Complex.zero_re]
  exact Function.mem_support.mp hnonzero he

/-- Off the trace, the winding number of a contour cycle is eventually constant near every
point. -/
theorem windingNumber_eventuallyEq (C : Cycle) {z : ℂ} (hz : z ∉ trace C) :
    (fun w ↦ windingNumber w C) =ᶠ[𝓝 z] fun _ ↦ windingNumber z C := by
  rw [← nhdsWithin_eq_nhds.mpr (C.isCompact_trace.isClosed.isOpen_compl.mem_nhds hz)]
  exact (eventually_nhds_subtype_iff (trace C)ᶜ ⟨z, hz⟩
    (fun w ↦ windingNumber w C = windingNumber z C)).mp
    (C.isLocallyConstant_windingNumber.eventually_eq ⟨z, hz⟩)

/-- The actual trace-zero cycle weight agrees with its restriction to a domain in which
the cycle is null-homologous. -/
theorem indicator_windingWeight_eq_self (C : Contour.Cycle) {U : Set ℂ}
    (hindex : Contour.Cycle.IsNullHomologous C U) :
    U.indicator C.windingWeight = C.windingWeight := by
  ext z
  by_cases hz : z ∈ U
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    by_cases ht : z ∈ trace C
    · rw [C.windingWeight_eq_zero_of_mem ht]
    · rw [C.windingWeight_eq_of_notMem ht,
        Contour.Cycle.isNullHomologous_iff.mp hindex z hz, Complex.zero_re]

/-- If `C` lies in `U` and is null-homologous in `U`, then `tsupport C.windingWeight ⊆ U`.
Compactness of `tsupport C.windingWeight` is given separately by
`hasCompactSupport_windingWeight`. -/
theorem tsupport_windingWeight_subset (C : Cycle) {U : Set ℂ} (htrace : C.IsIn U)
    (hnull : C.IsNullHomologous U) : tsupport C.windingWeight ⊆ U := fun z hz ↦ by
  by_contra hzU
  have htr : z ∉ C.trace := fun h ↦ hzU (C.isIn_iff.mp htrace h)
  have hev : C.windingWeight =ᶠ[𝓝 z] 0 := by
    filter_upwards [C.windingNumber_eventuallyEq htr,
      C.isCompact_trace.isClosed.isOpen_compl.mem_nhds htr] with w hweq hwtr
    rw [C.windingWeight_eq_of_notMem hwtr, hweq, C.isNullHomologous_iff.mp hnull z hzU,
      Complex.zero_re, Pi.zero_apply]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz

end TauCeti.Contour.Cycle

end
