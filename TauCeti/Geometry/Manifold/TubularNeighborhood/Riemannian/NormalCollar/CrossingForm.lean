/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Sides
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The crossing form of a compact hypersurface collar

The differential of a smooth cutoff in the normal coordinate extends by zero to the ambient
manifold. Its support lies in the image of the band where the cutoff transitions. This is the
collar construction of the form dual to a hypersurface in Bott and Tu.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Chapter I, §5.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.NormalCollar

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N] [T2Space N]
  {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞} {ε a b : ℝ}

omit [IsManifold J 2 N] [T2Space N] in
private theorem mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const {g : N → ℝ} {y : N}
    {r : ℝ} (h : g =ᶠ[𝓝 y] fun _ ↦ r) :
    mextDeriv (RoughForm.ofFunction J g) y = 0 := by
  have heq : g =ᶠ[𝓝 y] fun z ↦ (0 : N → ℝ) z + r := by simpa using h
  rw [mextDeriv_ofFunction_eq_of_eventuallyEq_add_const heq, mextDeriv_ofFunction_zero]
  rfl

omit [T2Space N] in
private theorem smoothAt_of_smoothPrimitive {α : RoughForm J N ℝ 1} {g : N → ℝ} {U : Set N}
    (hprim : IsPrimitiveOn α g U) (hg : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ g U) {y : N} (hy : y ∈ U) :
    ContMDiffAt J (J.prod 𝓘(ℝ, V [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (V [⋀^Fin 1]→L[ℝ] ℝ) z (α z)) y := by
  have hU := hprim.isOpen
  have h0 : ContMDiffOn J (J.prod 𝓘(ℝ, V [⋀^Fin 0]→L[ℝ] ℝ)) (∞ + 1)
      (fun z ↦ TotalSpace.mk' (V [⋀^Fin 0]→L[ℝ] ℝ) z (RoughForm.ofFunction J g z)) U := by
    intro z hz
    have hzC := (hg z hz).contMDiffAt (hU.mem_nhds hz)
    exact (contMDiffAt_ofFunction_iff.2 (by simpa using hzC)).contMDiffWithinAt
  have hd := contMDiffOn_mextDerivWithin (n := ∞) _ h0 hU.uniqueMDiffOn
    (by rw [hU.interior_eq]; exact subset_closure)
  refine ((hd y hy).contMDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hy] with z hz
  rw [mextDerivWithin_of_isOpen hU hz, hprim.mextDeriv_eq z hz]

omit [T2Space N] [IsManifold J 2 N] [CompactSpace M] in
private theorem mextDeriv_cutoff_eq_zero_off_band {χ : ℝ → ℝ}
    (hχa : ∀ t < a, χ t = 0) (hχb : ∀ t > b, χ t = 1) {y : N}
    (ht : y ∈ c.target) (hy : y ∉ c '' (univ ×ˢ Icc a b)) :
    mextDeriv (RoughForm.ofFunction J (χ ∘ coordinate c.toOpenPartialHomeomorph)) y = 0 := by
  let t := coordinate c.toOpenPartialHomeomorph
  have hcoord : ContinuousAt t y :=
    (contMDiffOn_coordinate (c := c) y ht).continuousWithinAt.continuousAt
      (c.open_target.mem_nhds ht)
  have hy' : t y ∉ Icc a b := by
    intro h
    have himg : (c.symm y).2 ∈ Icc a b := by
      simpa only [t, coordinate_def, c.coe_toOpenPartialHomeomorph_symm] using h
    exact hy ⟨c.symm y, ⟨mem_univ _, himg⟩, c.right_inv ht⟩
  rw [mem_Icc, not_and_or, not_le, not_le] at hy'
  rcases hy' with h | h
  · exact mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const
      ((hcoord.eventually_lt continuousAt_const h).mono fun z hz ↦ hχa (t z) hz)
  · exact mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const
      ((continuousAt_const.eventually_lt hcoord h).mono fun z hz ↦ hχb (t z) hz)

/-- Extending the differential of a normal cutoff by zero gives a smooth closed crossing form
supported in the closed collar band of the transition. On the collar, the cutoff in the normal
coordinate is a primitive. -/
theorem exists_crossingForm (hc : c.source = univ ×ˢ Ioo (-ε) ε)
    (ha : -ε < a) (hb : b < ε) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχa : ∀ t < a, χ t = 0) (hχb : ∀ t > b, χ t = 1) :
    ∃ α : RoughForm J N ℝ 1, IsSmoothForm J ∞ α ∧ mextDeriv α = 0 ∧
      tsupport (show N → V [⋀^Fin 1]→L[ℝ] ℝ from α) ⊆ c '' (univ ×ˢ Icc a b) ∧
      IsPrimitiveOn α (χ ∘ coordinate c.toOpenPartialHomeomorph) c.target := by
  let g := χ ∘ coordinate c.toOpenPartialHomeomorph
  let α := (mextDeriv (RoughForm.ofFunction J g)).indicator c.target
  let C := c '' (univ ×ˢ Icc a b)
  have hCsource : univ ×ˢ Icc a b ⊆ c.source := by
    rw [hc]
    exact prod_mono_right (Icc_subset_Ioo ha hb)
  have hC : IsClosed C :=
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (c.contMDiffOn.continuousOn.mono hCsource)).isClosed
  have hCt : C ⊆ c.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact c.map_source (hCsource hp)
  have hg : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ g c.target :=
    hχ.contMDiff.comp_contMDiffOn contMDiffOn_coordinate
  have hprim : IsPrimitiveOn α g c.target :=
    ⟨c.open_target, hg.mdifferentiableOn (by simp), fun _ hy ↦
      (RoughForm.indicator_apply_of_mem _ hy).symm⟩
  have hz (y : N) (hy : y ∉ C) : α y = 0 := by
    by_cases ht : y ∈ c.target
    · rw [← hprim.mextDeriv_eq y ht]
      exact mextDeriv_cutoff_eq_zero_off_band hχa hχb ht hy
    · exact RoughForm.indicator_apply_of_notMem _ ht
  have hα : IsSmoothForm J ∞ α := by
    rw [isSmoothForm_def]
    intro y
    by_cases hy : y ∈ c.target
    · exact smoothAt_of_smoothPrimitive hprim hg hy
    · refine ((IsSmoothForm.zero (I := J) (M := N) (F := ℝ) (k := 1) ∞).contMDiff y)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds (fun hz' ↦ hy (hCt hz'))] with z hz'
      rw [hz z hz']
      rfl
  refine ⟨α, hα, ?_, closure_minimal (fun y hy ↦ ?_) hC, hprim⟩
  · refine mextDeriv_eq_zero_of_forall_exists_isPrimitiveOn fun y ↦ ?_
    by_cases hy : y ∈ c.target
    · exact ⟨g, c.target, hy, hprim, hg.of_le (by simp)⟩
    · refine ⟨0, Cᶜ, fun hz' ↦ hy (hCt hz'), ⟨hC.isOpen_compl, mdifferentiableOn_const,
        fun z hz' ↦ ?_⟩, contMDiffOn_const⟩
      rw [mextDeriv_ofFunction_zero, hz z hz']
      rfl
  · by_contra hy'
    exact hy (hz y hy')

end TauCeti.NormalCollar
