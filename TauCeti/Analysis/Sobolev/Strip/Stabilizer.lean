/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Fredholm.Stabilization

/-!
# Stabilizers of bounded support over the strip

A Fredholm operator `D` with values in `Lᵖ(ℝ × [0, 1], W)` need not be onto. Adjoining a
finite-dimensional space `S` of sections that complements the range of `D` makes the stabilized
operator `(ξ, σ) ↦ D ξ + σ` onto. The linear gluing of operators over the strip
(`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`) needs
such stabilizers whose sections vanish near the ends that are glued. This file provides them for
every finite `p`.

* **Bounded support.** If every element of a finite-dimensional space of `Lᵖ` sections vanishes
  for `|s|` large, they all vanish beyond a common bound `T`
  (`TauCeti.StripSobolev.exists_forall_ae_eq_zero_of_finiteDimensional`), so beyond any `T' ≥ T`
  they vanish on either side (`TauCeti.StripSobolev.ae_subtypeL_eq_zero_of_lt`,
  `TauCeti.StripSobolev.ae_subtypeL_eq_zero_of_lt_neg`).
* **Stabilizers.** For `p ≠ ∞`, a Fredholm operator `D` from a Banach space into `Lᵖ` has a
  finite-dimensional stabilizer `S`, a topological complement of its range, whose sections all
  vanish for `|s|` beyond some `T`, and the stabilized operator has a bounded linear right inverse
  (`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero`). The sections vanishing
  for `|s|` large are dense, as they contain the smooth compactly supported ones
  (`MeasureTheory.Lp.dense_hasCompactSupport_contDiff`), so this follows from the general
  `ContinuousLinearMap.IsFredholm.exists_le_isTopCompl_rightInverse_coprod_of_dense`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator by a finite-dimensional space complementing its range) and
  Chapter 10 (linear gluing).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞}

variable (W p) in
/-- The `Lᵖ` sections vanishing almost everywhere on `|s| > T`. -/
private def vanishingLp (T : ℝ) : Submodule ℝ (Lp W p stripMeasure) where
  carrier := {η | ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0}
  zero_mem' := by
    rw [mem_ofPred_eq]
    filter_upwards [Lp.coeFn_zero W p stripMeasure] with z hz _ using hz
  add_mem' := by
    rintro η η' hη hη'
    rw [mem_ofPred_eq] at hη hη' ⊢
    filter_upwards [Lp.coeFn_add η η', hη, hη'] with z hz h h' hT
    exact hz.trans (by simp [h hT, h' hT])
  smul_mem' := by
    rintro c η hη
    rw [mem_ofPred_eq] at hη ⊢
    filter_upwards [Lp.coeFn_smul c η, hη] with z hz h hT
    exact hz.trans (by simp [h hT])

private theorem mem_vanishingLp_iff {T : ℝ} {η : Lp W p stripMeasure} :
    η ∈ vanishingLp W p T ↔ ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0 :=
  Iff.rfl

private theorem vanishingLp_mono : Monotone (vanishingLp W p) := fun _ _ h _ hη ↦ by
  rw [mem_vanishingLp_iff] at hη ⊢
  filter_upwards [hη] with z hz hT using hz (h.trans_lt hT)

/-- A finite-dimensional space of sections vanishing for `|s|` large lies in one
`vanishingLp W p T`: it is a compact element of the lattice of submodules, below the supremum of
the directed family `vanishingLp W p T`. -/
private theorem exists_le_vanishingLp {S : Submodule ℝ (Lp W p stripMeasure)}
    [FiniteDimensional ℝ S] (hS : S ≤ ⨆ T, vanishingLp W p T) : ∃ T, S ≤ vanishingLp W p T := by
  obtain ⟨_, ⟨T, rfl⟩, hT⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).1
    ((Submodule.fg_iff_compact S).1 ((Submodule.fg_iff_finiteDimensional S).2 inferInstance))
    (range (vanishingLp W p)) (range_nonempty _)
    vanishingLp_mono.directed_le.directedOn_range (by rwa [sSup_range])
  exact ⟨T, hT⟩

/-- **Bounded support of finitely many sections.** If every section of a finite-dimensional space
of `Lᵖ` sections vanishes for `|s|` large, they all vanish for `|s|` beyond a common bound `T`. -/
theorem exists_forall_ae_eq_zero_of_finiteDimensional {S : Submodule ℝ (Lp W p stripMeasure)}
    [FiniteDimensional ℝ S] (hS : ∀ η ∈ S, ∃ T : ℝ, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) :
    ∃ T : ℝ, ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0 := by
  obtain ⟨T, hT⟩ := exists_le_vanishingLp fun η hη ↦
    have ⟨T, hT⟩ := hS η hη
    Submodule.mem_iSup_of_mem T (mem_vanishingLp_iff.2 hT)
  exact ⟨T, fun η hη ↦ mem_vanishingLp_iff.1 (hT hη)⟩

variable [Fact (1 ≤ p)]

/-- Sections of `S` vanishing for `|s| > T` vanish for `s > T'` whenever `T ≤ T'`: as a stabilizer
`S.subtypeL` of the left piece of a gluing, they vanish beyond its glued end. -/
theorem ae_subtypeL_eq_zero_of_lt {S : Submodule ℝ (Lp W p stripMeasure)} {T T' : ℝ}
    (hT : ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) (hTT' : T ≤ T') (σ : S) :
    ∀ᵐ z ∂stripMeasure, T' < z.1 → S.subtypeL σ z = 0 := by
  filter_upwards [hT σ σ.property] with z hz h using
    hz (hTT'.trans_lt (h.trans_le (le_abs_self _)))

/-- Sections of `S` vanishing for `|s| > T` vanish for `s < -T'` whenever `T ≤ T'`: as a
stabilizer `S.subtypeL` of the right piece of a gluing, they vanish beyond its glued end. -/
theorem ae_subtypeL_eq_zero_of_lt_neg {S : Submodule ℝ (Lp W p stripMeasure)} {T T' : ℝ}
    (hT : ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) (hTT' : T ≤ T') (σ : S) :
    ∀ᵐ z ∂stripMeasure, z.1 < -T' → S.subtypeL σ z = 0 := by
  filter_upwards [hT σ σ.property] with z hz h using
    hz (hTT'.trans_lt (lt_neg_of_lt_neg h |>.trans_le (neg_le_abs _)))

/-- For `p ≠ ∞`, the `Lᵖ` sections vanishing for `|s|` large are dense: they contain the classes
of the smooth compactly supported maps. -/
private theorem dense_iSup_vanishingLp (hp : p ≠ ∞) :
    Dense ((⨆ T, vanishingLp W p T : Submodule ℝ _) : Set (Lp W p stripMeasure)) := by
  refine (Lp.dense_hasCompactSupport_contDiff (F := W) (μ := stripMeasure) hp).mono ?_
  rintro f ⟨g, hfg, hgc, -⟩
  obtain ⟨T, hT⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  refine Submodule.mem_iSup_of_mem T (mem_vanishingLp_iff.2 ?_)
  filter_upwards [hfg] with z hz hzT
  rw [hz]
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  have hzT' : ‖z‖ ≤ T := mem_closedBall_zero_iff.1 (hT h)
  exact (le_max_left _ _).trans hzT' |>.not_gt hzT

end TauCeti.StripSobolev

namespace ContinuousLinearMap

open TauCeti.StripSobolev

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Stabilizers of bounded support.** For `p ≠ ∞`, a Fredholm operator `D` from a Banach space
into `Lᵖ(ℝ × [0, 1], W)` has a stabilizer `S` that is a topological complement of the range of
`D`, hence finite-dimensional and isomorphic to the cokernel of `D`, whose sections all vanish for
`|s|` beyond some `T`. The stabilized operator `(ξ, σ) ↦ D ξ + σ` has a bounded linear right
inverse `Q`. -/
theorem IsFredholm.exists_isTopCompl_forall_ae_eq_zero {D : E →L[ℝ] Lp W p stripMeasure}
    (hD : D.IsFredholm) (hp : p ≠ ∞) :
    ∃ S : Submodule ℝ (Lp W p stripMeasure), S.IsTopCompl D.range ∧ FiniteDimensional ℝ S ∧
      (∃ T : ℝ, ∀ η ∈ S, ∀ᵐ z ∂stripMeasure, T < |z.1| → η z = 0) ∧
      ∃ Q : Lp W p stripMeasure →L[ℝ] E × S,
        (D.coprod S.subtypeL).comp Q = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨S, hSD, hS, _, Q, hQ⟩ :=
    hD.exists_le_isTopCompl_rightInverse_coprod_of_dense (dense_iSup_vanishingLp hp)
  obtain ⟨T, hT⟩ := exists_le_vanishingLp hSD
  exact ⟨S, hS, inferInstance, ⟨T, fun η hη ↦ mem_vanishingLp_iff.1 (hT hη)⟩, Q, hQ⟩

end ContinuousLinearMap
