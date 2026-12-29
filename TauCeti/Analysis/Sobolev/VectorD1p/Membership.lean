/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Analysis.Sobolev.VectorD1p.Basic
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Membership in the homogeneous Sobolev space `D^{1,p}(Ω; V)`

The space `D^{1,p}(Ω; V) = {u ∈ L^q(Ω; V) : ∇u ∈ Lᵖ(Ω)}` is `TauCeti.VectorD1p`, a Banach space
whose elements are classes of functions. This file gives the corresponding predicate on functions,
`TauCeti.MemD1p q p Ω u μ`. Under the hypotheses of `TauCeti.exists_valueL_ae_eq_iff_memD1p`
(`E` finite-dimensional, `V` complete, `μ` finite on compact sets, `1 ≤ q` and `1 ≤ p`) a function
satisfies it exactly when it represents an element of the space. For `q` the Sobolev conjugate of
`p` and `Ω = ⊤` it says that `u ∈ \dot W^{1,p}(E; V)`.

The predicate needs no hypotheses on the exponents, and it lets statements about a given function,
such as a connection one-form, avoid equivalence classes.

## Main declarations

* `TauCeti.MemD1p`: the predicate, with `TauCeti.memD1p_iff` and `TauCeti.memD1p_top_iff`.
* `TauCeti.exists_valueL_ae_eq_iff_memD1p`: agreement with `TauCeti.VectorD1p`.
* `TauCeti.MemD1p.memW1pLoc`: for `p ≤ q`, members are of class `W^{1,p}_loc`.
* `ContDiff.memD1p`: compactly supported `C¹` functions are members.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `MemD1p q p Ω u μ` says that `u ∈ L^q(Ω; V)` has a weak derivative on `Ω` that lies in
`Lᵖ(Ω)`. Under the hypotheses of `TauCeti.exists_valueL_ae_eq_iff_memD1p` (`E`
finite-dimensional, `V` complete, `μ` finite on compact sets, `1 ≤ q` and `1 ≤ p`) this says that
`u` represents an element of `TauCeti.VectorD1p μ Ω V q p`. -/
def MemD1p (q p : ℝ≥0∞) (Ω : Opens E) (u : E → V) (μ : Measure E := by volume_tac) : Prop :=
  MemLp u q (μ.restrict Ω) ∧
    ∃ D : E → E →L[ℝ] V, HasWeakFDerivOn μ Ω u D ∧ MemLp D p (μ.restrict Ω)

variable {μ : Measure E} {Ω Ω' : Opens E} {q p : ℝ≥0∞} {u v : E → V}

/-- The constructor-and-eliminator form of `TauCeti.MemD1p`. -/
theorem memD1p_iff : MemD1p q p Ω u μ ↔ MemLp u q (μ.restrict Ω) ∧
    ∃ D : E → E →L[ℝ] V, HasWeakFDerivOn μ Ω u D ∧ MemLp D p (μ.restrict Ω) :=
  Iff.rfl

/-- On the whole space the norms are those of the measure `μ` itself. -/
theorem memD1p_top_iff : MemD1p q p ⊤ u μ ↔ MemLp u q μ ∧
    ∃ D : E → E →L[ℝ] V, HasWeakFDerivOn μ ⊤ u D ∧ MemLp D p μ := by
  rw [memD1p_iff, Measure.restrict_coe_opens_top]

@[simp]
theorem memD1p_zero [CompleteSpace V] : MemD1p q p Ω (0 : E → V) μ :=
  ⟨MemLp.zero, 0, hasWeakFDerivOn_zero, MemLp.zero (ε := E →L[ℝ] V)⟩

namespace MemD1p

theorem memLp (hu : MemD1p q p Ω u μ) : MemLp u q (μ.restrict Ω) := hu.1

theorem exists_hasWeakFDerivOn (hu : MemD1p q p Ω u μ) :
    ∃ D : E → E →L[ℝ] V, HasWeakFDerivOn μ Ω u D ∧ MemLp D p (μ.restrict Ω) := hu.2

/-- Every weak derivative of a member lies in `Lᵖ(Ω)`. -/
theorem memLp_of_hasWeakFDerivOn [FiniteDimensional ℝ E] [BorelSpace E]
    (hu : MemD1p q p Ω u μ) {D : E → E →L[ℝ] V} (hD : HasWeakFDerivOn μ Ω u D) :
    MemLp D p (μ.restrict Ω) := by
  obtain ⟨-, D', hD', hD'p⟩ := hu
  exact hD'p.ae_eq (hD'.ae_eq hD)

/-- Membership depends only on the class of `u` almost everywhere on `Ω`. -/
theorem congr_ae (hu : MemD1p q p Ω u μ) (h : u =ᵐ[μ.restrict Ω] v) : MemD1p q p Ω v μ := by
  obtain ⟨hq, D, hD, hDp⟩ := hu
  exact ⟨hq.ae_eq h, D, hD.congr_ae h, hDp⟩

/-- Members restrict to smaller open sets. -/
theorem mono (hu : MemD1p q p Ω u μ) (hΩ : Ω' ≤ Ω) : MemD1p q p Ω' u μ := by
  obtain ⟨hq, D, hD, hDp⟩ := hu
  exact ⟨hq.mono_measure (Measure.restrict_mono hΩ le_rfl), D, hD.mono hΩ,
    hDp.mono_measure (Measure.restrict_mono hΩ le_rfl)⟩

theorem neg (hu : MemD1p q p Ω u μ) : MemD1p q p Ω (-u) μ := by
  obtain ⟨hq, D, hD, hDp⟩ := hu
  exact ⟨hq.neg, -D, hD.neg, hDp.neg⟩

theorem const_smul (hu : MemD1p q p Ω u μ) (c : ℝ) : MemD1p q p Ω (c • u) μ := by
  obtain ⟨hq, D, hD, hDp⟩ := hu
  exact ⟨hq.const_smul c, c • D, hD.const_smul c, hDp.const_smul c⟩

theorem add [OpensMeasurableSpace E] (hu : MemD1p q p Ω u μ) (hv : MemD1p q p Ω v μ) :
    MemD1p q p Ω (u + v) μ := by
  obtain ⟨hq, D, hD, hDp⟩ := hu
  obtain ⟨hq', D', hD', hDp'⟩ := hv
  exact ⟨hq.add hq', D + D', hD.add hD', hDp.add hDp'⟩

theorem sub [OpensMeasurableSpace E] (hu : MemD1p q p Ω u μ) (hv : MemD1p q p Ω v μ) :
    MemD1p q p Ω (u - v) μ := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Postcomposition with a continuous linear map preserves membership. -/
theorem clm_comp [OpensMeasurableSpace E] [CompleteSpace W] (hu : MemD1p q p Ω u μ)
    (L : V →L[ℝ] W) : MemD1p q p Ω (fun x ↦ L (u x)) μ := by
  obtain ⟨hq, D, hD, hDp⟩ := hu
  exact ⟨L.comp_memLp' hq, fun x ↦ L.comp (D x), hD.clm_comp L,
    (ContinuousLinearMap.compL ℝ E V W L).comp_memLp' hDp⟩

/-- For `p ≤ q`, the members are of class `W^{1,p}_loc(Ω)`. -/
theorem memW1pLoc [IsFiniteMeasureOnCompacts μ] (hu : MemD1p q p Ω u μ) (hpq : p ≤ q) :
    MemW1pLoc p Ω u μ := by
  obtain ⟨hq, D, hD, hDp⟩ := hu
  exact memW1pLoc_iff.2 ⟨hq.memLpLoc.mono_exponent hpq, D, hD, hDp.memLpLoc⟩

end MemD1p

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace V]

/-- **Compactly supported `C¹` functions** belong to `D^{1,p}(Ω; V)`, for all exponents. -/
theorem _root_.ContDiff.memD1p [μ.IsAddHaarMeasure] (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : MemD1p q p Ω u μ :=
  ⟨(hu.continuous.memLp_of_hasCompactSupport hc).restrict _, fderiv ℝ u,
    hu.contDiffOn.hasWeakFDerivOn_fderiv,
    ((hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hc.fderiv (𝕜 := ℝ))).restrict _⟩

/-- **The predicate and the space.** A function satisfies `TauCeti.MemD1p` exactly when it
represents an element of `TauCeti.VectorD1p`. -/
theorem exists_valueL_ae_eq_iff_memD1p [IsFiniteMeasureOnCompacts μ] [Fact (1 ≤ q)]
    [Fact (1 ≤ p)] :
    (∃ w : VectorD1p μ Ω V q p, VectorD1p.valueL μ Ω V q p w =ᵐ[μ.restrict Ω] u) ↔
      MemD1p q p Ω u μ := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨D, hDp, hD⟩ := VectorD1p.mem_range_valueL_iff.1 ⟨w, rfl⟩
    exact ⟨(Lp.memLp _).ae_eq hw, D, hD.congr_ae hw, hDp⟩
  · rintro ⟨hq, D, hD, hDp⟩
    obtain ⟨w, hw⟩ := VectorD1p.mem_range_valueL_iff.2 ⟨D, hDp, hD.congr_ae hq.coeFn_toLp.symm⟩
    exact ⟨w, hw ▸ hq.coeFn_toLp⟩

end FiniteDimensional

end TauCeti
