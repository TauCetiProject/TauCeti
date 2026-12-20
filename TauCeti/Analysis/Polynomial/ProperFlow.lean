/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates

/-!
# Bounded returns of unipotent trajectories

A nonconstant polynomial path leaves every bounded set in both time directions.
Thus a return to a bounded set at arbitrarily large times forces the trajectory
to be constant. Nonconstant polynomial paths are proper. In a Hausdorff
topological group with a faithful continuous representation, each nontrivial
continuous unipotent one-parameter subgroup is a closed embedding and has
closed conjugation orbits.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemmas 3.1 and 3.3
  and Proposition 3.2, pp. 356–358.
-/

public section

open Filter Polynomial Set Topology TauCeti.Polynomial

variable {ι : Type*} [Fintype ι]

namespace TauCeti.Polynomial

variable [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G}

variable (hρ : Continuous ρ) (hc : Continuous u)
  (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hρ hc hm hn

/-- Arbitrarily late bounded returns of a linear orbit imply that the vector
is fixed by the entire flow. -/
theorem fixed_of_frequently_bounded_unipotent {v : ι → ℝ} {R : ℝ}
    (hb : ∃ᶠ t in atTop, ‖(ρ (u t) : Matrix ι ι ℝ).mulVec v‖ ≤ R) (s : ℝ) :
    (ρ (u s) : Matrix ι ι ℝ).mulVec v = v := by
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  simp only [TauCeti.matrixCoordinates_def] at hp
  have he :=
    (hp.mulVec (M := fun t ↦ (ρ (u t)).val) v).eq_of_frequently_bounded hb s 0
  simpa [flow_zero hm] using he

/-- A one-parameter unipotent group has closed linear orbits. -/
theorem isClosed_range_unipotent_mulVec (v : ι → ℝ) :
    IsClosed (range (fun t ↦ (ρ (u t) : Matrix ι ι ℝ).mulVec v)) := by
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  simp only [TauCeti.matrixCoordinates_def] at hp
  exact (hp.mulVec (M := fun t ↦ (ρ (u t)).val) v).isClosedMap.isClosed_range

/-- A matrix whose conjugates return to a bounded set at arbitrarily large
times commutes with the flow. The norm is the maximum of the absolute entries. -/
theorem commute_of_frequently_bounded_conj_matrix {B : Matrix ι ι ℝ} {R : ℝ}
    (hb : ∃ᶠ t in atTop,
      ‖Function.uncurry ((ρ (u t) : Matrix ι ι ℝ) * B * (ρ (u (-t)) : Matrix ι ι ℝ))‖ ≤ R)
    (s : ℝ) : Commute (ρ (u s) : Matrix ι ι ℝ) B := by
  have hp := isPolynomialPath_uncurry_conj_of_unipotent_flow (hρ.comp hc) hm hn B
  have he := hp.eq_of_frequently_bounded hb s 0
  have hh : (ρ (u s) : Matrix ι ι ℝ) * B * (ρ (u (-s)) : Matrix ι ι ℝ) = B := by
    ext i j
    simpa [flow_zero hm, Function.uncurry] using congrFun he (i, j)
  have hi : (ρ (u (-s)) : Matrix ι ι ℝ) * (ρ (u s) : Matrix ι ι ℝ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, flow_neg hm, inv_mul_cancel,
      map_one, Matrix.GeneralLinearGroup.coe_one]
  calc
    _ = (ρ (u s) : Matrix ι ι ℝ) * B *
        ((ρ (u (-s)) : Matrix ι ι ℝ) * (ρ (u s) : Matrix ι ι ℝ)) := by rw [hi, mul_one]
    _ = _ := by rw [← mul_assoc, hh]

variable (hi : Function.Injective ρ)
include hi

/-- If conjugates of a group element return to a fixed compact set at
arbitrarily large times then the element centralizes the whole flow. -/
theorem commute_of_frequently_mem_compact_conj {g : G} {K : Set G} (hK : IsCompact K)
    (hb : ∃ᶠ t in atTop, u t * g * (u t)⁻¹ ∈ K) (s : ℝ) : Commute (u s) g := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_matrixCoordinates hρ).norm.continuousOn
  have hp := isPolynomialPath_matrixCoordinates_conj_of_unipotent_flow (hρ.comp hc) hm hn g
  have he := hp.eq_of_frequently_bounded (R := R)
    (hb.mono fun t ht ↦ hR (mem_image_of_mem _ ht)) s 0
  have hh := matrixCoordinates_injective hi he
  rw [flow_zero hm, one_mul, inv_one, mul_one] at hh
  exact mul_inv_eq_iff_eq_mul.mp hh

/-- Nontrivial unipotent flows have no nonzero periods in the ambient group. -/
theorem injective_of_unipotent (hne : ∃ t, u t ≠ 1) : Function.Injective u := by
  obtain ⟨t, ht⟩ := hne
  intro a b he
  by_contra hne
  have hp : Function.Periodic u (a - b) := by
    intro s
    rw [hm]
    have h : u (a - b) = 1 := by
      apply mul_right_cancel (b := u b)
      rw [← hm, sub_add_cancel, one_mul, he]
    rw [h, mul_one]
  have hq := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  apply ht
  rw [← flow_zero hm]
  apply matrixCoordinates_injective hi
  exact hq.eq_of_periodic (sub_ne_zero.mpr hne)
    (fun s ↦ congrArg (matrixCoordinates ρ) (hp s)) t 0

/-- Conjugation by a one-parameter unipotent group has closed orbits
in the ambient group. -/
theorem isClosed_range_unipotent_conj [T2Space G] [IsTopologicalGroup G] (g : G) :
    IsClosed (range (fun t ↦ u t * g * (u t)⁻¹)) := by
  apply IsClosedMap.isClosed_range
  apply IsPolynomialPath.isClosedMap_of_injective
    (d := 2 * (Fintype.card ι - 1)) _ (by fun_prop) (continuous_matrixCoordinates hρ)
    (matrixCoordinates_injective hi)
  simpa only [Function.comp_def] using
    isPolynomialPath_matrixCoordinates_conj_of_unipotent_flow (hρ.comp hc) hm hn g

/-- In a Hausdorff group with a faithful continuous representation, a
nontrivial continuous unipotent one-parameter subgroup is a closed embedding. -/
theorem isClosedEmbedding_of_unipotent [T2Space G] (hne : ∃ t, u t ≠ 1) :
    IsClosedEmbedding u := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap hc
    (injective_of_unipotent hρ hc hm hn hi hne)
  obtain ⟨s, hs⟩ := hne
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  apply IsProperMap.isClosedMap
  apply IsPolynomialPath.isProperMap_of_ne (u := u)
    (F := matrixCoordinates ρ) (s := s) (t := 0) hp hc
    (continuous_matrixCoordinates hρ)
  rw [flow_zero hm]
  exact (matrixCoordinates_injective hi).ne hs

/-- The range is closed also when the flow is trivial. -/
theorem isClosed_range_of_unipotent [T2Space G] : IsClosed (range u) := by
  by_cases hne : ∃ t, u t ≠ 1
  · exact (isClosedEmbedding_of_unipotent hρ hc hm hn hi hne).isClosed_range
  push Not at hne
  have he : u = fun _ ↦ 1 := _root_.funext hne
  rw [he, range_const]
  exact isClosed_singleton

end TauCeti.Polynomial
