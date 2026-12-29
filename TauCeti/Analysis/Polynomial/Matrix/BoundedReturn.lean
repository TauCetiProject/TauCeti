/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates

import TauCeti.Analysis.Polynomial.Tail

/-!
# Bounded returns of unipotent trajectories

For a continuous unipotent flow, arbitrarily late bounded returns of a linear
orbit imply that the vector is fixed. Compact returns of a conjugate imply
commutation in a faithful continuous representation.
See `TauCeti.Analysis.Polynomial.Tail` for
`IsPolynomialPath.eq_of_frequently_bounded`, the general result on bounded returns.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemmas 3.1 and 3.3
  and Proposition 3.2, pp. 356–358.
-/

public section

open Filter Polynomial Set Topology TauCeti.Polynomial

variable {ι : Type*} [Fintype ι]

namespace TauCeti.Polynomial

section MatrixOrbit

variable [DecidableEq ι] {G : Type*} [MulOne G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G}

variable (hc : Continuous (ρ ∘ u))
  (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hc hm hn

/-- Arbitrarily late bounded returns of a linear orbit imply that the vector
is fixed by the entire flow. -/
theorem mulVec_eq_self_of_unipotent_flow_of_frequently_bounded {v : ι → ℝ} {R : ℝ}
    (hb : ∃ᶠ t in atTop, ‖(ρ (u t) : Matrix ι ι ℝ).mulVec v‖ ≤ R) (s : ℝ) :
    (ρ (u s) : Matrix ι ι ℝ).mulVec v = v := by
  have he := (isPolynomialPath_mulVec_of_unipotent_flow hc hm hn v).eq_of_frequently_bounded hb s 0
  have h0 := ρ.map_flow_zero hm
  simpa [h0] using he

/-- A matrix whose conjugates return to a bounded set at arbitrarily large
times commutes with the flow. The norm is the maximum of the absolute entries. -/
theorem commute_of_unipotent_flow_of_frequently_bounded_conj {B : Matrix ι ι ℝ} {R : ℝ}
    (hb : ∃ᶠ t in atTop,
      ‖Function.uncurry ((ρ (u t) : Matrix ι ι ℝ) * B * (ρ (u (-t)) : Matrix ι ι ℝ))‖ ≤ R)
    (s : ℝ) : Commute (ρ (u s) : Matrix ι ι ℝ) B := by
  have hp := isPolynomialPath_uncurry_conj_of_unipotent_flow hc hm hn B
  have he := hp.eq_of_frequently_bounded hb s 0
  have h0 := ρ.map_flow_zero hm
  have hh : (ρ (u s) : Matrix ι ι ℝ) * B * (ρ (u (-s)) : Matrix ι ι ℝ) = B := by
    ext i j
    simpa [h0, Function.uncurry] using congrFun he (i, j)
  rw [ρ.map_flow_neg hm] at hh
  exact (Units.mul_inv_eq_iff_eq_mul _).mp hh

end MatrixOrbit

section Conjugation

variable [DecidableEq ι] {G : Type*} [Group G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G}

variable (hc : Continuous (ρ ∘ u))
  (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hc hm hn

variable (hi : Function.Injective ρ)
include hi

variable [TopologicalSpace G] (hρ : Continuous ρ)
include hρ

/-- If conjugates of a group element return to a fixed compact set at
arbitrarily large times then the element centralizes the whole flow. -/
theorem commute_of_unipotent_flow_of_frequently_mem_compact_conj
    {g : G} {K : Set G} (hK : IsCompact K)
    (hb : ∃ᶠ t in atTop, u t * g * (u t)⁻¹ ∈ K) (s : ℝ) : Commute (u s) g := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_matrixCoordinates hρ).norm.continuousOn
  have h : Commute (ρ (u s)).val (ρ g).val := by
    apply commute_of_unipotent_flow_of_frequently_bounded_conj hc hm hn (R := R)
    refine hb.mono fun t ht ↦ ?_
    simpa only [matrixCoordinates_def, map_mul, map_inv, Units.val_mul,
      ρ.map_flow_neg hm] using hR (mem_image_of_mem _ ht)
  apply hi
  rw [map_mul, map_mul]
  exact Units.ext h

end Conjugation

end TauCeti.Polynomial
