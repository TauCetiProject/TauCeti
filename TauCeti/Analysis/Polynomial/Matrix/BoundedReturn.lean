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
commutation in a faithful continuous representation. Linear and conjugation
orbits are closed. A nontrivial flow in such a representation is injective
and is a closed embedding. The general polynomial path results are in
`TauCeti.Analysis.Polynomial.Path`.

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
  have h0 := map_flow_zero ρ hm
  simpa [h0] using he

/-- A one-parameter unipotent group has closed linear orbits. -/
theorem isClosed_range_mulVec_of_unipotent_flow (v : ι → ℝ) :
    IsClosed (range (fun t ↦ (ρ (u t) : Matrix ι ι ℝ).mulVec v)) := by
  exact (isPolynomialPath_mulVec_of_unipotent_flow hc hm hn v).isClosedMap.isClosed_range

/-- A matrix whose conjugates return to a bounded set at arbitrarily large
times commutes with the flow. The norm is the maximum of the absolute entries. -/
theorem commute_of_unipotent_flow_of_frequently_bounded_conj {B : Matrix ι ι ℝ} {R : ℝ}
    (hb : ∃ᶠ t in atTop,
      ‖Function.uncurry ((ρ (u t) : Matrix ι ι ℝ) * B * (ρ (u (-t)) : Matrix ι ι ℝ))‖ ≤ R)
    (s : ℝ) : Commute (ρ (u s) : Matrix ι ι ℝ) B := by
  have hp := isPolynomialPath_uncurry_conj_of_unipotent_flow hc hm hn B
  have he := hp.eq_of_frequently_bounded hb s 0
  have h0 := map_flow_zero ρ hm
  have hh : (ρ (u s) : Matrix ι ι ℝ) * B * (ρ (u (-s)) : Matrix ι ι ℝ) = B := by
    ext i j
    simpa [h0, Function.uncurry] using congrFun he (i, j)
  have hi : (ρ (u (-s)) : Matrix ι ι ℝ) * (ρ (u s) : Matrix ι ι ℝ) = 1 := by
    have hinv : ρ (u (-s)) = (ρ (u s))⁻¹ :=
      map_flow_neg ρ hm s
    rw [hinv, Units.inv_mul]
  calc
    _ = (ρ (u s) : Matrix ι ι ℝ) * B *
        ((ρ (u (-s)) : Matrix ι ι ℝ) * (ρ (u s) : Matrix ι ι ℝ)) := by rw [hi, mul_one]
    _ = _ := by rw [← mul_assoc, hh]

end MatrixOrbit

section Linear

variable [DecidableEq ι] {G : Type*} [MulOne G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G}

variable (hc : Continuous (ρ ∘ u))
  (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hc hm hn

variable (hi : Function.Injective ρ)
include hi

/-- Nontrivial unipotent flows have no nonzero periods in the ambient group. -/
theorem injective_of_unipotent_flow_of_ne_one (hne : ∃ t, u t ≠ 1) : Function.Injective u := by
  obtain ⟨t, ht⟩ := hne
  intro a b he
  by_contra hne
  have hp : Function.Periodic u (a - b) := by
    intro s
    rw [hm]
    have h : u (a - b) = 1 := by
      apply hi
      apply mul_right_cancel (b := ρ (u b))
      rw [← map_mul, ← hm, sub_add_cancel, map_one, one_mul, he]
    apply hi
    rw [h, map_mul, map_one, mul_one]
  have hq := isPolynomialPath_matrixCoordinates_of_unipotent_flow hc hm hn
  apply ht
  have h0 : u 0 = 1 := hi ((map_flow_zero ρ hm).trans (map_one ρ).symm)
  rw [← h0]
  apply matrixCoordinates_injective hi
  exact hq.eq_of_periodic (sub_ne_zero.mpr hne)
    (fun s ↦ congrArg (matrixCoordinates ρ) (hp s)) t 0

end Linear

section Closed

variable [DecidableEq ι] {G : Type*} [MulOne G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G}

variable [TopologicalSpace G]
variable (hρ : Continuous ρ) (hc : Continuous u)
  (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hρ hc hm hn

variable (hi : Function.Injective ρ)
include hi

/-- A continuous unipotent flow in a faithful continuous representation
maps closed sets to closed sets. This includes the trivial flow. -/
theorem isClosedMap_of_unipotent_flow : IsClosedMap u := by
  have hp := isPolynomialPath_matrixCoordinates_of_unipotent_flow (hρ.comp hc) hm hn
  exact IsPolynomialPath.isClosedMap_of_comp_of_injective (F := matrixCoordinates ρ) hp hc
    (continuous_matrixCoordinates hρ) (matrixCoordinates_injective hi)

/-- In a group with a faithful continuous representation, a
nontrivial continuous unipotent one-parameter subgroup is a closed embedding. -/
theorem isClosedEmbedding_of_unipotent_flow_of_ne_one (hne : ∃ t, u t ≠ 1) :
    IsClosedEmbedding u := by
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hc
    (injective_of_unipotent_flow_of_ne_one (hρ.comp hc) hm hn hi hne)
    (isClosedMap_of_unipotent_flow hρ hc hm hn hi)
/-- In a group with a faithful continuous representation, every continuous
unipotent one-parameter subgroup has closed range. -/
theorem isClosed_range_of_unipotent_flow : IsClosed (range u) :=
  (isClosedMap_of_unipotent_flow hρ hc hm hn hi).isClosed_range

end Closed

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
      map_flow_neg ρ hm] using hR (mem_image_of_mem _ ht)
  apply hi
  rw [map_mul, map_mul]
  exact Units.ext h

end Conjugation

section ClosedConjugation

variable [DecidableEq ι] {G : Type*} [Group G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G}

variable [TopologicalSpace G]
variable (hρ : Continuous ρ) (hc : Continuous u)
  (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hρ hc hm hn

variable (hi : Function.Injective ρ)
include hi

/-- Conjugation by a one-parameter unipotent group has closed orbits
in the ambient group. -/
theorem isClosed_range_conj_of_unipotent_flow [IsTopologicalGroup G] (g : G) :
    IsClosed (range (fun t ↦ u t * g * (u t)⁻¹)) := by
  apply IsClosedMap.isClosed_range
  apply IsPolynomialPath.isClosedMap_of_comp_of_injective
    (d := 2 * (Fintype.card ι - 1)) _ (by fun_prop) (continuous_matrixCoordinates hρ)
    (matrixCoordinates_injective hi)
  simpa only [Function.comp_def] using
    isPolynomialPath_matrixCoordinates_conj_of_unipotent_flow (hρ.comp hc) hm hn g

end ClosedConjugation

end TauCeti.Polynomial
