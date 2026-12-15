/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Enriques.TenCurve
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.WeightedDegree
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Two-section incidences in the Enriques ten-curve lattices

A two-section of a simple `I₄*` fibre has nonnegative incidences of weighted degree two.
If it generates an even index-two extension of one of the ten-curve lattices, its discriminant
class must be nonzero and isotropic. We compute this class from the incidences and identify
exactly which of the fifteen vectors of `AffineDynkinType.weightedDegreeVectors_D8_two` give
each spinor. These are numerical tests, not geometric existence statements.

We use the node order of `AffineDynkinType.D 8`: the nodes for Schröer's `C₀, …, C₈` are
`0, 7, 1, 2, 3, 4, 5, 6, 8`. The Gram bases omit `C₀`, so their first eight slots read
`7, 1, 2, 3, 4, 5, 6, 8`. In both lattices the final two dual basis vectors are integral;
their coefficients do not affect the class. Thus the pairing hypotheses only concern the eight
basis components. For the degree-two test, the weighted sum determines the remaining entry
`a 0`; no hypothesis on the square of the two-section is needed.

## References

* S. Schröer, *There is no Enriques surface over the integers*, §12, proofs of Propositions
  12.2 and 12.3, matrices (14) and (16).
-/

public section

namespace TauCeti.EnriquesTenCurve

open IntegralLattice AffineDynkinType

variable {a : Fin (D 8).nodes → ℕ}

-- Only five columns have nonzero class. Combine the three occurrences of the vector class.
private theorem mk_eq_of_incidence {G M : Matrix (Fin 10) (Fin 10) ℤ} {hG : G.IsSymm}
    (hM : G * M = (2 : ℤ) • 1)
    {L : IntegralLattice (Fin 10 → ℚ)} (hL : L = ofGramMatrix (Pi.basisFun ℚ (Fin 10)) G hG)
    (c : Fin 10 → L.DiscriminantGroup)
    (hc : ∀ i, ∃ y : L.dualCarrier, (∀ j, y.val j = (M j i : ℚ) / 2) ∧
      Submodule.Quotient.mk y = c i)
    (hv : c 2 = c 0 ∧ c 4 = c 0) (hz : c 1 = 0 ∧ c 3 = 0 ∧ c 5 = 0 ∧ c 8 = 0 ∧ c 9 = 0)
    (x : L.dualCarrier)
    (hx : ∀ i : Fin 8, L.form x
      (Pi.single (i.castAdd 2) 1) = a (![7, 1, 2, 3, 4, 5, 6, 8] i)) :
    Submodule.Quotient.mk x = (a 7 + a 2 + a 4) • c 0 + a 6 • c 6 + a 8 • c 7 := by
  subst L
  have hmk (i : Fin 10) : Submodule.Quotient.mk
      ⟨_, mem_ofGramMatrix_basisFun_dualCarrier_of_mul_eq_smul_one G hG hM two_ne_zero i⟩ =
        c i := by
    obtain ⟨y, hy, hcy⟩ := hc i
    rw [← hcy]
    congr 1
    exact Subtype.ext (funext fun j ↦ by simp [hy])
  choose w hw using (mem_ofGramMatrix_basisFun_dualCarrier_iff G hG x).mp x.property
  have hw' (i : Fin 10) : (ofGramMatrix (Pi.basisFun ℚ (Fin 10)) G hG).form x
      (Pi.single i 1) = w i := by
    rw [← Pi.basisFun_apply, form_ofGramMatrix_basisFun_right, hw]
  have he (i : Fin 8) : w (i.castAdd 2) = (a (![7, 1, 2, 3, 4, 5, 6, 8] i) : ℤ) := by
    exact_mod_cast (hw' _).symm.trans (hx i)
  obtain ⟨h2, h4⟩ := hv
  obtain ⟨h1, h3, h5, h8, h9⟩ := hz
  rw [discriminantGroup_mk_eq_sum_smul_of_mul_eq_smul_one G hG hM two_ne_zero x w hw']
  simp only [hmk]
  -- Evaluate the inclusion `Fin.castAdd 2` at the five surviving slots.
  have hw₀ : w 0 = a 7 := he 0
  have hw₂ : w 2 = a 2 := he 2
  have hw₄ : w 4 = a 4 := he 4
  have hw₆ : w 6 = a 6 := he 6
  have hw₇ : w 7 = a 8 := he 7
  simp [Fin.sum_univ_succ, h1, h2, h3, h4, h5, h8, h9, hw₀, hw₂, hw₄, hw₆, hw₇,
    add_smul, add_assoc]

/-- The discriminant class in `N₁` from the incidences with `C₁, …, C₈`, independent of the
pairings with `R` and `F`. -/
theorem mk_firstLattice_eq_of_incidence (x : firstLattice.dualCarrier)
    (hx : ∀ i : Fin 8, firstLattice.form x (Pi.single (i.castAdd 2) 1) =
      a (![7, 1, 2, 3, 4, 5, 6, 8] i)) :
    Submodule.Quotient.mk x = (a 7 + a 2 + a 4) • firstDualClass 0 +
      a 6 • firstDualClass 6 + a 8 • firstDualClass 7 :=
  mk_eq_of_incidence firstGram_mul_firstGramTwiceInverse firstLattice_def firstDualClass
    (fun i ↦ ⟨⟨_, firstDualVector_mem_dualCarrier i⟩, firstDualVector_apply i,
      mk_firstDualVector i⟩) (by simp) (by simp) x hx

/-- The discriminant class in `N₂` from the incidences with `C₁, …, C₈`, independent of the
pairings with `F'` and `F`. -/
theorem mk_secondLattice_eq_of_incidence (x : secondLattice.dualCarrier)
    (hx : ∀ i : Fin 8, secondLattice.form x (Pi.single (i.castAdd 2) 1) =
      a (![7, 1, 2, 3, 4, 5, 6, 8] i)) :
    Submodule.Quotient.mk x = (a 7 + a 2 + a 4) • secondDualClass 0 +
      a 6 • secondDualClass 6 + a 8 • secondDualClass 7 :=
  mk_eq_of_incidence secondGram_mul_secondGramTwiceInverse secondLattice_def secondDualClass
    (fun i ↦ ⟨⟨_, secondDualVector_mem_dualCarrier i⟩, secondDualVector_apply i,
      mk_secondDualVector i⟩) (by simp) (by simp) x hx

-- A spinor is represented by a hit at each fork. Adding the vector class interchanges
-- the spinors; in particular each of them occurs for two different pairs of tips.
private theorem spinor_iff {A : Type*} [AddGroup A] {v s t : A}
    (hc : Function.Bijective ![(0 : A), v, s, t]) (h₂ : AddMonoid.exponent A = 2)
    (ha : a ∈ (D 8).weightedDegreeVectors 2) :
    let z := (a 7 + a 2 + a 4) • v + a 6 • s + a 8 • t
    (z = s ↔ a = Pi.single 0 1 + Pi.single 6 1 ∨ a = Pi.single 7 1 + Pi.single 8 1) ∧
    (z = t ↔ a = Pi.single 0 1 + Pi.single 8 1 ∨ a = Pi.single 6 1 + Pi.single 7 1) := by
  let : IsAddKleinFour A := ⟨(Nat.card_eq_of_bijective _ hc).symm.trans (by simp), h₂⟩
  let b : Fin 4 → ZMod 2 × ZMod 2 := ![0, (1, 1), (1, 0), (0, 1)]
  have hb : Function.Bijective b := by
    apply (Fintype.bijective_iff_injective_and_card b).mpr
    exact ⟨by unfold Function.Injective; decide, by simp⟩
  let e := (Equiv.ofBijective _ hc).symm.trans (Equiv.ofBijective b hb)
  have he (i : Fin 4) : e (![0, v, s, t] i) = b i :=
    congrArg (Equiv.ofBijective b hb) ((Equiv.ofBijective _ hc).symm_apply_apply i)
  let f := IsAddKleinFour.addEquiv e (he 0)
  have hv : f v = (1, 1) := he 1
  have hs : f s = (1, 0) := he 2
  have ht : f t = (0, 1) := he 3
  dsimp only
  simp only [← f.injective.eq_iff (b := s), ← f.injective.eq_iff (b := t), map_add, map_nsmul,
    hv, hs, ht]
  revert a
  rw [weightedDegreeVectors_D8_two]
  decide +kernel

/-- In the first lattice the spinor `C₇*` occurs exactly for `{C₀,C₇}` and `{C₁,C₈}`;
`C₈*` occurs exactly for `{C₀,C₈}` and `{C₁,C₇}`. -/
theorem mk_eq_firstDualClass_spinor_iff (x : firstLattice.dualCarrier)
    (ha : a ∈ (D 8).weightedDegreeVectors 2)
    (hx : ∀ i : Fin 8, firstLattice.form x (Pi.single (i.castAdd 2) 1) =
      a (![7, 1, 2, 3, 4, 5, 6, 8] i)) :
    (Submodule.Quotient.mk x = firstDualClass 6 ↔
      a = Pi.single 0 1 + Pi.single 6 1 ∨ a = Pi.single 7 1 + Pi.single 8 1) ∧
    (Submodule.Quotient.mk x = firstDualClass 7 ↔
      a = Pi.single 0 1 + Pi.single 8 1 ∨ a = Pi.single 6 1 + Pi.single 7 1) := by
  rw [mk_firstLattice_eq_of_incidence x hx]
  exact spinor_iff bijective_vecCons_zero_firstDualClass exponent_discriminantGroup_firstLattice ha

/-- The second lattice gives exactly the same pairs for each spinor as the first lattice. -/
theorem mk_eq_secondDualClass_spinor_iff (x : secondLattice.dualCarrier)
    (ha : a ∈ (D 8).weightedDegreeVectors 2)
    (hx : ∀ i : Fin 8, secondLattice.form x (Pi.single (i.castAdd 2) 1) =
      a (![7, 1, 2, 3, 4, 5, 6, 8] i)) :
    (Submodule.Quotient.mk x = secondDualClass 6 ↔
      a = Pi.single 0 1 + Pi.single 6 1 ∨ a = Pi.single 7 1 + Pi.single 8 1) ∧
    (Submodule.Quotient.mk x = secondDualClass 7 ↔
      a = Pi.single 0 1 + Pi.single 8 1 ∨ a = Pi.single 6 1 + Pi.single 7 1) := by
  rw [mk_secondLattice_eq_of_incidence x hx]
  exact spinor_iff bijective_vecCons_zero_secondDualClass
    exponent_discriminantGroup_secondLattice ha

/-! ## Relabelling the two forks with the last two basis vectors fixed -/

open _root_.Matrix

/-- The fibre components in either ten-curve basis, indexed by the affine diagram.
The omitted component is `C₀ = 2F - C₁ - 2(C₂ + ⋯ + C₆) - C₇ - C₈`. -/
def componentVector : Fin (D 8).nodes → Fin 10 → ℤ :=
  ![![-1, -2, -2, -2, -2, -2, -1, -1, 0, 2], Pi.single 1 1, Pi.single 2 1, Pi.single 3 1,
    Pi.single 4 1, Pi.single 5 1, Pi.single 6 1, Pi.single 0 1, Pi.single 7 1]

/-- The component vectors in diagram order. -/
theorem componentVector_def :
    componentVector =
      ![![-1, -2, -2, -2, -2, -2, -1, -1, 0, 2], Pi.single 1 1, Pi.single 2 1, Pi.single 3 1,
        Pi.single 4 1, Pi.single 5 1, Pi.single 6 1, Pi.single 0 1, Pi.single 7 1] := (rfl)

/-- The coordinates of the component omitted from the basis. -/
@[simp] theorem componentVector_zero :
    componentVector 0 = ![-1, -2, -2, -2, -2, -2, -1, -1, 0, 2] := (rfl)

/-- The remaining components are exactly the first eight basis vectors. -/
@[simp] theorem componentVector_basis (i : Fin 8) :
    componentVector (![7, 1, 2, 3, 4, 5, 6, 8] i) = Pi.single (i.castAdd 2) 1 := by
  revert i
  decide

/-- Independent exchanges of `C₀,C₁` (left) and `C₇,C₈` (right) in diagram numbering. -/
def tipSwap (l r : Bool) : (D 8).graph ≃g (D 8).graph :=
  (if l then swapLeavesD8Left else .refl).comp (if r then swapLeavesD8Right else .refl)

/-- Action of the two tip swaps on the nodes. -/
@[simp↓] theorem coe_tipSwap (l r : Bool) :
    ⇑(tipSwap l r) = (if l then Equiv.swap 0 7 else Equiv.refl _) ∘
      (if r then Equiv.swap 6 8 else Equiv.refl _) := by
  rw [tipSwap, SimpleGraph.Iso.coe_comp]
  cases l <;> cases r <;> simp [-nodes_D] <;> rfl

/-- Both tip exchanges lift to integral involutions preserving the first Gram matrix and
fixing `R,F`. The same basis change preserves the second Gram matrix exactly when the left
fork is untouched: `F'` pairs differently with `C₀` and `C₁`. -/
theorem exists_matrix_tipSwap (l r : Bool) :
    ∃ P : Matrix (Fin 10) (Fin 10) ℤ, P * P = 1 ∧
      (∀ i, P *ᵥ componentVector i = componentVector (tipSwap l r i)) ∧
      P *ᵥ Pi.single 8 1 = Pi.single 8 1 ∧ P *ᵥ Pi.single 9 1 = Pi.single 9 1 ∧
      Pᵀ * firstGram * P = firstGram ∧ (Pᵀ * secondGram * P = secondGram ↔ l = false) := by
  let u := componentVector ∘ tipSwap l r
  refine ⟨(of ![u 7, u 1, u 2, u 3, u 4, u 5, u 6, u 8, Pi.single 8 1, Pi.single 9 1])ᵀ, ?_⟩
  simp only [u, coe_tipSwap]
  cases l <;> cases r <;> decide +kernel

private theorem nonzero_isotropic_iff_pairs {L : IntegralLattice (Fin 10 → ℚ)} {hL : L.IsEven}
    {z v s t : L.DiscriminantGroup} (hc : Function.Injective ![0, v, s, t])
    (hq : {y | L.discriminantQuadraticMap hL y = 0} = {0, s, t})
    (h : (z = s ↔ a = Pi.single 0 1 + Pi.single 6 1 ∨ a = Pi.single 7 1 + Pi.single 8 1) ∧
      (z = t ↔ a = Pi.single 0 1 + Pi.single 8 1 ∨ a = Pi.single 6 1 + Pi.single 7 1)) :
    z ≠ 0 ∧ L.discriminantQuadraticMap hL z = 0 ↔
      (a = Pi.single 0 1 + Pi.single 6 1 ∨ a = Pi.single 7 1 + Pi.single 8 1) ∨
      (a = Pi.single 0 1 + Pi.single 8 1 ∨ a = Pi.single 6 1 + Pi.single 7 1) := by
  have hs : s ≠ 0 := hc.ne (by decide : (2 : Fin 4) ≠ 0)
  have ht : t ≠ 0 := hc.ne (by decide : (3 : Fin 4) ≠ 0)
  have hz := Set.ext_iff.mp hq z
  simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [← h.1, ← h.2, hz]
  grind

/-- A degree-two incidence vector represents a nonzero isotropic class in `N₁` precisely
when independent tip swaps reduce it to `{C₀,C₈}`. -/
theorem nonzero_isotropic_firstLattice_iff (x : firstLattice.dualCarrier)
    (ha : a ∈ (D 8).weightedDegreeVectors 2)
    (hx : ∀ i : Fin 8, firstLattice.form x (Pi.single (i.castAdd 2) 1) =
      a (![7, 1, 2, 3, 4, 5, 6, 8] i)) :
    let z : firstLattice.DiscriminantGroup := Submodule.Quotient.mk x
    z ≠ 0 ∧ firstLattice.discriminantQuadraticMap isEven_firstLattice z = 0 ↔
      ∃ l r, a ∘ tipSwap l r = Pi.single 0 1 + Pi.single 8 1 := by
  refine (nonzero_isotropic_iff_pairs bijective_vecCons_zero_firstDualClass.1
    setOf_discriminantQuadraticMap_firstLattice_eq_zero
    (mk_eq_firstDualClass_spinor_iff x ha hx)).trans ?_
  clear hx
  revert a
  simp only [weightedDegreeVectors_D8_two, coe_tipSwap]
  decide +kernel

/-- In `N₂` only the right swap is needed, leaving the two alternatives `{C₀,C₈}`
and `{C₁,C₈}` distinguished by their incidence with the marked left fork. -/
theorem nonzero_isotropic_secondLattice_iff (x : secondLattice.dualCarrier)
    (ha : a ∈ (D 8).weightedDegreeVectors 2)
    (hx : ∀ i : Fin 8, secondLattice.form x (Pi.single (i.castAdd 2) 1) =
      a (![7, 1, 2, 3, 4, 5, 6, 8] i)) :
    let z : secondLattice.DiscriminantGroup := Submodule.Quotient.mk x
    z ≠ 0 ∧ secondLattice.discriminantQuadraticMap isEven_secondLattice z = 0 ↔
      ∃ r, a ∘ tipSwap false r = Pi.single 0 1 + Pi.single 8 1 ∨
        a ∘ tipSwap false r = Pi.single 7 1 + Pi.single 8 1 := by
  refine (nonzero_isotropic_iff_pairs bijective_vecCons_zero_secondDualClass.1
    setOf_discriminantQuadraticMap_secondLattice_eq_zero
    (mk_eq_secondDualClass_spinor_iff x ha hx)).trans ?_
  clear hx
  revert a
  simp only [weightedDegreeVectors_D8_two, coe_tipSwap]
  decide +kernel

end TauCeti.EnriquesTenCurve
