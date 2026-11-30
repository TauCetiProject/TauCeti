/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Elliptic
public import TauCeti.NumberTheory.Modular.Invariants.Basic

/-!
# Elliptic-orbit comparison for modular-triple invariants

For a finite-index subgroup `Γ' ≤ PSL(2, ℤ)` with coset enumeration `e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n`,
this file identifies the elliptic-point counts `ellipticTwo` and `ellipticThree` of
`modularTriple Γ' e` (from `TauCeti.NumberTheory.Modular.Invariants.Basic`) with the elliptic
orbits of `Γ'.map psl2zToPSL2R` on `ℍ`:

* **Elliptic orbits**: fixed points of `permS`, `permR`, and `σ0`
  (`fixedPermSEquivOrderTwoEllipticOrbits`, `fixedPermREquivOrderThreeEllipticOrbits`,
  `fixedσ0EquivOrderThreeEllipticOrbits`) biject onto order-`2` and order-`3` elliptic orbits of
  `Γ'.map psl2zToPSL2R` on `ℍ`, identifying `ellipticTwo` and `ellipticThree`
  (`ellipticTwo_eq_card_orderTwoEllipticOrbits`, `ellipticThree_eq_card_orderThreeEllipticOrbits`)
  and yielding the orbifold defect sum `finsum_mem_ellipticOrbits_map_psl2zToPSL2R`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Springer, 2005,
  §§2.4, 3.1, 3.7.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §1.6.
-/

public section

noncomputable section

open Equiv Matrix Matrix.ProjectiveSpecialLinearGroup MulAction Subgroup UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup

variable {n : ℕ}

/-- **Order-`2` elliptic orbits via fixed points of `permS`.** The fixed points of `permS Γ' e`
are in bijection with the elliptic orbits of `Γ'.map psl2zToPSL2R` on `ℍ` having stabilizer
order `2`: the fixed point `e (g Γ')` maps to the orbit of `g⁻¹ • i`. -/
def fixedPermSEquivOrderTwoEllipticOrbits (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    {x : Fin n // permS Γ' e x = x} ≃
      {q : orbitRel.Quotient (Γ'.map psl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} :=
  (Equiv.subtypeEquivRight fun _ ↦ by rw [permS, modularTriple_σ1]).trans
    ((e.fixedPermutationRepresentationEquiv (S : PSL(2, ℤ))).trans
      (fixedCosetSEquivOrderTwoEllipticOrbits Γ'))

/-- Evaluating `fixedPermSEquivOrderTwoEllipticOrbits` on `e (g Γ')` gives the orbit of
`g⁻¹ • i`. -/
@[simp] theorem fixedPermSEquivOrderTwoEllipticOrbits_mk (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) (g : PSL(2, ℤ))
    (hg : permS Γ' e (e (g : PSL(2, ℤ) ⧸ Γ')) = e (g : PSL(2, ℤ) ⧸ Γ')) :
    (fixedPermSEquivOrderTwoEllipticOrbits Γ' e ⟨e (g : PSL(2, ℤ) ⧸ Γ'), hg⟩).val =
      Quotient.mk (orbitRel (Γ'.map psl2zToPSL2R) ℍ) (g⁻¹ • I) := by
  rw [fixedPermSEquivOrderTwoEllipticOrbits, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply, e.fixedPermutationRepresentationEquiv_apply_mk,
    fixedCosetSEquivOrderTwoEllipticOrbits_mk]

/-- **Order-`3` elliptic orbits via fixed points of `permR`.** The fixed points of `permR Γ' e`
are in bijection with the elliptic orbits of `Γ'.map psl2zToPSL2R` on `ℍ` having stabilizer
order `3`: the fixed point `e (g Γ')` maps to the orbit of `g⁻¹ • ρ`. -/
def fixedPermREquivOrderThreeEllipticOrbits (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    {x : Fin n // permR Γ' e x = x} ≃
      {q : orbitRel.Quotient (Γ'.map psl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} :=
  (Equiv.subtypeEquivRight fun _ ↦ by rw [permR_def]).trans
    ((e.fixedPermutationRepresentationEquiv (R : PSL(2, ℤ))).trans
      (fixedCosetREquivOrderThreeEllipticOrbits Γ'))

/-- Evaluating `fixedPermREquivOrderThreeEllipticOrbits` on `e (g Γ')` gives the orbit of
`g⁻¹ • ρ`. -/
@[simp] theorem fixedPermREquivOrderThreeEllipticOrbits_mk (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) (g : PSL(2, ℤ))
    (hg : permR Γ' e (e (g : PSL(2, ℤ) ⧸ Γ')) = e (g : PSL(2, ℤ) ⧸ Γ')) :
    (fixedPermREquivOrderThreeEllipticOrbits Γ' e ⟨e (g : PSL(2, ℤ) ⧸ Γ'), hg⟩).val =
      Quotient.mk (orbitRel (Γ'.map psl2zToPSL2R) ℍ) (g⁻¹ • ρ) := by
  rw [fixedPermREquivOrderThreeEllipticOrbits, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply, e.fixedPermutationRepresentationEquiv_apply_mk,
    fixedCosetREquivOrderThreeEllipticOrbits_mk]

/-- **Order-`3` elliptic orbits via fixed points of `σ0`.** The fixed points of
`(modularTriple Γ' e).σ0` are in bijection with the elliptic orbits of `Γ'.map psl2zToPSL2R` on
`ℍ` having stabilizer order `3`: `e (g Γ')` maps to the orbit of `(S * g)⁻¹ • ρ`. -/
def fixedσ0EquivOrderThreeEllipticOrbits (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    {x : Fin n // (modularTriple Γ' e).σ0 x = x} ≃
      {q : orbitRel.Quotient (Γ'.map psl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} :=
  (fixedσ0EquivFixedPermR Γ' e).trans (fixedPermREquivOrderThreeEllipticOrbits Γ' e)

/-- Evaluating `fixedσ0EquivOrderThreeEllipticOrbits` on `e (g Γ')` gives the orbit of
`((S : PSL(2, ℤ)) * g)⁻¹ • ρ`. -/
@[simp] theorem fixedσ0EquivOrderThreeEllipticOrbits_mk (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) (g : PSL(2, ℤ))
    (hg : (modularTriple Γ' e).σ0 (e (g : PSL(2, ℤ) ⧸ Γ')) = e (g : PSL(2, ℤ) ⧸ Γ')) :
    (fixedσ0EquivOrderThreeEllipticOrbits Γ' e ⟨e (g : PSL(2, ℤ) ⧸ Γ'), hg⟩).val =
      Quotient.mk (orbitRel (Γ'.map psl2zToPSL2R) ℍ)
        ((((S : PSL(2, ℤ)) * g)⁻¹ : PSL(2, ℤ)) • ρ) := by
  have hmk : fixedσ0EquivFixedPermR Γ' e ⟨e (g : PSL(2, ℤ) ⧸ Γ'), hg⟩ =
      ⟨e ((((S : PSL(2, ℤ)) * g : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ')), by
        rw [← fixedσ0EquivFixedPermR_mk Γ' e g hg]
        exact (fixedσ0EquivFixedPermR Γ' e ⟨e (g : PSL(2, ℤ) ⧸ Γ'), hg⟩).property⟩ :=
    Subtype.ext (fixedσ0EquivFixedPermR_mk Γ' e g hg)
  rw [fixedσ0EquivOrderThreeEllipticOrbits, Equiv.trans_apply, hmk,
    fixedPermREquivOrderThreeEllipticOrbits_mk]

/-- The combinatorial count `ellipticTwo` equals the number of order-`2` elliptic orbits of
`Γ'.map psl2zToPSL2R` on `ℍ`. -/
theorem ellipticTwo_eq_card_orderTwoEllipticOrbits (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    ellipticTwo Γ' e =
      Nat.card {q : orbitRel.Quotient (Γ'.map psl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} := by
  rw [ellipticTwo_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (fixedPermSEquivOrderTwoEllipticOrbits Γ' e)]

/-- The combinatorial count `ellipticThree` equals the number of order-`3` elliptic orbits of
`Γ'.map psl2zToPSL2R` on `ℍ`. -/
theorem ellipticThree_eq_card_orderThreeEllipticOrbits (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    ellipticThree Γ' e =
      Nat.card {q : orbitRel.Quotient (Γ'.map psl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} := by
  rw [ellipticThree_eq_card_fixed_permR, ← Nat.card_eq_fintype_card,
    Nat.card_congr (fixedPermREquivOrderThreeEllipticOrbits Γ' e)]

/-- **The elliptic orbifold defect sum.** For any finite-index `Γ' ≤ PSL(2, ℤ)`, every elliptic
orbit has stabilizer order `2` or `3`, so `∑ₑ (1 - 1 / mₑ) = ε₂ / 2 + 2 ε₃ / 3`. -/
theorem finsum_mem_ellipticOrbits_map_psl2zToPSL2R (Γ' : Subgroup PSL(2, ℤ))
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    ∑ᶠ q ∈ (Γ'.map psl2zToPSL2R).ellipticOrbits, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (ellipticTwo Γ' e : ℝ) / 2 + 2 * (ellipticThree Γ' e : ℝ) / 3 := by
  let S (k : ℕ) : Set (orbitRel.Quotient (Γ'.map psl2zToPSL2R) ℍ) :=
    {q | cardStabilizerOnOrbit q = k}
  have hunion : (Γ'.map psl2zToPSL2R).ellipticOrbits = S 2 ∪ S 3 := by
    ext q; induction q using Quotient.inductionOn with | h z =>
    rw [Subgroup.quotientMk_mem_ellipticOrbits_iff, mem_freeLocus, ← Subgroup.card_eq_one,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, cardStabilizerOnOrbit_mk,
      ← Γ'.map_liftSL_sl2zToPSL2R]
    refine ⟨fun hne ↦ ?_, fun h ↦ by rcases h with h2 | h3 <;> omega⟩
    rcases Γ'.liftSL.exists_smul_eq_of_card_stabilizer_ne_one hne with ⟨_, -, h2⟩ | ⟨_, -, h3⟩
    · exact Or.inl h2
    · exact Or.inr h3
  have hfin₂ : (S 2).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (fixedPermSEquivOrderTwoEllipticOrbits Γ' e))
  have hfin₃ : (S 3).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (fixedPermREquivOrderThreeEllipticOrbits Γ' e))
  have hsum (k : ℕ) (hfin : (S k).Finite) :
      ∑ᶠ q ∈ S k, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
        (Nat.card {q : orbitRel.Quotient (Γ'.map psl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = k} : ℝ) * (1 - (k : ℝ)⁻¹) := by
    rw [finsum_mem_congr rfl fun q hq ↦ by rw [Set.mem_ofPred_eq.mp hq],
      finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    dsimp only [S]
    rw [Set.coe_ofPred]
  rw [hunion, finsum_mem_union (Set.disjoint_left.mpr fun _ h2 h3 ↦ by
      rw [Set.mem_ofPred_eq] at h2 h3; omega) hfin₂ hfin₃, hsum 2 hfin₂, hsum 3 hfin₃,
    ← ellipticTwo_eq_card_orderTwoEllipticOrbits Γ' e,
    ← ellipticThree_eq_card_orderThreeEllipticOrbits Γ' e]
  norm_num; ring

end TauCeti.ModularGroup
