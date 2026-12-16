/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Combinatorics.Additive.Polynomial.MonomialCount.Basic
import TauCeti.RingTheory.MvPolynomial.Box

/-!
# Dimension of reduced bounded-degree polynomial spaces

This file relates `monomialCount` to the `R`-rank of multivariate polynomials with both individual
and total degree bounds, sizing the space of reduced bounded-degree polynomials when constructing
vanishing polynomials in polynomial-method arguments such as the Ellenberg–Gijswijt theorem:

* `finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount` (in namespace
  `TauCeti.Combinatorics.Additive.Polynomial`): for any finite `σ`, commutative semiring `R` with
  the strong rank condition, `0 < q`, and `d : ℕ`,
  `MvPolynomial.restrictDegree σ R (q - 1) ⊓ MvPolynomial.restrictTotalDegree σ R d` has `finrank`
  equal to `monomialCount q (Nat.card σ) d`.
-/

public section

open Finset

namespace TauCeti.Combinatorics.Additive.Polynomial

/-- For any finite type `σ`, commutative semiring `R` satisfying the strong rank condition, and
`0 < q`, the polynomials in `σ`-indexed variables of partial degree at most `q - 1` and total
degree at most `d` have `R`-rank equal to `monomialCount q (Nat.card σ) d`. -/
theorem finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount (σ R : Type*) [Finite σ]
    [CommSemiring R] [StrongRankCondition R] {q : ℕ} (hq : 0 < q) (d : ℕ) :
    Module.finrank R
      (↥(MvPolynomial.restrictDegree σ R (q - 1) ⊓
          MvPolynomial.restrictTotalDegree σ R d)) =
      monomialCount q (Nat.card σ) d := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have := Fintype.ofFinite σ
  let e := Finite.equivFin σ
  let box : (Fin (Nat.card σ) → Fin (m + 1)) → σ →₀ ℕ :=
    fun c => MvPolynomial.boxMonomial (fun _ : σ => m) (c ∘ e)
  have hbox_inj : Function.Injective box :=
    MvPolynomial.boxMonomial_injective.comp e.surjective.injective_comp_right
  have hsum (I : σ → Fin (m + 1)) :
      (MvPolynomial.boxMonomial (fun _ : σ => m) I).sum (fun _ k => k) =
        ∑ i, (I (e.symm i) : ℕ) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← e.symm.sum_comp]
    simp only [MvPolynomial.boxMonomial_apply]
  have hmem (c : Fin (Nat.card σ) → Fin (m + 1))
      (hc : ((∑ i, (c i : ℕ) : ℕ) : ℝ) ≤ d) :
      box c ∈ {s : σ →₀ ℕ | ∀ i, s i ≤ m} ∩ {s : σ →₀ ℕ | s.sum (fun _ k => k) ≤ d} := by
    refine ⟨MvPolynomial.boxMonomial_le _ _, ?_⟩
    have hc' : (box c).sum (fun _ k => k) = ∑ i, (c i : ℕ) := by
      simpa only [box, Function.comp_apply, Equiv.apply_symm_apply] using hsum (c ∘ e)
    rw [Set.mem_ofPred_eq, hc']
    exact_mod_cast hc
  rw [Nat.succ_sub_one, MvPolynomial.restrictDegree, MvPolynomial.restrictTotalDegree,
    ← MvPolynomial.restrictSupport_inter, MvPolynomial.finrank_restrictSupport]
  rw [monomialCount_eq_card_filter, ← Nat.card_eq_finsetCard]
  refine (Nat.card_congr
    (Equiv.ofBijective (fun c => ⟨box c.val, hmem c.val (mem_filter.mp c.prop).2⟩)
      ⟨fun _ _ h => Subtype.ext (hbox_inj (congrArg Subtype.val h)), ?_⟩)).symm
  rintro ⟨s, hsdeg, hstot⟩
  obtain ⟨I, rfl⟩ := MvPolynomial.exists_boxMonomial_eq hsdeg
  refine ⟨⟨I ∘ e.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩,
    Subtype.ext (congrArg (MvPolynomial.boxMonomial _) (by ext i; simp))⟩
  rw [Set.mem_ofPred_eq, hsum I] at hstot
  exact_mod_cast hstot

end TauCeti.Combinatorics.Additive.Polynomial
