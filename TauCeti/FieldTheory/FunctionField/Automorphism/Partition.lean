/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.IsFunctionField`, `IntermediateField.fixedField` and `TauCeti.genus` occur in the
-- statements below, as do the instances making `F` a finite Galois extension of a fixed field.
public import TauCeti.FieldTheory.FunctionField.Automorphism.Tame
-- Non-public, in the proofs only: the count of a partition of a finite subgroup.
import TauCeti.Algebra.Group.Subgroup.Finite

/-!
# Groups of automorphisms partitioned by subgroups

Let `F / k` be an algebraic function field with exact constant field `k`, and let `G` be a finite
group of `k`-automorphisms of `F` whose order is invertible in `k`. Suppose that `G` is
*partitioned* by subgroups `H i`, `i ∈ ι`: every nonidentity element of `G` lies in exactly one
`H i`. Then **Accola's genus relation** holds:

`∑ i, |H i| (2 g(F^{H i}) - 2) = (|ι| - 1) (2g - 2) + |G| (2 g(F^G) - 2)`

(`TauCeti.sum_natCard_mul_two_mul_genus_fixedField_sub_two_eq`). Every place is tame over each
fixed field (`TauCeti.Place.isTame_fixedField`), and at a place `Q` of `F` the tame different of
`F / F^H` has coefficient `|H ∩ I_Q| - 1` (`TauCeti.Place.ramificationIdx_fixedField`). The
subgroups `H i ∩ I_Q` partition `G ∩ I_Q`, so `∑ i, (|H i ∩ I_Q| - 1) = |G ∩ I_Q| - 1`
(`Subgroup.sum_card_inf_add_one_eq`): the tame differents of the `F / F^{H i}` sum to that of
`F / F^G`. Subtracting the Hurwitz formulas
(`TauCeti.two_mul_genus_sub_two_eq_natCard_mul_add_degree_tameDifferent`) eliminates them.

The relation computes the genus of one quotient from the others. Conjugate subgroups have
isomorphic fixed fields, hence the same genus (`Subgroup.genus_fixedField_map_conj`); for instance
the dihedral group of order `2m`, `m` odd, is partitioned by its rotation subgroup and its `m`
reflection subgroups, which are all conjugate.

## Main results

* `TauCeti.sum_natCard_mul_two_mul_genus_fixedField_sub_two_eq`: **Accola's genus relation** for
  a finite group of order invertible in `k` partitioned by subgroups.

## References

* R. D. M. Accola, *Riemann surfaces with automorphism groups admitting partitions*,
  Proc. Amer. Math. Soc. 21 (1969), 477–482.
-/

public section

open IntermediateField

namespace TauCeti

variable {k : Type*} {F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Accola's genus relation**: let `G` be a finite group of automorphisms of a function field
`F` with exact constant field `k`, of order invertible in `k`, and let the subgroups `H i ≤ G`
partition `G`, every nonidentity element of `G` lying in exactly one `H i`. Then
`∑ i, |H i| (2g(F^{H i}) - 2) = (|ι| - 1) (2g(F) - 2) + |G| (2g(F^G) - 2)`. -/
theorem sum_natCard_mul_two_mul_genus_fixedField_sub_two_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (G : Subgroup (F ≃ₐ[k] F)) [Finite G]
    (hG : (Nat.card G : k) ≠ 0) {ι : Type*} [Fintype ι] (H : ι → Subgroup (F ≃ₐ[k] F))
    (hHG : ∀ i, H i ≤ G) (hpart : ∀ σ ∈ G, σ ≠ 1 → ∃! i, σ ∈ H i) :
    ∑ i, Nat.card (H i) * (2 * (genus k (fixedField (H i)) : ℤ) - 2) =
      (Fintype.card ι - 1 : ℤ) * (2 * genus k F - 2) +
        Nat.card G * (2 * genus k (fixedField G) - 2) := by
  have hfin (i : ι) : Finite (H i) := Finite.Set.subset (G : Set (F ≃ₐ[k] F)) (hHG i)
  have hHi (i : ι) : (Nat.card (H i) : k) ≠ 0 := by
    obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le (hHG i)
    exact fun h ↦ hG (by rw [hc, Nat.cast_mul, h, zero_mul])
  -- The tame differents of the `F / F^{H i}` sum to that of `F / F^G`, coefficientwise.
  have hdiv : ∑ i, Divisor.tameDifferent k F (hF.fixedField (H i)) =
      Divisor.tameDifferent k F (hF.fixedField G) := by
    ext Q
    set I := (Q.integers.inertiaSubgroup k).map (Q.integers.decompositionSubgroup k).subtype
    have : Finite ↥(G ⊓ I) := Finite.Set.subset (G : Set (F ≃ₐ[k] F)) inf_le_left
    have hcount := Subgroup.sum_card_inf_add_one_eq H (G ⊓ I) fun σ hσ h1 ↦ hpart σ hσ.1 h1
    simp only [← inf_assoc, inf_eq_left.2 (hHG _)] at hcount
    rw [AlgebraicGeometry.WeilDivisor.coeff_eq_apply, _root_.sum_apply]
    simp only [← AlgebraicGeometry.WeilDivisor.coeff_eq_apply, Divisor.coeff_tameDifferent,
      Place.ramificationIdx_fixedField _ (hHi _) Q, Place.ramificationIdx_fixedField G hG Q,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have := congrArg (Nat.cast : ℕ → ℤ) hcount
    push_cast at this
    linarith
  have hsum := congrArg Divisor.degree hdiv
  rw [map_sum] at hsum
  rw [Finset.sum_congr rfl fun i _ ↦ eq_sub_of_add_eq
      (two_mul_genus_sub_two_eq_natCard_mul_add_degree_tameDifferent hF hex (H i)
        (Place.isTame_fixedField _ (hHi i))).symm,
    Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [two_mul_genus_sub_two_eq_natCard_mul_add_degree_tameDifferent hF hex G
    (Place.isTame_fixedField G hG)]

end TauCeti
