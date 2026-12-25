/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.IsFunctionField`, `IntermediateField.fixedField` and `TauCeti.genus` occur in the
-- statements below, as do the instances making `F` a finite Galois extension of a fixed field.
public import TauCeti.FieldTheory.FunctionField.Automorphism.Tame
-- Non-public, in the proofs only: the count of a partition of a finite subgroup, the elements of
-- square one in a group of odd order, the invariance of the genus under field isomorphisms, and
-- the order and the partition of a generalized dihedral group.
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.SquareRoot
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.GroupTheory.Subgroup.CyclicExtension
import TauCeti.GroupTheory.Subgroup.InvertingInvolution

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
isomorphic fixed fields, hence the same genus (`Subgroup.genus_fixedField_map_conj`). For
instance let `w` be an involution that conjugates a group `U` of odd order by inversion. The
generalized dihedral group `U ⊔ ⟨w⟩` is partitioned by `U` and the subgroups `⟨w u⟩`, which are all
conjugate to `⟨w⟩` (`Subgroup.existsUnique_mem_elim_zpowers_mul`,
`Subgroup.exists_conj_eq_mul_of_conj_eq_inv`), and the relation becomes
`g(F^U) + 2 g(F^⟨w⟩) = g(F) + 2 g(F^(U ⊔ ⟨w⟩))`
(`TauCeti.genus_fixedField_add_two_mul_genus_fixedField_zpowers`).

## Main results

* `TauCeti.sum_natCard_mul_two_mul_genus_fixedField_sub_two_eq`: **Accola's genus relation** for
  a finite group of order invertible in `k` partitioned by subgroups.
* `Subgroup.genus_fixedField_map_conj`: conjugate groups of automorphisms have fixed fields of the
  same genus.
* `TauCeti.genus_fixedField_add_two_mul_genus_fixedField_zpowers`: the relation for the
  generalized dihedral group of a group of odd order and an involution inverting it.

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
  have hHi (i : ι) : (Nat.card (H i) : k) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hG (Nat.cast_dvd_cast (Subgroup.card_dvd_of_le (hHG i)))
  -- The tame differents of the `F / F^{H i}` sum to that of `F / F^G`, coefficientwise.
  have hdiv : ∑ i, Divisor.tameDifferent k F (hF.fixedField (H i)) =
      Divisor.tameDifferent k F (hF.fixedField G) := by
    ext Q
    have hsep (i : ι) := Place.isSeparable_residueField_fixedField (H i) (hHi i) Q
    have := Place.isSeparable_residueField_fixedField G hG Q
    set I := (Q.integers.inertiaSubgroup k).map (Q.integers.decompositionSubgroup k).subtype
    have : Finite ↥(G ⊓ I) := Finite.Set.subset (G : Set (F ≃ₐ[k] F)) inf_le_left
    have hcount := Subgroup.sum_card_inf_add_one_eq H (G ⊓ I) fun σ hσ h1 ↦ hpart σ hσ.1 h1
    simp only [← inf_assoc, inf_eq_left.2 (hHG _)] at hcount
    rw [AlgebraicGeometry.WeilDivisor.coeff_eq_apply, _root_.sum_apply]
    simp only [← AlgebraicGeometry.WeilDivisor.coeff_eq_apply, Divisor.coeff_tameDifferent,
      Place.ramificationIdx_fixedField,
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

/-- **Conjugate groups of automorphisms have fixed fields of the same genus**: for a group `H` of
automorphisms of `F` over `k` and `σ ∈ Aut(F / k)`, the fixed fields of `σ H σ⁻¹` and of `H` have
the same genus. -/
theorem _root_.Subgroup.genus_fixedField_map_conj (H : Subgroup (F ≃ₐ[k] F)) (σ : F ≃ₐ[k] F) :
    genus k (fixedField (H.map (MulAut.conj σ : (F ≃ₐ[k] F) →* (F ≃ₐ[k] F)))) =
      genus k (fixedField H) := by
  -- The fixed field of `σ H σ⁻¹` is the image of that of `H` under `σ`.
  rw [Subgroup.fixedField_map_conj]
  let e := (fixedField H).equivMap σ.toAlgHom
  exact genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes

/-- **Accola's genus relation for a generalized dihedral group**: let `U` be a finite group of odd
order of automorphisms of a function field `F` with exact constant field `k`, let `w` be an
automorphism with `w ^ 2 = 1` that conjugates `U` by inversion, and let `2 |U|` be invertible in
`k`. Then `g(F^U) + 2 g(F^⟨w⟩) = g(F) + 2 g(F^(U ⊔ ⟨w⟩))`. -/
theorem genus_fixedField_add_two_mul_genus_fixedField_zpowers (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (U : Subgroup (F ≃ₐ[k] F)) {w : F ≃ₐ[k] F}
    (hU : Odd (Nat.card U)) (hw : w ^ 2 = 1) (hinv : ∀ u ∈ U, w * u * w⁻¹ = u⁻¹)
    (h2U : ((2 * Nat.card U : ℕ) : k) ≠ 0) :
    genus k (fixedField U) + 2 * genus k (fixedField (Subgroup.zpowers w)) =
      genus k F + 2 * genus k (fixedField (U ⊔ Subgroup.zpowers w)) := by
  have : Finite U := Nat.finite_of_card_ne_zero hU.pos.ne'
  by_cases hwU : w ∈ U
  · -- Then `U` has exponent two and odd order, so it is trivial and both sides are `3 g(F)`.
    have hbot : U = ⊥ := U.eq_bot_iff_forall.2 fun u hu ↦
      congrArg Subtype.val ((mul_self_eq_one_iff_of_odd_card hU (g := ⟨u, hu⟩)).1
        (Subtype.ext (by simpa [sq] using Subgroup.sq_eq_one_of_mem_of_conj_eq_inv hwU hinv hu)))
    obtain rfl : w = 1 := Subgroup.mem_bot.1 (hbot ▸ hwU)
    rw [hbot, Subgroup.zpowers_one_eq_bot, sup_bot_eq, fixedField_bot,
      genus_eq_of_ringEquiv (RingEquiv.refl k) topEquiv.toRingEquiv
        (topEquiv (F := k) (E := F)).commutes]
  have hnorm := Subgroup.mem_normalizer_of_conj_eq_inv hinv
  have hwsq : w ^ 2 ∈ U := hw ▸ one_mem U
  have hfin := U.finite_sup_zpowers two_pos hnorm hwsq
  have := Subgroup.normal_subgroupOf_sup_zpowers_of_le_of_mem_normalizer le_rfl hnorm
  have hcard := U.natCard_sup_zpowers_eq_prime_mul_of_pow_mem hwU hwsq
  have := Fintype.ofFinite U
  -- The parts are `U` and the reflection subgroups `⟨w u⟩`.
  let H (i : Option U) : Subgroup (F ≃ₐ[k] F) := i.elim U fun u ↦ Subgroup.zpowers (w * u)
  have h0 : H none = U := Option.elim_none ..
  have hH (u : U) : H (some u) = Subgroup.zpowers (w * (u : F ≃ₐ[k] F)) := Option.elim_some ..
  have hle (i : Option U) : H i ≤ U ⊔ Subgroup.zpowers w := by
    rcases i with _ | u
    · exact h0.trans_le le_sup_left
    · exact (hH u).trans_le (Subgroup.zpowers_le.2 (mul_mem
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers w)) (Subgroup.mem_sup_left u.property)))
  -- The reflection subgroups have order two and are conjugate to `⟨w⟩`.
  have hs (u : U) : Nat.card (H (some u)) = 2 := by
    rw [hH, Nat.card_zpowers]
    refine orderOf_eq_prime ((Subgroup.mul_sq_eq_sq_of_conj_eq_inv hinv u.property).trans hw)
      fun h ↦ hwU ?_
    exact eq_inv_of_mul_eq_one_left h ▸ inv_mem u.property
  have hg (u : U) : genus k (fixedField (H (some u))) =
      genus k (fixedField (Subgroup.zpowers w)) := by
    obtain ⟨v, -, hv⟩ := Subgroup.exists_conj_eq_mul_of_conj_eq_inv hinv hU u.property
    have h := Subgroup.genus_fixedField_map_conj (Subgroup.zpowers w) v
    rwa [MonoidHom.map_zpowers, MonoidHom.coe_ofClass, MulAut.conj_apply, hv, ← hH] at h
  have key := sum_natCard_mul_two_mul_genus_fixedField_sub_two_eq hF hex _ (hcard ▸ h2U) H hle
    fun σ hσ hσ1 ↦ Subgroup.existsUnique_mem_elim_zpowers_mul hinv hw hwU hσ hσ1
  rw [Fintype.sum_option, h0, Fintype.card_option] at key
  simp only [hs, hg, hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card] at key
  push_cast at key
  -- With `a`, `b`, `d` the genera of the quotients by `U`, `⟨w⟩` and the whole group, divide
  -- `|U| (2a - 2) + |U| · 2 (2b - 2) = |U| (2g - 2) + 2 |U| (2d - 2)` by `2 |U|`.
  have hU0 : (Nat.card U : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hU.pos.ne'
  exact_mod_cast mul_left_cancel₀ hU0 (by linarith :
    (Nat.card U : ℤ) * (genus k (fixedField U) + 2 * genus k (fixedField (Subgroup.zpowers w))) =
      Nat.card U * (genus k F + 2 * genus k (fixedField (U ⊔ Subgroup.zpowers w))))

end TauCeti
