/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.GroupTheory.Index.Basic

/-!
# Products of character sums over different subgroups

For finite subgroups `A` and `B` of a group `G` and a multiplicative character `χ : G →* k`, this
file computes the product of the character sums `∑_{a ∈ A} χ(a) a` and `∑_{b ∈ B} χ(b) b` in the
group algebra `k[G]`, and the product of three such sums when the middle subgroup lies in the
product set of the outer two.

Each element of the product set `AB` is a product `ab` in exactly `|A ∩ B|` ways, so the
coefficient of `g` in the product of the two sums is `|A ∩ B| χ(g)` on `AB` and zero elsewhere
(`TauCeti.subgroupCharSum_mul_subgroupCharSum_coeff`). When `AB` is a subgroup `W`, this says that
the product is `|A ∩ B|` times the character sum of `W`
(`TauCeti.subgroupCharSum_mul_subgroupCharSum`). Dividing by the subgroup orders, the normalized
sums `e_H = |H|⁻¹ ∑_{h ∈ H} χ(h) h` satisfy the **factorization** `e_A e_B = e_W`.

For subgroups `U`, `V` and an element `g = uv` of the product set `UV`, the translation laws of
the two sums give `(∑_U) g (∑_V) = χ(g⁻¹) (∑_U)(∑_V)`. Summing over a subgroup `W` contained in
`UV` gives `(∑_U)(∑_W)(∑_V) = |W| (∑_U)(∑_V)`, and for the normalized sums the **betweenness
identity** `e_U e_W e_V = e_U e_V`, whenever `|W|` is invertible in `k`. This covers the case
`W = (W ∩ U)(W ∩ V)`.

The identities for the sums themselves hold over every (commutative) semiring, with no
denominators. The normalized forms are stated for `Ring.inverse |H| • ∑_{h ∈ H} χ(h) h` over a
commutative semiring, which is the normalized sum in a coefficient ring such as `ℤ[1/p]` when the
subgroups are `p`-groups, and restated for the subgroup average
`TauCeti.groupAlgebraSubgroupAverage`, the case of the trivial character.

These identities among the averaging idempotents of unipotent radicals enter the comparison of
Harish-Chandra induction through two parabolic subgroups `P = LU` and `Q = LV` with a common Levi
complement `L` (Howlett–Lehrer, Dipper–Du): there right multiplication by `e_U e_V` maps the left
ideal `k[G] e_U` to `k[G] e_V`, and the products of averages that arise are reduced by the
factorization and betweenness identities.

## Main results

* `TauCeti.subgroupCharSum_mul_subgroupCharSum_coeff`: the coefficients of the product of two
  character sums;
* `TauCeti.subgroupCharSum_mul_subgroupCharSum`: the product of the character sums of `A` and `B`
  is `|A ∩ B|` times the character sum of `W`, when `AB = W`;
* `TauCeti.subgroupCharSum_mul_single_mul_subgroupCharSum`: the translation law for an element of
  the product set `UV` between the character sums of `U` and `V`;
* `TauCeti.subgroupCharSum_mul_subgroupCharSum_mul_subgroupCharSum`: the character sum of a
  subgroup `W ⊆ UV` between those of `U` and `V` contributes the factor `|W|`;
* `TauCeti.ringInverse_natCard_smul_subgroupCharSum_mul` and
  `TauCeti.groupAlgebraSubgroupAverage_mul_groupAlgebraSubgroupAverage`: the factorization
  `e_A e_B = e_W` when `AB = W`;
* `TauCeti.ringInverse_natCard_smul_subgroupCharSum_mul_mul` and
  `TauCeti.groupAlgebraSubgroupAverage_mul_mul`: the betweenness identity `e_U e_W e_V = e_U e_V`
  when `W ⊆ UV` and `|W|` is invertible.

## References

* R. B. Howlett and G. I. Lehrer, *On Harish-Chandra induction and restriction for modules of
  Levi subgroups*, J. Algebra **165** (1994), 172–183.
* R. Dipper and J. Du, *Harish-Chandra vertices*, J. reine angew. Math. **437** (1993), 101–130.
-/

public section

namespace TauCeti

open scoped Pointwise

section Semiring

variable {k G : Type*} [Semiring k] [Group G] (χ : G →* k)

/-- The coefficient of `g` in the product of the character sums of two finite subgroups `A` and
`B` is `|A ∩ B| χ(g)` if `g` lies in the product set `AB`, and zero otherwise: an element of `AB`
is a product `ab` with `a ∈ A` and `b ∈ B` in exactly `|A ∩ B|` ways. -/
@[simp]
theorem subgroupCharSum_mul_subgroupCharSum_coeff (A B : Subgroup G) [Fintype A] [Fintype B]
    [DecidablePred (· ∈ (A : Set G) * (B : Set G))] (g : G) :
    (subgroupCharSum χ A * subgroupCharSum χ B).coeff g =
      if g ∈ (A : Set G) * (B : Set G) then Nat.card ↥(A ⊓ B) • χ g else 0 := by
  classical
  have hprod : subgroupCharSum χ A * subgroupCharSum χ B =
      ∑ p : A × B, MonoidAlgebra.single ((p.1 : G) * p.2) (χ ((p.1 : G) * p.2)) := by
    simp [subgroupCharSum_def, Finset.sum_mul_sum, Fintype.sum_prod_type,
      MonoidAlgebra.smul_single]
  rw [hprod, MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hg
  · -- The pairs `(a, b)` with `ab = g` are counted by `Subgroup.card_filter_mul_eq_natCard_inf`.
    obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := Set.mem_mul.1 hg
    rw [← Subgroup.card_filter_mul_eq_natCard_inf ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩, ← Finset.sum_const,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [@eq_comm _ (a₀ * b₀)]
      split_ifs with hp <;> simp [hp]
  · exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.2 fun hp ↦
      absurd (hp ▸ Set.mul_mem_mul p.1.property p.2.property) hg

/-- If the product set `AB` of two finite subgroups is a subgroup `W`, then the product of the
character sums of `A` and `B` is `|A ∩ B|` times the character sum of `W`. For `A = B = W` this
is `TauCeti.subgroupCharSum_mul_self`. -/
theorem subgroupCharSum_mul_subgroupCharSum {A B W : Subgroup G} [Fintype A] [Fintype B]
    [Fintype W] (h : (A : Set G) * (B : Set G) = W) :
    subgroupCharSum χ A * subgroupCharSum χ B = Nat.card ↥(A ⊓ B) • subgroupCharSum χ W := by
  classical
  ext g
  simp only [subgroupCharSum_mul_subgroupCharSum_coeff, h, SetLike.mem_coe,
    MonoidAlgebra.coeff_smul, smul_apply, subgroupCharSum_coeff, smul_ite, smul_zero]

end Semiring

section CommSemiring

variable {k G : Type*} [CommSemiring k] [Group G] (χ : G →* k)

/-- An element `g` of the product set `UV` placed between the character sums of `U` and `V`
scales their product by `χ(g⁻¹)`. This combines the translation laws
`TauCeti.subgroupCharSum_mul_single` and `TauCeti.single_mul_subgroupCharSum`, which treat the
elements of `U` on the right and of `V` on the left. -/
theorem subgroupCharSum_mul_single_mul_subgroupCharSum {U V : Subgroup G} [Fintype U]
    [Fintype V] {g : G} (hg : g ∈ (U : Set G) * (V : Set G)) :
    subgroupCharSum χ U * MonoidAlgebra.single g 1 * subgroupCharSum χ V =
      χ g⁻¹ • (subgroupCharSum χ U * subgroupCharSum χ V) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.1 hg
  calc subgroupCharSum χ U * MonoidAlgebra.single (u * v) 1 * subgroupCharSum χ V
      = subgroupCharSum χ U * MonoidAlgebra.single u 1 *
          (MonoidAlgebra.single v 1 * subgroupCharSum χ V) := by
        rw [← mul_assoc, mul_assoc _ (MonoidAlgebra.single u 1),
          MonoidAlgebra.single_mul_single, mul_one]
    _ = χ (u * v)⁻¹ • (subgroupCharSum χ U * subgroupCharSum χ V) := by
        rw [subgroupCharSum_mul_single χ U ⟨u, hu⟩, single_mul_subgroupCharSum χ V ⟨v, hv⟩,
          smul_mul_smul_comm, mul_inv_rev, map_mul, mul_comm]

/-- If a finite subgroup `W` is contained in the product set `UV`, then its character sum between
those of `U` and `V` contributes only the factor `|W|`. -/
theorem subgroupCharSum_mul_subgroupCharSum_mul_subgroupCharSum {U V W : Subgroup G}
    [Fintype U] [Fintype V] [Fintype W] (h : (W : Set G) ⊆ (U : Set G) * (V : Set G)) :
    subgroupCharSum χ U * subgroupCharSum χ W * subgroupCharSum χ V =
      Nat.card W • (subgroupCharSum χ U * subgroupCharSum χ V) := by
  have hterm (w : W) :
      subgroupCharSum χ U * χ (w : G) • MonoidAlgebra.of k G (w : G) * subgroupCharSum χ V =
        subgroupCharSum χ U * subgroupCharSum χ V := by
    rw [MonoidAlgebra.of_apply, mul_smul_comm, smul_mul_assoc,
      subgroupCharSum_mul_single_mul_subgroupCharSum χ (h w.property)]
    simp [smul_smul, ← map_mul]
  rw [subgroupCharSum_def χ W, Finset.mul_sum, Finset.sum_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- **Factorization of normalized character sums.** If the product set `AB` of two finite
subgroups is a subgroup `W`, then the normalized character sums satisfy `e_A e_B = e_W`. No
invertibility is assumed: if `|A|` or `|B|` is not a unit of `k` then neither is `|W|`, and both
sides vanish. -/
theorem ringInverse_natCard_smul_subgroupCharSum_mul {A B W : Subgroup G} [Fintype A]
    [Fintype B] [Fintype W] (h : (A : Set G) * (B : Set G) = W) :
    Ring.inverse (Nat.card A : k) • subgroupCharSum χ A *
        Ring.inverse (Nat.card B : k) • subgroupCharSum χ B =
      Ring.inverse (Nat.card W : k) • subgroupCharSum χ W := by
  have hcard : (Nat.card A : k) * Nat.card B = Nat.card W * Nat.card ↥(A ⊓ B) := by
    have hAB := card_mul_mul_card_inf A B
    rw [h] at hAB
    exact_mod_cast congrArg (Nat.cast : ℕ → k) hAB.symm
  have hscalar : Ring.inverse (Nat.card A : k) * Ring.inverse (Nat.card B : k) *
      Nat.card ↥(A ⊓ B) = Ring.inverse (Nat.card W : k) := by
    rw [mul_comm (Ring.inverse (Nat.card A : k)), ← Ring.mul_inverse_rev, hcard,
      Ring.mul_inverse_rev]
    by_cases hd : IsUnit (Nat.card ↥(A ⊓ B) : k)
    · rw [mul_right_comm, Ring.inverse_mul_cancel _ hd, one_mul]
    · -- `A ∩ B` is a subgroup of `W`, so `|W|` is not a unit either.
      have hle : A ⊓ B ≤ W := inf_le_left.trans <| SetLike.coe_subset_coe.1 <|
        h ▸ Set.subset_mul_left (A : Set G) B.one_mem
      have hW : ¬IsUnit (Nat.card W : k) := fun hW ↦
        hd (isUnit_natCard_of_le hle hW)
      rw [Ring.inverse_non_unit _ hd, Ring.inverse_non_unit _ hW, zero_mul, zero_mul]
  rw [smul_mul_smul_comm, subgroupCharSum_mul_subgroupCharSum χ h, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, hscalar]

/-- **Betweenness for normalized character sums.** If a finite subgroup `W` of invertible order is
contained in the product set `UV`, then `e_U e_W e_V = e_U e_V` for the normalized character sums.
This applies when `W = (W ∩ U)(W ∩ V)`.

The invertibility of `|W|` cannot be dropped: over a field of characteristic `2`, take two Sylow
`3`-subgroups `U`, `V` of the alternating group on four letters and `W` generated by an involution
in `UV`; then `e_W = 0` but `e_U e_V ≠ 0`. -/
theorem ringInverse_natCard_smul_subgroupCharSum_mul_mul {U V W : Subgroup G} [Fintype U]
    [Fintype V] [Fintype W] (hW : IsUnit (Nat.card W : k))
    (h : (W : Set G) ⊆ (U : Set G) * (V : Set G)) :
    Ring.inverse (Nat.card U : k) • subgroupCharSum χ U *
          Ring.inverse (Nat.card W : k) • subgroupCharSum χ W *
        Ring.inverse (Nat.card V : k) • subgroupCharSum χ V =
      Ring.inverse (Nat.card U : k) • subgroupCharSum χ U *
        Ring.inverse (Nat.card V : k) • subgroupCharSum χ V := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    subgroupCharSum_mul_subgroupCharSum_mul_subgroupCharSum χ h, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, mul_right_comm (Ring.inverse (Nat.card U : k)),
    Ring.inverse_mul_cancel_right _ _ hW]

end CommSemiring

section SubgroupAverage

variable {G : Type*} [Group G] (k : Type*) [CommSemiring k]

/-- **Factorization of subgroup averages.** If the product set `AB` of two finite subgroups is a
subgroup `W`, then the average of `W` is the product of the averages of `A` and `B`. -/
theorem groupAlgebraSubgroupAverage_mul_groupAlgebraSubgroupAverage {A B W : Subgroup G}
    [Fintype A] [Fintype B] [Fintype W] (h : (A : Set G) * (B : Set G) = W) :
    groupAlgebraSubgroupAverage k A * groupAlgebraSubgroupAverage k B =
      groupAlgebraSubgroupAverage k W := by
  simpa only [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum] using
    ringInverse_natCard_smul_subgroupCharSum_mul (1 : G →* k) h

variable {H K : Subgroup G} [Fintype H] [Fintype K]

/-- Averaging over the smaller subgroup first leaves the larger average unchanged. -/
theorem groupAlgebraSubgroupAverage_mul_of_le (h : H ≤ K) :
    groupAlgebraSubgroupAverage k K * groupAlgebraSubgroupAverage k H =
      groupAlgebraSubgroupAverage k K := by
  apply groupAlgebraSubgroupAverage_mul_groupAlgebraSubgroupAverage
  rw [← Subgroup.coe_mul_of_right_le_normalizer_left K H (h.trans K.le_normalizer),
    sup_eq_left.mpr h]

/-- The larger average also absorbs the smaller average on the left. -/
theorem mul_groupAlgebraSubgroupAverage_of_le (h : H ≤ K) :
    groupAlgebraSubgroupAverage k H * groupAlgebraSubgroupAverage k K =
      groupAlgebraSubgroupAverage k K := by
  apply groupAlgebraSubgroupAverage_mul_groupAlgebraSubgroupAverage
  rw [← Subgroup.coe_mul_of_left_le_normalizer_right H K (h.trans K.le_normalizer),
    sup_eq_right.mpr h]

variable {k} in
/-- **Betweenness for subgroup averages.** If a finite subgroup `W` whose order is a unit of `k`
is contained in the product set `UV`, then the average of `W` is absorbed between the averages of
`U` and `V`. This applies when `W = (W ∩ U)(W ∩ V)`. -/
theorem groupAlgebraSubgroupAverage_mul_mul {U V W : Subgroup G} [Fintype U] [Fintype V]
    [Fintype W] (hW : IsUnit (Nat.card W : k)) (h : (W : Set G) ⊆ (U : Set G) * (V : Set G)) :
    groupAlgebraSubgroupAverage k U * groupAlgebraSubgroupAverage k W *
        groupAlgebraSubgroupAverage k V =
      groupAlgebraSubgroupAverage k U * groupAlgebraSubgroupAverage k V := by
  simpa only [groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum] using
    ringInverse_natCard_smul_subgroupCharSum_mul_mul (1 : G →* k) hW h

end SubgroupAverage

end TauCeti
