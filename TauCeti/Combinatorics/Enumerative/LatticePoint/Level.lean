/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.MvPowerSeries.GenFun
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Counting vectors by level

An integer vector `a : ι → ℤ` grades the vectors `α : ι → ℕ` by the *level* `L(α) = ∑ᵢ aᵢ αᵢ`.
For a set `G` of such vectors, for instance the lattice points of a rational cone in the nonnegative
orthant, the numbers of elements of `G` of level `r = 0, 1, 2, …` are the coefficients of the
*level series* `G(λ) = ∑ᵣ #{α ∈ G | L(α) = r} λʳ`. The Ehrhart series of a polytope in the
nonnegative orthant is of this form, for the cone over the polytope graded by its height.

The level series arises from the generating function `G(x) = ∑_{γ ∈ G} x^γ` by the substitution
`xᵢ ↦ λ^(aᵢ)`. The entries of `a` may be zero or negative, so this is not a substitution into
arbitrary power series. It makes sense if `G(x) ∏ₖ (1 - x^(βₖ))` is a polynomial for finitely many
vectors `βₖ` of positive level. Then `G(λ) ∏ₖ (1 - λ^(L(βₖ)))` is a polynomial too, and over a
nontrivial ring `G` has finitely many elements below each level. This is proved one factor at a
time, since multiplication by `1 - x^β` multiplies the level series by `1 - λ^(L(β))` up to a
polynomial.

If `G` is a finitely generated monoid whose nonzero elements have positive level, then it has
finitely many elements of each level by `AddSubmonoid.FG.finite_degree_eq`.

## Main definitions

* `TauCeti.level a`: the level `L(α) = ∑ᵢ aᵢ αᵢ`, as an additive homomorphism.
* `TauCeti.levelCount a G r`: the number of elements of `G` of level `r`.
* `TauCeti.levelSeries R a G`: the generating function `∑ᵣ levelCount a G r λʳ`.

## Main results

* `TauCeti.finite_setOf_level_le_of_genFun_mul_prod_eq_coe`: if all `βₖ` have positive level, then
  `G` has finitely many elements below each level.
* `TauCeti.exists_levelSeries_mul_prod_eq_coe`: a denominator `∏ₖ (1 - x^(βₖ))` of the
  generating function of `G` gives the denominator `∏ₖ (1 - λ^(L(βₖ)))` of its level series.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, Lemma 4.5.17.
* M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015,
  Lemma 3.10.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/LevelSpecialization.lean` proves the specialization of the
  generating function of a subset of a monoid along a positive grading, over `ℤ`
  (`exists_levelSpec_presentation`). The proof here shares its comparison of the series after
  multiplication by `x^β`, needs no ambient monoid, and removes the factors one at a time.
-/

public section

open Finset Function Polynomial

namespace TauCeti

/-! ### Levels -/

section Defs

variable {ι : Type*} [Fintype ι]

/-- The level `∑ᵢ aᵢ αᵢ` of a vector `α` of natural numbers, for the grading given by the integer
vector `a`. -/
def level (a : ι → ℤ) : (ι → ℕ) →+ ℤ :=
  (Fintype.linearCombination ℕ a).toAddMonoidHom

theorem level_apply (a : ι → ℤ) (α : ι → ℕ) : level a α = ∑ i, a i * α i := by
  simp [level, Fintype.linearCombination_apply, mul_comm]

/-- The number of elements of level `r` of a set `G` of vectors of natural numbers. It is `0` if
there are infinitely many. -/
noncomputable def levelCount (a : ι → ℤ) (G : Set (ι → ℕ)) (r : ℕ) : ℕ :=
  Nat.card {α // α ∈ G ∧ level a α = r}

theorem levelCount_def (a : ι → ℤ) (G : Set (ι → ℕ)) (r : ℕ) :
    levelCount a G r = Nat.card {α // α ∈ G ∧ level a α = r} :=
  (rfl)

/-- The level series `∑ᵣ #{α ∈ G | L(α) = r} λʳ` of a set `G` of vectors of natural numbers. As in
`TauCeti.levelCount`, a level with infinitely many elements contributes `0`. -/
noncomputable def levelSeries (R : Type*) [Semiring R] (a : ι → ℤ) (G : Set (ι → ℕ)) :
    PowerSeries R :=
  PowerSeries.mk fun r => (levelCount a G r : R)

@[simp]
theorem coeff_levelSeries (R : Type*) [Semiring R] (a : ι → ℤ) (G : Set (ι → ℕ)) (r : ℕ) :
    PowerSeries.coeff r (levelSeries R a G) = levelCount a G r :=
  PowerSeries.coeff_mk _ _

/-- The level series is defined over `ℕ`, and so is compatible with change of coefficients. -/
@[simp]
theorem map_levelSeries {R R' : Type*} [Semiring R] [Semiring R'] (f : R →+* R') (a : ι → ℤ)
    (G : Set (ι → ℕ)) : PowerSeries.map f (levelSeries R a G) = levelSeries R' a G := by
  ext r
  simp

end Defs

/-! ### Positive gradings -/

section Positive

variable {ι : Type*} [Fintype ι] {a : ι → ℤ} {S : AddSubmonoid (ι → ℕ)}

/-- Under a positive grading, `0` is the only element of level `0`. -/
theorem levelCount_zero_right (ha : ∀ α ∈ S, α ≠ 0 → 0 < level a α) : levelCount a S 0 = 1 := by
  rw [levelCount_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, zero_mem S, by simp⟩, fun α => Subtype.ext (by_contra fun h => ?_)⟩
  exact (ha α α.property.1 h).ne' α.property.2

end Positive

/-! ### Specialization of generating functions -/

section Specialization

variable {R σ : Type*} [CommRing R] (L : (σ →₀ ℕ) →+ ℤ)

/-- The sums of the coefficients of `F` over the exponents of level `r`. -/
private noncomputable def levelSum (F : MvPowerSeries σ R) (r : ℤ) : R :=
  ∑ᶠ d, if L d = r then MvPowerSeries.coeff d F else 0

/-- The condition that `F` has finitely many exponents below each level. -/
private def FiniteBelow (F : MvPowerSeries σ R) : Prop :=
  ∀ r : ℤ, {d | MvPowerSeries.coeff d F ≠ 0 ∧ L d ≤ r}.Finite

variable {L} {F : MvPowerSeries σ R} {β : σ →₀ ℕ}

private theorem FiniteBelow.finite_support (hF : FiniteBelow L F) (r : ℤ) :
    (support fun d => if L d = r then MvPowerSeries.coeff d F else 0).Finite :=
  (hF r).subset fun d hd => by
    simp only [mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    exact ⟨hd.2, hd.1.le⟩

private theorem FiniteBelow.mul_monomial (hF : FiniteBelow L F) :
    FiniteBelow L (F * MvPowerSeries.monomial β 1) := fun r =>
  ((hF (r - L β)).image (· + β)).subset fun d ⟨hd, hdr⟩ => by
    rw [MvPowerSeries.coeff_mul_monomial, ne_eq, ite_eq_right_iff, not_forall, mul_one] at hd
    obtain ⟨hβ, hd⟩ := hd
    obtain ⟨e, rfl⟩ := exists_add_of_le hβ
    rw [add_tsub_cancel_left] at hd
    rw [map_add] at hdr
    exact ⟨e, ⟨hd, by lia⟩, add_comm _ _⟩

private theorem FiniteBelow.mul_one_sub_monomial (hF : FiniteBelow L F) :
    FiniteBelow L (F * (1 - MvPowerSeries.monomial β 1)) := fun r =>
  ((hF r).union (hF.mul_monomial (β := β) r)).subset fun d ⟨hd, hdr⟩ => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, hdr, and_true, not_or, not_not] at h
    exact hd (by rw [mul_sub, mul_one, map_sub, h.1, h.2, sub_zero])

/-- If `L β > 0`, then every exponent of `F` is the sum of an exponent of `F (1 - x^β)` and a
multiple of `β`. -/
private theorem FiniteBelow.of_mul_one_sub_monomial (hβ : 0 < L β)
    (h : FiniteBelow L (F * (1 - MvPowerSeries.monomial β 1))) : FiniteBelow L F := by
  classical
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp at hβ
  let g : MvPowerSeries σ R := fun u => if u ∈ AddSubmonoid.multiples β then 1 else 0
  have hg (u) : MvPowerSeries.coeff u g = if u ∈ AddSubmonoid.multiples β then 1 else 0 :=
    MvPowerSeries.coeff_apply _ _
  have hF : F * (1 - MvPowerSeries.monomial β 1) * g = F := by
    rw [mul_assoc, mul_comm _ g, (MvPowerSeries.mul_one_sub_monomial_eq_one_iff hβ0).2 hg, mul_one]
  intro r
  refine ((h r).biUnion fun e _ => ((Set.finite_Iic (r - L e).toNat).image
    fun k => e + k • β)).subset fun d ⟨hd, hdr⟩ => ?_
  rw [← hF, MvPowerSeries.coeff_mul] at hd
  obtain ⟨⟨e, u⟩, heu, hne⟩ := exists_ne_zero_of_sum_ne_zero hd
  obtain rfl := mem_antidiagonal.1 heu
  have hu : u ∈ AddSubmonoid.multiples β := by
    by_contra hu
    simp [hg, hu] at hne
  obtain ⟨k, rfl⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 hu
  have he := left_ne_zero_of_mul hne
  rw [map_add, map_nsmul, nsmul_eq_mul] at hdr
  have : (k : ℤ) ≤ k * L β := le_mul_of_one_le_right (by lia) hβ
  exact Set.mem_biUnion (x := e) ⟨he, by lia⟩ ⟨k, by simp only [Set.mem_Iic]; lia, rfl⟩

private theorem levelSum_mul_monomial (F : MvPowerSeries σ R) (r : ℤ) :
    levelSum L (F * MvPowerSeries.monomial β 1) r = levelSum L F (r - L β) := by
  have hsupp : (support fun d => if L d = r then
      MvPowerSeries.coeff d (F * MvPowerSeries.monomial β 1) else 0) ⊆ Set.range (· + β) := by
    intro d hd
    by_cases hβd : β ≤ d
    · exact ⟨d - β, tsub_add_cancel_of_le hβd⟩
    · simp [MvPowerSeries.coeff_mul_monomial, hβd] at hd
  rw [levelSum, levelSum, ← finsum_mem_univ, ← finsum_mem_inter_support, Set.univ_inter,
    ← Set.inter_eq_self_of_subset_right hsupp, finsum_mem_inter_support,
    finsum_mem_range (add_left_injective β)]
  exact finsum_congr fun e => by
    simp [MvPowerSeries.coeff_add_mul_monomial, eq_sub_iff_add_eq]

/-- Multiplication by `1 - x^β` multiplies the series of the level sums by `1 - λ^(L β)`, up to a
polynomial: the exponents `d` of `F` with `L d < 0 ≤ L (d + β)` contribute to finitely many
coefficients. -/
private theorem FiniteBelow.exists_mk_levelSum_mul_one_sub_monomial (hF : FiniteBelow L F)
    (hβ : 0 ≤ L β) :
    ∃ Q : R[X], (PowerSeries.mk fun r : ℕ => levelSum L F r) * (1 - PowerSeries.X ^ (L β).toNat) =
      (PowerSeries.mk fun r : ℕ =>
        levelSum L (F * (1 - MvPowerSeries.monomial β 1)) r) + (Q : PowerSeries R) := by
  have hsub (r : ℤ) : levelSum L (F * (1 - MvPowerSeries.monomial β 1)) r =
      levelSum L F r - levelSum L F (r - L β) := by
    rw [← levelSum_mul_monomial, levelSum, levelSum, levelSum,
      ← finsum_sub_distrib (hF.finite_support r) (hF.mul_monomial.finite_support r)]
    exact finsum_congr fun d => by split_ifs <;> simp [mul_sub]
  obtain ⟨Q, -, hQ⟩ := PowerSeries.exists_degree_lt_coe_eq (d₀ := (L β).toNat)
    ((PowerSeries.mk fun r : ℕ => levelSum L F r) * (1 - PowerSeries.X ^ (L β).toNat) -
      PowerSeries.mk fun r : ℕ => levelSum L (F * (1 - MvPowerSeries.monomial β 1)) r)
    fun r hr => by
      have hrβ : ((r - (L β).toNat : ℕ) : ℤ) = r - L β := by lia
      rw [mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_mul_X_pow', ite_eq_left hr]
      simp only [PowerSeries.coeff_mk, hsub, hrβ, sub_self]
  exact ⟨Q, by rw [hQ, add_sub_cancel]⟩

private theorem coe_prod_one_sub_X_pow {κ : Type*} (C : Finset κ) (n : κ → ℕ) :
    ((∏ k ∈ C, (1 - X ^ n k) : R[X]) : PowerSeries R) = ∏ k ∈ C, (1 - PowerSeries.X ^ n k) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp

/-- If `F ∏ₖ (1 - x^(βₖ))` is a polynomial and all `βₖ` have positive level, then `F` has finitely
many exponents below each level, and the series of its level sums multiplied by
`∏ₖ (1 - λ^(L βₖ))` is a polynomial. -/
private theorem finiteBelow_and_exists_mk_levelSum_mul_prod_eq_coe {κ : Type*} (C : Finset κ)
    {β : κ → σ →₀ ℕ} (hβ : ∀ k ∈ C, 0 < L (β k)) {P : MvPolynomial σ R}
    (h : F * ∏ k ∈ C, (1 - MvPowerSeries.monomial (β k) 1) = P) :
    FiniteBelow L F ∧ ∃ Q : R[X], (PowerSeries.mk fun r : ℕ => levelSum L F r) *
      ∏ k ∈ C, (1 - PowerSeries.X ^ (L (β k)).toNat) = Q := by
  classical
  induction C using Finset.induction_on generalizing F with
  | empty =>
    rw [prod_empty, mul_one] at h
    subst h
    have hmem {d} (hd : MvPowerSeries.coeff d (P : MvPowerSeries σ R) ≠ 0) : d ∈ P.support := by
      rwa [MvPolynomial.coeff_coe, ← MvPolynomial.mem_support_iff] at hd
    refine ⟨fun r => P.support.finite_toSet.subset fun d hd => hmem hd.1, ?_⟩
    obtain ⟨Q, -, hQ⟩ := PowerSeries.exists_degree_lt_coe_eq
      (PowerSeries.mk fun r : ℕ => levelSum L (P : MvPowerSeries σ R) r)
      (d₀ := P.support.sup (fun d => (L d).toNat) + 1) fun r hr => by
        rw [PowerSeries.coeff_mk, levelSum]
        refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
        rw [ite_eq_right_iff]
        refine fun hdr => by_contra fun hd => ?_
        have := le_sup (f := fun d => (L d).toNat) (hmem hd)
        lia
    exact ⟨Q, by rw [prod_empty, mul_one, hQ]⟩
  | insert k C hk ih =>
    rw [forall_mem_insert] at hβ
    rw [prod_insert hk, ← mul_assoc] at h
    obtain ⟨hfin, Q, hQ⟩ := ih hβ.2 h
    have hF := hfin.of_mul_one_sub_monomial hβ.1
    obtain ⟨Q', hQ'⟩ := hF.exists_mk_levelSum_mul_one_sub_monomial hβ.1.le
    refine ⟨hF, Q + Q' * ∏ k ∈ C, (1 - X ^ (L (β k)).toNat), ?_⟩
    rw [prod_insert hk, ← mul_assoc, hQ', add_mul, hQ]
    rw [Polynomial.coe_add, Polynomial.coe_mul, coe_prod_one_sub_X_pow]

/-- The level sums of the generating function of `G` count its elements. -/
private theorem FiniteBelow.levelSum_genFun {ι : Type*} [Fintype ι] {a : ι → ℤ} {G : Set (ι → ℕ)}
    (hG : FiniteBelow ((level a).comp (FunLike.coeAddMonoidHom (ι →₀ ℕ)))
      (MvPowerSeries.genFun R G)) (r : ℕ) :
    levelSum ((level a).comp (FunLike.coeAddMonoidHom (ι →₀ ℕ))) (MvPowerSeries.genFun R G) r =
      levelCount a G r := by
  classical
  nontriviality R
  have hfin := hG.finite_support r
  have hmem (d : ι →₀ ℕ) : d ∈ hfin.toFinset ↔ ⇑d ∈ G ∧ level a d = r := by
    simp [MvPowerSeries.coeff_genFun, and_comm]
  rw [levelSum, finsum_eq_sum _ hfin, levelCount_def,
    Nat.subtype_card (hfin.toFinset.map Finsupp.equivFunOnFinite.toEmbedding), card_map,
    card_eq_sum_ones, Nat.cast_sum]
  · refine sum_congr rfl fun d hd => ?_
    have := (hmem d).1 hd
    simp [MvPowerSeries.coeff_genFun, this.1, this.2]
  · intro α
    rw [mem_map_equiv, hmem, Finsupp.coe_equivFunOnFinite_symm]

/-- Suppose that the generating function of a set `G` of vectors of natural numbers, over a
nontrivial ring, multiplied by `∏ₖ (1 - x^(βₖ))` is a polynomial, for a finite family of vectors
`βₖ` of positive level. Then `G` has finitely many elements below each level. -/
theorem finite_setOf_level_le_of_genFun_mul_prod_eq_coe [Nontrivial R] {ι κ : Type*} [Fintype ι]
    {a : ι → ℤ} {G : Set (ι → ℕ)} {C : Finset κ} {β : κ → ι → ℕ} (hβ : ∀ k ∈ C, 0 < level a (β k))
    {P : MvPolynomial ι R}
    (h : MvPowerSeries.genFun R G *
      ∏ k ∈ C, (1 - MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (β k)) 1) = P) (r : ℤ) :
    {α | α ∈ G ∧ level a α ≤ r}.Finite := by
  classical
  have hfin := (finiteBelow_and_exists_mk_levelSum_mul_prod_eq_coe
    (L := (level a).comp (FunLike.coeAddMonoidHom (ι →₀ ℕ))) C (by simpa using hβ) h).1 r
  refine (hfin.image Finsupp.equivFunOnFinite).subset fun α hα =>
    ⟨Finsupp.equivFunOnFinite.symm α, ?_, Equiv.apply_symm_apply _ _⟩
  simpa [MvPowerSeries.coeff_genFun] using hα

/-- **Specialization of a generating function to levels**: if the generating function of a set `G`
of vectors of natural numbers multiplied by `∏ₖ (1 - x^(βₖ))`, for a finite family of vectors `βₖ`,
is a polynomial, then the level series of `G` multiplied by `∏ₖ (1 - λ^(L(βₖ)))` is a polynomial.

The factor `1 - λ^(L(βₖ))` is understood to be `0` if `L(βₖ) ≤ 0`, so the statement has content only
if all `βₖ` have positive level. In that case, over a nontrivial ring, the level sets of
`G` are finite by `TauCeti.finite_setOf_level_le_of_genFun_mul_prod_eq_coe`. -/
theorem exists_levelSeries_mul_prod_eq_coe {ι κ : Type*} [Fintype ι] (a : ι → ℤ) {G : Set (ι → ℕ)}
    {C : Finset κ} {β : κ → ι → ℕ} {P : MvPolynomial ι R}
    (h : MvPowerSeries.genFun R G *
      ∏ k ∈ C, (1 - MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (β k)) 1) = P) :
    ∃ Q : R[X], levelSeries R a G *
      ((∏ k ∈ C, (1 - X ^ (level a (β k)).toNat) : R[X]) : PowerSeries R) = Q := by
  classical
  by_cases hβ : ∀ k ∈ C, 0 < level a (β k)
  · obtain ⟨hfin, Q, hQ⟩ := finiteBelow_and_exists_mk_levelSum_mul_prod_eq_coe
      (L := (level a).comp (FunLike.coeAddMonoidHom (ι →₀ ℕ))) C (by simpa using hβ) h
    have hG : levelSeries R a G = PowerSeries.mk fun r : ℕ =>
        levelSum ((level a).comp (FunLike.coeAddMonoidHom (ι →₀ ℕ)))
          (MvPowerSeries.genFun R G) r := by
      ext r
      rw [coeff_levelSeries, PowerSeries.coeff_mk, hfin.levelSum_genFun]
    refine ⟨Q, ?_⟩
    rw [hG, ← hQ, coe_prod_one_sub_X_pow]
    simp
  · push Not at hβ
    obtain ⟨k, hk, hk0⟩ := hβ
    exact ⟨0, by rw [prod_eq_zero hk (by simp [Int.toNat_of_nonpos hk0])]; simp⟩

end Specialization

end TauCeti
