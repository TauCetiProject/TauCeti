/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.MvPowerSeries.GenFun
public import TauCeti.RingTheory.MvPowerSeries.LevelSum
public import TauCeti.RingTheory.PowerSeries.Rational
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Counting vectors by level

An integer vector `a : ι → ℤ` grades the vectors `α : ι → ℕ` by the *level* `L(α) = ∑ᵢ aᵢ αᵢ`.
For a set `G` of such vectors, for instance the lattice points of a rational cone in the nonnegative
orthant, the numbers of elements of `G` of level `r = 0, 1, 2, …` are the coefficients of the
*level series* `G(λ) = ∑ᵣ #{α ∈ G | L(α) = r} λʳ`. The Ehrhart series of a polytope in the
nonnegative orthant is of this form, for the cone over the polytope graded by its height.

Suppose that `G` has finitely many elements below each level. Then the specialization `xᵢ ↦ λ^(aᵢ)`
of the generating function `G(x) = ∑_{γ ∈ G} x^γ` is a Laurent series, and the level series is its
part in degrees `r ≥ 0`. It is the whole specialization if `G` has no element of negative level. The
entries of `a` may be zero or negative, so this is not a substitution into arbitrary power series.

If `G(x) ∏ₖ (1 - x^(βₖ))` is a polynomial for finitely many vectors `βₖ`, then so is
`G(λ) ∏ₖ (1 - λ^(L(βₖ)))`, where a factor with `L(βₖ) ≤ 0` is understood to be `0`. If all `βₖ` have
positive level, then the product `∏ₖ (1 - λ^(L(βₖ)))` has constant coefficient `1`, so it is a
denominator of `G(λ)`. In this case, over a nontrivial ring, `G` has finitely many elements below
each level. Both statements are instances of results on arbitrary multivariate power series, in
`TauCeti.RingTheory.MvPowerSeries.LevelSum`.

If instead a nonzero vector of level at most `0` exists such that translation by it preserves `G`,
then `G(λ)` is rational for a different reason. If this level is negative, the numbers of elements
of each level are eventually periodic, with period its absolute value. If it is `0`, then
`G(λ) = 0`.

If `G` is a finitely generated monoid whose nonzero elements have positive level, then it has
finitely many elements of each level by `AddSubmonoid.FG.finite_degree_eq`.

## Main definitions

* `TauCeti.level a`: the level `L(α) = ∑ᵢ aᵢ αᵢ`, as an additive homomorphism.
* `TauCeti.levelCount a G r`: the number of elements of `G` of level `r`.
* `TauCeti.levelSeries R a G`: the generating function `∑ᵣ levelCount a G r λʳ`.

## Main results

* `TauCeti.levelSum_genFun`: the level sums of the generating function of `G` count its elements.
* `TauCeti.finite_setOf_level_le_of_genFun_mul_prod_eq_coe`: if `G(x) ∏ₖ (1 - x^(βₖ))` is a
  polynomial over a nontrivial ring and all `βₖ` have positive level, then `G` has finitely many
  elements below each level.
* `TauCeti.exists_levelSeries_mul_prod_eq_coe`: if `G(x) ∏ₖ (1 - x^(βₖ))` is a polynomial, then the
  level series of `G` multiplied by `∏ₖ (1 - λ^(L(βₖ)))` is a polynomial.
* `TauCeti.isRational_levelSeries_of_add_mem`: if translation by a nonzero vector of level at most
  `0` preserves `G`, then the level series of `G` is rational.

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
  (`exists_levelSpec_presentation`). The specialization here needs no ambient monoid.
-/

public section

open Finset Polynomial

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

/-- On finitely supported functions, the level is Mathlib's `Finsupp.weight`. -/
theorem weight_eq_level (a : ι → ℤ) (d : ι →₀ ℕ) : Finsupp.weight a d = level a d := by
  simp [level_apply, Finsupp.weight_eq_sum, mul_comm]

/-- The number of elements of level `r` of a set `G` of vectors of natural numbers. It is `0` if
there are infinitely many. -/
noncomputable def levelCount (a : ι → ℤ) (G : Set (ι → ℕ)) (r : ℕ) : ℕ :=
  Nat.card {α // α ∈ G ∧ level a α = r}

theorem levelCount_def (a : ι → ℤ) (G : Set (ι → ℕ)) (r : ℕ) :
    levelCount a G r = Nat.card {α // α ∈ G ∧ level a α = r} :=
  (rfl)

/-- The level count as the number of elements of a set. -/
theorem levelCount_eq_ncard (a : ι → ℤ) (G : Set (ι → ℕ)) (r : ℕ) :
    levelCount a G r = {α | α ∈ G ∧ level a α = r}.ncard := by
  rw [levelCount_def, ← Nat.card_coe_set_eq, Set.coe_ofPred]

@[simp]
theorem levelCount_empty (a : ι → ℤ) (r : ℕ) : levelCount a ∅ r = 0 := by
  simp [levelCount_eq_ncard]

/-- The level counts of disjoint sets with finitely many elements of level `r` add up. -/
theorem levelCount_union {a : ι → ℤ} {A B : Set (ι → ℕ)} (hAB : Disjoint A B) {r : ℕ}
    (hA : {α | α ∈ A ∧ level a α = r}.Finite) (hB : {α | α ∈ B ∧ level a α = r}.Finite) :
    levelCount a (A ∪ B) r = levelCount a A r + levelCount a B r := by
  simp only [levelCount_eq_ncard, Set.mem_union, or_and_right, Set.ofPred_or]
  exact Set.ncard_union_eq (hAB.mono (Set.sep_subset _ _) (Set.sep_subset _ _)) hA hB

/-- The level series `∑ᵣ #{α ∈ G | L(α) = r} λʳ` of a set `G` of vectors of natural numbers. As in
`TauCeti.levelCount`, a level with infinitely many elements contributes `0`. -/
noncomputable def levelSeries (R : Type*) [Semiring R] (a : ι → ℤ) (G : Set (ι → ℕ)) :
    PowerSeries R :=
  PowerSeries.mk fun r => (levelCount a G r : R)

@[simp]
theorem coeff_levelSeries (R : Type*) [Semiring R] (a : ι → ℤ) (G : Set (ι → ℕ)) (r : ℕ) :
    PowerSeries.coeff r (levelSeries R a G) = levelCount a G r :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem levelSeries_empty (R : Type*) [Semiring R] (a : ι → ℤ) : levelSeries R a ∅ = 0 := by
  ext r
  simp

/-- The level series of disjoint sets with finite level sets add up. -/
theorem levelSeries_union (R : Type*) [Semiring R] {a : ι → ℤ} {A B : Set (ι → ℕ)}
    (hAB : Disjoint A B) (hA : ∀ r : ℕ, {α | α ∈ A ∧ level a α = r}.Finite)
    (hB : ∀ r : ℕ, {α | α ∈ B ∧ level a α = r}.Finite) :
    levelSeries R a (A ∪ B) = levelSeries R a A + levelSeries R a B := by
  ext r
  simp [levelCount_union hAB (hA r) (hB r)]

/-- The level series is defined over `ℕ`, and so is compatible with change of coefficients. -/
@[simp]
theorem _root_.RingHom.map_levelSeries {R R' : Type*} [Semiring R] [Semiring R'] (f : R →+* R')
    (a : ι → ℤ) (G : Set (ι → ℕ)) : PowerSeries.map f (levelSeries R a G) = levelSeries R' a G := by
  ext r
  simp

/-- If `G` contains `0` and every other element of `G` has nonzero level, then `0` is the only
element of level `0`. This applies to a submonoid with a grading positive at its nonzero
elements. -/
theorem levelCount_zero_right {a : ι → ℤ} {G : Set (ι → ℕ)} (h0 : 0 ∈ G)
    (ha : ∀ α ∈ G, α ≠ 0 → level a α ≠ 0) : levelCount a G 0 = 1 := by
  rw [levelCount_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, h0, by simp⟩, fun α => Subtype.ext (by_contra fun h => ?_)⟩
  exact ha α α.property.1 h α.property.2

end Defs

/-! ### Translation by a vector of nonpositive level -/

section Translation

variable {ι : Type*} [Fintype ι] {a : ι → ℤ} {G : Set (ι → ℕ)} {α : ι → ℕ}

/-- If translation by a nonzero vector of level `0` preserves `G`, then every level set of `G` is
empty or infinite, so `G` has level series `0`. -/
theorem levelSeries_eq_zero_of_add_mem (R : Type*) [Semiring R] (hα0 : α ≠ 0) (hα : level a α = 0)
    (hadd : ∀ γ ∈ G, α + γ ∈ G) : levelSeries R a G = 0 := by
  ext r
  rw [coeff_levelSeries, map_zero, levelCount_eq_ncard]
  suffices h : {γ | γ ∈ G ∧ level a γ = r}.ncard = 0 by rw [h, Nat.cast_zero]
  -- A finite nonempty level set has a maximal element `γ`, but `α + γ` is a larger one.
  by_contra h
  obtain ⟨γ, hγ⟩ := (Set.finite_of_ncard_ne_zero h).exists_maximal (Set.nonempty_of_ncard_ne_zero h)
  exact hγ.not_gt ⟨hadd γ hγ.prop.1, by simp [hα, hγ.prop.2]⟩
    (lt_add_of_pos_left γ (pos_iff_ne_zero.2 hα0))

/-- If translation by a vector of level `-m ≤ 0` preserves `G`, then the numbers of elements of `G`
of each level are eventually periodic with period `m`. -/
theorem exists_levelCount_add_eq (hadd : ∀ γ ∈ G, α + γ ∈ G) {m : ℕ} (hα : level a α = -m) :
    ∃ N, ∀ r ≥ N, levelCount a G (r + m) = levelCount a G r := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  -- Along a residue class modulo `m`, translation by `α` embeds each level set into the previous
  -- one, so the cardinalities in `ℕ∞` decrease.
  have hN (s : ℕ) := WellFoundedLT.antitone_chain_condition
    (f := fun k : ℕ => {γ | γ ∈ G ∧ level a γ = (s + k * m : ℕ)}.encard) <|
    antitone_nat_of_succ_le fun k => Set.encard_le_encard_of_injOn (f := (α + ·))
      (fun γ ⟨hγ, hγr⟩ => ⟨hadd γ hγ, by rw [map_add, hα, hγr]; push_cast; ring⟩)
      (add_right_injective α).injOn
  choose N hN using hN
  refine ⟨(range m).sup N * m, fun r hr => ?_⟩
  have hk : N (r % m) ≤ r / m :=
    (le_sup (mem_range.2 (r.mod_lt hm))).trans ((Nat.le_div_iff_mul_le hm).2 hr)
  have h := (hN (r % m) (r / m + 1) (by lia)).symm.trans (hN (r % m) (r / m) hk)
  rw [levelCount_eq_ncard, levelCount_eq_ncard]
  simpa [Set.ncard_def, add_mul, ← add_assoc, Nat.mod_add_div'] using congrArg ENat.toNat h

/-- If translation by a nonzero vector of level at most `0` preserves `G`, then the level series of
`G` is rational, where levels with infinitely many elements count as `0`. -/
theorem isRational_levelSeries_of_add_mem (R : Type*) [CommRing R] (hα0 : α ≠ 0)
    (hα : level a α ≤ 0) (hadd : ∀ γ ∈ G, α + γ ∈ G) : (levelSeries R a G).IsRational := by
  obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hα
  obtain rfl | hm0 := m.eq_zero_or_pos
  · simp [levelSeries_eq_zero_of_add_mem R hα0 (by simpa using hm) hadd]
  obtain ⟨N, hN⟩ := exists_levelCount_add_eq hadd hm
  exact PowerSeries.isRational_of_coeff_add_eq (N := N) hm0 fun r hr => by simp [hN r hr]

end Translation

/-! ### Specialization of generating functions -/

section Specialization

/-- The level sums of the generating function of `G` count the elements of `G`. No finiteness is
needed: both sides are `0` at a level with infinitely many elements. -/
theorem levelSum_genFun (R : Type*) [Semiring R] {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (G : Set (ι → ℕ)) (r : ℕ) :
    (MvPowerSeries.genFun R G).levelSum (Finsupp.weight a) r = levelCount a G r := by
  classical
  rw [MvPowerSeries.levelSum_def, ← finsum_comp_equiv Finsupp.equivFunOnFinite.symm,
    levelCount_eq_ncard, ← nsmul_one (A := R), ← Set.finsum_mem_const]
  exact finsum_congr fun α => by
    by_cases hα : α ∈ G <;> simp [MvPowerSeries.coeff_genFun, weight_eq_level, finsum_eq_if, hα]

variable {R : Type*} [CommRing R]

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
  have hfin := MvPowerSeries.hasFiniteSublevels_def.1
    ((MvPowerSeries.hasFiniteSublevels_mul_prod_one_sub_monomial_iff
      (L := Finsupp.weight a) (by simpa [weight_eq_level] using hβ) 1).1
      (h ▸ P.hasFiniteSublevels_coe)) r
  refine (hfin.image Finsupp.equivFunOnFinite).subset fun α hα =>
    ⟨Finsupp.equivFunOnFinite.symm α, ?_, Equiv.apply_symm_apply _ _⟩
  simpa [MvPowerSeries.coeff_genFun, weight_eq_level] using hα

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
  obtain ⟨Q, hQ⟩ := MvPowerSeries.exists_mk_levelSum_mul_prod_eq_coe (Finsupp.weight a) h
  have hG : levelSeries R a G = PowerSeries.mk fun r : ℕ =>
      (MvPowerSeries.genFun R G).levelSum (Finsupp.weight a) r := by
    ext r
    rw [coeff_levelSeries, PowerSeries.coeff_mk, levelSum_genFun]
  exact ⟨Q, by simpa [hG, weight_eq_level] using hQ⟩

end Specialization

end TauCeti
