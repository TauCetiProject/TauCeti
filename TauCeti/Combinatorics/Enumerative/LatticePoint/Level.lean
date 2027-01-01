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
import TauCeti.RingTheory.PowerSeries.Basic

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
then `G(λ)` is rational for a different reason: along each residue class modulo the absolute value
of this level, the numbers of elements are eventually constant.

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
  rw [coeff_levelSeries, map_zero, levelCount_def]
  rcases isEmpty_or_nonempty {γ // γ ∈ G ∧ level a γ = r} with h | ⟨γ, hγ, hγr⟩
  · simp
  have hmem (k : ℕ) : k • α + γ ∈ G ∧ level a (k • α + γ) = r := by
    have h : Set.MapsTo (α + ·) G G := hadd
    exact ⟨by simpa only [add_left_iterate] using h.iterate k hγ,
      by rw [map_add, map_nsmul, hα, smul_zero, zero_add, hγr]⟩
  have : Infinite {γ // γ ∈ G ∧ level a γ = r} :=
    .of_injective (fun k => ⟨k • α + γ, hmem k⟩) fun k l hkl => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hα0
      rw [Pi.zero_apply] at hi
      simpa [hi] using congrFun (congrArg Subtype.val hkl) i
  simp

/-- If translation by a vector of level `-m ≤ 0` preserves `G`, then the numbers of elements of `G`
of the levels `s, s + m, s + 2m, …` are eventually constant. -/
theorem exists_levelCount_add_mul_eq (hadd : ∀ γ ∈ G, α + γ ∈ G) {m : ℕ} (hα : level a α = -m)
    (s : ℕ) :
    ∃ N, ∀ k ≥ N, levelCount a G (s + (k + 1) * m) = levelCount a G (s + k * m) := by
  let T (k : ℕ) : Set (ι → ℕ) := {γ | γ ∈ G ∧ level a γ = (s + k * m : ℕ)}
  have hT (k : ℕ) : levelCount a G (s + k * m) = (T k).ncard := by
    rw [levelCount_def, ← Nat.card_coe_set_eq, Set.coe_ofPred]
  have hsub (k : ℕ) : (α + ·) '' T (k + 1) ⊆ T k := by
    rintro _ ⟨γ, ⟨hγ, hγr⟩, rfl⟩
    exact ⟨hadd γ hγ, by rw [map_add, hα, hγr]; push_cast; ring⟩
  have hinj : (α + · : (ι → ℕ) → ι → ℕ).Injective := add_right_injective α
  simp only [hT]
  by_cases h : ∃ k₀, (T k₀).Finite
  · -- From the first finite level on, the numbers decrease.
    obtain ⟨k₀, hk₀⟩ := h
    have hfin (j : ℕ) : (T (k₀ + j)).Finite := by
      induction j with
      | zero => exact hk₀
      | succ j ih => exact (ih.subset (hsub _)).of_finite_image hinj.injOn
    have hanti : Antitone fun j => (T (k₀ + j)).ncard := antitone_nat_of_succ_le fun j => by
      rw [← Set.ncard_image_of_injective _ hinj]
      exact Set.ncard_le_ncard (hsub _) (hfin j)
    obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hanti
    refine ⟨k₀ + n, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h₁ := hn (n + j) (by lia)
    have h₂ := hn (n + j + 1) (by lia)
    simpa [add_assoc] using h₂.symm.trans h₁
  · push Not at h
    exact ⟨0, fun k _ => by rw [(h k).ncard, (h (k + 1)).ncard]⟩

/-- If translation by a nonzero vector of level at most `0` preserves `G`, then the level series of
`G` is rational, where levels with infinitely many elements count as `0`. -/
theorem isRational_levelSeries_of_add_mem (R : Type*) [CommRing R] (hα0 : α ≠ 0)
    (hα : level a α ≤ 0) (hadd : ∀ γ ∈ G, α + γ ∈ G) : (levelSeries R a G).IsRational := by
  obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hα
  obtain rfl | hm0 := m.eq_zero_or_pos
  · simp [levelSeries_eq_zero_of_add_mem R hα0 (by simpa using hm) hadd]
  choose N hN using exists_levelCount_add_mul_eq hadd hm
  let B := (range m).sup N
  obtain ⟨P, -, hP⟩ := PowerSeries.exists_degree_lt_coe_eq (d₀ := (B + 1) * m)
    (levelSeries R a G * (1 - PowerSeries.X ^ m)) fun r hr => by
      have hmr : m ≤ r := (Nat.le_mul_of_pos_left m B.succ_pos).trans hr
      have hk : B + 1 ≤ r / m := (Nat.le_div_iff_mul_le hm0).2 hr
      have hr' : r = r % m + (r / m - 1 + 1) * m := by
        rw [Nat.sub_add_cancel (by lia), mul_comm, Nat.mod_add_div]
      have hrm : r - m = r % m + (r / m - 1) * m := by
        rw [Nat.sub_eq_iff_eq_add hmr]
        linarith
      have := hN (r % m) (r / m - 1) ((le_sup (mem_range.2 (r.mod_lt hm0))).trans (by lia))
      rw [← hr', ← hrm] at this
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', ite_eq_left hmr]
      simp [this]
  exact PowerSeries.isRational_def.2 ⟨P, 1 - X ^ m, by simp [coeff_X_pow, hm0.ne], by simp [hP]⟩

end Translation

/-! ### Specialization of generating functions -/

section Specialization

/-- The level sums of the generating function of `G` count the elements of `G`. No finiteness is
needed: both sides are `0` at a level with infinitely many elements. -/
theorem levelSum_genFun (R : Type*) [Semiring R] {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (G : Set (ι → ℕ)) (r : ℕ) :
    (MvPowerSeries.genFun R G).levelSum (Finsupp.weight a) r = levelCount a G r := by
  classical
  rw [MvPowerSeries.levelSum_def, ← finsum_comp_equiv Finsupp.equivFunOnFinite.symm, levelCount_def,
    ← Set.coe_ofPred, Nat.card_coe_set_eq, ← nsmul_one (A := R), ← Set.finsum_mem_const]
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
      (L := Finsupp.weight a) (by simpa [weight_eq_level] using hβ)).1
      (h ▸ MvPowerSeries.hasFiniteSublevels_coe P)) r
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
