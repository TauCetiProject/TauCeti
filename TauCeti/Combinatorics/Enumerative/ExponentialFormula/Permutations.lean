/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.GroupTheory.Perm.PrescribedCycles
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.SameCycle

/-!
# Permutations weighted by their cycles

For weights `f, g : ℕ → R` and a finite type `α`, the permutation sum `permSum f g α` is the sum,
over the permutations `σ` of `α`, of `g k * f m₁ * ⋯ * f mₖ`, where `m₁, …, mₖ` are the lengths of
the cycles of `σ`. Fixed points are cycles of length one: the cycle lengths are the parts of
Mathlib's `Equiv.Perm.partition σ`, not the entries of `Equiv.Perm.cycleType σ`, which omits the
fixed points.

There are `∏ B ∈ P.parts, (#B - 1)!` permutations whose cycles are the blocks of a set partition
`P` (`Finpartition.natCard_perm_sameCycle_eq_prod_factorial`). So the permutation sum is a sum over
set partitions, with the weight `(m - 1)! f(m)` on a block of size `m`. The exponential generating
function of these weights is the series `cycleSeries f = ∑_{m ≥ 1} f(m) Xᵐ / m`, and the
compositional formula gives

`∑ₙ permSum f g (Fin n) Xⁿ / n! = (egf g)(cycleSeries f)`.

For `g = 1` the right side is `exp (cycleSeries f)`. Taking for `f(m)` the variable `t_m` of a
polynomial ring gives the generating function of the cycle indicators of the symmetric groups, and
taking for `f` the indicator of a set of cycle lengths counts the permutations all of whose cycles
have a length in that set.

## Main declarations

* `TauCeti.permSum`: the permutation sum of two weights.
* `TauCeti.cycleSeries`: the series `∑_{m ≥ 1} f(m) Xᵐ / m`.
* `TauCeti.cycleIndicator`: the cycle indicator `Zₙ = (1 / n!) ∑_σ ∏ᵢ tᵢ^(cᵢ(σ))` of the symmetric
  group on `n` letters, where `cᵢ(σ)` is the number of cycles of `σ` of length `i`.

## Main results

* `TauCeti.permSum_eq_sum_finpartition`: the permutation sum as a sum over set partitions.
* `TauCeti.permSum_congr`: the permutation sum depends only on the number of points.
* `TauCeti.egf_permSum`: the compositional formula for permutations.
* `TauCeti.egf_sum_prod_cycleWeight`: the exponential formula for permutations.
* `TauCeti.mk_cycleIndicator_eq_subst_exp`: `∑ₙ Zₙ Xⁿ = exp (∑_{i ≥ 1} tᵢ Xⁱ / i)`.
* `TauCeti.egf_card_perm_cycle_lengths`: the permutations with restricted cycle lengths.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999, §5.1,
  Corollaries 5.1.8 and 5.1.9, p. 6.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Theorem 1.3.3.
* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press,
  2009, Proposition II.4, p. 120.
* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, §3.5,
  pp. 81–83.
* C. Defant, AxiomMath/EnumerativeCombinatorics (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, files
  `EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean`, from which the partition
  form of the permutation sum and the compositional and exponential formulas are adapted, and
  `EnumerativeCombinatorics/Permutation/CycleIndicator.lean`, whose statement of the generating
  function of the cycle indicators is followed, and `EnumerativeCombinatorics/Definitions.lean`,
  which the definitions `permSum`, `cycleSeries` and `cycleIndicator` follow.
-/

public section

open Equiv Equiv.Perm Finset PowerSeries

open scoped Nat

namespace TauCeti

variable {R : Type*}

/-! ### The permutation sum -/

section PermSum

variable [CommSemiring R] (f g : ℕ → R)

/-- The **permutation sum** of the weights `f` and `g` over a finite type `α`: the sum, over the
permutations `σ` of `α`, of `g k * f m₁ * ⋯ * f mₖ`, where `m₁, …, mₖ` are the lengths of the cycles
of `σ`, fixed points included. -/
def permSum (α : Type*) [Fintype α] [DecidableEq α] : R :=
  ∑ σ : Perm α, g (Multiset.card σ.partition.parts) * (σ.partition.parts.map f).prod

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The defining formula of the permutation sum. -/
theorem permSum_def :
    permSum f g α =
      ∑ σ : Perm α, g (Multiset.card σ.partition.parts) * (σ.partition.parts.map f).prod :=
  (rfl)

/-- On an empty type, the only permutation has no cycles, so the permutation sum is `g 0`. -/
@[simp]
theorem permSum_of_isEmpty [IsEmpty α] : permSum f g α = g 0 := by
  simp [permSum_def]

/-- With both weights equal to `1`, the permutation sum counts all permutations. -/
@[simp]
theorem permSum_one_one : permSum (1 : ℕ → R) 1 α = (Fintype.card α)! := by
  simp [permSum_def, Fintype.card_perm]

/-- A ring homomorphism maps the permutation sum of two weights to that of the image weights. -/
theorem _root_.RingHom.map_permSum {S : Type*} [CommSemiring S] (φ : R →+* S)
    (f g : ℕ → R) (α : Type*) [Fintype α] [DecidableEq α] :
    φ (permSum f g α) = permSum (φ ∘ f) (φ ∘ g) α := by
  simp [permSum_def, map_multiset_prod]

/-- **The permutation sum as a sum over set partitions** (Stanley, *Enumerative Combinatorics*,
vol. 2, p. 6): grouping the permutations by the set partition into their cycles puts the weight
`(m - 1)! f(m)` on a block with `m` elements. -/
theorem permSum_eq_sum_finpartition :
    permSum f g α = ∑ P : Finpartition (univ : Finset α),
      g #P.parts * ∏ B ∈ P.parts, ((#B - 1)! * f #B) := by
  classical
  rw [permSum_def, ← sum_fiberwise univ fun σ : Perm α =>
    Finpartition.ofSetoid (SameCycle.setoid σ)]
  refine sum_congr rfl fun P _ => ?_
  have hiff (σ : Perm α) : Finpartition.ofSetoid (SameCycle.setoid σ) = P ↔
      ∀ x y, σ.SameCycle x y ↔ y ∈ P.part x := Finpartition.ofSetoid_eq_iff
  have hcard : #{σ : Perm α | Finpartition.ofSetoid (SameCycle.setoid σ) = P} =
      ∏ B ∈ P.parts, (#B - 1)! := by
    rw [← P.natCard_perm_sameCycle_eq_prod_factorial, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    simp only [hiff, P.mem_part_iff_exists, and_comm]
  have hterm (σ : Perm α) (hσ : σ ∈ ({σ | Finpartition.ofSetoid (SameCycle.setoid σ) = P} :
      Finset (Perm α))) :
      g (Multiset.card σ.partition.parts) * (σ.partition.parts.map f).prod =
        g #P.parts * ∏ B ∈ P.parts, f #B := by
    rw [← fullCycleType_def, P.fullCycleType_eq_map_card_parts
      ((hiff σ).1 (mem_filter.1 hσ).2), Multiset.card_map, Multiset.map_map,
      card_val, prod_eq_multiset_prod, Function.comp_def]
  rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul, prod_mul_distrib, Nat.cast_prod]
  ring

variable {α} in
/-- The permutation sum depends only on the number of points. -/
theorem permSum_congr {β : Type*} [Fintype β] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) : permSum f g α = permSum f g β := by
  let e : α ≃ β := Fintype.equivOfCardEq h
  rw [permSum_def, permSum_def, ← e.permCongr.sum_comp]
  simp only [parts_partition_permCongr]

end PermSum

/-! ### The cycle series -/

section CycleSeries

variable [Semiring R] [Algebra ℚ R] (f : ℕ → R)

/-- The series `∑_{m ≥ 1} f(m) Xᵐ / m`. Its constant coefficient is `0`, whatever `f 0` is, since
`0⁻¹ = 0` in `ℚ`. -/
noncomputable def cycleSeries : R⟦X⟧ :=
  PowerSeries.mk fun m => (m : ℚ)⁻¹ • f m

/-- The defining formula of the cycle series. It turns `(exp R).subst (cycleSeries f)` into the form
in which the exponential of a series `∑ sₘ Xᵐ / m` is treated in
`TauCeti.RingTheory.PowerSeries.Log.Basic`. -/
theorem cycleSeries_def : cycleSeries f = PowerSeries.mk fun m => (m : ℚ)⁻¹ • f m :=
  (rfl)

/-- The coefficient of `Xᵐ` in `cycleSeries f` is `f(m) / m`, and `0` for `m = 0`. -/
@[simp]
theorem coeff_cycleSeries (m : ℕ) : coeff m (cycleSeries f) = (m : ℚ)⁻¹ • f m := by
  rw [cycleSeries, coeff_mk]

/-- The series `cycleSeries f` has constant coefficient `0`, so over a commutative ring it can be
substituted into any power series. -/
@[simp]
theorem constantCoeff_cycleSeries : constantCoeff (cycleSeries f) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- A ring homomorphism of `ℚ`-algebras maps the cycle series of a sequence to that of the image
sequence. -/
theorem _root_.RingHom.map_cycleSeries {S : Type*} [Semiring S] [Algebra ℚ S] (φ : R →+* S)
    (f : ℕ → R) : map φ (cycleSeries f) = cycleSeries (φ ∘ f) := by
  ext m
  rw [coeff_map, coeff_cycleSeries, coeff_cycleSeries, Algebra.smul_def, Algebra.smul_def, map_mul,
    RingHom.map_rat_algebraMap, Function.comp_apply]

/-- The cycle series of `f` is the exponential generating function of the numbers
`(m - 1)! f(m)`, `m ≥ 1`, of cyclic arrangements of `m` points weighted by `f(m)`. -/
theorem egf_factorial_mul_eq_cycleSeries :
    egf (fun m => if m = 0 then 0 else ((m - 1)! : R) * f m) = cycleSeries f := by
  ext m
  rcases m with _ | m
  · simp
  · have h : (1 / (m + 1)! : ℚ) * m ! = ((m + 1 : ℕ) : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [coeff_egf, coeff_cycleSeries, ite_eq_right m.succ_ne_zero, Nat.add_sub_cancel, ← mul_assoc,
      ← map_natCast (algebraMap ℚ R), ← map_mul, h, Algebra.smul_def]

end CycleSeries

/-! ### The compositional and exponential formulas -/

section Formula

variable [CommRing R] [Algebra ℚ R]

/-- **The compositional formula for permutations** (Stanley, *Enumerative Combinatorics*, vol. 2,
Corollary 5.1.8). The exponential generating function of the permutation sums of `f` and `g` is that
of `g`, evaluated at `∑_{m ≥ 1} f(m) Xᵐ / m`. -/
theorem egf_permSum (f g : ℕ → R) :
    egf (fun n => permSum f g (Fin n)) = (egf g).subst (cycleSeries f) := by
  rw [← egf_factorial_mul_eq_cycleSeries, ← egf_sum_finpartition_eq_subst g _ (ite_eq_left rfl),
    egf_inj]
  funext n
  rw [permSum_eq_sum_finpartition]
  refine sum_congr rfl fun P _ => congrArg _ (prod_congr rfl fun B hB => ?_)
  rw [ite_eq_right (P.nonempty_of_mem_parts hB).card_ne_zero]

/-- **The exponential formula for permutations** (Stanley, *Enumerative Combinatorics*, vol. 2,
Corollary 5.1.9). Weighting each permutation by the product of `t(m)` over its cycle lengths `m`,
fixed points included, gives the exponential generating function `exp (∑_{m ≥ 1} t(m) Xᵐ / m)`.
Grouping the permutations by cycle type gives the form
`TauCeti.subst_exp_mk_inv_smul_eq_mk_sum_partition`, a sum over the partitions of `n`. -/
theorem egf_sum_prod_cycleWeight (t : ℕ → R) :
    egf (fun n => ∑ σ : Perm (Fin n), (σ.partition.parts.map t).prod) =
      (exp R).subst (cycleSeries t) := by
  rw [← egf_one, ← egf_permSum]
  simp [permSum_def]

/-- **Permutations with restricted cycle lengths** (Flajolet–Sedgewick, Proposition II.4; Wilf,
§3.5). For a predicate `p`, the permutations of `Fin n` all of whose cycles, fixed points included,
have a length satisfying `p` have the exponential generating function
`exp (∑_{m ≥ 1, p m} Xᵐ / m)`. The length of the cycle of `σ` through `i` is
`Function.minimalPeriod σ i`. -/
theorem egf_card_perm_cycle_lengths (p : ℕ → Prop) [DecidablePred p] :
    egf (fun n => (Nat.card {σ : Perm (Fin n) // ∀ i, p (Function.minimalPeriod σ i)} : R)) =
      (exp R).subst (cycleSeries fun m => if p m then 1 else 0) := by
  classical
  rw [← egf_sum_prod_cycleWeight, egf_inj]
  funext n
  have hprod (σ : Perm (Fin n)) : (σ.partition.parts.map fun m => if p m then (1 : R) else 0).prod =
      if ∀ i, p (Function.minimalPeriod σ i) then 1 else 0 := by
    have hiff : (∀ i, p (Function.minimalPeriod σ i)) ↔ ∀ m ∈ σ.partition.parts, p m := by
      simp [← fullCycleType_def, mem_fullCycleType_iff]
    split_ifs with h
    · exact Multiset.prod_eq_one fun _ hx => by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hx
        exact ite_eq_left (hiff.1 h m hm)
    · obtain ⟨m, hm, hpm⟩ : ∃ m ∈ σ.partition.parts, ¬ p m := by simpa [hiff] using h
      exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨m, hm, ite_eq_right hpm⟩)
  simp_rw [hprod]
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Formula

/-! ### The cycle indicator of the symmetric group -/

section CycleIndicator

/-- The **cycle indicator** (cycle index) of the symmetric group on `n` letters:
`Zₙ = (1 / n!) ∑_σ ∏ m, t_m`, the product running over the cycle lengths `m` of `σ`, fixed points
included. The variable `t_m` is `MvPolynomial.X m`. -/
noncomputable def cycleIndicator (n : ℕ) : MvPolynomial ℕ ℚ :=
  (1 / n ! : ℚ) •
    ∑ σ : Perm (Fin n), (σ.partition.parts.map MvPolynomial.X).prod

/-- The defining formula of the cycle indicator, as a sum over permutations of products over the
cycle lengths. -/
theorem cycleIndicator_def (n : ℕ) :
    cycleIndicator n = (1 / n ! : ℚ) •
      ∑ σ : Perm (Fin n), (σ.partition.parts.map MvPolynomial.X).prod :=
  (rfl)

/-- The cycle indicator in terms of the numbers `cᵢ(σ)` of cycles of length `i`: it is
`(1 / n!) ∑_σ ∏ᵢ tᵢ^(cᵢ(σ))`. -/
theorem cycleIndicator_eq_sum_prod_pow (n : ℕ) :
    cycleIndicator n = (1 / n ! : ℚ) •
      ∑ σ : Perm (Fin n), ∏ i ∈ Icc 1 n, MvPolynomial.X i ^ σ.partition.parts.count i := by
  simp_rw [cycleIndicator_def, Nat.Partition.prod_map_parts_eq_prod_pow_count, Fintype.card_fin]

/-- The cycle indicator of the symmetric group on no letters is `1`. -/
@[simp]
theorem cycleIndicator_zero : cycleIndicator 0 = 1 := by
  simp [cycleIndicator_def]

/-- Evaluating the cycle indicator at `t` averages the products of `t(m)` over the cycle lengths
`m` of the permutations of `Fin n`. -/
theorem aeval_cycleIndicator [CommSemiring R] [Algebra ℚ R] (t : ℕ → R) (n : ℕ) :
    MvPolynomial.aeval t (cycleIndicator n) =
      (1 / n ! : ℚ) • ∑ σ : Perm (Fin n), (σ.partition.parts.map t).prod := by
  simp [cycleIndicator_def, map_multiset_prod]

/-- **The generating function of the cycle indicators** (Stanley, *Enumerative Combinatorics*,
vol. 1, Theorem 1.3.3): `∑ₙ Zₙ Xⁿ = exp (∑_{i ≥ 1} tᵢ Xⁱ / i)`. -/
theorem mk_cycleIndicator_eq_subst_exp :
    PowerSeries.mk cycleIndicator =
      (exp (MvPolynomial ℕ ℚ)).subst (cycleSeries MvPolynomial.X) := by
  rw [← egf_sum_prod_cycleWeight]
  ext1 n
  rw [coeff_mk, coeff_egf, cycleIndicator_def, Algebra.smul_def]

end CycleIndicator

end TauCeti
