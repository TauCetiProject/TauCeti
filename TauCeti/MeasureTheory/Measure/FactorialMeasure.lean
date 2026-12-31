/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.IntegerValued.Configuration
public import TauCeti.MeasureTheory.Measure.IntegerValued.Pi
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Factorial powers of a measure

The `n`th factorial power `μ⁽ⁿ⁾` of a finite counting measure `μ = ∑ᵢ δ_{xᵢ}`, a sum over a
finite index type `ι`, is the measure on `Fin n → X` that counts the ordered `n`-tuples of
distinct points of `μ`, a point of mass `m` counting as `m` separate points: it is the sum of
`δ_{(x_{σ 0}, …, x_{σ (n - 1)})}` over the injective maps `σ : Fin n ↪ ι`. Its values on
products of disjoint windows are the factorial moments `∏ⱼ μ(Bⱼ)^{(nⱼ)}` of the counts, and its
expectations along a point process are the factorial moment measures.

Following Last and Penrose, `MeasureTheory.Measure.factorialMeasure μ n` is defined by the
recursion of their Lemma 4.2, which makes sense for every measure:
`μ⁽⁰⁾` is the point mass at the empty tuple and
`μ⁽ⁿ⁺¹⁾ = (μ⁽ⁿ⁾ ⊗ μ) ∘ snoc⁻¹ - ∑_{j < n} μ⁽ⁿ⁾ ∘ (x ↦ snoc x x_j)⁻¹`,
where `Fin.snoc` appends an entry and the subtraction is `Measure.sub`. The first term appends
every point of `μ` to every tuple of `μ⁽ⁿ⁾`, and the subtracted terms are the appended points that
repeat an entry of the tuple. For a finite counting measure the subtracted measure lies below the
first term, and `MeasureTheory.Measure.factorialMeasure_sum_dirac` identifies the recursion with
the sum over injective tuples. For other measures the recursion still defines a measure, but it
need not carry this combinatorial meaning: for an infinite point measure such as
`∑_{i : ℕ} δ_a = ∞ • δ_a` both terms are `∞ • δ_{(a, a)}`, so the subtraction gives `μ⁽²⁾ = 0`.

## Main definitions

* `MeasureTheory.Measure.factorialMeasure μ n`: the `n`th factorial power of `μ`, a measure on
  `Fin n → X`.

## Main statements

* `MeasureTheory.Measure.factorialMeasure_two`: the second factorial power is the product
  `μ ⊗ μ` minus the diagonal image of `μ`.
* `MeasureTheory.Measure.factorialMeasure_restrict`: for s-finite `μ` and measurable `W`, the
  factorial powers of `μ` restricted to `W` are the factorial powers of `μ` restricted to `Wⁿ`.
* `MeasureTheory.Measure.sq_le_factorialMeasure_two_add`: for s-finite measures the squared
  mass of any window is at most the second factorial power on the box plus the window mass.
* `MeasureTheory.Measure.le_factorialMeasure_two_of_two_le`: for an s-finite measure, the box
  dominates the window mass when that mass is finite and at least two.
* `MeasureTheory.Measure.IsIntegerValued.factorialMeasure_two_add_map`: for a σ-finite
  integer-valued `μ`, the second factorial power and the image on the diagonal add up to `μ ⊗ μ`.
* `MeasureTheory.Measure.factorialMeasure_sum_dirac`: the factorial powers of `∑ᵢ δ_{xᵢ}` over a
  finite index type are the sums of `δ_{x ∘ σ}` over the injective tuples `σ` of indices.
* `TauCeti.factorialMeasure_configurationMeasure`: the same formula for the measure
  `TauCeti.configurationMeasure ⟨k, x⟩` of a configuration `x : Fin k → X`.
* `MeasureTheory.Measure.factorialMeasure_sum_dirac_univ`: the `n`th factorial power of a sum of
  `k` point masses has total mass `k^{(n)} = k (k - 1) ⋯ (k - n + 1)`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (4.4)–(4.7), p. 28, and Lemma 4.2 and Proposition 4.3, p. 29.
-/

public section

noncomputable section

open Set TauCeti.MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The `n`th **factorial power** `μ⁽ⁿ⁾` of a measure `μ`, a measure on `Fin n → X`, by the
recursion `μ⁽⁰⁾ = δ_∅` and
`μ⁽ⁿ⁺¹⁾ = (μ⁽ⁿ⁾ ⊗ μ) ∘ snoc⁻¹ - ∑_{j < n} μ⁽ⁿ⁾ ∘ (x ↦ snoc x x_j)⁻¹` of Last and Penrose. For a
finite sum `∑ᵢ δ_{xᵢ}` over a finite index type it counts the ordered tuples of distinct
indices, that is, of distinct points with multiplicity, a point of mass `m` counting as `m`
separate points (`MeasureTheory.Measure.factorialMeasure_sum_dirac`). -/
def factorialMeasure (μ : Measure X) : (n : ℕ) → Measure (Fin n → X)
  | 0 => dirac finZeroElim
  | n + 1 =>
      ((factorialMeasure μ n).prod μ).map (fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) -
        ∑ j : Fin n, (factorialMeasure μ n).map (fun x ↦ Fin.snoc (α := fun _ ↦ X) x (x j))

variable (μ : Measure X)

/-- The zeroth factorial power is the point mass at the empty tuple. -/
@[simp]
theorem factorialMeasure_zero : factorialMeasure μ 0 = dirac finZeroElim := by
  rw [factorialMeasure]

/-- The recursion defining the factorial powers: append every point of `μ` to every tuple of
`μ⁽ⁿ⁾`, then remove the appended points that repeat an entry of the tuple. -/
theorem factorialMeasure_succ (n : ℕ) :
    factorialMeasure μ (n + 1) =
      ((factorialMeasure μ n).prod μ).map (fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) -
        ∑ j : Fin n, (factorialMeasure μ n).map (fun x ↦ Fin.snoc (α := fun _ ↦ X) x (x j)) := by
  rw [factorialMeasure]

/-- The factorial powers of an s-finite measure are s-finite: each lies below the image of a
product of s-finite measures. -/
instance [SFinite μ] (n : ℕ) : SFinite (factorialMeasure μ n) := by
  induction n with
  | zero => rw [factorialMeasure_zero]; infer_instance
  | succ n ih =>
    rw [factorialMeasure_succ]
    exact sfinite_of_absolutelyContinuous (absolutelyContinuous_of_le sub_le)

/-- The factorial powers of a finite measure are finite: each lies below the image of a product
of finite measures. -/
instance [IsFiniteMeasure μ] (n : ℕ) : IsFiniteMeasure (factorialMeasure μ n) := by
  induction n with
  | zero => rw [factorialMeasure_zero]; infer_instance
  | succ n ih =>
    rw [factorialMeasure_succ]
    exact isFiniteMeasure_of_le _ sub_le

/-- The first factorial power is `μ` itself, carried to the one-entry tuples. -/
@[simp]
theorem factorialMeasure_one [SFinite μ] : factorialMeasure μ 1 = μ.map fun x _ ↦ x := by
  rw [factorialMeasure_succ, factorialMeasure_zero, dirac_prod, Finset.univ_eq_empty,
    Finset.sum_empty, Measure.sub_zero, map_map (measurable_finSnoc _) measurable_prodMk_left]
  simp only [Function.comp_def, Fin.snoc_zero]

/-- The second factorial power of `μ` is the product `μ ⊗ μ` minus the image of `μ` on the
diagonal, both carried to the two-entry tuples. If `μ` is not s-finite, both sides are zero, since
`μ ⊗ μ` is then zero by convention. -/
theorem factorialMeasure_two :
    factorialMeasure μ 2 = (μ.prod μ).map (fun p ↦ ![p.1, p.2]) - μ.map fun x ↦ ![x, x] := by
  by_cases hμ : SFinite μ
  swap
  · simp [factorialMeasure_succ, prod_eq_zero_of_not_sfinite hμ]
  have hc : Measurable fun (x : X) (_ : Fin 1) ↦ x := by fun_prop
  have hsnoc (x y : X) : (Fin.snoc (α := fun _ ↦ X) (fun _ : Fin 1 ↦ x) y) = ![x, y] := by
    ext i
    fin_cases i <;> simp [Fin.snoc]
  have hprod : (μ.map fun (x : X) (_ : Fin 1) ↦ x).prod μ =
      (μ.prod μ).map (Prod.map (fun (x : X) (_ : Fin 1) ↦ x) id) := by
    rw [← map_prod_map _ _ hc measurable_id, map_id]
  rw [factorialMeasure_succ, factorialMeasure_one, Fin.sum_univ_one, hprod,
    map_map (measurable_finSnoc _) (hc.prodMap measurable_id),
    map_map (measurable_finSnoc_apply_self _) hc]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, hsnoc]

/-- **Restriction.** The factorial powers of `μ` restricted to a measurable window `W` are the
factorial powers of `μ` restricted to the tuples with all entries in `W`. -/
theorem factorialMeasure_restrict [SFinite μ] {W : Set X} (hW : MeasurableSet W) (n : ℕ) :
    factorialMeasure (μ.restrict W) n = (factorialMeasure μ n).restrict (univ.pi fun _ ↦ W) := by
  induction n with
  | zero =>
    rw [show (univ.pi fun _ : Fin 0 ↦ W) = univ from eq_univ_of_forall fun _ i ↦ i.elim0,
      restrict_univ, factorialMeasure_zero, factorialMeasure_zero]
  | succ n ih =>
    have hWn : MeasurableSet (univ.pi fun _ : Fin (n + 1) ↦ W) := .univ_pi fun _ ↦ hW
    have hpre : (fun p : (Fin n → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) ⁻¹'
        univ.pi (fun _ ↦ W) = univ.pi (fun _ ↦ W) ×ˢ W := by
      ext p
      simp [Fin.forall_fin_succ', and_comm]
    have hpre' (j : Fin n) : (fun x : Fin n → X ↦ Fin.snoc (α := fun _ ↦ X) x (x j)) ⁻¹'
        univ.pi (fun _ ↦ W) = univ.pi fun _ ↦ W := by
      ext x
      simp only [mem_preimage, mem_univ_pi, Fin.forall_fin_succ', Fin.snoc_castSucc,
        Fin.snoc_last, and_iff_left_iff_imp]
      exact fun h ↦ h j
    simp_rw [factorialMeasure_succ, ih, restrict_sub_eq_restrict_sub_restrict hWn,
      restrict_map (measurable_finSnoc _) hWn, hpre, prod_restrict,
      ← sum_fintype, restrict_sum_of_countable,
      restrict_map (measurable_finSnoc_apply_self _) hWn, hpre']

private theorem pair_eq_finTwoArrow_symm :
    (fun p : X × X ↦ ![p.1, p.2]) = MeasurableEquiv.finTwoArrow.symm := by
  funext p
  apply MeasurableEquiv.finTwoArrow.injective
  rw [MeasurableEquiv.apply_symm_apply]
  simp [MeasurableEquiv.finTwoArrow_apply]

/-- The second factorial power of a σ-finite measure `μ` is `μ ⊗ μ` minus the image of `μ` on the
diagonal, with the subtraction `Measure.sub`. -/
theorem factorialMeasure_two_eq_pi_sub_map [SigmaFinite μ] :
    μ.factorialMeasure 2 = (Measure.pi fun _ ↦ μ) - μ.map fun x _ ↦ x := by
  have hd : (fun x : X ↦ ![x, x]) = fun x _ ↦ x := by
    funext x i
    fin_cases i <;> rfl
  rw [factorialMeasure_two, pair_eq_finTwoArrow_symm, hd,
    (measurePreserving_finTwoArrow μ).symm.map_eq]

/-- On any window of an s-finite measure, the second factorial power plus the window mass
bounds the squared mass from above, even for noninteger measures. -/
theorem sq_le_factorialMeasure_two_add [SFinite μ] (A : Set X) :
    μ A ^ 2 ≤ μ.factorialMeasure 2 (univ.pi fun _ ↦ A) + μ A := by
  have hp : Measurable (fun p : X × X ↦ ![p.1, p.2]) := by
    rw [pair_eq_finTwoArrow_symm]
    exact MeasurableEquiv.finTwoArrow.symm.measurable
  have hd : Measurable (fun x : X ↦ ![x, x]) := hp.comp (measurable_id.prodMk measurable_id)
  have hpre : (fun p : X × X ↦ ![p.1, p.2]) ⁻¹' (univ.pi fun _ ↦ A) = A ×ˢ A := by
    ext p
    simp [Fin.forall_fin_two]
  have h := Measure.le_sub_add ((μ.prod μ).map fun p ↦ ![p.1, p.2])
    (μ.map fun x ↦ ![x, x]) (univ.pi fun _ ↦ A)
  rw [add_apply, ← factorialMeasure_two] at h
  rw [sq, ← prod_prod, ← hpre]
  refine (le_map_apply hp.aemeasurable _).trans (h.trans (add_le_add_right ?_ _))
  have he := le_map_apply (μ := μ.map fun x ↦ ![x, x]) (measurable_pi_apply 0).aemeasurable A
  rw [map_map (measurable_pi_apply 0) hd] at he
  simp only [Function.comp_def, Matrix.cons_val_zero, Measure.map_id'] at he
  refine le_trans (measure_mono ?_) he
  exact fun z hz ↦ hz 0 (mem_univ _)

/-- For an s-finite measure, a window of finite mass at least two has mass at most
the second factorial power on its square. -/
theorem le_factorialMeasure_two_of_two_le {μ : Measure X} [SFinite μ] {A : Set X}
    (h : 2 ≤ μ A) (hf : μ A ≠ ∞) :
    μ A ≤ μ.factorialMeasure 2 (univ.pi fun _ ↦ A) := by
  apply ENNReal.le_of_add_le_add_right hf
  rw [← two_mul]
  exact (mul_le_mul_left h _).trans (by rw [← sq]; exact μ.sq_le_factorialMeasure_two_add A)

/-- **Pairs of points of an integer-valued measure.** For a σ-finite integer-valued measure `μ`, the
product `μ ⊗ μ`, which counts all pairs of points of `μ`, is the sum of the second factorial power,
which counts the pairs of distinct points, and the image of `μ` on the diagonal. The space is an
arbitrary measurable space, so `μ` need not be a sum of point masses. -/
theorem IsIntegerValued.factorialMeasure_two_add_map {μ : Measure X} [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) :
    μ.factorialMeasure 2 + μ.map (fun x _ ↦ x) = Measure.pi fun _ ↦ μ := by
  rw [factorialMeasure_two_eq_pi_sub_map]
  exact sub_add_cancel_of_le_measure hμ.map_diag_le_pi

/-- On a measurable set of pairs, the second factorial power plus the mass of its diagonal
preimage equals the product measure under the identification of pairs with two-tuples. -/
theorem IsIntegerValued.factorialMeasure_two_add_preimage {μ : Measure X} [SigmaFinite μ]
    (hi : μ.IsIntegerValued) {C : Set (Fin 2 → X)} (hC : MeasurableSet C) :
    μ.factorialMeasure 2 C + μ ((fun x _ ↦ x) ⁻¹' C) =
      μ.prod μ (MeasurableEquiv.finTwoArrow.symm ⁻¹' C) := by
  rw [← Measure.map_apply (by fun_prop) hC, ← add_apply, hi.factorialMeasure_two_add_map,
    ← (measurePreserving_finTwoArrow _).symm.measure_preimage_equiv]

/-- **Factorial powers of a counting measure.** The `n`th factorial power of `∑ᵢ δ_{xᵢ}` is the
sum of the point masses at the tuples `x ∘ σ` over the injective tuples `σ` of indices: it counts
the ordered `n`-tuples of distinct points, a repeated point `xᵢ = xⱼ` with `i ≠ j` counting as two
points. -/
@[simp]
theorem factorialMeasure_sum_dirac {ι : Type*} [Fintype ι] (x : ι → X) (n : ℕ) :
    factorialMeasure (∑ i, dirac (x i)) n = ∑ σ : Fin n ↪ ι, dirac (x ∘ σ) := by
  classical
  induction n with
  | zero =>
    rw [factorialMeasure_zero, Fintype.sum_subsingleton _ Function.Embedding.ofIsEmpty]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    let y (σ : Fin n ↪ ι) (i : ι) : Fin (n + 1) → X := Fin.snoc (α := fun _ ↦ X) (x ∘ σ) (x i)
    -- appending every point of `μ` to every injective `n`-tuple
    have hA : ((∑ σ : Fin n ↪ ι, dirac (x ∘ σ)).prod (∑ i, dirac (x i))).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) = ∑ σ : Fin n ↪ ι, ∑ i, dirac (y σ i) := by
      rw [← sum_fintype, ← sum_fintype, prod_sum, map_sum (measurable_finSnoc _).aemeasurable,
        sum_fintype, Fintype.sum_prod_type]
      simp [y, dirac_prod_dirac, map_dirac' (measurable_finSnoc _)]
    -- appending an entry of the tuple
    have hD : ∑ j : Fin n, (∑ σ : Fin n ↪ ι, dirac (x ∘ σ)).map
        (fun z ↦ Fin.snoc (α := fun _ ↦ X) z (z j)) =
        ∑ σ : Fin n ↪ ι, ∑ j, dirac (y σ (σ j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_finset_sum' (measurable_finSnoc_apply_self j).aemeasurable]
      simp [y, map_dirac' (measurable_finSnoc_apply_self j)]
    -- the appended point is a new point or an entry of the tuple
    have hsplit (σ : Fin n ↪ ι) : ∑ i, dirac (y σ i) =
        ∑ i ∈ ({i | i ∉ range σ} : Finset ι), dirac (y σ i) + ∑ j, dirac (y σ (σ j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ range σ),
        ← Finset.sum_map Finset.univ σ fun i ↦ dirac (y σ i)]
      congr 2
      ext i
      simp
    rw [factorialMeasure_succ, ih, hA, hD, Finset.sum_congr rfl fun σ _ ↦ hsplit σ,
      Finset.sum_add_distrib, Measure.add_sub_cancel,
      Fintype.sum_embedding_snoc n fun τ ↦ dirac (x ∘ τ)]
    simp only [y, Fin.comp_snoc]

/-- The `n`th factorial power of `∑ᵢ δ_{xᵢ}` gives a measurable set `s` of tuples the number of
injective tuples `σ` of indices with `x ∘ σ ∈ s`. -/
theorem factorialMeasure_sum_dirac_apply {ι : Type*} [Fintype ι] (x : ι → X) (n : ℕ)
    {s : Set (Fin n → X)} (hs : MeasurableSet s) :
    factorialMeasure (∑ i, dirac (x i)) n s = Nat.card {σ : Fin n ↪ ι // x ∘ σ ∈ s} := by
  classical
  rw [factorialMeasure_sum_dirac]
  simp [dirac_apply' _ hs, indicator_apply, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- On a product of measurable windows `s i`, the `n`th factorial power of `∑ᵢ δ_{xᵢ}` is the
number of injective tuples `σ` of indices whose `i`th point `x (σ i)` lies in `s i`. -/
theorem factorialMeasure_sum_dirac_univ_pi {ι : Type*} [Fintype ι] (x : ι → X) {n : ℕ}
    {s : Fin n → Set X} (hs : ∀ i, MeasurableSet (s i)) :
    factorialMeasure (∑ i, dirac (x i)) n (univ.pi s) =
      Nat.card {σ : Fin n ↪ ι // ∀ i, x (σ i) ∈ s i} := by
  rw [factorialMeasure_sum_dirac_apply x n (.univ_pi hs)]
  simp

/-- The `n`th factorial power of a sum of `k` point masses has total mass the falling factorial
`k^{(n)} = k (k - 1) ⋯ (k - n + 1)`, which vanishes for `n > k`. -/
theorem factorialMeasure_sum_dirac_univ {ι : Type*} [Fintype ι] (x : ι → X) (n : ℕ) :
    factorialMeasure (∑ i, dirac (x i)) n univ = (Fintype.card ι).descFactorial n := by
  rw [factorialMeasure_sum_dirac_apply x n .univ]
  simp [Fintype.card_embedding_eq]

/-- A point of mass `k` has as `n`th factorial power the point mass at the constant tuple, with
weight the falling factorial `k^{(n)}`; for instance `(3δ_a)⁽³⁾ = 6 δ_{(a, a, a)}`. -/
@[simp]
theorem factorialMeasure_nsmul_dirac (k : ℕ) (a : X) (n : ℕ) :
    factorialMeasure (k • dirac a) n = k.descFactorial n • dirac fun _ ↦ a := by
  have h : k • dirac a = ∑ _ : Fin k, dirac a := by simp
  rw [h, factorialMeasure_sum_dirac (fun _ : Fin k ↦ a)]
  simp [Function.comp_def, Fintype.card_embedding_eq]

end MeasureTheory.Measure

namespace TauCeti

/-- **Factorial powers of a configuration.** The `n`th factorial power of the measure
`∑ᵢ δ_{xᵢ}` of a configuration `x : Fin k → X` is the sum of the point masses at its injective
subtuples `x ∘ σ`. -/
@[simp]
theorem factorialMeasure_configurationMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (x : Fin k → X) (n : ℕ) :
    (configurationMeasure ⟨k, x⟩).factorialMeasure n =
      ∑ σ : Fin n ↪ Fin k, MeasureTheory.Measure.dirac (x ∘ σ) := by
  rw [configurationMeasure_def, MeasureTheory.Measure.factorialMeasure_sum_dirac]

end TauCeti
