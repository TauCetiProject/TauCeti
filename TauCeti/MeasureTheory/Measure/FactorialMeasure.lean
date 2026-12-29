/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.IntegerValued.Configuration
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

* `MeasureTheory.Measure.factorialMeasure_restrict`: for s-finite `μ` and measurable `W`, the
  factorial powers of `μ` restricted to `W` are the factorial powers of `μ` restricted to `Wⁿ`.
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

/-- The second factorial power of a σ-finite measure `μ` is `μ ⊗ μ` minus the image of `μ` on the
diagonal, with the subtraction `Measure.sub`. -/
private theorem factorialMeasure_two_eq_pi_sub_map [SigmaFinite μ] :
    μ.factorialMeasure 2 = (Measure.pi fun _ ↦ μ) - μ.map fun x _ ↦ x := by
  have hc : Measurable fun (x : X) (_ : Fin 1) ↦ x := by fun_prop
  have hs : (fun p : X × X ↦ Fin.snoc (α := fun _ ↦ X) (fun _ : Fin 1 ↦ p.1) p.2) =
      MeasurableEquiv.finTwoArrow.symm := by
    ext p i
    fin_cases i <;> rfl
  have hd : (fun x : X ↦ Fin.snoc (α := fun _ ↦ X) (fun _ : Fin 1 ↦ x) x) = fun x _ ↦ x := by
    ext x i
    fin_cases i <;> rfl
  have h1 : (μ.map fun x _ ↦ x).prod μ =
      (μ.prod μ).map (Prod.map (fun (x : X) (_ : Fin 1) ↦ x) id) := by
    rw [← map_prod_map _ _ hc measurable_id, map_id]
  rw [factorialMeasure_succ, factorialMeasure_one, Fin.sum_univ_one, h1,
    map_map (measurable_finSnoc _) (hc.prodMap measurable_id),
    map_map (measurable_finSnoc_apply_self _) hc,
    ← (measurePreserving_finTwoArrow μ).symm.map_eq]
  exact congrArg₂ _ (congrArg (map · _) hs) (congrArg (map · _) hd)

/-- The image on the diagonal of a finite integer-valued measure `μ` lies below `μ ⊗ μ`. By
induction on the total mass, `μ` splits into measures with only one nonzero value `n`, for which
`μ ⊗ μ` is `n` times the image on the diagonal. -/
private theorem IsIntegerValued.map_diag_le_of_isFiniteMeasure (n : ℕ) {μ : Measure X}
    (hμ : μ.IsIntegerValued) (hn : μ univ = n) :
    μ.map (fun x ↦ (x, x)) ≤ μ.prod μ := by
  induction n using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
    have hdiag : Measurable fun x : X ↦ (x, x) := by fun_prop
    have hfin : IsFiniteMeasure μ := ⟨by simp [hn]⟩
    by_cases h : ∃ A, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0
    · obtain ⟨A, hA, hA0, hA1⟩ := h
      have key {B : Set X} (hB : MeasurableSet B) (hB1 : μ Bᶜ ≠ 0) :
          (μ.restrict B).map (fun x ↦ (x, x)) ≤ (μ.restrict B).prod (μ.restrict B) := by
        obtain ⟨m, hm⟩ := hμ.exists_eq_natCast hB (measure_lt_top μ B)
        refine ih m ?_ (hμ.restrict (A := B)) (by rw [restrict_apply_univ, hm])
        have h := measure_add_measure_compl (μ := μ) hB
        rw [hn, hm] at h
        have : (m : ℝ≥0∞) < n := h ▸ ENNReal.lt_add_right (ENNReal.natCast_ne_top m) hB1
        exact_mod_cast this
      calc μ.map (fun x ↦ (x, x))
          = (μ.restrict A).map (fun x ↦ (x, x)) + (μ.restrict Aᶜ).map (fun x ↦ (x, x)) := by
            rw [← Measure.map_add _ _ hdiag, restrict_add_restrict_compl hA]
        _ ≤ (μ.restrict A).prod (μ.restrict A) + (μ.restrict Aᶜ).prod (μ.restrict Aᶜ) :=
            add_le_add (key hA hA1) (key hA.compl (by rwa [compl_compl]))
        _ ≤ μ.prod μ := by
            conv_rhs => rw [← restrict_add_restrict_compl (μ := μ) hA]
            rw [prod_add, add_prod, add_prod]
            exact add_le_add (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl)
    · -- `μ` takes only the values `0` and `n`, so that `μ ⊗ μ` is `n` times the diagonal image
      push Not at h
      have hval {A : Set X} (hA : MeasurableSet A) (h0 : μ A ≠ 0) : μ A = n := by
        rw [← hn, ← measure_add_measure_compl hA, h A hA h0, add_zero]
      have : IsFiniteMeasure ((n : ℝ≥0∞) • μ.map fun x ↦ (x, x)) :=
        (μ.map fun x ↦ (x, x)).smul_finite (ENNReal.natCast_ne_top n)
      have hprod : μ.prod μ = (n : ℝ≥0∞) • μ.map fun x ↦ (x, x) := by
        refine ext_prod fun {s t} hs ht ↦ ?_
        rw [prod_prod, smul_apply, smul_eq_mul, map_apply hdiag (hs.prod ht), mk_preimage_prod,
          preimage_id', preimage_id']
        by_cases hs0 : μ s = 0
        · rw [hs0, measure_mono_null inter_subset_left hs0, zero_mul, mul_zero]
        · rw [hval hs hs0, inter_comm, measure_inter_conull (h s hs hs0)]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [measure_univ_eq_zero.1 (hn.trans Nat.cast_zero)]
      · rw [hprod]
        intro s
        rw [smul_apply, smul_eq_mul]
        exact le_mul_of_one_le_left' (by exact_mod_cast hpos)

/-- **Pairs of points of an integer-valued measure.** For a σ-finite integer-valued measure `μ`, the
product `μ ⊗ μ`, which counts all pairs of points of `μ`, is the sum of the second factorial power,
which counts the pairs of distinct points, and the image of `μ` on the diagonal. The space is an
arbitrary measurable space, so `μ` need not be a sum of point masses. -/
theorem IsIntegerValued.factorialMeasure_two_add_map {μ : Measure X} [SigmaFinite μ]
    (hμ : μ.IsIntegerValued) :
    μ.factorialMeasure 2 + μ.map (fun x _ ↦ x) = Measure.pi fun _ ↦ μ := by
  have hdiag : Measurable fun (x : X) (_ : Fin 2) ↦ x := by fun_prop
  -- It suffices to compare the restrictions to the boxes of the spanning sets.
  refine ext_of_iUnion_eq_univ (s := fun n ↦ univ.pi fun _ ↦ spanningSets μ n) ?_ fun n ↦ ?_
  · rw [iUnion_univ_pi_of_monotone fun _ ↦ monotone_spanningSets μ, iUnion_spanningSets,
      Set.pi_univ]
  have hW := measurableSet_spanningSets μ n
  have hbox : MeasurableSet (univ.pi fun _ : Fin 2 ↦ spanningSets μ n) := .univ_pi fun _ ↦ hW
  have : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
    isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top μ n).ne
  have hpre : (fun (x : X) (_ : Fin 2) ↦ x) ⁻¹' (univ.pi fun _ ↦ spanningSets μ n) =
      spanningSets μ n := by ext; simp
  rw [restrict_add, ← factorialMeasure_restrict _ hW, restrict_map hdiag hbox, hpre,
    restrict_pi_pi, factorialMeasure_two_eq_pi_sub_map]
  refine sub_add_cancel_of_le ?_
  obtain ⟨k, hk⟩ := (hμ.restrict (A := spanningSets μ n)).exists_eq_natCast .univ
    (measure_lt_top _ univ)
  have h := map_mono (IsIntegerValued.map_diag_le_of_isFiniteMeasure k hμ.restrict hk)
    MeasurableEquiv.finTwoArrow.symm.measurable
  rw [map_map (MeasurableEquiv.measurable _) (by fun_prop),
    (measurePreserving_finTwoArrow _).symm.map_eq] at h
  convert h using 2
  ext x i
  fin_cases i <;> rfl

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
