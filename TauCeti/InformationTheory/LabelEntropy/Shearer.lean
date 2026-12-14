/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Probability.UniformOn
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.MeasurableSpace.Restrict

/-!
# Shearer's lemma

Let `X i : Ω → L i`, for `i` in a finite type `ι`, be a family of labels into finite types with
measurable fibres, and let `F j`, for `j ∈ s`, be finite sets of indices such that every index lies
in at least `k` of them. Shearer's lemma says that, under a probability measure, `k` times the
entropy of the whole family is at most the sum of the entropies of the subfamilies indexed by the
`F j`:

`k H(X) ≤ ∑ j ∈ s, H(X_(F j))`.

The cases `F j = ι \ {j}` and `F j = {j}` are Han's inequality and the subadditivity of entropy.
In counting form: for `k ≥ 1`, a finite set `T` of families `(i : ι) → A i` has
`#T ^ k ≤ ∏ j ∈ s, #T_j`, where `T_j` is the set of restrictions of the members of `T` to `F j`.

The entropy of the joint labels of finite subfamilies is a monotone submodular set function that
vanishes on the empty family (`TauCeti.isSubmodular_labelEntropy_restrict`), so the entropy form is
Shearer's inequality for such set functions,
`TauCeti.IsSubmodular.nsmul_le_sum_of_le_card_filter_mem`.
The counting form applies it to the coordinates of the uniform law on `T`: the whole family then
has entropy `log #T`, and the restriction to `F j` takes at most `#T_j` values.

## Main results

* `TauCeti.isSubmodular_labelEntropy_restrict`: `S ↦ H(X_S)` is submodular under a finite
  measure.
* `TauCeti.mul_labelEntropy_le_sum_labelEntropy_restrict`: Shearer's lemma, entropy form.
* `Finset.card_pow_le_prod_card_image_restrict`: Shearer's lemma, counting form.

## References

* F. R. K. Chung, R. L. Graham, P. Frankl and J. B. Shearer, *Some intersection theorems for
  ordered sets and graphs*, J. Combin. Theory Ser. A 43 (1986), 23–37.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 1.8 (online draft).
* D. Galvin, *Three tutorial lectures on entropy and counting*, arXiv:1406.7872, Lemmas 2.8
  and 2.9.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Finset

namespace TauCeti

variable {Ω ι J : Type*} {L : ι → Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Under a finite measure, the entropy `S ↦ H(X_S)` of the joint labels of the finite
subfamilies of a family of labels with measurable fibres is submodular. -/
theorem isSubmodular_labelEntropy_restrict [DecidableEq ι] [∀ i, Fintype (L i)]
    [IsFiniteMeasure μ] (X : (i : ι) → Ω → L i) (hX : ∀ i a, MeasurableSet (X i ⁻¹' {a})) :
    IsSubmodular fun S : Finset ι ↦ labelEntropy μ (fun ω ↦ S.restrict (fun i ↦ X i ω)) :=
  (isSubmodular_def _).mpr fun S T ↦ labelEntropy_restrict_union_add_inter_le X S T
    (MeasureTheory.measurableSet_preimage_restrict_singleton X hX _)
    (MeasureTheory.measurableSet_preimage_restrict_singleton X hX _)

/-- **Shearer's lemma.** Let `X` be a family of labels into finite types with measurable fibres,
indexed by a finite type, under a probability (or zero) measure. If every index lies in at least
`k` of the finite sets `F j`, `j ∈ s`, then `k` times the entropy of the whole family is at most
the sum of the entropies of the subfamilies indexed by the `F j`. -/
theorem mul_labelEntropy_le_sum_labelEntropy_restrict [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (L i)] [IsZeroOrProbabilityMeasure μ] (X : (i : ι) → Ω → L i)
    (hX : ∀ i a, MeasurableSet (X i ⁻¹' {a})) (s : Finset J) (F : J → Finset ι) {k : ℕ}
    (hk : ∀ i, k ≤ #{j ∈ s | i ∈ F j}) :
    k * labelEntropy μ (fun ω i ↦ X i ω) ≤
      ∑ j ∈ s, labelEntropy μ (fun ω ↦ (F j).restrict (fun i ↦ X i ω)) := by
  have h := (isSubmodular_labelEntropy_restrict X hX).nsmul_le_sum_of_le_card_filter_mem
    (fun _ _ hST ↦ labelEntropy_restrict_mono (μ := μ) X hST
      (MeasureTheory.measurableSet_preimage_restrict_singleton X hX _))
    (labelEntropy_restrict_empty (μ := μ) X) s F (U := Finset.univ) fun i _ ↦ hk i
  rwa [nsmul_eq_mul, labelEntropy_restrict_univ] at h

section Counting

variable {A : ι → Type*} [∀ i, DecidableEq (A i)] {T : Finset ((i : ι) → A i)}

/-- The `i`-th coordinate of a member of a finite set `T` of families, as a label with values in
the finite set of `i`-th coordinates of members of `T`. -/
private def coordLabel (T : Finset ((i : ι) → A i)) (i : ι) (t : T) : T.image (· i) :=
  ⟨t.val i, Finset.mem_image_of_mem _ t.property⟩

@[simp]
private theorem coordLabel_val (i : ι) (t : T) : (coordLabel T i t).val = t.val i := rfl

variable [DecidableEq ι] [MeasurableSpace T] [DiscreteMeasurableSpace T]

/-- Under the uniform law on a finite set `T` of families, the family of coordinate
labels, with values in the finite sets of coordinates of members of `T`, has entropy `log #T`. -/
private theorem labelEntropy_uniformOn_coord [Fintype ι] :
    labelEntropy (uniformOn (Set.univ : Set T)) (fun t i ↦ coordLabel T i t) = log #T := by
  -- The family of coordinates is injective on `T`.
  have hX : Function.Injective fun (t : T) i ↦ coordLabel T i t := fun t t' h ↦
    Subtype.ext (funext fun i ↦ by simpa using congrArg Subtype.val (congrFun h i))
  -- Pass from the extended-valued partition entropy to the real label entropy by `toReal`.
  simpa [toReal_countablePartitionEntropy, log_natCast_nonneg] using
    congrArg ENNReal.toReal (countablePartitionEntropy_uniformOn_of_injOn (s := .univ) hX.injOn)

/-- Under a probability measure on a finite set `T` of families, the joint coordinate label on
`S` takes its values among the restrictions of the members of `T` to `S`, so its entropy is at
most `log #T_S`. -/
private theorem labelEntropy_restrict_coord_le (μ : Measure T) [IsProbabilityMeasure μ]
    (S : Finset ι) :
    labelEntropy μ (fun t ↦ S.restrict fun i ↦ coordLabel T i t) ≤
      log #(T.image S.restrict) := by
  let _ : MeasurableSpace (T.image S.restrict) := ⊤
  let Y (t : T) : T.image S.restrict := ⟨S.restrict t.val, Finset.mem_image_of_mem _ t.property⟩
  let e (y : T.image S.restrict) (i : S) : T.image (· i) :=
    ⟨y.val i, by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
      exact Finset.mem_image.mpr ⟨x, hx, by rw [← hxy, Finset.restrict_def]⟩⟩
  have he : Function.Injective e := fun y y' h ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  -- Both sides evaluate to `⟨t.val i, _⟩` at `i`, so the label is `e ∘ Y` by definition.
  have hY : (fun t ↦ S.restrict fun i ↦ coordLabel T i t) = e ∘ Y := rfl
  rw [hY, labelEntropy_comp_of_injective Y he, ← Fintype.card_coe]
  exact (labelEntropy_nonneg_le_log_card (μ := μ) (Measurable.of_discrete (f := Y))).2

end Counting

end TauCeti

open TauCeti

/-- **Shearer's lemma, counting form.** Let `F j`, `j ∈ s`, be finite sets of indices such that
every index lies in at least `k ≥ 1` of them. A finite set `T` of families `(i : ι) → A i` has
at most `∏ j ∈ s, #T_j` elements to the power `k`, where `T_j` is the set of restrictions of the
members of `T` to `F j`. -/
theorem Finset.card_pow_le_prod_card_image_restrict [DecidableEq ι] {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : Finset ((i : ι) → A i)) (s : Finset J) (F : J → Finset ι)
    {k : ℕ} (hk₀ : k ≠ 0) (hk : ∀ i, k ≤ #{j ∈ s | i ∈ F j}) :
    #T ^ k ≤ ∏ j ∈ s, #(T.image (F j).restrict) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [hk₀]
  -- Every index lies in some `F j`, so the index type is finite.
  let _ : Fintype ι := ⟨s.biUnion F, fun i ↦ by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp ((Nat.pos_of_ne_zero hk₀).trans_le (hk i))
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mp hj⟩⟩
  -- Apply the entropy form to the coordinates of the uniform law on `T`.
  let _ : MeasurableSpace T := ⊤
  have : Nonempty T := hT.to_subtype
  have hShearer := mul_labelEntropy_le_sum_labelEntropy_restrict
    (μ := uniformOn (Set.univ : Set T))
    (coordLabel T) (fun _ _ ↦ .of_discrete) s F hk
  rw [labelEntropy_uniformOn_coord] at hShearer
  have hpos (j : J) : 0 < #(T.image (F j).restrict) := (hT.image _).card_pos
  -- Take logarithms: `k log #T ≤ ∑ j, log #T_j`.
  have hmain : log ((#T ^ k : ℕ) : ℝ) ≤ log ((∏ j ∈ s, #(T.image (F j).restrict) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, log_pow, Nat.cast_prod,
      log_prod fun j _ ↦ Nat.cast_ne_zero.mpr (hpos j).ne']
    exact hShearer.trans (Finset.sum_le_sum fun j _ ↦ labelEntropy_restrict_coord_le _ (F j))
  have hcast := (log_le_log_iff (by exact_mod_cast pow_pos hT.card_pos k)
    (by exact_mod_cast Finset.prod_pos fun j _ ↦ hpos j)).mp hmain
  exact_mod_cast hcast
