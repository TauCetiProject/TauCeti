/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.CountableInter
public import TauCeti.ModelTheory.Saturation.Basic
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability

/-!
# Saturation of ultraproducts

Keisler's theorem: over a countable language, an ultraproduct along an ultrafilter that is not
countably complete is `ℵ₁`-saturated.

The work is done by `FirstOrder.Language.Ultraproduct.exists_realize_of_countable`, which needs
no hypothesis on the language: along such an ultrafilter, a countable set of formulas with
parameters from the ultraproduct that is finitely satisfiable in the ultraproduct is realized
there. The proof writes the formulas as `φ₀, φ₁, …`, takes a decreasing sequence `Jₙ` of sets
of the ultrafilter with empty intersection, and at each index `i` realizes `φ₀, …, φₙ` in the
factor `M i` for the largest `n` it can. Łoś's theorem
(`FirstOrder.Language.Ultraproduct.realize_formula_cast`) then shows that the resulting element
realizes every `φₖ`.

## Main statements

* `Ultrafilter.exists_antitone_iInter_eq_empty`: an ultrafilter that is not countably complete
  contains a decreasing sequence of sets with empty intersection.
* `Ultrafilter.not_countableInterFilter_of_le_cofinite`: a nonprincipal ultrafilter on a
  countable type is not countably complete.
* `FirstOrder.Language.Ultraproduct.exists_realize_of_countable`: countable saturation of
  ultraproducts, for formulas with parameters.
* `FirstOrder.Language.Ultraproduct.isSaturated_aleph_one_product`: Keisler's theorem.
* `FirstOrder.Language.Ultraproduct.isSaturated_aleph_one_product_of_le_cofinite`: the case of a
  nonprincipal ultrafilter on a countable type.

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, §6.1.
* D. Marker, *Model Theory: An Introduction*, Exercise 4.5.37.
-/

public section

open Filter Set Cardinal

namespace Ultrafilter

variable {ι : Type*}

/-- An ultrafilter that is not countably complete contains a decreasing sequence of sets whose
intersection is empty. -/
theorem exists_antitone_iInter_eq_empty (U : Ultrafilter ι)
    (hU : ¬CountableInterFilter (U : Filter ι)) :
    ∃ J : ℕ → Set ι, Antitone J ∧ (∀ n, J n ∈ U) ∧ ⋂ n, J n = ∅ := by
  obtain ⟨S, hSc, hSU, hS⟩ : ∃ S : Set (Set ι), S.Countable ∧ (∀ s ∈ S, s ∈ U) ∧ ⋂₀ S ∉ U := by
    by_contra! h
    exact hU ⟨fun S hSc hSU => h S hSc hSU⟩
  obtain ⟨t, rfl⟩ := hSc.exists_eq_range <| ne_empty_iff_nonempty.1 fun h =>
    hS (by rw [h, sInter_empty]; exact univ_mem)
  refine ⟨fun n => (⋂₀ range t)ᶜ ∩ ⋂ k ∈ Iio n, t k, fun m n hmn => ?_, fun n => ?_, ?_⟩
  · exact inter_subset_inter_right _ (biInter_subset_biInter_left (Iio_subset_Iio hmn))
  · exact inter_mem (compl_mem_iff_notMem.2 hS)
      ((biInter_mem (Set.finite_lt_nat n)).2 fun k _ => hSU _ (mem_range_self k))
  · refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
    rw [mem_iInter] at hi
    refine (hi 0).1 (mem_sInter.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact mem_iInter₂.1 (hi (k + 1)).2 k (Nat.lt_succ_self k)

/-- A nonprincipal ultrafilter on a countable type is not countably complete: the complements of
the singletons all belong to it, and their intersection is empty. -/
theorem not_countableInterFilter_of_le_cofinite [Countable ι] (U : Ultrafilter ι)
    (hU : (U : Filter ι) ≤ cofinite) : ¬CountableInterFilter (U : Filter ι) := by
  intro _
  have h : (⋂ i : ι, ({i}ᶜ : Set ι)) ∈ U :=
    countable_iInter_mem.2 fun i => hU (Set.finite_singleton i).compl_mem_cofinite
  have h' : (⋂ i : ι, ({i}ᶜ : Set ι)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun i hi => mem_iInter.1 hi i rfl
  exact U.empty_notMem (h' ▸ h)

end Ultrafilter

namespace FirstOrder.Language.Ultraproduct

universe w w'

/-- The sentence "some element satisfies all of the finitely many formulas `f b`". -/
private theorem realize_iExs_iInf {L : Language} {Q : Type*} [L.Structure Q] {β : Type*}
    [Finite β] {f : β → L.Formula Unit} :
    Q ⊨ ((Formula.iInf f).relabel (Sum.inr : Unit → Empty ⊕ Unit)).iExs Unit ↔
      ∃ x : Unit → Q, ∀ b, (f b).Realize x := by
  simp only [Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel, Sum.elim_comp_inr,
    Formula.realize_iInf]

/-- The choice at the heart of Keisler's theorem. Let `J` be a decreasing sequence of sets with
empty intersection, and `R k i` a condition on elements of `Y i`. Then a single choice `y i` at
each index satisfies `R k i` whenever `i ∈ J k` and the conditions `R 0 i, …, R k i` can be met
together: take `y i` meeting `R 0 i, …, R n i` for the largest `n` it can, below the first time
`i` leaves `J`. -/
private theorem exists_forall_of_antitone {ι : Type*} {J : ℕ → Set ι} (hJa : Antitone J)
    (hJe : ⋂ n, J n = ∅) {Y : ι → Type*} [∀ i, Nonempty (Y i)] (R : ℕ → ∀ i, Y i → Prop) :
    ∃ y : ∀ i, Y i, ∀ k i, i ∈ J k → (∃ z, ∀ j ≤ k, R j i z) → R k i (y i) := by
  classical
  have hJex (i : ι) : ∃ m, i ∉ J m := by
    by_contra! h
    exact (eq_empty_iff_forall_notMem.1 hJe) i (mem_iInter.2 h)
  -- `m i` is the first time `i` leaves `J`, and `n i` the largest feasible stage below it.
  let m : ι → ℕ := fun i => Nat.find (hJex i)
  have hm {i : ι} {k : ℕ} (hk : i ∈ J k) : k ≤ m i := by
    by_contra! h
    exact Nat.find_spec (hJex i) (hJa h.le hk)
  let n : ι → ℕ := fun i => Nat.findGreatest (fun k => ∃ z, ∀ j ≤ k, R j i z) (m i)
  refine ⟨fun i => if h : ∃ z, ∀ j ≤ n i, R j i z then h.choose else Classical.arbitrary _,
    fun k i hJ hk => ?_⟩
  have hn : ∃ z, ∀ j ≤ n i, R j i z :=
    Nat.findGreatest_spec (P := fun k => ∃ z, ∀ j ≤ k, R j i z) (hm hJ) hk
  simp only [hn, ↓reduceDIte]
  exact hn.choose_spec k (Nat.le_findGreatest (hm hJ) hk)

variable {L : Language} {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
  {U : Ultrafilter ι}

/-- Łoś's theorem for a formula whose parameters `a` are given in the ultraproduct and whose
variables are given by families: it holds when it holds at almost every index, at the chosen
representatives of the parameters. -/
private theorem realize_sum_elim_iff [∀ i, Nonempty (M i)] {α β : Type*}
    (a : α → (U : Filter ι).Product M) (ψ : L.Formula (α ⊕ β)) (y : β → ∀ i, M i) :
    ψ.Realize (Sum.elim a fun b => (y b : (U : Filter ι).Product M)) ↔
      ∀ᶠ i in (U : Filter ι), ψ.Realize (Sum.elim (fun j => (a j).out i) fun b => y b i) := by
  refine Iff.trans (iff_of_eq ?_) ((realize_formula_cast ψ (Sum.elim (fun j => (a j).out) y)).trans
    (Filter.eventually_congr (Eventually.of_forall fun i => iff_of_eq ?_)))
  · congr 1
    funext j
    rcases j with j | j
    · exact (Quotient.out_eq (a j)).symm
    · rfl
  · congr 1
    funext j
    rcases j with j | j <;> rfl

/-- **Countable saturation of ultraproducts.** Along an ultrafilter that is not countably
complete, a countable set of formulas with parameters `a` from the ultraproduct, finitely
satisfiable in the ultraproduct, is realized in the ultraproduct. -/
theorem exists_realize_of_countable (hU : ¬CountableInterFilter (U : Filter ι)) {α β : Type*}
    (a : α → (U : Filter ι).Product M) (Φ : Set (L.Formula (α ⊕ β))) (hΦ : Φ.Countable)
    (hfin : ∀ s : Finset (L.Formula (α ⊕ β)), ↑s ⊆ Φ →
      ∃ x : β → (U : Filter ι).Product M, ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    ∃ x : β → (U : Filter ι).Product M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a x) := by
  classical
  obtain ⟨x₀, -⟩ := hfin ∅ (by simp)
  -- Without variables there is nothing to realize.
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · refine ⟨x₀, fun φ hφ => ?_⟩
    obtain ⟨x, hx⟩ := hfin {φ} (by simpa using hφ)
    exact Subsingleton.elim x x₀ ▸ hx φ (Finset.mem_singleton_self φ)
  have : ∀ i, Nonempty (M i) := fun i => ⟨(x₀ b₀).out i⟩
  rcases Φ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨x₀, by simp⟩
  obtain ⟨φ, rfl⟩ := hΦ.exists_eq_range hne
  obtain ⟨J, hJa, hJU, hJe⟩ := U.exists_antitone_iInter_eq_empty hU
  -- At almost every index, `φ 0, …, φ n` are realized together.
  have hD (n : ℕ) : ∀ᶠ i in (U : Filter ι),
      ∃ z : β → M i, ∀ k ≤ n, (φ k).Realize (Sum.elim (fun j => (a j).out i) z) := by
    obtain ⟨x, hx⟩ := hfin ((Finset.range (n + 1)).image φ) (by simp [Set.subset_def])
    have hx' : ∀ k ∈ {k | k ≤ n}, ∀ᶠ i in (U : Filter ι),
        (φ k).Realize (Sum.elim (fun j => (a j).out i) fun b => (x b).out i) := by
      intro k hk
      refine (realize_sum_elim_iff a (φ k) fun b => (x b).out).1 ?_
      rw [show (fun b => (((x b).out : ∀ i, M i) : (U : Filter ι).Product M)) = x from
        funext fun b => Quotient.out_eq (x b)]
      exact hx _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩)
    exact ((eventually_all_finite (Set.finite_le_nat n)).2 hx').mono fun i hi => ⟨_, hi⟩
  obtain ⟨y, hy⟩ := exists_forall_of_antitone hJa hJe (Y := fun i => β → M i)
    fun k i z => (φ k).Realize (Sum.elim (fun j => (a j).out i) z)
  refine ⟨fun b => ((fun i => y i b : ∀ i, M i) : (U : Filter ι).Product M), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (realize_sum_elim_iff a (φ k) fun b i => y i b).2 <|
    ((hD k).and (Filter.eventually_mem_set.2 (hJU k))).mono fun i hi => hy k i hi.2 hi.1

/-- **Keisler's theorem.** Over a countable language, an ultraproduct along an ultrafilter that
is not countably complete is `ℵ₁`-saturated. -/
theorem isSaturated_aleph_one_product [Countable L.Symbols] {ι : Type w'} (U : Ultrafilter ι)
    (hU : ¬CountableInterFilter (U : Filter ι)) (M : ι → Type w) [∀ i, L.Structure (M i)] :
    L.IsSaturated (aleph.{max w' w} 1) ((U : Filter ι).Product M) := by
  refine ⟨fun {γ} a ha => ?_⟩
  have : Countable γ := mk_le_aleph0_iff.1 (lt_aleph_one_iff.1 ha)
  let P := (U : Filter ι).Product M
  let : (constantsOn γ).Structure P := constantsOn.structure a
  intro p
  let T := L[[γ]].completeTheory P
  -- The type is realized in a model of `T`, which makes `P` nonempty.
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in T p
  have hP : Nonempty P := by
    by_contra h
    have hσ : (Sentence.cardGe L[[γ]] 1).not ∈ T := by
      rw [mem_completeTheory, Sentence.realize_not, Sentence.realize_cardGe]
      simpa [Cardinal.one_le_iff_ne_zero, mk_ne_zero_iff] using h
    have hN : N ⊨ (Sentence.cardGe L[[γ]] 1).not := Theory.realize_sentence_of_mem T hσ
    rw [Sentence.realize_not, Sentence.realize_cardGe] at hN
    exact hN (by simp [Cardinal.one_le_iff_ne_zero])
  have hNP : N ≅[L[[γ]]] P :=
    (completeTheory.isComplete _ P).models_elementarily_equivalent N P
  refine ⟨hP, ?_⟩
  -- A sentence of the type, read as an `L`-formula in the parameters and one variable.
  let f : L[[γ]][[Unit]].Sentence → L.Formula (γ ⊕ Unit) := fun σ =>
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
  have hf (σ : L[[γ]][[Unit]].Sentence) (x : Unit → P) :
      (f σ).Realize (Sum.elim a x) ↔ σ ∈ T.typeOf x := by
    rw [Theory.CompleteType.mem_typeOf]
    exact BoundedFormula.realize_constantsVarsEquiv (φ := Formula.equivSentence.symm σ)
      (v := x) (xs := default)
  -- The type is finitely satisfiable in `P`, since it is realized in `N`.
  have hfin (s : Finset (L[[γ]][[Unit]].Sentence))
      (hs : (s : Set (L[[γ]][[Unit]].Sentence)) ⊆ p) :
      ∃ x : Unit → P, ∀ σ ∈ s, σ ∈ T.typeOf x := by
    let θ : L[[γ]].Sentence := ((Formula.iInf fun σ : s =>
      Formula.equivSentence.symm (σ : L[[γ]][[Unit]].Sentence)).relabel
        (Sum.inr : Unit → Empty ⊕ Unit)).iExs Unit
    obtain ⟨x, hx⟩ := realize_iExs_iInf.1 ((hNP.realize_sentence θ).1 (realize_iExs_iInf.2
      ⟨v, fun σ => Theory.CompleteType.mem_typeOf.1 (hv ▸ hs σ.property)⟩))
    exact ⟨x, fun σ hσ => Theory.CompleteType.mem_typeOf.2 (hx ⟨σ, hσ⟩)⟩
  -- Countable saturation realizes the type.
  obtain ⟨x, hx⟩ := exists_realize_of_countable hU a (f '' (p : Set (L[[γ]][[Unit]].Sentence)))
    ((Set.to_countable _).image f) fun s hs => by
      classical
      obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := hfin s' hs'
      refine ⟨x, fun φ hφ => ?_⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hφ
      exact (hf σ x).2 (hx σ hσ)
  refine ⟨x, SetLike.ext fun σ => ⟨fun h => ?_, fun h => (hf σ x).1 (hx _ ⟨σ, h, rfl⟩)⟩⟩
  by_contra hσ
  exact ((T.typeOf x).not_mem_iff σ).1
    ((hf _ x).1 (hx _ ⟨σ.not, (p.not_mem_iff σ).2 hσ, rfl⟩)) h

/-- A nonprincipal ultrafilter on a countable type gives an `ℵ₁`-saturated ultraproduct over a
countable language. -/
theorem isSaturated_aleph_one_product_of_le_cofinite [Countable L.Symbols] {ι : Type w'}
    [Countable ι] (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ cofinite) (M : ι → Type w)
    [∀ i, L.Structure (M i)] :
    L.IsSaturated (aleph.{max w' w} 1) ((U : Filter ι).Product M) :=
  isSaturated_aleph_one_product U (U.not_countableInterFilter_of_le_cofinite hU) M

end FirstOrder.Language.Ultraproduct
