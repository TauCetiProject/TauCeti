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
import TauCeti.Data.Set.Lattice
import TauCeti.ModelTheory.Ultraproduct
import TauCeti.Order.Filter.Ultrafilter

/-!
# Saturation of ultraproducts

Keisler's theorem: over a countable language, an ultraproduct along an ultrafilter that is not
countably complete is `ℵ₁`-saturated.

The work is done by `FirstOrder.Language.Ultraproduct.exists_realize_of_countable`, which needs
no hypothesis on the language: along such an ultrafilter, a countable set of formulas with
parameters from the ultraproduct that is finitely satisfiable in the ultraproduct is realized
there. The proof writes the formulas as `φ₀, φ₁, …`, takes a decreasing sequence `Jₙ` of sets
of the ultrafilter with empty intersection, and at each index `i` realizes `φ₀, …, φₙ` in the
factor `M i` for the largest `n` it can (`TauCeti.exists_forall_of_antitone`). Łoś's theorem
(`FirstOrder.Language.Ultraproduct.realize_formula_cast`, read at chosen representatives by
`FirstOrder.Language.Ultraproduct.realize_sum_elim_iff`) then shows that the resulting element
realizes every `φₖ`.

## Main statements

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

namespace FirstOrder.Language.Ultraproduct

universe w w'

variable {L : Language} {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
  {U : Ultrafilter ι}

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
      -- The variables enter `realize_sum_elim_iff` as the classes of the chosen representatives
      -- of `x`; these classes are `x` itself, so `hx` applies.
      have hxo : (fun b => (((x b).out : ∀ i, M i) : (U : Filter ι).Product M)) = x :=
        funext fun b => Quotient.out_eq (x b)
      rw [hxo]
      exact hx _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩)
    exact ((eventually_all_finite (Set.finite_le_nat n)).2 hx').mono fun i hi => ⟨_, hi⟩
  obtain ⟨y, hy⟩ := TauCeti.exists_forall_of_antitone hJa hJe (Y := fun i => β → M i)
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
  obtain ⟨N, -⟩ := Theory.exists_modelType_is_realized_in T p
  have hP : Nonempty P := by
    by_contra h
    have hσ : (Sentence.cardGe L[[γ]] 1).not ∈ T := by
      rw [mem_completeTheory, Sentence.realize_not, Sentence.realize_cardGe]
      simpa [Cardinal.one_le_iff_ne_zero, mk_ne_zero_iff] using h
    have hN : N ⊨ (Sentence.cardGe L[[γ]] 1).not := Theory.realize_sentence_of_mem T hσ
    rw [Sentence.realize_not, Sentence.realize_cardGe] at hN
    exact hN (by simp [Cardinal.one_le_iff_ne_zero])
  refine ⟨hP, ?_⟩
  -- A sentence of the type, read as an `L`-formula in the parameters and one variable.
  let f : L[[γ]][[Unit]].Sentence → L.Formula (γ ⊕ Unit) := fun σ =>
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
  have hf (σ : L[[γ]][[Unit]].Sentence) (x : Unit → P) :
      (f σ).Realize (Sum.elim a x) ↔ σ ∈ T.typeOf x := by
    rw [Theory.CompleteType.mem_typeOf]
    exact BoundedFormula.realize_constantsVarsEquiv (φ := Formula.equivSentence.symm σ)
      (v := x) (xs := default)
  -- Countable saturation realizes the type.
  obtain ⟨x, hx⟩ := exists_realize_of_countable hU a (f '' (p : Set (L[[γ]][[Unit]].Sentence)))
    ((Set.to_countable _).image f) fun s hs => by
      classical
      obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
      -- The type is finitely satisfiable in `P`.
      obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf s' hs'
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
  isSaturated_aleph_one_product U (Filter.not_countableInterFilter_of_le_cofinite _ hU) M

end FirstOrder.Language.Ultraproduct
