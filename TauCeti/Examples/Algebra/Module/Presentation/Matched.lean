/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.Algebra.Module.Presentation.Cyclic
public import TauCeti.Algebra.Module.Presentation.Matched
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Checks for matched finite presentations

* An abelian group `K` spanned by one element `g` with `2 • g = 0` and mapping onto `ℤ/2` gets
  matched data, hence has order two, with `g` as the generator of its presentation. This is the
  shape of the computation of `K₂(ℤ)`, where `g = {-1, -1}` and the map is the real sign; the
  spanning and surjectivity proofs are supplied separately.
* The empty presentation has order one. The zero group has matched data with no generators and
  relations and itself as the lower bound, while `ℤ/2` has no matched data without generators.
* The generator `1` of `ℤ/2` satisfies `4 • 1 = 0` and spans `ℤ/2`, so the presented module `ℤ/4`
  surjects onto `ℤ/2`: only an upper bound four. No matched data for `ℤ/2` use these relations,
  since the lower bound would need `4 ≤ 2`.
* Matched data built from the complete presentation of `ℤ/4` give back that presentation.
-/

public section

namespace TauCeti.Examples.MatchedFinitePresentation

open Module TauCeti

/-- Matched data for an abelian group `K` spanned by one element `g` with `2 • g = 0` and mapping
onto `ℤ/2` by `s`. -/
noncomputable def orderTwo {K : Type*} [AddCommGroup K] (g : K) (hg : 2 • g = 0)
    (hspan : Submodule.span ℤ {g} = ⊤) (s : K →+ ZMod 2) (hs : Function.Surjective s) :
    MatchedFinitePresentation ℤ K (ZMod 2) where
  toRelations := cyclicRelations 2
  var _ := g
  linearCombination_var_relation _ := by simpa [two_zsmul, two_nsmul] using hg
  span_var_eq_top := by rwa [Set.range_unique]
  lowerMap := s
  lowerMap_surjective := hs
  finite_quotient := Nat.finite_of_card_ne_zero (by simp [card_quotient_cyclicRelations])
  card_lower_eq := by simp [card_quotient_cyclicRelations]

example {K : Type*} [AddCommGroup K] (g : K) (hg : 2 • g = 0)
    (hspan : Submodule.span ℤ {g} = ⊤) (s : K →+ ZMod 2) (hs : Function.Surjective s) :
    Nat.card K = 2 := by
  rw [(orderTwo g hg hspan s hs).card_eq, ← (orderTwo g hg hspan s hs).card_lower_eq,
    Nat.card_zmod]

example {K : Type*} [AddCommGroup K] (g : K) (hg : 2 • g = 0)
    (hspan : Submodule.span ℤ {g} = ⊤) (s : K →+ ZMod 2) (hs : Function.Surjective s) :
    (orderTwo g hg hspan s hs).toPresentation.var () = g := by
  simp [orderTwo]

/-- No generators and no relations. -/
abbrev emptyRelations : Relations.{0, 0} ℤ where
  G := Empty
  R := Empty
  relation := Empty.elim

instance : Subsingleton emptyRelations.Quotient :=
  emptyRelations.surjective_toQuotient.subsingleton

/-- The empty presentation has order one. -/
example : Nat.card emptyRelations.Quotient = 1 :=
  Nat.card_of_subsingleton 0

/-- The zero group has matched data with no generators and relations and itself as the lower
bound. -/
example : MatchedFinitePresentation ℤ PUnit PUnit where
  toRelations := emptyRelations
  var := isEmptyElim
  linearCombination_var_relation := isEmptyElim
  span_var_eq_top := Subsingleton.elim _ _
  lowerMap := AddMonoidHom.id PUnit
  lowerMap_surjective := Function.surjective_id
  card_lower_eq := by rw [Nat.card_unique, Nat.card_of_subsingleton 0]

/-- `ℤ/2` has no matched data without generators. -/
example {B : Type*} [AddCommGroup B] (P : MatchedFinitePresentation ℤ (ZMod 2) B) :
    Nonempty P.G := by
  by_contra h
  have : IsEmpty P.G := not_nonempty_iff.1 h
  have := P.subsingleton_of_isEmpty
  exact zero_ne_one (Subsingleton.elim (0 : ZMod 2) 1)

/-- The generator `1` of `ℤ/2` satisfies `4 • 1 = 0`. -/
def fourSolution : (cyclicRelations (4 : ℤ)).Solution (ZMod 2) where
  var _ := 1
  linearCombination_var_relation _ := by
    simp only [Finsupp.linearCombination_single]
    decide

/-- The solution spans `ℤ/2`, so the presented module `ℤ/4` surjects onto `ℤ/2`. -/
example : Function.Surjective fourSolution.fromQuotient := by
  rw [Relations.Solution.surjective_fromQuotient_iff_surjective_π,
    Relations.Solution.surjective_π_iff_span_eq_top]
  refine eq_top_iff.2 fun x _ ↦ ?_
  rw [Set.range_unique, Submodule.mem_span_singleton]
  exact ⟨x.cast, by simp [fourSolution]⟩

/-- No matched data for `ℤ/2` use the relation `4 • g = 0`: the lower bound would need `4 ≤ 2`. -/
example {B : Type*} [AddCommGroup B] (P : MatchedFinitePresentation ℤ (ZMod 2) B)
    (h : P.toRelations = cyclicRelations 4) : False := by
  have := P.card_eq
  rw [h, card_quotient_cyclicRelations, Nat.card_zmod] at this
  exact absurd this (by decide)

instance : Finite (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
  Finite.of_equiv _ (Int.quotientSpanEquivZMod 4).symm.toEquiv

/-- Matched data built from the complete presentation of `ℤ/4` give back that presentation. -/
example : (MatchedFinitePresentation.ofIsPresentation
    (cyclicSolution_isPresentation (4 : ℤ))).toPresentation =
      .ofIsPresentation (cyclicSolution_isPresentation (4 : ℤ)) := by
  simp

example : (MatchedFinitePresentation.ofIsPresentation
    (cyclicSolution_isPresentation (4 : ℤ))).toPresentation.toRelations = cyclicRelations 4 := by
  simp

end TauCeti.Examples.MatchedFinitePresentation
