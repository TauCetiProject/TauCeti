/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RLabeling.Basic
public import TauCeti.Order.UpperLower.SaturatedChain
import TauCeti.Combinatorics.Enumerative.PPartition

/-!
# The R-labeling of the lattice of lower sets of a finite poset

Let `Q` be a finite poset and `ω : Q → ℤ` a function. A covering pair `I ⋖ J` in the lattice of
lower sets of `Q` adds one element `a`, and we label it by `ω a` (`TauCeti.lowerSetLabel`). Along
the saturated chain given by a linear extension `w` of `J \ I`, the label word is `ω (w 0), ω (w 1),
…` (`TauCeti.chainLabels_linearExtensionEquivSaturatedChain`).

If `ω` is a *natural labelling*, that is injective with `ω x < ω y` whenever `x < y`, then this is
an R-labeling (`TauCeti.isRLabeling_lowerSetLabel`): the only listing of `J \ I` with increasing
labels sorts it by `ω`, and that listing is a linear extension because `ω` is natural.

The maximal chains with a given descent set are therefore counted by linear extensions
(`TauCeti.numChainsWithDescents_lowerSetLabel`). So the R-labeling theorem
`TauCeti.flagH_eq_numChainsWithDescents`, applied to this labeling, and the theorem
`TauCeti.flagH_lowerSet_eq_natCard_linearExtension` on the flag h-vector of the lattice of lower
sets count the same chains.

## Main definitions

* `TauCeti.lowerSetLabel ω`: the labeling of pairs of lower sets whose value at a covering pair is
  `ω` of the added element.

## Main results

* `TauCeti.isRLabeling_lowerSetLabel`: for a natural labelling `ω` it is an R-labeling.
* `TauCeti.numChainsWithDescents_lowerSetLabel`: the maximal chains of lower sets with descent set
  `S` are as many as the linear extensions whose word has descent set `S`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Example 3.14.3.
-/

public section

namespace TauCeti

open Function

variable {Q : Type*} [PartialOrder Q]

/-- The labeling of pairs of lower sets by a function `ω` on elements: the sum of `ω` over `J \ I`.
Its value at a covering pair `I ⋖ J` is `ω` of the element added to `I`
(`TauCeti.lowerSetLabel_of_insert_eq`). -/
noncomputable def lowerSetLabel (ω : Q → ℤ) (I J : LowerSet Q) : ℤ :=
  ∑ᶠ x ∈ (J : Set Q) \ I, ω x

/-- The label of a pair of lower sets is the sum of `ω` over their difference. -/
theorem lowerSetLabel_def (ω : Q → ℤ) (I J : LowerSet Q) :
    lowerSetLabel ω I J = ∑ᶠ x ∈ (J : Set Q) \ I, ω x := by
  rw [lowerSetLabel]

/-- If `J` is `I` with one element `a` added, the label of the pair `(I, J)` is `ω a`. -/
theorem lowerSetLabel_of_insert_eq (ω : Q → ℤ) {I J : LowerSet Q} {a : Q} (ha : a ∉ I)
    (h : insert a (I : Set Q) = J) : lowerSetLabel ω I J = ω a := by
  rw [lowerSetLabel, ← h, Set.insert_sdiff_of_notMem _ ha, sdiff_self]
  simp

/-- If a covering pair `I ⋖ J` adds the element `a`, its label is `ω a`. -/
private theorem lowerSetLabel_of_covBy (ω : Q → ℤ) {I J : LowerSet Q} {a : Q} (hIJ : I ⋖ J)
    (h : insert a (I : Set Q) = J) : lowerSetLabel ω I J = ω a :=
  lowerSetLabel_of_insert_eq ω
    (fun ha => hIJ.ne (SetLike.coe_injective ((Set.insert_eq_of_mem ha).symm.trans h))) h

/-- The label word of the saturated chain from `I` to `J` given by a linear extension `w` of `J \ I`
is `ω (w 0), ω (w 1), …`. -/
theorem chainLabels_linearExtensionEquivSaturatedChain (ω : Q → ℤ) {I J : LowerSet Q} (hIJ : I ≤ J)
    (w : {w : Fin ((J : Set Q) \ I).ncard ≃ ↥((J : Set Q) \ I) // StrictMono w.symm}) :
    chainLabels (lowerSetLabel ω) (LowerSet.linearExtensionEquivSaturatedChain hIJ w).val =
      (fun i => ω (w.val i)) ∘
        Fin.cast (LowerSet.length_linearExtensionEquivSaturatedChain hIJ w) :=
  funext fun i => (chainLabels_apply _ _ i).trans <| lowerSetLabel_of_covBy ω
    ((LowerSet.linearExtensionEquivSaturatedChain hIJ w).val.step i)
    (LowerSet.insert_linearExtensionEquivSaturatedChain hIJ w i)

/-- The label word of the maximal chain of lower sets given by a linear extension `w` is
`ω (w 0), ω (w 1), …`. -/
theorem chainLabels_linearExtensionEquivMaximalChain [Fintype Q] (ω : Q → ℤ)
    (w : {w : Fin (Fintype.card Q) ≃ Q // StrictMono w.symm}) :
    chainLabels (lowerSetLabel ω) (LowerSet.linearExtensionEquivMaximalChain w).val =
      (ω ∘ w.val) ∘ Fin.cast (LowerSet.length_linearExtensionEquivMaximalChain w) :=
  funext fun i => (chainLabels_apply _ _ i).trans <| lowerSetLabel_of_covBy ω
    ((LowerSet.linearExtensionEquivMaximalChain w).val.step i)
    (LowerSet.insert_linearExtensionEquivMaximalChain w i)

/-- A finite poset `P` with a natural labelling `ω` has exactly one linear extension along which
`ω` increases: the listing sorted by `ω`. -/
private theorem existsUnique_monotone_comp {P : Type*} [PartialOrder P] [Finite P] {n : ℕ}
    (hn : Nat.card P = n) {ω : P → ℤ} (hωi : Injective ω) (hω : StrictMono ω) :
    ∃! w : {w : Fin n ≃ P // StrictMono w.symm}, Monotone (ω ∘ w.val) := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card] at hn
  subst hn
  -- `ω ∘ w` is monotone exactly when a constant function is a partition of the chain of `w`
  refine (existsUnique_congr fun w => ?_).1
    (existsUnique_isPPartition_comp hωi ((isPPartition_const_iff ()).2 hω.monotone))
  exact isPPartition_const_iff (γ := ω ∘ w.val) ()

/-- **The R-labeling of the lattice of lower sets** (Stanley, EC1 Example 3.14.3). Let `ω` be a
natural labelling of a finite poset `Q`: injective, with `ω x < ω y` whenever `x < y`. Labelling a
covering pair `I ⋖ J` of lower sets by `ω` of the element of `J \ I` is an R-labeling of the lattice
of lower sets of `Q`. -/
theorem isRLabeling_lowerSetLabel [Finite Q] {ω : Q → ℤ} (hωi : Injective ω) (hω : StrictMono ω) :
    IsRLabeling (LowerSet Q) (lowerSetLabel ω) := by
  refine (isRLabeling_iff _ _).2 fun I J hIJ => ?_
  let e := LowerSet.linearExtensionEquivSaturatedChain hIJ
  -- the label word of a chain weakly increases exactly when `ω` does along its linear extension
  have hmono (w) : Monotone (chainLabels (lowerSetLabel ω) (e w).val) ↔
      Monotone ((fun x : ↥((J : Set Q) \ I) => ω x) ∘ w.val) := by
    rw [chainLabels_linearExtensionEquivSaturatedChain]
    refine ⟨fun h i j hij => ?_, fun h i j hij => h hij⟩
    exact h (a := i.cast (LowerSet.length_linearExtensionEquivSaturatedChain hIJ w).symm)
      (b := j.cast (LowerSet.length_linearExtensionEquivSaturatedChain hIJ w).symm) hij
  obtain ⟨w, hw, huniq⟩ := existsUnique_monotone_comp (P := ↥((J : Set Q) \ I)) rfl
    (hωi.comp Subtype.val_injective) fun x y hxy => hω hxy
  refine ⟨(e w).val, ⟨(e w).property.1, (e w).property.2, (hmono w).2 hw⟩, ?_⟩
  rintro c ⟨hI, hJ, hc⟩
  obtain ⟨w', hw'⟩ := e.surjective ⟨c, hI, hJ⟩
  obtain rfl : (e w').val = c := congrArg Subtype.val hw'
  rw [huniq w' ((hmono w').1 hc)]

/-- **Descents of maximal chains of lower sets.** Label each covering pair of lower sets of a finite
poset `Q` with `n` elements by `ω` of the added element. The maximal chains whose label word has
shifted descent set `S` are as many as the linear extensions `w` of `Q` whose word
`ω (w 0) ⋯ ω (w (n - 1))` has shifted descent set `S`. No condition on `ω` is needed. -/
theorem numChainsWithDescents_lowerSetLabel [Fintype Q] (ω : Q → ℤ) (S : Finset ℕ) :
    numChainsWithDescents (LowerSet Q) (lowerSetLabel ω) S =
      Nat.card {w : Fin (Fintype.card Q) ≃ Q //
        StrictMono w.symm ∧ (descentSet (ω ∘ w)).image (· + 1) = S} := by
  rw [numChainsWithDescents_eq_natCard]
  symm
  refine Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
    (LowerSet.linearExtensionEquivMaximalChain.subtypeEquiv fun w => ?_).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter _
        fun c : RelSeries {(A, B) : LowerSet Q × LowerSet Q | A ⋖ B} =>
        (descentSet (chainLabels (lowerSetLabel ω) c)).image (· + 1) = S).trans <|
          Equiv.subtypeEquivRight fun c => and_assoc
  rw [chainLabels_linearExtensionEquivMaximalChain, descentSet_comp_cast]

end TauCeti
