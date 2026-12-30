/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Thin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# Thin and nonthin face posets

* `TauCeti.CircleFace` is the face poset of the circle with two vertices and two edges, in which
  each edge lies above both vertices. With a least and a greatest element adjoined it is thin
  (`isThin_withBot_withTop_circleFace`). Its order complex is a `4`-cycle, in which every vertex
  lies in two edges (`isPseudomanifoldOfDim_orderComplex_circleFace`).
* The two-element chain is thin, but it is not thin after a least and a greatest element are
  adjoined (`isThin_fin_two`, `not_isThin_withBot_withTop_fin_two`). Its order complex is an edge,
  whose two ends lie in one edge each. So thinness of a poset itself does not give the ridge
  condition.
-/

public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TauCeti

/-- The face poset of the circle with two vertices and two edges. The first entry says whether a
cell is an edge, and the second one distinguishes the two cells of each dimension. -/
@[expose] def CircleFace : Type := Bool × Bool

namespace CircleFace

instance : DecidableEq CircleFace := inferInstanceAs (DecidableEq (Bool × Bool))
instance : Fintype CircleFace := inferInstanceAs (Fintype (Bool × Bool))
instance : Nonempty CircleFace := ⟨(false, false)⟩

/-- Two different cells are related when the first is a vertex and the second is an edge. -/
instance : PartialOrder CircleFace where
  le a b := a = b ∨ a.1 < b.1
  le_refl _ := .inl rfl
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE CircleFace :=
  fun a b => inferInstanceAs (Decidable (a = b ∨ a.1 < b.1))

instance : DecidableLT CircleFace := decidableLTOfDecidableLE

end CircleFace

/-- The order complex of the face poset of the circle with two vertices and two edges is a pure
complex of dimension one. -/
theorem isPure_orderComplex_circleFace :
    IsPure (orderComplex CircleFace).toPreAbstractSimplicialComplex 1 := by
  refine isPure_iff.mpr fun σ hσ => ?_
  have key : ∀ σ : Finset CircleFace, (σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p) →
      ∃ τ : Finset CircleFace, (τ.Nonempty ∧ ∀ p ∈ τ, ∀ q ∈ τ, p ≤ q ∨ q ≤ p) ∧
        σ ⊆ τ ∧ τ.card = 1 + 1 := by
    decide
  obtain ⟨τ, hτ, h⟩ := key σ (mem_orderComplex_iff'.mp hσ)
  exact ⟨τ, mem_orderComplex_iff'.mpr hτ, h⟩

/-- **The face poset of the circle with two vertices and two edges is thin** once a least and a
greatest element are adjoined. -/
theorem isThin_withBot_withTop_circleFace : IsThin (WithBot (WithTop CircleFace)) := by
  rw [isThin_withBot_withTop_iff_of_isPure isPure_orderComplex_circleFace le_rfl]
  refine ⟨isThin_iff.mpr fun x y z hxy hyz => ?_, fun y hy _ => ?_, fun x hx _ => ?_⟩
  · have : ∀ x y z : CircleFace, x < y → ¬ y < z := by decide
    exact (this x y z hxy.lt hyz.lt).elim
  · obtain ⟨x, hxy⟩ := not_isMin_iff.mp hy
    have : ∀ x y : CircleFace, x < y → (Finset.univ.filter (· < y)).card = 2 := by decide
    rw [Set.ncard_eq_toFinset_card', ← this x y hxy]
    congr 1
    ext
    simp
  · obtain ⟨y, hxy⟩ := not_isMax_iff.mp hx
    have : ∀ x y : CircleFace, x < y → (Finset.univ.filter (x < ·)).card = 2 := by decide
    rw [Set.ncard_eq_toFinset_card', ← this x y hxy]
    congr 1
    ext
    simp

/-- In the order complex of the face poset of the circle with two vertices and two edges, which is a
`4`-cycle, every vertex lies in exactly two edges. -/
theorem isPseudomanifoldOfDim_orderComplex_circleFace :
    IsPseudomanifoldOfDim (orderComplex CircleFace).toPreAbstractSimplicialComplex 1 :=
  (isThin_withBot_withTop_iff_isPseudomanifoldOfDim isPure_orderComplex_circleFace).mp
    isThin_withBot_withTop_circleFace

/-- The two-element chain has no interval of rank two, so it is thin. -/
theorem isThin_fin_two : IsThin (Fin 2) :=
  isThin_iff.mpr fun x y z hxy hyz => by
    have hxy := hxy.lt
    have hyz := hyz.lt
    omega

/-- **Thinness of a poset itself is weaker.** The two-element chain is not thin after a least and a
greatest element are adjoined, since `1` covers only one minimal element. -/
theorem not_isThin_withBot_withTop_fin_two : ¬ IsThin (WithBot (WithTop (Fin 2))) := by
  rw [isThin_withBot_withTop_iff]
  rintro ⟨-, h, -⟩
  have hcov : (0 : Fin 2) ⋖ 1 := ⟨by decide, by decide⟩
  have hIio : Set.Iio (1 : Fin 2) = {0} := by
    ext x
    rw [Set.mem_Iio, Set.mem_singleton_iff]
    omega
  simpa [hIio] using h (fun x _ => Fin.zero_le x) hcov

end TauCeti
