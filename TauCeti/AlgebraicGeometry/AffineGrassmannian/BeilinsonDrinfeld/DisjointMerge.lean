/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.DisjointMerge
import TauCeti.Data.Fin.SuccAbove

/-!
# Merging blocks of legs with disjoint graphs

Let `x_i : T ⟶ X` be finitely many legs over a base `B`, ordered in `m` blocks. A chain of
modifications of vector bundles on `T ×_B X` along these blocks has its `l`-th modification defined
over `TauCeti.AlgebraicGeometry.legsCompl`, the complement of the legs in the block `l`. Merge
consecutive blocks. This file proves that, if `X` is separated over `B` and any two legs in the same
merged block, but in distinct original blocks, have disjoint graphs, then the complements of the
legs satisfy the condition `TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge`. Under this
condition a chain of modifications can be recovered after forgetting the intermediate bundles
(`TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge.isEquivalence_coarsen`).

## Main results

* `TauCeti.AlgebraicGeometry.isDisjointMerge_legsCompl`: for a separated morphism, disjointness of
  the graphs of the legs implies the condition `IsDisjointMerge`;
* `TauCeti.AlgebraicGeometry.isDisjointMerge_legsCompl_succAbove`: the case of two adjacent blocks.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1 and the paragraph after Definition 2.14.
-/

public section

open CategoryTheory Limits

universe w u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open ModificationChain (IsDisjointMerge)

variable {B X : Scheme.{u}} {f : X ⟶ B} {T : Over B} {I : Type w} [Fintype I] {m m' : ℕ}
  {c : I → Fin m} {d : I → Fin m'} {x : I → (T ⟶ Over.mk f)}

/-- **Merging blocks of disjoint legs.** Let `f` be separated, and suppose that each leg in the
block `l` of `c` lies in the block `j` of `d` with `s j ≤ l < s (j + 1)`. If the graphs of two legs
are disjoint whenever they lie in the same block of `d` but in distinct blocks of `c`, then the
complements of the legs satisfy
`TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge`. -/
theorem isDisjointMerge_legsCompl [IsSeparated f] {s : Fin (m' + 1) →o Fin (m + 1)}
    (hs₀ : s 0 = 0) (hsₗ : s (Fin.last m') = Fin.last m)
    (hcd : ∀ i, s (d i).castSucc ≤ (c i).castSucc ∧ (c i).castSucc < s (d i).succ)
    (hx : ∀ i i', d i = d i' → c i < c i' →
      Disjoint (Set.range (graphSection (x i))) (Set.range (graphSection (x i')))) :
    IsDisjointMerge s (legsCompl c x) (legsCompl d x) where
  map_zero := hs₀
  map_last := hsₗ
  le := legsCompl_le_legsCompl_of_mem_block x s hcd
  transitionOpen_le j z hz := by
    rw [ModificationChain.mem_transitionOpen, min_eq_left (s.monotone j.castSucc_le_succ),
      max_eq_right (s.monotone j.castSucc_le_succ)] at hz
    refine mem_legsCompl_iff.mpr fun i hi ↦ ?_
    subst hi
    exact mem_legsCompl_iff.mp (hz (c i) (hcd i).1 (hcd i).2) i rfl
  codisjoint j l l' h₁ hl h₂ := by
    refine codisjoint_iff.mpr (top_le_iff.mp fun z _ ↦ ?_)
    by_contra hz
    simp only [TopologicalSpace.Opens.mem_sup, mem_legsCompl_iff, not_or, not_forall,
      not_not] at hz
    obtain ⟨⟨i, rfl, hi⟩, i', rfl, hi'⟩ := hz
    have hl' := Fin.castSucc_lt_castSucc_iff.mpr hl
    -- The blocks of `c` between `s j` and `s (j + 1)` are those merged into the block `j` of `d`.
    have hj : d i = j := s.monotone.eq_of_castSucc_le_and_lt_succ (hcd i) ⟨h₁, hl'.trans h₂⟩
    have hj' : d i' = j := s.monotone.eq_of_castSucc_le_and_lt_succ (hcd i') ⟨h₁.trans hl'.le, h₂⟩
    exact Set.disjoint_left.mp (hx i i' (hj.trans hj'.symm) hl) hi hi'

/-- **Merging two adjacent blocks.** Let `f` be separated. If the graphs of the legs in the block
`i` are disjoint from those of the legs in the block `i + 1`, then the complements of the legs
satisfy the condition for merging these two blocks. -/
theorem isDisjointMerge_legsCompl_succAbove [IsSeparated f] {c : I → Fin (m + 2)} (i : Fin (m + 1))
    (hx : ∀ j j', c j = i.castSucc → c j' = i.succ →
      Disjoint (Set.range (graphSection (x j))) (Set.range (graphSection (x j')))) :
    IsDisjointMerge (Fin.succAboveOrderEmb i.succ.castSucc).toOrderHom (legsCompl c x)
      (legsCompl (fun j ↦ i.predAbove (c j)) x) := by
  refine isDisjointMerge_legsCompl ?_ ?_ (fun j ↦ ?_) fun j j' h h' ↦ ?_
  · simp only [Fin.ext_iff, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
      Fin.val_succAbove, Fin.val_zero, Fin.val_castSucc, Fin.val_succ]
    grind
  · simp only [Fin.ext_iff, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
      Fin.val_succAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
    grind
  · simp only [Fin.le_def, Fin.lt_def, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
      Fin.val_succAbove, Fin.val_predAbove, Fin.val_castSucc, Fin.val_succ]
    grind
  · have key : c j = i.castSucc ∧ c j' = i.succ := by
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_predAbove, Fin.val_castSucc, Fin.val_succ] at *
      grind
    exact hx j j' key.1 key.2

end TauCeti.AlgebraicGeometry
