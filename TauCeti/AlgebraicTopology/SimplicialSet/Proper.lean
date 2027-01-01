/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Proper
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.HomotopyCartesian
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MappingSpace
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Properness of the Kan–Quillen classes of simplicial sets

The weak equivalences of simplicial sets are the maps whose geometric realization is a weak
homotopy equivalence, the cofibrations are the monomorphisms and the fibrations are the Kan
fibrations. This file proves that these classes are left and right proper
(`HomotopicalAlgebra.IsLeftProper`, `HomotopicalAlgebra.IsRightProper`): the pushout of a weak
equivalence along a monomorphism, and the pullback of a weak equivalence along a Kan fibration, are
weak equivalences. Properness only involves the three classes, so it holds for the Kan–Quillen model
structure on `SSet` as soon as that is assembled from them.

Right properness rests on the fact that the realization of a pullback square of a Kan fibration
`p : X ⟶ S` along any map `K ⟶ S` is a homotopy-cartesian square of spaces
(`SSet.isHomotopyCartesian_toTop_map_of_isPullback_of_fibration`). By the criterion
`SSet.isHomotopyCartesian_toTop_map_of_isPullback`, it suffices that over every simplex
`σ : Δ[n] ⟶ S` the base change `X_σ` of `p` contains the fibre over each vertex of `Δ[n]` by a weak
equivalence. The inclusion of a vertex into `Δ[n]` is anodyne
(`SSet.anodyneExtensions_stdSimplex_vertex`), and the pullback of an anodyne extension along the
Kan fibration `X_σ ⟶ Δ[n]` is anodyne (`SSet.anodyneExtensions.of_isPullback`), so the inclusion
of the fibre is even an anodyne extension. In particular the realization of the fibre of a Kan
fibration over a vertex is a homotopy fibre of its realization.

In a homotopy-cartesian square one of two parallel maps is a weak homotopy equivalence as soon as
the other one is. This gives two consequences for a pullback square of a Kan fibration `p` along
`s : K ⟶ S`:

* if `s` is a weak equivalence, then so is its base change `K ×_S X ⟶ X`
  (`SSet.modelCategoryQuillen.weakEquivalence_fst_of_isPullback`), which is right properness;
* if `p` is a weak equivalence, then so is its base change `K ×_S X ⟶ K`
  (`SSet.modelCategoryQuillen.weakEquivalence_snd_of_isPullback`). Applied to the vertices of the
  base, this says that the fibres of a Kan fibration which is a weak equivalence have weakly
  contractible realizations.

Left properness is a case of the gluing lemma
`SSet.modelCategoryQuillen.weakEquivalence_of_isPushout_of_isPushout`: the pushout square of a weak
equivalence `A ⟶ B` along a monomorphism `A ⟶ X` is the map of pushouts induced by a map from the
span `X ⟵ A ⟶ A` to the span `X ⟵ A ⟶ B`.

## Main results

* `SSet.isHomotopyCartesian_toTop_map_of_isPullback_of_fibration`: pullback squares of Kan
  fibrations realize to homotopy-cartesian squares.
* `SSet.modelCategoryQuillen.weakEquivalence_fst_of_isPullback`: the pullback of a weak
  equivalence along a Kan fibration is a weak equivalence.
* `SSet.modelCategoryQuillen.weakEquivalence_snd_of_isPullback`: the pullback of a Kan fibration
  which is a weak equivalence is a weak equivalence.
* `SSet.modelCategoryQuillen.isLeftProper`, `SSet.modelCategoryQuillen.isRightProper`: the
  Kan–Quillen classes are left and right proper.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, the lemma in the proof of Theorem B.
* P. G. Goerss, J. F. Jardine, *Simplicial homotopy theory*, Progress in Math. 174, Birkhäuser,
  1999, Section II.8 (properness of simplicial sets).
-/

public section

universe u

open CategoryTheory Limits HomotopicalAlgebra

namespace SSet

open modelCategoryQuillen

variable {X S Y K : SSet.{u}} {p : X ⟶ S} {a : Y ⟶ X} {q : Y ⟶ K} {s : K ⟶ S}

/-- **Pullbacks of Kan fibrations are homotopy pullbacks.** The realization of a pullback square
of a Kan fibration `p` along any map `s` is homotopy-cartesian. In particular the realization of the
fibre of `p` over a vertex is a homotopy fibre of the realization of `p`. -/
theorem isHomotopyCartesian_toTop_map_of_isPullback_of_fibration [Fibration p]
    (sq : IsPullback a q p s) : (sq.toCommSq.map toTop).IsHomotopyCartesian := by
  refine isHomotopyCartesian_toTop_map_of_isPullback (fun {n} σ v ↦ ?_) sq
  -- Over a simplex `σ`, the fibre over a vertex `v` is a base change of the anodyne vertex
  -- inclusion `v` along the Kan fibration `X_σ ⟶ Δ[n]`, hence anodyne.
  have h₁ := IsPullback.of_hasPullback p σ
  have : Fibration (pullback.snd p σ) :=
    ⟨(fibrations SSet.{u}).of_isPullback h₁ (mem_fibrations p)⟩
  have h₂ := IsPullback.of_hasPullback (pullback.snd p σ) v
  exact ⟨_, _, _, _, _, _, h₁, h₂, weakEquivalence_of_anodyneExtensions
    (anodyneExtensions.of_isPullback h₂.flip (anodyneExtensions_stdSimplex_vertex v))⟩

namespace modelCategoryQuillen

/-- **Right properness.** In a pullback square of a Kan fibration `p` along a weak equivalence `s`,
the map `a` parallel to `s` is a weak equivalence. -/
theorem weakEquivalence_fst_of_isPullback [Fibration p] [WeakEquivalence s]
    (sq : IsPullback a q p s) : WeakEquivalence a := by
  rw [weakEquivalence_iff]
  exact (TauCeti.isHomotopyCartesian_iff_top_of_bot _ ((weakEquivalence_iff s).1 ‹_›)).1
    ((CommSq.isHomotopyCartesian_iff _).1
      (isHomotopyCartesian_toTop_map_of_isPullback_of_fibration sq))

/-- In a pullback square of a Kan fibration `p` which is a weak equivalence, along any map `s`, the
map `q` parallel to `p` is a weak equivalence. For `s` the inclusion of a vertex, this says that the
fibres of `p` have weakly contractible realizations. -/
theorem weakEquivalence_snd_of_isPullback [Fibration p] [WeakEquivalence p]
    (sq : IsPullback a q p s) : WeakEquivalence q := by
  rw [weakEquivalence_iff]
  exact (TauCeti.isHomotopyCartesian_iff_top_of_bot _ ((weakEquivalence_iff p).1 ‹_›)).1
    ((CommSq.isHomotopyCartesian_iff _).1
      (isHomotopyCartesian_toTop_map_of_isPullback_of_fibration sq).flip)

/-- The Kan–Quillen classes of simplicial sets are right proper: the pullback of a weak equivalence
along a Kan fibration is a weak equivalence. -/
instance isRightProper : IsRightProper SSet.{u} :=
  (isRightProper_iff _).2 fun _ _ _ _ _ _ _ _ sq _ _ ↦ weakEquivalence_fst_of_isPullback sq

/-- The Kan–Quillen classes of simplicial sets are left proper: the pushout of a weak equivalence
along a monomorphism is a weak equivalence. -/
instance isLeftProper : IsLeftProper SSet.{u} := by
  refine (isLeftProper_iff _).2 fun A B X Y t l r b sq hl ht ↦ ?_
  have : Mono l := (cofibration_iff l).1 hl
  -- Compare the trivial pushout of the span `X ⟵ A ⟶ A` with the pushout `Y` of `X ⟵ A ⟶ B`.
  exact weakEquivalence_of_isPushout_of_isPushout (i := l) (i' := l)
    (IsPushout.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩) sq.flip
    (a := 𝟙 A) (b := 𝟙 X) (c := t) (by simp) (by simp) sq.w.symm

end modelCategoryQuillen

end SSet
