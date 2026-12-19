/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.PullbackHom
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.LiftingProperties.Over
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Kan fibrations and interval objects in based simplicial sets

The based mapping simplicial set preserves Kan fibrations in its target. In particular,
based maps into a Kan complex form a Kan complex, and simplicial loops preserve Kan complexes.
These are point-set lifting statements, independent of a stable model structure.

The target-only assertion is the based pullback–hom corner theorem applied to the
initial based map. The Kan-complex assertion uses the unpointed restriction map at
the basepoint; its fibre retains the prescribed basepoint.

The smash unit is a discrete Kan complex. Factoring its fold map gives a based interval
object whose first endpoint inclusion is an anodyne extension.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Chapter I.
-/

public section

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra
open scoped Simplicial

universe u

namespace TauCeti.PointedSSet

open SSet.modelCategoryQuillen

variable {X E B : PointedSSet.{u}}

/-- The based mapping simplicial set preserves Kan fibrations in the target. -/
instance fibration_ihom_map (X : PointedSSet.{u}) (p : E ⟶ B) [Fibration p.right] :
    Fibration ((PointedSSet.ihom X).map p).right :=
  fibration_pullbackObjObjπ (initial.to X) p
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to X) p
      initialIsInitial)

/-- Based maps into a Kan complex form a Kan complex, with no hypothesis on the source. -/
instance kanComplex_ihom (X E : PointedSSet.{u}) [SSet.KanComplex E.right] :
    SSet.KanComplex ((PointedSSet.ihom X).obj E).right := by
  have hf : Fibration (SSet.stdSimplex.isTerminalObj₀.from (basedMaps X E).toSSet) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact MorphismProperty.of_isPullback (basedMaps_isPullback X E)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
  exact (isFibrant_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀).2 hf

open MorphismProperty

/-- The smash unit is a Kan complex, since its underlying simplicial set is constant. -/
instance kanComplex_smashUnit : SSet.KanComplex (𝟙_ PointedSSet.{u}).right := by
  let U := 𝟙_ PointedSSet.{u}
  let v : ULift.{u} Bool → U.right _⦋0⦌ :=
    fun b ↦ if b.down then tensorUnitSimplex _ else U.point _
  have hv : Function.Bijective v := by
    constructor
    · rintro ⟨_ | _⟩ ⟨_ | _⟩ h
      · rfl
      · exact (tensorUnitSimplex_ne_point _ h.symm).elim
      · exact (tensorUnitSimplex_ne_point _ h).elim
      · rfl
    · intro x
      rcases eq_point_or_eq_tensorUnitSimplex x with rfl | rfl
      · exact ⟨⟨false⟩, rfl⟩
      · exact ⟨⟨true⟩, rfl⟩
  let u := (SSet.constHomEquiv _).symm v
  have : IsIso u := by
    apply SSet.isIso_constHomEquiv_symm hv
    intro n x
    rcases eq_point_or_eq_tensorUnitSimplex x with rfl | rfl
    · exact ⟨_, map_point U _⟩
    · exact ⟨_, map_tensorUnitSimplex _⟩
  have : Fibration (inv u) :=
    (HomotopicalAlgebra.fibration_iff _).2 ((fibrations _).of_isIso _)
  exact isFibrant_of_fibration (inv u)

/-- There is a based interval object: a monomorphism from the two copies of the unit and
a contraction whose first section is an anodyne extension. -/
theorem exists_smashUnit_interval :
    ∃ (K : PointedSSet.{u}) (j : (𝟙_ _) ⨿ (𝟙_ _) ⟶ K) (p : K ⟶ 𝟙_ _),
      j ≫ p = coprod.desc (𝟙 _) (𝟙 _) ∧ Mono j.right ∧
        SSet.anodyneExtensions (coprod.inl ≫ j).right := by
  have : HasFactorization (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp := by
    rw [← llp_rlp_I, rlp_llp_rlp]
    infer_instance
  let U := 𝟙_ PointedSSet.{u}
  let D := factorizationData (monomorphisms SSet.{u}).under
    (monomorphisms SSet.{u}).rlp.under (coprod.desc (𝟙 U) (𝟙 U))
  refine ⟨D.Z, D.i, D.p, D.fac, D.hi, ?_⟩
  have hp : (monomorphisms SSet.{u}).rlp D.p.right := D.hp
  have : Fibration D.p.right :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (antitone_rlp J_le_monomorphisms _ hp)
  have : SSet.KanComplex D.Z.right := isFibrant_of_fibration D.p.right
  have he : (coprod.inl ≫ D.i).right ≫ D.p.right = 𝟙 _ := by
    rw [← Under.comp_right, Category.assoc, D.fac, coprod.inl_desc, Under.id_right]
  have := mono_of_mono_fac he
  rw [SSet.anodyneExtensions_iff_isWeakHomotopyEquivalence]
  have := SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms hp
  have : SSet.IsWeakHomotopyEquivalence ((coprod.inl ≫ D.i).right ≫ D.p.right) := by
    rw [he]
    infer_instance
  exact SSet.IsWeakHomotopyEquivalence.of_postcomp _ D.p.right

end TauCeti.PointedSSet
