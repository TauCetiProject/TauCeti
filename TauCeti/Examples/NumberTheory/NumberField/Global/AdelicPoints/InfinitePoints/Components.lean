/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Components
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteComponents
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Examples of connected components of infinite adelic points

* For an affine group `G` of finite type over a number field `K`, the group `G(K_∞)` is a
  Hausdorff, second countable, locally compact and σ-compact topological group, and its identity
  component is an open subgroup of finite index. Here `G` need not be smooth or connected.
* The group `𝔾ₘ(K_∞) = K_∞ˣ` has `2 ^ r₁` connected components, for `r₁` the number of real places
  of `K`: two for each real place, and one for each complex place.
* The discrete group `ℤ` has infinitely many connected components, so it is not isomorphic, as a
  topological group, to the group of real points of an affine group of finite type over `ℝ`,
  although it is a closed subgroup of `ℝ`.
-/

public section

open NumberField

open scoped LaurentPolynomial

namespace TauCeti.AdelicPoints

section FiniteType

variable (K H : Type*) [Field K] [CommRing H] [HopfAlgebra K H]

example : T2Space (InfinitePoints K H) := inferInstance

variable [NumberField K] [Algebra.FiniteType K H]

example : SecondCountableTopology (InfinitePoints K H) := inferInstance

example : LocallyCompactSpace (InfinitePoints K H) := inferInstance

example : SigmaCompactSpace (InfinitePoints K H) := inferInstance

/-- The identity component of `G(K_∞)` is an open subgroup. -/
example :
    IsOpen (Subgroup.connectedComponentOfOne (InfinitePoints K H) : Set (InfinitePoints K H)) := by
  rw [← OpenSubgroup.toSubgroup_connectedComponentOfOne]
  exact (OpenSubgroup.connectedComponentOfOne (InfinitePoints K H)).isOpen

/-- The identity component of `G(K_∞)` has finite index. -/
example : (Subgroup.connectedComponentOfOne (InfinitePoints K H)).FiniteIndex :=
  inferInstance

end FiniteType

section MultiplicativeGroup

variable {K : Type*} [Field K]

/-- At a real place `w` the group `𝔾ₘ(K_w)` is `ℝˣ`, with two connected components. -/
theorem natCard_connectedComponents_multiplicativeGroup_of_isReal {w : InfinitePlace K}
    (hw : w.IsReal) :
    Nat.card (ConnectedComponents (InfiniteLocalPoints K K[T;T⁻¹] w)) = 2 := by
  let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
  let e : InfiniteLocalPoints K K[T;T⁻¹] w ≃ₜ* GL (Fin 1) ℝ :=
    ((InfinitePlace.Completion.realContinuousAlgEquiv hw
        rfl).symm.mapValueContinuousMulEquiv.trans
      (MultiplicativeGroup.pointsContinuousMulEquiv (R := K) (A := ℝ))).trans
        (Matrix.GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) ℝ).symm
  rw [Nat.card_congr e.toHomeomorph.connectedComponentsCongr.toEquiv,
    Matrix.GeneralLinearGroup.natCard_connectedComponents_real]

/-- At a complex place `w` the group `𝔾ₘ(K_w)` is `ℂˣ`, which is connected. -/
theorem natCard_connectedComponents_multiplicativeGroup_of_isComplex {w : InfinitePlace K}
    (hw : w.IsComplex) :
    Nat.card (ConnectedComponents (InfiniteLocalPoints K K[T;T⁻¹] w)) = 1 := by
  have := InfinitePlace.Completion.connectedSpace_units_of_isComplex hw
  rw [Nat.card_congr (MultiplicativeGroup.pointsContinuousMulEquiv (R := K)
    (A := w.Completion)).toHomeomorph.connectedComponentsCongr.toEquiv]
  simp

/-- The group `𝔾ₘ(K_∞) = K_∞ˣ` has `2 ^ r₁` connected components. -/
example [NumberField K] :
    Nat.card (ConnectedComponents (InfinitePoints K K[T;T⁻¹])) =
      2 ^ InfinitePlace.nrRealPlaces K := by
  classical
  have h (w : InfinitePlace K) :
      Nat.card (ConnectedComponents (InfiniteLocalPoints K K[T;T⁻¹] w)) =
        if w.IsReal then 2 else 1 := by
    split_ifs with hw
    · exact natCard_connectedComponents_multiplicativeGroup_of_isReal hw
    · exact natCard_connectedComponents_multiplicativeGroup_of_isComplex
        (InfinitePlace.not_isReal_iff_isComplex.1 hw)
  simp [natCard_connectedComponents_infinitePoints, h, Finset.prod_ite,
    InfinitePlace.nrRealPlaces, Fintype.card_subtype]

end MultiplicativeGroup

/-- The discrete group `ℤ` has infinitely many connected components, so it is not isomorphic, as
a topological group, to the group of real points of an affine group of finite type over `ℝ`. -/
example (H : Type*) [CommRing H] [HopfAlgebra ℝ H] [Algebra.FiniteType ℝ H] :
    IsEmpty (WithConv (H →ₐ[ℝ] ℝ) ≃ₜ* Multiplicative ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  have : Finite (ConnectedComponents (Multiplicative ℤ)) :=
    .of_equiv _ e.toHomeomorph.connectedComponentsCongr.toEquiv
  have hinj : ((↑) : Multiplicative ℤ → ConnectedComponents (Multiplicative ℤ)).Injective :=
    fun a b h ↦ by
      simpa [connectedComponent_eq_singleton] using ConnectedComponents.coe_eq_coe'.1 h
  exact not_finite_iff_infinite.2 (inferInstance : Infinite (Multiplicative ℤ))
    (.of_injective _ hinj)

end TauCeti.AdelicPoints
