/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear.Matrix
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.MaximalCompact
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact

/-!
# The standard choices for automorphic forms on `GLₙ`

For `GLₙ` over a number field `K` there are standard choices of the auxiliary data that enter the
definition of an automorphic form: the identity embedding of `GLₙ`, the general linear group over
`𝓞 K` as integral model, and at an infinite place `w` the orthogonal group `O(n)`, if `w` is real,
or the unitary group `U(n)`, if `w` is complex.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.generalLinear`: the standard automorphic data for `GLₙ`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_compactSubgroupAtInfinity_generalLinear`: `K_∞` is the
  product of the standard maximal compact subgroups.
* `TauCeti.AdelicPoints.AutomorphicData.height_generalLinear`,
  `TauCeti.AdelicPoints.AutomorphicData.height_generalLinear_eq_of_forall_apply_eq`: the height is
  the height of the adelic matrix.
-/

public section

noncomputable section

open Matrix NumberField
open scoped MatrixGroups NumberField

namespace TauCeti

namespace AdelicPoints.AutomorphicData

universe u
variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- **The standard automorphic data for `GLₙ`** over a number field: the identity embedding, the
general linear group over `𝓞 K`, and `O(n)` at the real and `U(n)` at the complex places. -/
def generalLinear : AutomorphicData K (GeneralLinear.coordinateHopfAlgebra K n) where
  embedding := .id K n
  integralModel := .generalLinear K n ∅
  compactSubgroup w := (w.maxCompact (Fin n)).comap
    (infiniteLocalPointsGLEquiv K n w : InfiniteLocalPoints K _ w →* GL (Fin n) w.Completion)
  maximal_isCompact_compactSubgroup _ :=
    (Subgroup.maximal_isCompact_comap_iff _).2 InfinitePlace.maximal_isCompact_maxCompact

@[simp]
theorem embedding_generalLinear : (generalLinear K n).embedding = .id K n :=
  (rfl)

@[simp]
theorem integralModel_generalLinear :
    (generalLinear K n).integralModel = .generalLinear K n ∅ :=
  (rfl)

variable {K n}

/-- A local point of `GLₙ` at an infinite place lies in the compact subgroup of the standard data
exactly when its matrix lies in the standard maximal compact subgroup. -/
@[simp]
theorem mem_compactSubgroup_generalLinear {w : InfinitePlace K}
    {g : InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w} :
    g ∈ (generalLinear K n).compactSubgroup w ↔
      infiniteLocalPointsGLEquiv K n w g ∈ w.maxCompact (Fin n) :=
  (Iff.rfl)

/-- A family of points of `GLₙ` at the infinite places lies in `K_∞` for the standard data exactly
when the matrix at each place lies in the standard maximal compact subgroup: `O(n)` at a real and
`U(n)` at a complex place. -/
theorem mem_compactSubgroupAtInfinity_generalLinear
    {g : ∀ w, InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w} :
    g ∈ (generalLinear K n).compactSubgroupAtInfinity ↔
      ∀ w, infiniteLocalPointsGLEquiv K n w (g w) ∈ w.maxCompact (Fin n) := by
  simp

/-- The height of the standard data at an adelic point of `GLₙ` is the height of its matrix. -/
theorem height_generalLinear
    (x : AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)) :
    (generalLinear K n).height (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K _ x) =
      (GeneralLinear.pointsMulEquiv n x).dualAugmentedHeight := by
  have hx : BialgHom.mapDomain (.id K (GeneralLinear.coordinateHopfAlgebra K n)) x = x := by
    ext c
    simp
  rw [height_infinitePlacesFiniteContinuousMulEquiv, embedding_generalLinear,
    AdelicPoints.height_def]
  exact congrArg (fun y ↦ (GeneralLinear.pointsMulEquiv n y).dualAugmentedHeight) hx

/-- The height of the standard data is the height of the adelic matrix with the given components. -/
theorem height_generalLinear_eq_of_forall_apply_eq
    {g : (∀ w, InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w) ×
      FiniteAdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)}
    {y : GL (Fin n) (AdeleRing (𝓞 K) K)}
    (h₁ : ∀ w i j, (y i j).1 w = infiniteLocalPointsGLEquiv K n w (g.1 w) i j)
    (h₂ : ∀ i j, (y i j).2 = GeneralLinear.pointsMulEquiv n g.2 i j) :
    (generalLinear K n).height g = y.dualAugmentedHeight := by
  let x : AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n) :=
    (GeneralLinear.pointsMulEquiv n).symm y
  have hx : GeneralLinear.pointsMulEquiv n x = y := MulEquiv.apply_symm_apply _ _
  have hxy (i j : Fin n) := (congrArg (fun z : GL (Fin n) (AdeleRing (𝓞 K) K) ↦ z i j) hx).symm
  suffices H : infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K _ x = g by
    rw [← H, height_generalLinear, hx]
  refine Prod.ext (funext fun w ↦ (infiniteLocalPointsGLEquiv K n w).injective ?_)
    ((GeneralLinear.pointsMulEquiv n).injective ?_) <;> ext i j
  · rw [← h₁, hxy]
    simp only [infinitePlacesFiniteContinuousMulEquiv_apply_fst, infiniteLocalPointsGLEquiv_apply,
      GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
      infinitePlaceProjection_apply_apply]
  · rw [← h₂, hxy]
    simp only [infinitePlacesFiniteContinuousMulEquiv_apply_snd,
      GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
      finiteProjection_apply_apply]

end AdelicPoints.AutomorphicData

end TauCeti
