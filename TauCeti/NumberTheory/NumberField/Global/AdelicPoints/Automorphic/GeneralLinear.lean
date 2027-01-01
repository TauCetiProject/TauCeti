/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Data
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear.Rat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Extension
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.MaximalCompact
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact

/-!
# The standard choices for automorphic forms on `GLₙ`

For `GLₙ` over a number field `K` there are standard choices of the auxiliary data that enter the
definition of an automorphic form: the identity embedding of `GLₙ`, the general linear group over
`𝓞 K` as integral model, and at an infinite place `w` the orthogonal group `O(n)`, if `w` is real,
or the unitary group `U(n)`, if `w` is complex.

Over `ℚ` the points at the infinite places are the matrices in `GLₙ(ℝ)`. There the standard maximal
compact subgroup at infinity is `O(n)`, and the standard height is the height of the adelic matrix,
read over the adeles for `𝓞 ℚ`; the matrix itself may be given over the adeles for any Dedekind
domain with fraction field `ℚ` over which `𝓞 ℚ` is integral, for example `ℤ`.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.generalLinear`: the standard automorphic data for `GLₙ`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_compactSubgroupAtInfinity_generalLinear`: `K_∞` is the
  product of the standard maximal compact subgroups.
* `TauCeti.AdelicPoints.AutomorphicData.height_generalLinear`,
  `TauCeti.AdelicPoints.AutomorphicData.height_generalLinear_eq_of_forall_apply_eq`: the height is
  the height of the adelic matrix.
* `TauCeti.AdelicPoints.AutomorphicData.mem_compactSubgroupAtInfinity_generalLinear_rat_iff`: over
  `ℚ`, `K_∞` is `O(n)`.
* `TauCeti.AdelicPoints.AutomorphicData.height_generalLinear_eq_of_ratEquiv`: over `ℚ`, the height
  is the height of the adelic matrix with a given real and finite part, read over the adeles for
  `𝓞 ℚ`.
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
    (GeneralLinear.pointsContinuousMulEquiv (k := K) (R := w.Completion) n :
      InfiniteLocalPoints K _ w →* GL (Fin n) w.Completion)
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
      GeneralLinear.pointsContinuousMulEquiv (k := K) (R := w.Completion) n g ∈
        w.maxCompact (Fin n) :=
  (Iff.rfl)

/-- A family of points of `GLₙ` at the infinite places lies in `K_∞` for the standard data exactly
when the matrix at each place lies in the standard maximal compact subgroup: `O(n)` at a real and
`U(n)` at a complex place. -/
theorem mem_compactSubgroupAtInfinity_generalLinear
    {g : ∀ w, InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w} :
    g ∈ (generalLinear K n).compactSubgroupAtInfinity ↔
      ∀ w, GeneralLinear.pointsContinuousMulEquiv (k := K) (R := w.Completion) n (g w) ∈
        w.maxCompact (Fin n) := by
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
    (h₁ : ∀ w i j, (y i j).1 w =
      GeneralLinear.pointsContinuousMulEquiv (k := K) (R := w.Completion) n (g.1 w) i j)
    (h₂ : ∀ i j, (y i j).2 = GeneralLinear.pointsMulEquiv n g.2 i j) :
    (generalLinear K n).height g = y.dualAugmentedHeight := by
  let x : AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n) :=
    (GeneralLinear.pointsMulEquiv n).symm y
  have hx : GeneralLinear.pointsMulEquiv n x = y := MulEquiv.apply_symm_apply _ _
  have hxy (i j : Fin n) := (congrArg (fun z : GL (Fin n) (AdeleRing (𝓞 K) K) ↦ z i j) hx).symm
  suffices H : infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K _ x = g by
    rw [← H, height_generalLinear, hx]
  refine Prod.ext (funext fun w ↦
      (GeneralLinear.pointsContinuousMulEquiv (k := K) (R := w.Completion) n).injective ?_)
    ((GeneralLinear.pointsMulEquiv n).injective ?_) <;> ext i j
  · rw [← h₁, hxy]
    simp only [infinitePlacesFiniteContinuousMulEquiv_apply_fst,
      GeneralLinear.pointsContinuousMulEquiv_apply,
      GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
      infinitePlaceProjection_apply_apply]
  · rw [← h₂, hxy]
    simp only [infinitePlacesFiniteContinuousMulEquiv_apply_snd,
      GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
      finiteProjection_apply_apply]

section Rat

/-! ### The standard data over `ℚ` -/

open GeneralLinear IsDedekindDomain NumberField.InfinitePlace.Completion

attribute [local instance high] InfinitePlace.completionAlgebra

/-- **The standard maximal compact subgroup at infinity of `GLₙ` over `ℚ` is `O(n)`**, the unitary
subgroup of `GLₙ(ℝ)`. -/
theorem mem_compactSubgroupAtInfinity_generalLinear_rat_iff
    {g : ∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w} :
    g ∈ (generalLinear ℚ n).compactSubgroupAtInfinity ↔
      ratInfinitePlacesGLContinuousMulEquiv n g ∈ unitarySubgroup (GL (Fin n) ℝ) := by
  rw [mem_compactSubgroupAtInfinity_generalLinear, ratInfinitePlacesGLContinuousMulEquiv_apply,
    ← InfinitePlace.mem_maxCompact_iff_of_isReal]
  exact Unique.forall_iff

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [Algebra R (𝓞 ℚ)] [IsScalarTower R (𝓞 ℚ) ℚ] [Algebra.IsIntegral R (𝓞 ℚ)]

/-- **The standard height on `GLₙ` over `ℚ` is the height of the adelic matrix.** If the real matrix
and the finite adelic matrix of `g` are the two components of an invertible matrix `x` over the
adeles for the ring of integers `R`, then the height of `g` is the height of the image of `x` in the
invertible matrices over the adeles for `𝓞 ℚ`. -/
theorem height_generalLinear_eq_of_ratEquiv
    {g : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ×
      FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ n)} {x : GL (Fin n) (AdeleRing R ℚ)}
    (h : ∀ i j, AdeleRing.ratEquiv (x i j) =
      (ratInfinitePlacesGLContinuousMulEquiv n g.1 i j,
        finiteAdelicPointsGLContinuousMulEquiv R ℚ (𝓞 ℚ) n g.2 i j)) :
    (generalLinear ℚ n).height g =
      (GeneralLinearGroup.map (adeleExtension R ℚ (𝓞 ℚ) ℚ) x).dualAugmentedHeight := by
  refine height_generalLinear_eq_of_forall_apply_eq (Unique.forall_iff.2 ?_) ?_ <;>
    intro i j <;> rw [GeneralLinearGroup.map_apply]
  · have hij := congrArg Prod.fst (h i j)
    rw [AdeleRing.ratEquiv_fst, ← AdeleRing.ratRealComponent_adeleExtension (B := 𝓞 ℚ),
      AdeleRing.ratRealComponent_apply, ratInfinitePlacesGLContinuousMulEquiv_apply,
      GeneralLinearGroup.map_apply] at hij
    exact (extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).injective hij
  · have hij := congrArg Prod.snd (h i j)
    rw [AdeleRing.ratEquiv_snd, finiteAdelicPointsGLContinuousMulEquiv_apply_apply] at hij
    rw [adeleExtension_snd, hij, finiteAdeleExtension_finiteAdeleExtensionEquiv_symm]

end Rat

end AdelicPoints.AutomorphicData

end TauCeti
