/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Extension
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The adelic points of `GLₙ` over `ℚ` as matrices

The field `ℚ` has one infinite place, with completion `ℝ`, so the points of `GLₙ` at the infinite
places are the matrices in `GLₙ(ℝ)`. Under this isomorphism of topological groups, and the one of
the finite adelic points with `GLₙ(𝔸_f)`, the diagonal rational points become the rational matrices,
the standard maximal compact subgroup at infinity becomes `O(n)`, and the standard height becomes
the height of the adelic matrix. The finite adeles are formed for any Dedekind domain `R` with
fraction field `ℚ` over which `𝓞 ℚ` is integral, for example `ℤ`.

## Main definitions

* `TauCeti.AdelicPoints.ratInfinitePlacesGLEquiv`: the isomorphism `∏_{w ∣ ∞} GLₙ(ℚ_w) ≃ GLₙ(ℝ)`.

## Main results

* `TauCeti.AdelicPoints.mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_rat_iff`: the
  diagonal rational points are the rational matrices.
* `TauCeti.AdelicPoints.mem_compactSubgroupAtInfinity_generalLinear_rat_iff`: the standard compact
  subgroup at infinity is `O(n)`.
* `TauCeti.AdelicPoints.height_generalLinear_eq_of_ratEquiv`: the standard height is the height of
  the adelic matrix.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField
open NumberField.InfinitePlace.Completion
open scoped NumberField

namespace TauCeti.AdelicPoints

open GeneralLinear PointTopology

attribute [local instance high] InfinitePlace.completionAlgebra

variable (n : ℕ)

/-- **The points of `GLₙ` at the infinite place of `ℚ` are the real matrices.** The product over the
infinite places has one factor, and the completion there is `ℝ`. -/
def ratInfinitePlacesGLEquiv :
    (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ≃ₜ* GL (Fin n) ℝ :=
  -- the unique factor
  let e₁ : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ≃ₜ*
      InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) Rat.infinitePlace :=
    { MulEquiv.piUnique _ with
      continuous_toFun := continuous_apply Rat.infinitePlace
      continuous_invFun := (Homeomorph.piUnique _).symm.continuous }
  -- the completion is `ℝ`
  let e₂ : GL (Fin n) Rat.infinitePlace.Completion ≃ₜ* GL (Fin n) ℝ :=
    { GeneralLinearGroup.mapEquiv (Fin n) (ringEquivRealOfIsReal Rat.isReal_infinitePlace) with
      continuous_toFun := GeneralLinearGroup.continuous_mapEquiv _
        (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous
      continuous_invFun := GeneralLinearGroup.continuous_mapEquiv
        (ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm
        (isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm.continuous }
  (e₁.trans (infiniteLocalPointsGLEquiv ℚ n Rat.infinitePlace)).trans e₂

variable {n}

/-- The real matrix of a family of points at the infinite places is the matrix at the infinite
place, read in `ℝ`. -/
@[simp]
theorem ratInfinitePlacesGLEquiv_apply
    (g : ∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) :
    ratInfinitePlacesGLEquiv n g =
      GeneralLinearGroup.map (extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)
        (infiniteLocalPointsGLEquiv ℚ n Rat.infinitePlace (g Rat.infinitePlace)) :=
  Units.ext <| Matrix.ext fun _ _ ↦ ringEquivRealOfIsReal_apply _ _

/-- The point at the infinite place with a given real matrix is the point whose matrix has the
corresponding entries in the completion. -/
@[simp]
theorem ratInfinitePlacesGLEquiv_symm_apply (M : GL (Fin n) ℝ) :
    (ratInfinitePlacesGLEquiv n).symm M Rat.infinitePlace =
      (infiniteLocalPointsGLEquiv ℚ n Rat.infinitePlace).symm
        (GeneralLinearGroup.map
          (ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm.toRingHom M) :=
  (rfl)

/-- **The standard maximal compact subgroup at infinity of `GLₙ` over `ℚ` is `O(n)`**, the unitary
subgroup of `GLₙ(ℝ)`. -/
theorem mem_compactSubgroupAtInfinity_generalLinear_rat_iff
    {g : ∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w} :
    g ∈ (AutomorphicData.generalLinear ℚ n).compactSubgroupAtInfinity ↔
      ratInfinitePlacesGLEquiv n g ∈ unitarySubgroup (GL (Fin n) ℝ) := by
  rw [AutomorphicData.mem_compactSubgroupAtInfinity_generalLinear, ratInfinitePlacesGLEquiv_apply,
    ← InfinitePlace.mem_maxCompact_iff_of_isReal]
  exact Unique.forall_iff

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [Algebra R (𝓞 ℚ)] [IsScalarTower R (𝓞 ℚ) ℚ] [Algebra.IsIntegral R (𝓞 ℚ)]

/-- **The diagonal rational points of `GLₙ` over `ℚ` are the rational matrices**, embedded
diagonally in `GLₙ(ℝ) × GLₙ(𝔸_f)`. -/
theorem mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_rat_iff
    {g : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ×
      FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ n)} :
    g ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ n) ↔
      ∃ γ : GL (Fin n) ℚ, GeneralLinearGroup.map (algebraMap ℚ ℝ) γ =
          ratInfinitePlacesGLEquiv n g.1 ∧
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing R ℚ)) γ =
          finiteAdelicPointsGLEquiv R ℚ (𝓞 ℚ) n g.2 := by
  rw [mem_rationalSubgroupOfInfinitePlacesFinite_generalLinear_iff (R := R)]
  have hforall {p : InfinitePlace ℚ → Prop} : (∀ w, p w) ↔ p Rat.infinitePlace := Unique.forall_iff
  refine exists_congr fun γ ↦ and_congr_left' (hforall.trans ?_)
  have hinj : Function.Injective (GeneralLinearGroup.map (n := Fin n)
      (extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)) :=
    GeneralLinearGroup.map_injective (RingHom.injective _)
  rw [ratInfinitePlacesGLEquiv_apply, ← hinj.eq_iff, ← MonoidHom.comp_apply,
    ← GeneralLinearGroup.map_comp, Subsingleton.elim (algebraMap ℚ ℝ)
      ((extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
        (algebraMap ℚ Rat.infinitePlace.Completion))]

/-- **The standard height on `GLₙ` over `ℚ` is the height of the adelic matrix.** If the real matrix
and the finite adelic matrix of `g` are the two components of an invertible matrix `x` over the
adeles for the ring of integers `R`, then the height of `g` is the height of `x`. -/
theorem height_generalLinear_eq_of_ratEquiv
    {g : (∀ w, InfiniteLocalPoints ℚ (coordinateHopfAlgebra ℚ n) w) ×
      FiniteAdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ n)} {x : GL (Fin n) (AdeleRing R ℚ)}
    (h : ∀ i j, AdeleRing.ratEquiv (x i j) =
      (ratInfinitePlacesGLEquiv n g.1 i j, finiteAdelicPointsGLEquiv R ℚ (𝓞 ℚ) n g.2 i j)) :
    (AutomorphicData.generalLinear ℚ n).height g =
      (GeneralLinearGroup.map (adeleExtension R ℚ (𝓞 ℚ) ℚ) x).dualAugmentedHeight := by
  refine AutomorphicData.height_generalLinear_eq_of_forall_apply_eq (Unique.forall_iff.2 ?_) ?_ <;>
    intro i j <;> rw [GeneralLinearGroup.map_apply]
  · have hij := congrArg Prod.fst (h i j)
    rw [AdeleRing.ratEquiv_fst, ← AdeleRing.ratRealComponent_adeleExtension (B := 𝓞 ℚ),
      AdeleRing.ratRealComponent_apply, ratInfinitePlacesGLEquiv_apply,
      GeneralLinearGroup.map_apply] at hij
    exact (extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).injective hij
  · have hij := congrArg Prod.snd (h i j)
    rw [AdeleRing.ratEquiv_snd, finiteAdelicPointsGLEquiv_apply_apply] at hij
    rw [adeleExtension_snd, hij, finiteAdeleExtension_finiteAdeleExtensionEquiv_symm]

end TauCeti.AdelicPoints
