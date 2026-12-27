/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteComponents
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Arithmetic subgroups in the real points

Let `G = Spec H` be an affine group of finite type over `ℚ`. An arithmetic subgroup `Γ` of `G(ℚ)`
is discrete in `G(ℝ)`: the integral points of a model over `ℤ` are the real points all of whose
coordinates are integers. The identity component `G(ℝ)⁰` has finite index in `G(ℝ)`, so
`Γ ∩ G(ℝ)⁰` has finite index in `Γ` and is again arithmetic. The second statement holds for
`S`-arithmetic subgroups over any field with a real embedding.

## Main declarations

* `TauCeti.AdelicPoints.IsSArithmetic.inf_comap_connectedComponentOfOne`: the elements of an
  `S`-arithmetic subgroup lying in the identity component of the real points form an
  `S`-arithmetic subgroup.
* `TauCeti.AdelicPoints.IsSArithmetic.discreteTopology_map_rationalToReal`: arithmetic subgroups are
  discrete in the real points.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, pp. 33–35.
-/

public section

open IsDedekindDomain
open TauCeti.IntegralModel (SIntegerModel)

namespace TauCeti.AdelicPoints

open PointTopology

universe u

/-- **Restriction to the identity component of the real points.** Let `Γ ⊆ G(K)` be
`S`-arithmetic, and embed `K` in `ℝ`. The elements of `Γ` lying in `G(ℝ)⁰` form an `S`-arithmetic
subgroup, since `G(ℝ)⁰` has finite index in `G(ℝ)`. -/
theorem IsSArithmetic.inf_comap_connectedComponentOfOne {R : Type*} [CommRing R]
    [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K] {H : Type u}
    [CommRing H] [HopfAlgebra K H] [Algebra K ℝ] {S : Set (HeightOneSpectrum R)}
    {Γ : Subgroup (WithConv (H →ₐ[K] K))} (hΓ : IsSArithmetic S Γ) :
    IsSArithmetic S (Γ ⊓ (Subgroup.connectedComponentOfOne (WithConv (H →ₐ[K] ℝ))).comap
      (rationalToReal K H)) := by
  have := hΓ.finiteType
  have : (Γ ⊓ (Subgroup.connectedComponentOfOne (WithConv (H →ₐ[K] ℝ))).comap
      (rationalToReal K H)).IsFiniteRelIndex Γ :=
    (inferInstance : Γ.IsFiniteRelIndex Γ).inf Subgroup.isFiniteRelIndex_of_finiteIndex
  exact hΓ.of_le inf_le_left

variable {H : Type} [CommRing H] [HopfAlgebra ℚ H]

/-- The global integral points of a model over `ℤ` form a discrete subgroup of the real points. -/
private theorem discreteTopology_map_globalPoints
    (M : SIntegerModel ℤ ℚ H (∅ : Set (HeightOneSpectrum ℤ))) :
    DiscreteTopology ((M.globalPoints ∅ subset_rfl).map
      (rationalToReal ℚ H)) := by
  have := M.finitePresentation
  let A := (∅ : Set (HeightOneSpectrum ℤ)).integer ℚ
  -- The integral points are the points of `M` with values in the image `B` of `ℤ` in `ℝ`.
  let B : Subalgebra A ℝ := (Set.integerSubalgebra ℚ
    (subset_rfl : (∅ : Set (HeightOneSpectrum ℤ)) ⊆ ∅)).map (IsScalarTower.toAlgHom A ℚ ℝ)
  have hB : (B : Set ℝ) ⊆ Set.range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨m, hm⟩ := (Set.mem_integer_empty_iff ℚ).1 ((Set.mem_integerSubalgebra ℚ _).1 hb)
    exact ⟨m, by simp [← hm]⟩
  have : DiscreteTopology B :=
    (Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range.mono hB).to_subtype
  have : DiscreteTopology (M.coord →ₐ[A] B) := discreteTopology_of_finiteType
  have : DiscreteTopology (WithConv (M.coord →ₐ[A] B)) :=
    isHomeomorph_ofConv.isEmbedding.discreteTopology
  rw [← SetLike.isDiscrete_iff_discreteTopology]
  have hemb := IntegralModel.isEmbedding_pointsMap M.genericFiberEquiv B
  refine hemb.isInducing.isDiscrete_range.mono ?_
  rintro _ ⟨g, hg, rfl⟩
  refine (IntegralModel.mem_mrange_pointsMap_iff M.genericFiberEquiv B).2 fun a ↦ ?_
  rw [rationalToReal_apply_apply]
  exact ⟨_, (Set.mem_integerSubalgebra ℚ _).2 ((M.mem_globalPoints_iff subset_rfl).1 hg a), rfl⟩

/-- **Arithmetic subgroups are discrete in the real points.** If `Γ` is an arithmetic subgroup of
the rational points of an affine group over `ℚ`, then its image in the real points is discrete. -/
theorem IsSArithmetic.discreteTopology_map_rationalToReal {Γ : Subgroup (WithConv (H →ₐ[ℚ] ℚ))}
    (hΓ : IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Γ) :
    DiscreteTopology (Γ.map (rationalToReal ℚ H)) := by
  obtain ⟨S₀, h, M, hM⟩ := isSArithmetic_def.1 hΓ
  obtain rfl := Set.subset_empty_iff.1 h
  exact (hM.map _).discreteTopology_iff.2 (discreteTopology_map_globalPoints M)

end TauCeti.AdelicPoints
