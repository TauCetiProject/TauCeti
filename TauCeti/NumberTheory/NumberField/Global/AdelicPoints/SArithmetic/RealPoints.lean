/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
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

For a compact subgroup `U` of `G(𝔸_f)`, not necessarily open, the groups `Γ_{x,U} = G(ℚ) ∩ x U x⁻¹`
are also discrete in `G(ℝ)`, since they are contained in an arithmetic group up to finite index.

## Main declarations

* `TauCeti.AdelicPoints.IsSArithmetic.inf_comap_connectedComponentOfOne`: the elements of an
  `S`-arithmetic subgroup lying in the identity component of the real points form an
  `S`-arithmetic subgroup.
* `TauCeti.AdelicPoints.IsSArithmetic.discreteTopology_map_rationalToReal`: arithmetic subgroups are
  discrete in the real points.
* `TauCeti.AdelicPoints.discreteTopology_map_rationalToReal_levelArithmetic`: the groups `Γ_{x,U}`
  of a compact level are discrete in the real points.
* `TauCeti.AdelicPoints.discreteTopology_map_pointsBaseChange_iff`: discreteness in `G(ℝ)` can be
  read in the real points of the base change `G_ℝ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, pp. 33–35.
-/

public section

open IsDedekindDomain TensorProduct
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

/-- **The groups of compact levels are discrete in the real points.** For a compact subgroup `U` of
`G(𝔸_f)`, which need not be open, the image of `Γ_{x,U} = G(ℚ) ∩ x U x⁻¹` in `G(ℝ)` is discrete. -/
theorem discreteTopology_map_rationalToReal_levelArithmetic [Algebra.FiniteType ℚ H]
    (x : FiniteAdelicPoints ℤ ℚ H) {U : Subgroup (FiniteAdelicPoints ℤ ℚ H)}
    (hU : IsCompact (U : Set (FiniteAdelicPoints ℤ ℚ H))) :
    DiscreteTopology ((levelArithmetic x U).map (rationalToReal ℚ H)) := by
  -- Compare with the arithmetic group of a compact open level `V`: `Γ_{x,U} ∩ Γ_{x,V}` has finite
  -- index in `Γ_{x,U}`.
  obtain ⟨V⟩ := (inferInstance : Nonempty (CompactOpenSubgroup (FiniteAdelicPoints ℤ ℚ H)))
  let V' : Subgroup (FiniteAdelicPoints ℤ ℚ H) := V.toSubgroup
  let r := rationalToReal ℚ H
  have hV : DiscreteTopology ((levelArithmetic x V').map r) :=
    (isSArithmetic_empty_levelArithmetic x (U := V') V.isCompact
      V.isOpen).discreteTopology_map_rationalToReal
  have hUV : DiscreteTopology ((levelArithmetic x U ⊓ levelArithmetic x V').map r) :=
    DiscreteTopology.of_subset hV (Subgroup.map_mono inf_le_right)
  have : ((levelArithmetic x U ⊓ levelArithmetic x V').map r).IsFiniteRelIndex
      ((levelArithmetic x U).map r) :=
    Subgroup.IsFiniteRelIndex.map r ⟨(Subgroup.inf_relIndex_left _ _).trans_ne <|
      relIndex_levelArithmetic_ne_zero x (U' := V') V.isOpen hU⟩
  exact (Subgroup.discreteTopology_iff_of_isFiniteRelIndex (Subgroup.map_mono inf_le_left)).1 hUV

/-- **Discreteness in the real points of the base change.** The groups `G(ℝ)` and `G_ℝ(ℝ)` are
homeomorphic, so a subgroup of `G(ℚ)` is discrete in one exactly when it is discrete in the
other. -/
theorem discreteTopology_map_pointsBaseChange_iff {Γ : Subgroup (WithConv (H →ₐ[ℚ] ℚ))} :
    DiscreteTopology (Γ.map (AlgHom.pointsBaseChange ℝ) :
        Subgroup (WithConv (ℝ ⊗[ℚ] H →ₐ[ℝ] ℝ))) ↔
      DiscreteTopology (Γ.map (rationalToReal ℚ H)) := by
  let e := baseChangePointsContinuousMulEquiv (k := ℚ) (K := ℝ) (A := H) (R := ℝ)
  have h : ((Γ.map (AlgHom.pointsBaseChange ℝ) : Subgroup (WithConv (ℝ ⊗[ℚ] H →ₐ[ℝ] ℝ))) :
      Set (WithConv (ℝ ⊗[ℚ] H →ₐ[ℝ] ℝ))) = e '' (Γ.map (rationalToReal ℚ H)) := by
    ext g
    simp [e, AlgHom.pointsBaseChange_def, rationalToReal_def]
  rw [← SetLike.isDiscrete_iff_discreteTopology, ← SetLike.isDiscrete_iff_discreteTopology, h]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.image (f := e) e.toHomeomorph.isInducing⟩
  rw [← Set.preimage_image_eq (Γ.map (rationalToReal ℚ H) : Set _) e.injective]
  exact hs.preimage (f := e) e.continuous_toFun.continuousOn e.injective

end TauCeti.AdelicPoints
