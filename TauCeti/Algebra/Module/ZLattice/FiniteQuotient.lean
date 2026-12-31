/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import TauCeti.Topology.Algebra.Module.DiscreteSubgroup
public import Mathlib.Algebra.Module.ZLattice.Covolume

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Finite quotients of tori

Let `L` be a full lattice in a finite-dimensional real normed space `E`, so that `E ⧸ L` is a
compact torus, and let `F` be a finite subgroup of `E ⧸ L`. Its preimage
`L' = F.comap (QuotientAddGroup.mk' L)` in `E` contains `L` with `L' / L ≅ F`. It is again a full
lattice: it is discrete because `L` and `F` are, and it spans `E` because `L` does. The third
isomorphism theorem (`AddSubgroup.quotientComapMk'ContinuousAddEquiv`) identifies `(E ⧸ L) ⧸ F`
with `E ⧸ L'` as topological groups. So a finite quotient of a torus is a torus of the same
dimension; in circle coordinates for a basis of `L'` it is a product of `dim E` additive circles.

This is the statement used for compact connected Lie groups with trivial semisimple part: such a
group is the quotient of a torus `ℝʳ / Λ` by the finite group `Γ / Λ`, and is therefore itself a
torus.

## Main results

* `AddSubgroup.instIsZLatticeComapMk'`: the preimage `L'` in `E` of a finite subgroup of `E ⧸ L`
  is a full lattice. It is discrete by `AddSubgroup.instDiscreteTopologyComapMk'`.
* `AddSubgroup.nonempty_quotient_continuousAddEquiv_unitAddTorus`: `(E ⧸ L) ⧸ F` is a product
  of additive circles, indexed by any finite type of cardinality `dim E`.
* `AddSubgroup.covolume_eq_natCard_mul_covolume_comap_mk'`: the covolume of `L` is `#F` times
  that of `L'`.
* `LinearMap.instIsZLatticeRangeSupSpanInvNatCastSMul`: adjoining `(1 / m) • f l` to a full
  lattice `f Λ` gives a full lattice, the lattice of the quotient of the torus `E ⧸ f Λ` by
  translation by the torsion point `f l / m`. It is discrete by
  `LinearMap.instDiscreteTopologyRangeSupSpanInvNatCastSMul`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter I, § 3, and Chapter V, Theorem (8.1).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 6.31.
-/

public section

noncomputable section

open MeasureTheory Module QuotientAddGroup

namespace AddSubgroup

/-- The preimage in `E` of a finite subgroup of the torus `E ⧸ L` is a full lattice. -/
instance instIsZLatticeComapMk' {K : Type*} [NormedField K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] (L : AddSubgroup E) [DiscreteTopology L] [IsZLattice K L.toIntSubmodule]
    (F : AddSubgroup (E ⧸ L)) [Finite F] : IsZLattice K (F.comap (mk' L)).toIntSubmodule :=
  IsZLattice.of_le (L₁ := L.toIntSubmodule) (toIntSubmodule.monotone (le_comap_mk' L F))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : AddSubgroup E) [DiscreteTopology L] [IsZLattice ℝ L.toIntSubmodule]
  (F : AddSubgroup (E ⧸ L)) [Finite F]

/-- **A finite quotient of a torus is a product of circles.** For a finite subgroup `F` of the
torus `E ⧸ L`, the quotient `(E ⧸ L) ⧸ F` is isomorphic as a topological group to the product of
`dim E` additive circles, indexed by any finite type `ι` of that cardinality. -/
theorem nonempty_quotient_continuousAddEquiv_unitAddTorus {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ E) :
    Nonempty ((E ⧸ L) ⧸ F ≃ₜ+ UnitAddTorus ι) := by
  -- Circle coordinates in a `ℤ`-basis of the full lattice `L' = F.comap (mk' L)`, reindexed by `ι`.
  set L' := (F.comap (mk' L)).toIntSubmodule
  have := ZLattice.module_free ℝ L'
  have := ZLattice.module_finite ℝ L'
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L') = Fintype.card ι := by
    rw [hι, ← ZLattice.rank ℝ L', finrank_eq_card_chooseBasisIndex]
  let b := (Free.chooseBasis ℤ L').reindex (Fintype.equivOfCardEq hcard)
  exact ⟨(quotientComapMk'ContinuousAddEquiv L F).trans b.quotientLatticeEquiv⟩

/-- The preimage in `E` of a finite subgroup `F` of the torus `E ⧸ L` is a lattice whose covolume is
that of `L` divided by the order of `F`, for any Haar measure. -/
theorem covolume_eq_natCard_mul_covolume_comap_mk' [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    ZLattice.covolume L.toIntSubmodule μ =
      Nat.card F * ZLattice.covolume (F.comap (mk' L)).toIntSubmodule μ := by
  have hindex : L.relIndex (F.comap (mk' L)) = Nat.card F := by
    have h := relIndex_ker (F.comap (mk' L)) (mk' L)
    rwa [ker_mk', map_comap_eq_self_of_surjective (mk'_surjective L)] at h
  -- In linear coordinates `μ` is a multiple `c` of Lebesgue measure, and `c` multiplies both
  -- covolumes, so Mathlib's formula for lattices in `ι → ℝ` applies.
  let e : (Fin (finrank ℝ E) → ℝ) ≃L[ℝ] E := (finBasis ℝ E).equivFunL.symm
  have he : MeasurePreserving e (μ.map e.symm) μ :=
    ((e.symm.toHomeomorph.toMeasurableEquiv.measurable.measurePreserving μ).symm
      e.symm.toHomeomorph.toMeasurableEquiv)
  have : (μ.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ
  have hc (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
      ZLattice.covolume M μ = (μ.map e.symm).addHaarScalarFactor volume *
        ZLattice.covolume (ZLattice.comap ℝ M e.toLinearMap) := by
    have hdom := ZLattice.isAddFundamentalDomain
      (Free.chooseBasis ℤ (ZLattice.comap ℝ M e.toLinearMap))
    rw [← ZLattice.covolume_comap M μ (μ.map e.symm) he,
      ZLattice.covolume_eq_measure_fundamentalDomain _ _ (hdom _),
      ZLattice.covolume_eq_measure_fundamentalDomain _ _ (hdom volume), measureReal_def,
      measureReal_def,
      DFunLike.congr_fun (Measure.isAddLeftInvariant_eq_smul (μ.map e.symm) volume) _]
    simp
  have hle : ZLattice.comap ℝ L.toIntSubmodule e.toLinearMap ≤
      ZLattice.comap ℝ (F.comap (mk' L)).toIntSubmodule e.toLinearMap :=
    fun _ h ↦ le_comap_mk' L F h
  have hcoord := ZLattice.covolume_div_covolume_eq_relIndex _ _ hle
  rw [div_eq_iff (ZLattice.covolume_ne_zero _ _), ZLattice.comap_toAddSubgroup,
    ZLattice.comap_toAddSubgroup, relIndex_comap,
    map_comap_eq_self_of_surjective e.surjective] at hcoord
  rw [hc, hc, hcoord, toIntSubmodule_toAddSubgroup, toIntSubmodule_toAddSubgroup, hindex]
  ring

end AddSubgroup

/-- Adjoining `(1 / m) • f l` to a full lattice `f Λ` gives a full lattice
`f Λ + ℤ · f l / m`, the lattice of the quotient of the torus `E ⧸ f Λ` by translation by the
`m`-torsion point `f l / m`. It is discrete by
`LinearMap.instDiscreteTopologyRangeSupSpanInvNatCastSMul`. -/
instance LinearMap.instIsZLatticeRangeSupSpanInvNatCastSMul {𝕜 K Λ F : Type*} [DivisionRing 𝕜]
    [NormedField K] [AddCommGroup Λ] [NormedAddCommGroup F] [NormedSpace K F] [Module 𝕜 F]
    (f : Λ →ₗ[ℤ] F) [DiscreteTopology (LinearMap.range f)] [IsZLattice K (LinearMap.range f)]
    {m : ℕ} (l : Λ) :
    IsZLattice K (LinearMap.range f ⊔ ℤ ∙ ((m : 𝕜)⁻¹ • f l) : Submodule ℤ F) :=
  IsZLattice.of_le le_sup_left
