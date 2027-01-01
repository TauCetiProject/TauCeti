/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
public import TauCeti.Algebra.Polynomial.Laurent.Smooth
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Smooth
public import TauCeti.NumberTheory.LocalField.GaugeMeasure.AffineGroup
public import TauCeti.NumberTheory.LocalField.Units.FormMeasure
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.NumberTheory.LocalField.Topology

/-!
# The gauge measures of the additive and the multiplicative group

Let `K` be a nonarchimedean local field whose residue field has `q` elements, and `k` a field with a
homomorphism to `K`. This file computes the Haar measure `TauCeti.GaugeMeasure.gaugeMeasure K η` of
the standard gauge form `η` on the two affine groups of dimension one with coordinate `T`:

* on the additive group, with coordinate ring `k[T]`, the form `dT` gives the additive Haar measure
  of `K` for which `𝒪[K]` has volume one
  (`TauCeti.GaugeMeasure.map_gaugeMeasure_additiveGroup`);
* on the multiplicative group, with coordinate ring `k[T, T⁻¹]`, the form `dT/T` gives the measure
  `|x|_K⁻¹ dx` on `Kˣ` (`TauCeti.GaugeMeasure.map_gaugeMeasure_multiplicativeGroup`). So the units
  of `𝒪[K]` have mass `1 - q⁻¹`
  (`TauCeti.GaugeMeasure.gaugeMeasure_multiplicativeGroup_preimage_unitFiltration_zero`).

A left-invariant form is given by its value at the identity. For both groups this is the class of
`T` in the cotangent space at the identity, which has dimension one and is its own determinant line
by `TauCeti.detLineEquivOfFinrankEqOne`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, pp. 192-196.
-/

public section

open MeasureTheory Measure Set Filter Topology WithConv ValuativeRel Module
open TauCeti.Bialgebra (CotangentSpace TopFormLine cotangentMap)
open scoped NNReal ENNReal TauCeti.PointTopology LaurentPolynomial

namespace TauCeti

namespace GaugeMeasure

variable {k K : Type*} [Field k] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra k K] [MeasurableSpace K] [BorelSpace K]

/-- Let `Φ` be an isomorphism of the points of a group of dimension one with a topological group
`G`, and `j` the function on `G` corresponding to the coordinate `t`. A Haar measure on `G` that
near the identity is the volume in the coordinate `j` is the image under `Φ` of the measure of the
form with value `dt` at the identity. -/
private theorem map_gaugeMeasure_eq_of_finrank_eq_one {H G : Type*} [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] [MeasurableSpace (WithConv (H →ₐ[k] K))]
    [BorelSpace (WithConv (H →ₐ[k] K))] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (h1 : finrank k (CotangentSpace k H) = 1) {t : H}
    (ht : cotangentMap k H t ≠ 0) (Φ : WithConv (H →ₐ[k] K) ≃ₜ* G) {j : G → K}
    (hj : ∀ x, j (Φ x) = x.ofConv t) {ν : Measure G} [ν.IsHaarMeasure] {V : Set G}
    (hV : V ∈ 𝓝 1) (hν : ∀ s ⊆ V, MeasurableSet s → ν s = localAddHaar K (j '' s)) :
    (gaugeMeasure K (detLineEquivOfFinrankEqOne h1 (cotangentMap k H t))).map Φ = ν := by
  have hΦm : Measurable Φ := (map_continuous Φ).measurable
  have hΦm' : Measurable Φ.symm := (map_continuous Φ.symm).measurable
  have : (ν.map Φ.symm).IsHaarMeasure := Φ.symm.isHaarMeasure_map ν
  have h : ν.map Φ.symm = gaugeMeasure K (detLineEquivOfFinrankEqOne h1 (cotangentMap k H t)) := by
    refine eq_gaugeMeasure_of_exists_mem_nhds (t := fun _ : Fin 1 ↦ t) (c := 1)
      ((LinearEquiv.map_ne_zero_iff _).2 ht)
      (by simp [coe_detLineEquivOfFinrankEqOne, ExteriorAlgebra.ιMulti_apply])
      ⟨Φ ⁻¹' V, (map_continuous Φ).continuousAt.preimage_mem_nhds (by rwa [map_one]),
        fun s hs hsm ↦ ?_⟩
    have hs' : Φ.symm ⁻¹' s = Φ '' s := (Φ.toEquiv.image_eq_preimage_symm s).symm
    have h2 : (Measure.pi fun _ : Fin 1 ↦ localAddHaar K) ((fun x _ ↦ x.ofConv t) '' s) =
        localAddHaar K ((fun x ↦ x.ofConv t) '' s) := by
      rw [← (measurePreserving_funUnique (localAddHaar K) (Fin 1)).measure_preimage_equiv
        ((fun x ↦ x.ofConv t) '' s)]
      congr 1
      ext y
      simp [funext_iff]
    rw [map_apply hΦm' hsm, hν _ (hs' ▸ image_subset_iff.2 hs) (hΦm' hsm), hs', image_image,
      image_congr fun x _ ↦ hj x, h2]
    simp
  rw [← h, Measure.map_map hΦm hΦm']
  simp [Function.comp_def]

section Additive

variable [MeasurableSpace (WithConv (SymmetricAlgebra k k →ₐ[k] K))]
  [BorelSpace (WithConv (SymmetricAlgebra k k →ₐ[k] K))]

variable (k K) in
/-- **The gauge measure of the additive group**: the coordinate `T` on `𝔾ₐ(K)` takes the measure of
the invariant form `dT` to the additive Haar measure of `K` for which `𝒪[K]` has volume one. -/
theorem map_gaugeMeasure_additiveGroup :
    (gaugeMeasure K (detLineEquivOfFinrankEqOne (AdditiveGroup.finrank_cotangentSpace k)
      (cotangentMap k _ (SymmetricAlgebra.ι k k 1)))).map
        (fun x ↦ x.ofConv (SymmetricAlgebra.ι k k 1)) = localAddHaar K := by
  have hΦ (x : WithConv (SymmetricAlgebra k k →ₐ[k] K)) :
      (AdditiveGroup.gaPointsContinuousMulEquiv k K x).toAdd =
        x.ofConv (SymmetricAlgebra.ι k k 1) := by simp
  simp_rw [← hΦ]
  -- `Multiplicative K` is by definition the type `K`, with the same measures, and the instances of
  -- `TauCeti.MeasureTheory.Group.TypeTags` make `localAddHaar K` a Haar measure on it; the map
  -- `Multiplicative.toAdd` is the identity
  exact map_gaugeMeasure_eq_of_finrank_eq_one (ν := (localAddHaar K : Measure (Multiplicative K)))
    (AdditiveGroup.finrank_cotangentSpace k) (AdditiveGroup.cotangentMap_ι_one_ne_zero k)
    (AdditiveGroup.gaPointsContinuousMulEquiv k K) (j := Multiplicative.toAdd) hΦ univ_mem
    fun s _ _ ↦ congrArg (localAddHaar K) (image_id s).symm

end Additive

section Multiplicative

variable [MeasurableSpace (WithConv (k[T;T⁻¹] →ₐ[k] K))]
  [BorelSpace (WithConv (k[T;T⁻¹] →ₐ[k] K))]

variable (k K) in
/-- **The gauge measure of the multiplicative group**: under `𝔾ₘ(K) ≃ Kˣ` the measure of the
invariant form `dT/T` is the measure `|x|_K⁻¹ dx` on `Kˣ`. -/
theorem map_gaugeMeasure_multiplicativeGroup :
    (gaugeMeasure K (detLineEquivOfFinrankEqOne (MultiplicativeGroup.finrank_cotangentSpace k)
      (cotangentMap k _ (LaurentPolynomial.T 1)))).map
        (MultiplicativeGroup.pointsContinuousMulEquiv k K) =
      unitsFormMeasure K (localAddHaar K) := by
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  refine map_gaugeMeasure_eq_of_finrank_eq_one (MultiplicativeGroup.finrank_cotangentSpace k)
    (MultiplicativeGroup.cotangentMap_T_one_ne_zero k)
    (MultiplicativeGroup.pointsContinuousMulEquiv k K) (j := Units.val)
    (fun x ↦ by rw [MultiplicativeGroup.pointsContinuousMulEquiv_apply,
      MultiplicativeGroup.ofConv_T_one])
    ((isOpen_unitFiltration 0).mem_nhds (one_mem _)) fun s hs hsm ↦ ?_
  have hval : MeasurableSet (Units.val '' s) :=
    Units.measurableEmbedding_val₀.measurableSet_image.2 hsm
  rw [unitsFormMeasure_apply, withDensity_apply _ hval, ← setLIntegral_one]
  -- the density of `|dT/T|` is one on the units of `𝒪[K]`
  refine setLIntegral_congr_fun hval ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : normalizedAbsoluteValue K (u : K) = 1 :=
    (normalizedAbsoluteValue_eq_one_iff _).2 ((mem_unitFiltration_zero u).1 (hs hu))
  simp [hu1]

/-- **The mass of the units of `𝒪[K]`** for the invariant form `dT/T` on the multiplicative group is
`1 - q⁻¹`, where `q` is the cardinality of the residue field. -/
theorem gaugeMeasure_multiplicativeGroup_preimage_unitFiltration_zero :
    gaugeMeasure K (detLineEquivOfFinrankEqOne (MultiplicativeGroup.finrank_cotangentSpace k)
      (cotangentMap k _ (LaurentPolynomial.T 1)))
        (MultiplicativeGroup.pointsContinuousMulEquiv k K ⁻¹' unitFiltration K 0) =
      1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := by
  rw [← map_apply (map_continuous _).measurable (isOpen_unitFiltration 0).measurableSet,
    map_gaugeMeasure_multiplicativeGroup, unitsFormMeasure_unitFiltration_zero,
    localAddHaar_integer, mul_one]

end Multiplicative

end GaugeMeasure

end TauCeti
