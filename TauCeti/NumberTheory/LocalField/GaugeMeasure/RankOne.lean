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
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.Haar.Unique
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

/-- On a group of dimension one, near the identity the measure of the form with value `dt` at the
identity is the volume in the coordinate `t`. -/
private theorem exists_mem_nhds_gaugeMeasure_apply_of_finrank_eq_one {H : Type*} [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] [MeasurableSpace (WithConv (H →ₐ[k] K))]
    [BorelSpace (WithConv (H →ₐ[k] K))] (h1 : finrank k (CotangentSpace k H) = 1) {t : H}
    (ht : cotangentMap k H t ≠ 0) :
    ∃ U ∈ 𝓝 (1 : WithConv (H →ₐ[k] K)), ∀ s ⊆ U, MeasurableSet s →
      gaugeMeasure K (detLineEquivOfFinrankEqOne h1 (cotangentMap k H t)) s =
        localAddHaar K ((fun x ↦ x.ofConv t) '' s) := by
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_gaugeMeasure_apply (K := K) (t := fun _ : Fin 1 ↦ t)
    (c := 1) (η := detLineEquivOfFinrankEqOne h1 (cotangentMap k H t))
    (LinearIndependent.of_subsingleton 0 ht)
    (by simp [coe_detLineEquivOfFinrankEqOne, ExteriorAlgebra.ιMulti_apply])
  refine ⟨U, hU, fun s hs hsm ↦ ?_⟩
  rw [h s hs hsm, map_one, map_one, NNRat.cast_one, ENNReal.coe_one, one_mul]
  have h2 := (measurePreserving_funUnique (localAddHaar K) (Fin 1)).measure_preimage_equiv
    ((fun x ↦ x.ofConv t) '' s)
  refine (congrArg _ ?_).trans h2
  rw [← MeasurableEquiv.image_symm, image_image]
  -- the inverse of `MeasurableEquiv.funUnique` sends `a` to the constant function `a`
  rfl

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
  have h0 := AdditiveGroup.cotangentMap_ι_one_ne_zero k
  set μ := gaugeMeasure K (detLineEquivOfFinrankEqOne (AdditiveGroup.finrank_cotangentSpace k)
      (cotangentMap k _ (SymmetricAlgebra.ι k k 1)))
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_gaugeMeasure_apply_of_finrank_eq_one (K := K)
    (AdditiveGroup.finrank_cotangentSpace k) h0
  let Φ : WithConv (SymmetricAlgebra k k →ₐ[k] K) ≃ₜ K :=
    (AdditiveGroup.gaPointsContinuousMulEquiv k K).toHomeomorph.trans Homeomorph.ofAdd.symm
  have hΦ : (fun x : WithConv (SymmetricAlgebra k k →ₐ[k] K) ↦
      x.ofConv (SymmetricAlgebra.ι k k 1)) = Φ :=
    funext fun x ↦ by simp [Φ]
  have hΦ_mul (x y : WithConv (SymmetricAlgebra k k →ₐ[k] K)) : Φ (x * y) = Φ x + Φ y :=
    congrArg Multiplicative.toAdd (map_mul (AdditiveGroup.gaPointsContinuousMulEquiv k K) x y)
  have hΦ_one : Φ 1 = 0 :=
    congrArg Multiplicative.toAdd (map_one (AdditiveGroup.gaPointsContinuousMulEquiv k K))
  have hΦm : Measurable Φ := Φ.continuous.measurable
  rw [hΦ] at h ⊢
  have : (μ.map Φ).IsAddLeftInvariant := ⟨fun a ↦ by
    obtain ⟨g, rfl⟩ := Φ.surjective a
    rw [Measure.map_map (measurable_const_add _) hΦm]
    conv_rhs => rw [← map_mul_left_eq_self μ g, Measure.map_map hΦm (measurable_const_mul g)]
    exact congrArg (μ.map ·) (funext fun x ↦ (hΦ_mul g x).symm)⟩
  have : IsFiniteMeasureOnCompacts (μ.map Φ) :=
    Measure.IsFiniteMeasureOnCompacts.map μ Φ
  obtain ⟨C, hC, hC0⟩ := exists_compact_mem_nhds (0 : K)
  have hW : interior (Φ.symm ⁻¹' U ∩ C) ∈ 𝓝 (0 : K) := interior_mem_nhds.2 <| inter_mem
    (Φ.symm.continuous.continuousAt.preimage_mem_nhds (by
      rwa [← hΦ_one, Φ.symm_apply_apply])) hC0
  have hsub := interior_subset (s := Φ.symm ⁻¹' U ∩ C)
  refine isAddLeftInvariant_eq_of_apply_eq _ (localAddHaar K) (measure_pos_of_mem_nhds _ hW).ne'
    ((measure_mono (hsub.trans inter_subset_right)).trans_lt hC.measure_lt_top).ne ?_
  rw [map_apply hΦm isOpen_interior.measurableSet, h _ (fun x hx ↦ by simpa using (hsub hx).1)
    (hΦm isOpen_interior.measurableSet), image_preimage_eq _ Φ.surjective]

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
  have h0 := MultiplicativeGroup.cotangentMap_T_one_ne_zero k
  have hμ := isHaarMeasure_gaugeMeasure (K := K)
    ((LinearEquiv.map_ne_zero_iff
      (detLineEquivOfFinrankEqOne (MultiplicativeGroup.finrank_cotangentSpace k))).2 h0)
  set μ := gaugeMeasure K (detLineEquivOfFinrankEqOne (MultiplicativeGroup.finrank_cotangentSpace k)
      (cotangentMap k _ (LaurentPolynomial.T 1)))
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_gaugeMeasure_apply_of_finrank_eq_one (K := K)
    (MultiplicativeGroup.finrank_cotangentSpace k) h0
  let Φ := MultiplicativeGroup.pointsContinuousMulEquiv k K
  have hΦm : Measurable Φ := (map_continuous Φ).measurable
  have : (μ.map Φ).IsHaarMeasure := Φ.isHaarMeasure_map _
  have := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  have hW : interior (Φ.symm ⁻¹' U ∩ unitFiltration K 0) ∈ 𝓝 (1 : Kˣ) :=
    interior_mem_nhds.2 <| inter_mem ((map_continuous Φ.symm).continuousAt.preimage_mem_nhds
      (by rwa [map_one])) ((isOpen_unitFiltration 0).mem_nhds (one_mem _))
  have hsub := interior_subset (s := Φ.symm ⁻¹' U ∩ unitFiltration K 0)
  have hWm := (isOpen_interior (s := Φ.symm ⁻¹' U ∩ unitFiltration K 0)).measurableSet
  refine isMulLeftInvariant_eq_of_apply_eq (μ.map Φ) _ (measure_pos_of_mem_nhds _ hW).ne'
    ((measure_mono (hsub.trans inter_subset_right)).trans_lt
      (isCompact_unitFiltration 0).measure_lt_top).ne ?_
  have hval : MeasurableSet (Units.val '' interior (Φ.symm ⁻¹' U ∩ unitFiltration K 0)) :=
    Units.measurableEmbedding_val₀.measurableSet_image.2 hWm
  have himage : (fun x : WithConv (k[T;T⁻¹] →ₐ[k] K) ↦ x.ofConv (LaurentPolynomial.T 1)) =
      Units.val ∘ Φ := funext fun x ↦ by
    rw [Function.comp_apply, MultiplicativeGroup.pointsContinuousMulEquiv_apply,
      MultiplicativeGroup.ofConv_T_one]
  rw [map_apply hΦm hWm, h _ (fun x hx ↦ by simpa using (hsub hx).1) (hΦm hWm), himage, image_comp,
    image_preimage_eq _ Φ.surjective, unitsFormMeasure_apply, withDensity_apply _ hval,
    ← setLIntegral_one]
  -- the density of `|dT/T|` is one on the units of `𝒪[K]`
  refine setLIntegral_congr_fun hval ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : normalizedAbsoluteValue K (u : K) = 1 :=
    (normalizedAbsoluteValue_eq_one_iff _).2 ((mem_unitFiltration_zero u).1 (hsub hu).2)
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
