/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Trace

/-!
# Integral lattices in unscaled archimedean coordinates

In a definite Hermitian space over a CM field containing `i`, a lattice with integral
Hermitian pairings is Euclidean integral in the unscaled archimedean coordinates. The
half-trace formula is integral because the trace factors through the Gaussian subfield.
In full rank the resulting Euclidean lattice has covolume at least one, in the ordinary
Lebesgue measure, without a rescaling of the coordinates.

This is the covolume argument of `New.Filling.exists_isAddFundamentalDomain_columnLattice`
in `New/Spanning/RemainingTerms/ColumnLattice.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/ColumnLattice.lean
-/

public section

open Matrix NumberField MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  (V : FramedHermitianSpace E (1 : ι → ℤˣ))

/-- The unscaled archimedean coordinates as a rational linear map. -/
noncomputable def archCoordsLinearMap : (ι → E) →ₗ[ℚ] EuclideanSpace ℂ (ι × InfinitePlace E) :=
  AddMonoidHom.toRatLinearMap
    { toFun := V.archCoords
      map_zero' := V.archCoords_zero
      map_add' := V.archCoords_add }

/-- The rational linear map gives the unscaled coordinates. -/
@[simp] theorem archCoordsLinearMap_apply (x : ι → E) :
    V.archCoordsLinearMap x = V.archCoords x := (rfl)

/-- If the Hermitian pairing is integral on `L` and the field contains a primitive fourth
root of unity, the Euclidean image of `L` in the unscaled coordinates is integral. -/
theorem isIntegral_map_archCoordsLinearMap {ζ : E} (hζ : IsPrimitiveRoot ζ 4)
    {L : Submodule ℤ (ι → E)}
    (hL : ∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (star x ⬝ᵥ V.gram *ᵥ y)) :
    ZLattice.IsIntegral (L.map (V.archCoordsLinearMap.restrictScalars ℤ)) := by
  rw [ZLattice.isIntegral_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨a, ha⟩ := hζ.exists_int_trace_eq_two_mul (hL x hx y hy)
  have heq : (Algebra.trace ℚ E (star x ⬝ᵥ V.gram *ᵥ y) : ℝ) = 2 * (a : ℝ) := by
    exact_mod_cast ha
  rw [V.trace_gram_eq_two_mul_inner_archCoords] at heq
  exact ⟨a, by simpa only [LinearMap.restrictScalars_apply, V.archCoordsLinearMap_apply] using
    (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) heq)⟩

/-- A rationally spanning submodule has full real span in the unscaled archimedean
coordinates. -/
theorem span_map_archCoordsLinearMap (L : Submodule ℤ (ι → E))
    (hL : Submodule.span ℚ (L : Set (ι → E)) = ⊤) :
    Submodule.span ℝ (L.map (V.archCoordsLinearMap.restrictScalars ℤ) :
      Set (EuclideanSpace ℂ (ι × InfinitePlace E))) = ⊤ := by
  let S := Submodule.span ℝ (L.map (V.archCoordsLinearMap.restrictScalars ℤ) :
    Set (EuclideanSpace ℂ (ι × InfinitePlace E)))
  have hmap : ∀ x, V.archCoordsLinearMap x ∈ S := by
    have hle : Submodule.span ℚ (L : Set (ι → E)) ≤
        (S.restrictScalars ℚ).comap V.archCoordsLinearMap := by
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      exact Submodule.subset_span (Submodule.mem_map_of_mem hx)
    intro x
    exact hle (hL.symm ▸ Submodule.mem_top)
  have hdense : Dense (S : Set (EuclideanSpace ℂ (ι × InfinitePlace E))) := by
    apply V.denseRange_traceCoords.mono
    rintro _ ⟨x, rfl⟩
    rw [V.traceCoords_apply, ← V.archCoordsLinearMap_apply]
    exact S.smul_mem _ (hmap x)
  exact SetLike.coe_injective (S.isClosed_of_finiteDimensional.dense_iff.mp hdense)

/-- The unscaled image of a rationally spanning integral Hermitian lattice has a measurable
fundamental domain of finite Lebesgue measure at least one. -/
theorem exists_isAddFundamentalDomain_archCoords {ζ : E} (hζ : IsPrimitiveRoot ζ 4)
    {L : Submodule ℤ (ι → E)} (hspan : Submodule.span ℚ (L : Set (ι → E)) = ⊤)
    (hL : ∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (star x ⬝ᵥ V.gram *ᵥ y)) :
    ∃ D : Set (EuclideanSpace ℂ (ι × InfinitePlace E)),
      IsAddFundamentalDomain (L.map (V.archCoordsLinearMap.restrictScalars ℤ)) D volume ∧
      1 ≤ volume D ∧ volume D < ⊤ := by
  let M := L.map (V.archCoordsLinearMap.restrictScalars ℤ)
  have hM : ZLattice.IsIntegral M := V.isIntegral_map_archCoordsLinearMap hζ hL
  have : DiscreteTopology M := hM.discreteTopology
  have : IsZLattice ℝ M := ⟨V.span_map_archCoordsLinearMap L hspan⟩
  let b := Module.Free.chooseBasis ℤ M
  have hD := ZLattice.isAddFundamentalDomain b volume
  have hfinite : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ M)) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  refine ⟨_, hD, ?_, hfinite⟩
  have hc : 1 ≤ ZLattice.covolume M := by
    have hd := hM.one_le_det
    rw [ZLattice.det_def] at hd
    nlinarith [ZLattice.covolume_pos M volume]
  have hreal := ZLattice.covolume_eq_measure_fundamentalDomain M volume hD
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfinite.ne]
  exact ENNReal.ofReal_le_ofReal (hc.trans_eq hreal)

end TauCeti.FramedHermitianSpace
