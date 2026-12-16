/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.Algebra.Module.ZLattice.Complex
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Area of imaginary quadratic ideal lattices

At an imaginary quadratic field the mixed embedding has just one complex coordinate. This
identifies the mixed lattice of a fractional ideal with its image under either complex embedding,
without changing the measure. The resulting area formula also computes the area after arbitrary
nonzero complex scaling, as used for ideal representatives of CM period lattices.

The area statement is the one in `New.QuadField.area_eq_of_eq_scaledIdeal` in
`Lib/CM/GoodReduction` of [grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
Here it is deduced from Mathlib's covolume formula for the mixed ideal lattice.
-/

public noncomputable section

open MeasureTheory Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors Pointwise Real

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

open scoped Classical in
/-- For an imaginary quadratic field, the mixed embedding is any prescribed complex embedding
followed by a volume-preserving real-linear identification of `ℂ` with the mixed space. -/
theorem exists_measurePreserving_complexEquiv (hK : finrank ℚ K = 2) (σ : K →+* ℂ) :
    ∃ e : mixedSpace K ≃L[ℝ] ℂ, MeasurePreserving e volume volume ∧
      ∀ x : K, e (mixedEmbedding K x) = σ x := by
  classical
  let w : {v : InfinitePlace K // IsComplex v} := ⟨InfinitePlace.mk σ, IsTotallyComplex.isComplex _⟩
  have : IsEmpty {v : InfinitePlace K // IsReal v} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyComplex.nrRealPlaces_eq_zero K)
  let hUnique : Unique {v : InfinitePlace K // IsComplex v} :=
    ⟨⟨w⟩, fun v ↦ (Fintype.card_le_one_iff_subsingleton.mp
      (le_of_eq (nrComplexPlaces_eq_one_of_finrank_eq_two hK))).allEq v w⟩
  have hw : (default : {v : InfinitePlace K // IsComplex v}) = w := Subsingleton.elim _ _
  let e := (ContinuousLinearEquiv.uniqueProd ℝ
    ({v : InfinitePlace K // IsComplex v} → ℂ) ({v : InfinitePlace K // IsReal v} → ℝ)).trans
      (ContinuousLinearEquiv.funUnique {v : InfinitePlace K // IsComplex v} ℝ ℂ)
  have he_apply (z : mixedSpace K) : e z = z.2 w := by
    simp only [e, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.uniqueProd_apply,
      ContinuousLinearEquiv.coe_funUnique, Function.eval]
    rw [hw]
  let : IsProbabilityMeasure (volume : Measure ({v : InfinitePlace K // IsReal v} → ℝ)) :=
    ⟨by rw [volume_pi, Measure.pi_empty_univ]⟩
  have hproj : MeasurePreserving (Prod.snd : mixedSpace K → _) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_snd
  have hEval : MeasurePreserving
      (MeasurableEquiv.funUnique {v : InfinitePlace K // IsComplex v} ℂ)
      (volume : Measure ({v : InfinitePlace K // IsComplex v} → ℂ)) volume := by
    -- The singleton formula and the mixed space use different `Fintype` instances.
    convert volume_preserving_funUnique {v : InfinitePlace K // IsComplex v} ℂ using 2
    congr 1
    exact Subsingleton.elim _ _
  have he : MeasurePreserving e volume volume := by
    refine (hEval.comp hproj).congr e.continuous.measurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [he_apply, Function.comp_apply, MeasurableEquiv.funUnique_apply, hw]
  have happ (x : K) : e (mixedEmbedding K x) = (InfinitePlace.mk σ).embedding x := by
    rw [he_apply]
    exact mixedEmbedding_apply_isComplex K x w
  rcases embedding_mk_eq σ with h | h
  · exact ⟨e, he, fun x ↦ h ▸ happ x⟩
  · refine ⟨e.trans Complex.conjLIE.toContinuousLinearEquiv,
      Complex.conjLIE.measurePreserving.comp he, fun x ↦ ?_⟩
    simp [happ, h, ComplexEmbedding.conjugate_coe_eq]

/-- The area of the embedded ideal `σ(I)` scaled by `c` is `‖c‖² · N(I) · √|disc(K)| / 2`.
No choice of periods or ideal basis is required. -/
theorem covolume_smul_map_fractionalIdeal (hK : finrank ℚ K = 2) (σ : K →+* ℂ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (c : ℂˣ) :
    ZLattice.covolume ((c : ℂ) • ((I : Submodule (𝓞 K) K).restrictScalars ℤ).map
      σ.toAddMonoidHom.toIntLinearMap) =
      ‖(c : ℂ)‖ ^ 2 * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        √|(discr K : ℝ)| / 2 := by
  classical
  obtain ⟨e, he, hσ⟩ := exists_measurePreserving_complexEquiv hK σ
  let L := idealLattice K I
  let L' := ZLattice.comap ℝ L e.symm.toLinearMap
  have hL : ((I : Submodule (𝓞 K) K).restrictScalars ℤ).map
      σ.toAddMonoidHom.toIntLinearMap = L' := by
    ext z
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_ofClass, ZLattice.mem_comap,
      LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, L, L', mem_idealLattice]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    simpa only [hσ] using (e.eq_symm_apply (x := z) (y := mixedEmbedding K x)).symm
  have hcov : ZLattice.covolume L' = ZLattice.covolume L :=
    ZLattice.covolume_comap L volume volume (he.symm e.toHomeomorph.toMeasurableEquiv)
  have : NeZero (c : ℂ) := ⟨c.ne_zero⟩
  rw [hL, ZLattice.covolume_complex_smul, hcov]
  simp only [L, covolume_idealLattice,
    nrComplexPlaces_eq_one_of_finrank_eq_two hK, pow_one]
  ring

end NumberField.mixedEmbedding
