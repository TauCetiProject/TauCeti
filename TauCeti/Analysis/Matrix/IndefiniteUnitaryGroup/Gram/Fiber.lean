/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Action
public import TauCeti.MeasureTheory.Measure.FiberMeasure
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Block
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.SkewHermitian
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Matrix.Fiber
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Measures below the Gram fiber

Let `A` be an invertible Hermitian matrix, for instance a Hermitian involution `J`, and
`U(A) = Matrix.unitaryGroupOf A`. `Matrix.IsHermitian.gram` takes a matrix `E` of `p` columns to
its Hermitian Gram matrix `Eᴴ A E`. A measure `m` on `U(A)` is *below the Gram fiber at `E`* when
the image of `m` under `g ↦ g E` is below the fiber measure of the Gram map over the Gram matrix of
`E`, for Lebesgue measure on matrices and `TauCeti.hermitianLebesgue p` on Hermitian matrices
(`TauCeti.IsLeFiberMeasure`). The results of this file compare such measures with the Cayley
measure of `U(A)` and assemble them column by column.

* **Bases.** For square `E = 1`, a measure below the Gram fiber at `1` is at most
  `(2 ^ r |det A| ^ (2 r))⁻¹` times the Cayley measure `μ^c` of `U(A)` built from
  `TauCeti.skewHermitianLebesgue r`, and this multiple of `μ^c` is itself below the Gram fiber at
  `1`. For a Hermitian involution the constant is `2 ^ (-r)`: relative to the compact-dual
  normalisation `μ^c / vol U(r)` it is `vol U(r) / 2 ^ r`, the same for every signature. Both
  halves come from the polar formula `Matrix.IsGramSection.lintegral_eq`. The comparison is first
  made on compact subsets of open sets, where a neighbourhood of the identity in `GL` moves the
  compact set only inside the open set; it extends to all sets because every measure on `U(A)` is
  inner regular for compact subsets of open sets, and the Haar measure `μ^c` is outer regular.
  For a rectangular tuple `R` with `Rᴴ J R = A`, the same lower bound holds on its column span
  for the Gram map of `J`, using the image of Lebesgue measure under `X ↦ R * X`.
* **Appending columns.** If `m` is below the Gram fiber at `E₁` and `m'` fixes the columns of
  `E₁`, while the law of `g E₂` under `m'` is below the fiber measure of `Y ↦ (E₁ᴴ A Y, Yᴴ A Y)`,
  then `m ∗ m'` is below the Gram fiber at every `E` whose columns are those of `E₁` and `E₂` in
  some order. The Gram matrix of `E` is assembled from those of `E₁` and `E₂` and from `E₁ᴴ A E₂`
  by `TauCeti.hermitianBlockEquiv` (`Matrix.IsHermitian.gram_submatrix_fromCols`), which
  preserves Lebesgue measure. The case of one vector, and of tuples of standard basis vectors
  indexed by a set and that set with one more index, follow.

## Main results

* `Matrix.unitaryGroupOf.le_smul_cayleyMeasure_of_isLeFiberMeasure`,
  `Matrix.unitaryGroupOf.isLeFiberMeasure_map_smul_cayleyMeasure`: measures below the Gram fiber
  at `1` and the Cayley measure; `..._inv_two_pow_...` for a Hermitian involution.
* `Matrix.unitaryGroupOf.isLeFiberMeasure_gram_mul_cayleyMeasure`: the Cayley measure bound
  on the column span of a tuple with invertible Gram matrix.
* `Matrix.IsHermitian.isLeFiberMeasure_gram_dirac_of_fin_zero`: the tuple with no columns.
* `Matrix.unitaryGroupOf.isLeFiberMeasure_gram_one_submatrix_mconv_of_range_eq`: appending one
  standard basis vector, with the pairings indexed by a subtype.
* `Matrix.unitaryGroupOf.isLeFiberMeasure_gramBlocks_mconv`: appending columns, in Gram block
  coordinates.
* `Matrix.unitaryGroupOf.isLeFiberMeasure_gram_mconv`: appending columns, for the Gram matrix of
  all columns.
* `Matrix.unitaryGroupOf.isLeFiberMeasure_gram_mconv_of_mulVec`: appending one vector.
* `Matrix.unitaryGroupOf.isLeFiberMeasure_gram_one_submatrix_mconv`: appending one standard basis
  vector to a tuple of standard basis vectors.

* `Matrix.unitaryGroupOf.mconv_le_inv_two_pow_smul_cayleyMeasure`: completing a tuple by a
  definite complement gives a convolution bound by Cayley measure.

## Provenance

The joint fiber estimate and the convolution bound adapt
`New.LeGramFibre.mconv_embedH_le` from [ShortProof].

The Gram bound on the span of a tuple adapts `New.RealPlace.leFibreMeasure_definiteCols`
from [ShortProof], extending the case of `J`-orthonormal columns to invertible Gram matrices.

## References

* [ShortProof]: grh-lean, `grh/src/Lib/DiscreteSeries/Bessel/FrameFibre.lean`, commit
  `72fead1` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87 (fiber measures).
* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. 36 (1935)
  (the measure on the tuples of vectors with a prescribed Gram matrix).
* `New.LeGramFibre.le_haar`, `New.leGramFibre_haar`, `New.LeGramFibre.append`,
  `New.LeGramFibre.append_vector` and `New.LeGramFibre.insert` in
  `src/Lib/DiscreteSeries/Haar/GramFibre.lean` of grh-lean, commit `72fead1`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
* `New.LeGramFiber.insert` and `New.leGramFiber_dirac` in
  `src/Lib/DiscreteSeries/Haar/GramFibre.lean` of
  https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6` (Apache 2.0,
  descended from grh-lean), for the pairings indexed by a subtype and the tuple with no columns.
-/

public section

open MeasureTheory Filter TauCeti Topology Set
open scoped Matrix ENNReal Pointwise

namespace Matrix

variable {n m k : Type*} [Fintype n]

/-- **Gram fibers of the empty tuple.** For a tuple with no columns, the unit mass at the only
matrix is below the fiber measure of the Gram map. This starts an induction on the columns. -/
theorem IsHermitian.isLeFiberMeasure_gram_dirac_of_fin_zero {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    (E : Matrix n (Fin 0) ℂ) :
    IsLeFiberMeasure volume (hermitianLebesgue 0) hJ.gram (hJ.gram E) (Measure.dirac E) := by
  refine isLeFiberMeasure_iff.2 fun K _ C hC ↦ ?_
  -- the only neighborhood of the Gram matrix is the whole one-point space
  obtain ⟨S, hS, hSC⟩ := eventually_smallSets.1 hC
  have hS_univ : S = univ := Subsingleton.eq_univ_of_nonempty ⟨_, mem_of_mem_nhds hS⟩
  have h := hSC S subset_rfl (hS_univ ▸ isOpen_univ)
  have h_vol : (volume : Measure (Matrix n (Fin 0) ℂ)) = Measure.dirac E := by
    have h_univ : (volume : Measure (Matrix n (Fin 0) ℂ)) univ = 1 := by
      rw [show (univ : Set (Matrix n (Fin 0) ℂ)) = (univ : Set ℂ).matrix by
          ext; simp [Set.mem_matrix],
        Set.volume_matrix, Fintype.card_fin, mul_zero, pow_zero]
    refine Measure.ext fun s _ ↦ ?_
    induction s using Subsingleton.set_cases <;> simp [h_univ]
  simpa [hS_univ, hermitianLebesgue_zero, h_vol] using h

namespace unitaryGroupOf

variable [DecidableEq n]

/-- Multiplication by an isometry preserves the Hermitian Gram matrix. -/
@[simp] theorem gram_mul {J : Matrix n n ℂ} (g : unitaryGroupOf J) (hJ : J.IsHermitian)
    (X : Matrix n m ℂ) : hJ.gram ((g.val : Matrix n n ℂ) * X) = hJ.gram X :=
  hJ.gram_mul (mem_unitaryGroupOf_iff.mp g.property) X

/-! ### Bases -/

section Bases

/-- Let `C` be a compact subset of an open set `U` of `U(A)`. There is an open set `W` of matrices
containing `C` such that, for every matrix `x` close enough to `1`, every `g ∈ U(A)` with `g x ∈ W`
lies in `U`. -/
private theorem exists_isOpen_forall_mul_mem_imp_mem {A : Matrix n n ℂ}
    {U C : Set (unitaryGroupOf A)} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ W : Set (Matrix n n ℂ), IsOpen W ∧ (∀ g ∈ C, ((g : GL n ℂ) : Matrix n n ℂ) ∈ W) ∧
      ∀ᶠ x in 𝓝 (1 : Matrix n n ℂ), ∀ g : unitaryGroupOf A,
        ((g : GL n ℂ) : Matrix n n ℂ) * x ∈ W → g ∈ U := by
  -- Work in the topological group `GL n ℂ`, which contains `U(A)` with the subspace topology.
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  have hC' : IsCompact (((↑) : unitaryGroupOf A → GL n ℂ) '' C) := hC.image continuous_subtypeVal
  obtain ⟨V, hV, hCV⟩ := compact_open_separated_mul_right hC' hO (image_subset_iff.2 hCU)
  obtain ⟨V₁, hV₁, h1V₁, hV₁V⟩ := exists_open_nhds_one_mul_subset hV
  have hval := IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix n n ℂ)
  refine ⟨Units.val '' (((↑) '' C) * V₁), hval.isOpenMap _ hV₁.mul_left, fun g hg ↦ ⟨g, by
    simpa using Set.mul_mem_mul (mem_image_of_mem ((↑) : unitaryGroupOf A → GL n ℂ) hg) h1V₁,
    rfl⟩, ?_⟩
  -- If `x = s` with `s⁻¹ ∈ V₁` and `g s = c v` with `c ∈ C`, `v ∈ V₁`, then `g ∈ C V ⊆ O`.
  have hN : Units.val '' V₁⁻¹ ∈ 𝓝 (1 : Matrix n n ℂ) :=
    (hval.isOpenMap _ hV₁.inv).mem_nhds ⟨1, by simpa using h1V₁, Units.val_one⟩
  filter_upwards [hN] with x ⟨s, hs, hsx⟩ g ⟨w, hw, hwg⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, v, hv, rfl⟩ := hw
  have hgs : (g : GL n ℂ) * s = c * v := Units.ext (by rw [Units.val_mul, hsx, hwg])
  have hg : (g : GL n ℂ) = c * (v * s⁻¹) := by rw [← mul_assoc, ← hgs, mul_inv_cancel_right]
  rw [Set.mem_preimage, hg]
  exact hCV (Set.mul_mem_mul ⟨c, hc, rfl⟩ (hV₁V (Set.mul_mem_mul hv (Set.mem_inv.1 hs))))

variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
  [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

omit [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)] in
/-- The constant `(2 ^ r |det A| ^ (2 r))⁻¹` of the polar formula is finite. -/
private theorem inv_two_pow_mul_enorm_det_pow_ne_top (hA' : IsUnit A) :
    (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (mul_ne_zero (by simp)
    (pow_ne_zero _ (eNorm_ne_zero.2 ((isUnit_iff_isUnit_det A).1 hA').ne_zero)))

omit [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)] in
/-- For an involution `A`, `|det A| = 1`, so the constant of the polar formula is `2 ^ (-r)`. -/
private theorem inv_two_pow_mul_enorm_det_pow_of_mul_self_eq_one (hAA : A * A = 1) :
    (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ = (2 ^ r)⁻¹ := by
  rw [← ofReal_norm, norm_det_eq_one_of_mul_self_eq_one hAA]
  simp

/-- A measure below the Gram fiber at `1` gives at most `(2 ^ r |det A| ^ (2 r))⁻¹ μ^c(U)` to every
compact subset of an open set `U`. -/
private theorem measure_le_of_isLeFiberMeasure_of_isCompact (hA : A.IsHermitian) (hA' : IsUnit A)
    {m : Measure (unitaryGroupOf A)}
    (hm : IsLeFiberMeasure volume (hermitianLebesgue r) hA.gram (hA.gram 1)
      (m.map fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ)))
    {U C : Set (unitaryGroupOf A)} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) :
    m C ≤ (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ * cayleyMeasure A (skewHermitianLebesgue r) U := by
  obtain ⟨W, hW, hCW, hWU⟩ := exists_isOpen_forall_mul_mem_imp_mem hU hC hCU
  obtain ⟨V, σ, hσ, hAV, hσA⟩ := exists_isGramSection hA hA'
  have hb : hA.gram 1 = ⟨A, hA.isSelfAdjoint⟩ := Subtype.ext (by simp)
  -- Near the Gram matrix `A` of `1`, the section is close to `1`, so the polar coordinates
  -- `g σ(T)` of the points of `W` have `g ∈ U`.
  have hσc : Tendsto σ (𝓝 (hA.gram 1)) (𝓝 1) := by
    rw [hb, ← hσA]
    exact (hσ.differentiableAt hAV).continuousAt.tendsto
  have hV : V ∩ {T | ∀ g : unitaryGroupOf A,
      ((g : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * σ T ∈ W → g ∈ U} ∈ 𝓝 (hA.gram 1) :=
    inter_mem (hb ▸ hσ.isOpen.mem_nhds hAV) (hσc.eventually hWU)
  have hval : Measurable fun g : unitaryGroupOf A ↦ (g.val : Matrix (Fin r) (Fin r) ℂ) :=
    continuous_val.measurable
  calc m C ≤ m ((fun g : unitaryGroupOf A ↦ (g.val : Matrix (Fin r) (Fin r) ℂ)) ⁻¹' W) :=
        measure_mono hCW
    _ = ∫⁻ Y, W.indicator 1 Y ∂m.map fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ) := by
        rw [lintegral_indicator_one hW.measurableSet, Measure.map_apply hval hW.measurableSet]
    _ ≤ _ := hm.lintegral_le (K := W.indicator 1) (hW.lowerSemicontinuous_indicator zero_le_one) ?_
  filter_upwards [eventually_smallSets_subset.2 hV] with S hS hSo
  rw [hA.preimage_gram, (hσ.mono hSo (hS.trans inter_subset_left)).lintegral_eq hA hA'
    (measurable_one.indicator hW.measurableSet), mul_assoc]
  gcongr
  calc ∫⁻ T in S, ∫⁻ g, W.indicator 1 (((g : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * σ T)
        ∂cayleyMeasure A (skewHermitianLebesgue r) ∂hermitianLebesgue r
      ≤ ∫⁻ _ in S, cayleyMeasure A (skewHermitianLebesgue r) U ∂hermitianLebesgue r := by
        refine setLIntegral_mono' hSo.measurableSet fun T hT ↦ ?_
        rw [← lintegral_indicator_one hU.measurableSet]
        refine lintegral_mono fun g ↦ ?_
        by_cases hg : ((g : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * σ T ∈ W
        · simp [hg, (hS hT).2 g hg]
        · simp [hg]
    _ = _ := setLIntegral_const _ _

/-- **Measures below the Gram fiber on bases.** Let `A` be an invertible Hermitian matrix of size
`r`. A measure `m` on `U(A)` whose image under `g ↦ g` is below the fiber measure of the Gram map
`Y ↦ Yᴴ A Y` over `A`, for Lebesgue measure on matrices and `TauCeti.hermitianLebesgue r`, is at
most `(2 ^ r |det A| ^ (2 r))⁻¹` times the Cayley measure of `U(A)` built from
`TauCeti.skewHermitianLebesgue r`. -/
theorem le_smul_cayleyMeasure_of_isLeFiberMeasure (hA : A.IsHermitian) (hA' : IsUnit A)
    {m : Measure (unitaryGroupOf A)}
    (hm : IsLeFiberMeasure volume (hermitianLebesgue r) hA.gram (hA.gram 1)
      (m.map fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ))) :
    m ≤ (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ • cayleyMeasure A (skewHermitianLebesgue r) := by
  -- `U(A)` is a closed subset of the matrices, hence locally compact, second countable and
  -- metrizable.
  have hemb := isClosedEmbedding_val (R := ℂ) hA'
  have : TopologicalSpace.PseudoMetrizableSpace (unitaryGroupOf A) :=
    hemb.isInducing.pseudoMetrizableSpace
  have : LocallyCompactSpace (unitaryGroupOf A) := hemb.locallyCompactSpace
  have : SecondCountableTopology (unitaryGroupOf A) := hemb.isEmbedding.secondCountableTopology
  have := isHaarMeasure_cayleyMeasure (skewHermitianLebesgue r) hA hA'
  have hc := inv_two_pow_mul_enorm_det_pow_ne_top hA'
  have := Measure.OuterRegular.smul (cayleyMeasure A (skewHermitianLebesgue r)) hc
  -- On open sets: `m` is inner regular for compact subsets of open sets.
  have h_open (U : Set (unitaryGroupOf A)) (hU : IsOpen U) :
      m U ≤ ((2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ • cayleyMeasure A (skewHermitianLebesgue r)) U := by
    rw [((Measure.InnerRegularWRT.isCompact_isClosed m).trans
      (Measure.InnerRegularWRT.of_pseudoMetrizableSpace m)).measure_eq_iSup hU,
      smul_apply, smul_eq_mul]
    exact iSup₂_le fun K hKU ↦ iSup_le fun hK ↦
      measure_le_of_isLeFiberMeasure_of_isCompact hA hA' hm hU hK hKU
  -- On all sets: the Cayley measure is outer regular.
  refine Measure.le_iff'.2 fun s ↦ ?_
  rw [Set.measure_eq_iInf_isOpen s
    ((2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ • cayleyMeasure A (skewHermitianLebesgue r))]
  exact le_iInf₂ fun U hsU ↦ le_iInf fun hU ↦ (measure_mono hsU).trans (h_open U hU)

/-- **The Cayley measure on bases is below the Gram fiber.** Let `A` be an invertible Hermitian
matrix of size `r`. The image of `(2 ^ r |det A| ^ (2 r))⁻¹` times the Cayley measure of `U(A)`,
built from `TauCeti.skewHermitianLebesgue r`, under `g ↦ g` is below the fiber measure of the Gram
map `Y ↦ Yᴴ A Y` over `A`, for Lebesgue measure on matrices and `TauCeti.hermitianLebesgue r`. -/
theorem isLeFiberMeasure_map_smul_cayleyMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    IsLeFiberMeasure volume (hermitianLebesgue r) hA.gram (hA.gram 1)
      (((2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ • cayleyMeasure A (skewHermitianLebesgue r)).map
        fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ)) := by
  obtain ⟨V, σ, hσ, hAV, hσA⟩ := exists_isGramSection hA hA'
  have hb : hA.gram 1 = ⟨A, hA.isSelfAdjoint⟩ := Subtype.ext (by simp)
  have hc := inv_two_pow_mul_enorm_det_pow_ne_top hA'
  -- Polar coordinates `(T, g) ↦ g σ(T)` near the Gram matrix `A` of `1`.
  have h := hA.continuous_gram.measurable.isLeFiberMeasure_of_coordinates
    (μ := volume) (ν := hermitianLebesgue r) (b := hA.gram 1)
    (ρ := (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ • cayleyMeasure A (skewHermitianLebesgue r))
    (ψ := fun T g ↦ ((g : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * σ T) (w := 1) (V := V)
    (Measure.finiteAt_nhds _ _)
    (fun _ ↦ (continuous_val.matrix_mul continuous_const).measurable) (fun _ ↦ measurable_const)
    (hb ▸ hσ.isOpen.mem_nhds hAV)
    (fun T hT ↦ ae_of_all _ fun g _ ↦ by
      rw [gram_mul g hA]
      exact Subtype.ext ((hA.coe_gram _).trans (hσ.conjTranspose_mul_mul hT)))
    (ae_of_all _ fun g ↦ ⟨(continuous_const.matrix_mul continuous_id).continuousAt.comp
      (hb ▸ (hσ.differentiableAt hAV).continuousAt), lowerSemicontinuousAt_const⟩)
    (fun K hK ↦ by
      simp only [Pi.one_apply, one_mul, lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_const_mul' _ _ hc, ← hσ.lintegral_eq hA hA' hK]
      exact setLIntegral_le_lintegral _ _)
  rw [Pi.one_apply, withDensity_one, hb, hσA] at h
  simpa only [Matrix.mul_one, ← hb] using h

/-- **Measures below the Gram fiber on bases, for a Hermitian involution.** Let `A` be a Hermitian
involution (`A * A = 1`) of size `r`. A measure `m` on `U(A)` whose image under `g ↦ g` is below
the fiber measure of the Gram map over `A` is at most `2 ^ (-r)` times the Cayley measure of `U(A)`
built from `TauCeti.skewHermitianLebesgue r`, that is, `vol U(r) / 2 ^ r` times the compact-dual
measure `μ^c / vol U(r)`. -/
theorem le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure (hA : A.IsHermitian)
    (hAA : A * A = 1) {m : Measure (unitaryGroupOf A)}
    (hm : IsLeFiberMeasure volume (hermitianLebesgue r) hA.gram (hA.gram 1)
      (m.map fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ))) :
    m ≤ ((2 : ℝ≥0∞) ^ r)⁻¹ • cayleyMeasure A (skewHermitianLebesgue r) := by
  simpa only [inv_two_pow_mul_enorm_det_pow_of_mul_self_eq_one hAA] using
    le_smul_cayleyMeasure_of_isLeFiberMeasure hA ⟨⟨A, A, hAA, hAA⟩, rfl⟩ hm

/-- **The Cayley measure on bases is below the Gram fiber, for a Hermitian involution.** Let `A` be
a Hermitian involution (`A * A = 1`) of size `r`. The image under `g ↦ g` of `2 ^ (-r)` times
the Cayley measure of `U(A)` built from `TauCeti.skewHermitianLebesgue r`, that is, of
`vol U(r) / 2 ^ r` times the compact-dual measure `μ^c / vol U(r)`, is below the fiber measure of
the Gram map over `A`. -/
theorem isLeFiberMeasure_map_inv_two_pow_smul_cayleyMeasure (hA : A.IsHermitian)
    (hAA : A * A = 1) :
    IsLeFiberMeasure volume (hermitianLebesgue r) hA.gram (hA.gram 1)
      ((((2 : ℝ≥0∞) ^ r)⁻¹ • cayleyMeasure A (skewHermitianLebesgue r)).map
        fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ)) := by
  simpa only [inv_two_pow_mul_enorm_det_pow_of_mul_self_eq_one hAA] using
    isLeFiberMeasure_map_smul_cayleyMeasure hA ⟨⟨A, A, hAA, hAA⟩, rfl⟩

omit [DecidableEq n] in
/-- The Gram fiber bound on the span of a tuple `R` with invertible Gram matrix `A = Rᴴ J R`.
Give tuples in that span the image of Lebesgue measure under `X ↦ R * X`. The orbit of `R`
under right multiplication by `U(A)`, with the Cayley measure scaled by
`(2 ^ r |det A| ^ (2 r))⁻¹`, lies below the Gram fiber at `R`. -/
theorem isLeFiberMeasure_gram_mul_cayleyMeasure {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    {R : Matrix n (Fin r) ℂ} (hR : Rᴴ * J * R = A) (hA' : IsUnit A) :
    IsLeFiberMeasure (volume.map fun X : Matrix (Fin r) (Fin r) ℂ ↦ R * X)
      (hermitianLebesgue r) hJ.gram (hJ.gram R)
      (((2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ • cayleyMeasure A (skewHermitianLebesgue r)).map
        fun g ↦ R * (g.val : Matrix (Fin r) (Fin r) ℂ)) := by
  have hA : A.IsHermitian := hR ▸ isHermitian_conjTranspose_mul_mul R hJ
  let φ := fun X : Matrix (Fin r) (Fin r) ℂ ↦ R * X
  have hφ : Continuous φ := continuous_const.matrix_mul continuous_id
  have hgram : hJ.gram ∘ φ = hA.gram := by
    funext X
    apply Subtype.ext
    simp only [Function.comp_apply, φ, IsHermitian.coe_gram, conjTranspose_mul, ← hR,
      Matrix.mul_assoc]
  have h := isLeFiberMeasure_map_smul_cayleyMeasure hA hA'
  simp only [← hgram, Function.comp_apply, φ, Matrix.mul_one] at h
  have hmap := h.map hφ.measurable hφ hJ.measurable_gram
  rw [Measure.map_map hφ.measurable continuous_val.measurable] at hmap
  exact hmap

end Bases

/-! ### Appending columns -/

/-- Appending columns in Gram block coordinates. If the law of `g E₁` under `μ` lies below
the first Gram fiber, and the law of `g E₂` under `η` lies below the mixed and final Gram
fiber with `E₁` fixed, then the law of the combined columns under `μ ∗ₘ η` lies below the
combined Gram fiber. The second measure must fix `E₁` almost everywhere. -/
theorem isLeFiberMeasure_gramBlocks_mconv [Fintype m] [Fintype k]
    {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    (hJu : IsUnit J) (E₁ : Matrix n m ℂ) (E₂ : Matrix n k ℂ)
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    {μ η : Measure (unitaryGroupOf J)} [SFinite μ] [SFinite η]
    {ν₁ : Measure (selfAdjoint.submodule ℝ (Matrix m m ℂ))}
    {ν₂ : Measure (Matrix m k ℂ × selfAdjoint.submodule ℝ (Matrix k k ℂ))} [SFinite ν₂]
    (h₁ : IsLeFiberMeasure volume ν₁ hJ.gram (hJ.gram E₁)
      (μ.map fun g ↦ (g.val : Matrix n n ℂ) * E₁))
    (h₂ : IsLeFiberMeasure volume ν₂ (fun Y ↦ (E₁ᴴ * J * Y, hJ.gram Y))
      (E₁ᴴ * J * E₂, hJ.gram E₂) (η.map fun g ↦ (g.val : Matrix n n ℂ) * E₂))
    (hfix : ∀ᵐ g ∂η, (g.val : Matrix n n ℂ) * E₁ = E₁) :
    IsLeFiberMeasure (volume.prod volume) (ν₁.prod ν₂)
      (fun XY : Matrix n m ℂ × Matrix n k ℂ ↦
        (hJ.gram XY.1, XY.1ᴴ * J * XY.2, hJ.gram XY.2))
      (hJ.gram E₁, E₁ᴴ * J * E₂, hJ.gram E₂)
      ((μ ∗ₘ η).map fun g ↦ ((g.val : Matrix n n ℂ) * E₁, (g.val : Matrix n n ℂ) * E₂)) := by
  let act₁ (g : unitaryGroupOf J) := (g.val : Matrix n n ℂ) * E₁
  let append (p : unitaryGroupOf J × Matrix n k ℂ) :=
    (act₁ p.1, (p.1.val : Matrix n n ℂ) * p.2)
  let block (p : Matrix n m ℂ × Matrix n k ℂ) := (p.1ᴴ * J * p.2, hJ.gram p.2)
  have hval : Continuous fun g : unitaryGroupOf J ↦ (g.val : Matrix n n ℂ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have ha₁ : Measurable act₁ := (hval.matrix_mul continuous_const).measurable
  have hact : Measurable (fun p : unitaryGroupOf J × Matrix n k ℂ ↦
      (p.1.val : Matrix n n ℂ) * p.2) :=
    ((hval.comp continuous_fst).matrix_mul continuous_snd).measurable
  have happ : Measurable append := (ha₁.comp measurable_fst).prodMk hact
  have hblock : Continuous block := by dsimp only [block]; fun_prop
  have heq (g : unitaryGroupOf J) (Y : Matrix n k ℂ) :
      block (append (g, Y)) = (E₁ᴴ * J * Y, hJ.gram Y) :=
    Prod.ext
      (conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := ℂ)
        (mem_unitaryGroupOf_iff.mp g.property) E₁ Y)
      (gram_mul g hJ Y)
  have hpush : (μ.prod (volume : Measure (Matrix n k ℂ))).map append =
      (μ.map act₁).prod volume :=
    (MeasurePreserving.skew_product ⟨ha₁, rfl⟩ hact
      (Eventually.of_forall fun g ↦ (measurePreserving_mul_left_of_norm_det_eq_one
        (norm_det_eq_one_of_mem_unitaryGroupOf hJu g.property)).map_eq)).map_eq
  have hsecond := h₂.map_prod (ρ := μ) happ
    (Eventually.of_forall fun g ↦ by
      dsimp only [append, act₁]
      fun_prop)
    hblock.measurable heq
  rw [hpush] at hsecond
  let : MeasurableMul₂ (unitaryGroupOf J) := ⟨continuous_mul.measurable⟩
  have hconv := Measure.map_mconv_smul_prod_of_ae_smul_eq μ (x := E₁) (y := E₂) ha₁ hact hfix
  simp only [Subgroup.smul_def, GeneralLinearGroup.smul_def] at hconv
  rw [← hconv] at hsecond
  exact (h₁.prod_right hJ.continuous_gram.measurable).trans hsecond hblock

/-- **Appending columns in Gram fibers.** Let the columns of `E` be those of `E₁` and `E₂`, in the
order given by `e : Fin a ⊕ Fin b ≃ Fin c`. Suppose that `μ` is below the Gram fiber at `E₁`, that
`η` fixes the columns of `E₁` almost everywhere, and that the law of `g E₂` under `η` is below the
fiber measure of `Y ↦ (E₁ᴴ J Y, Yᴴ J Y)` over `(E₁ᴴ J E₂, E₂ᴴ J E₂)`, for Lebesgue measure on
matrices and on Hermitian matrices. Then `μ ∗ₘ η` is below the Gram fiber at `E`. -/
theorem isLeFiberMeasure_gram_mconv {a b c : ℕ} {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    (hJu : IsUnit J) {E₁ : Matrix n (Fin a) ℂ} {E₂ : Matrix n (Fin b) ℂ} {E : Matrix n (Fin c) ℂ}
    (e : Fin a ⊕ Fin b ≃ Fin c) (hE : E.submatrix id e = fromCols E₁ E₂)
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    {μ η : Measure (unitaryGroupOf J)} [SFinite μ] [SFinite η]
    (h₁ : IsLeFiberMeasure volume (hermitianLebesgue a) hJ.gram (hJ.gram E₁)
      (μ.map fun g ↦ (g.val : Matrix n n ℂ) * E₁))
    (h₂ : IsLeFiberMeasure volume (volume.prod (hermitianLebesgue b))
      (fun Y ↦ (E₁ᴴ * J * Y, hJ.gram Y)) (E₁ᴴ * J * E₂, hJ.gram E₂)
      (η.map fun g ↦ (g.val : Matrix n n ℂ) * E₂))
    (hfix : ∀ᵐ g ∂η, (g.val : Matrix n n ℂ) * E₁ = E₁) :
    IsLeFiberMeasure volume (hermitianLebesgue c) hJ.gram (hJ.gram E)
      ((μ ∗ₘ η).map fun g ↦ (g.val : Matrix n n ℂ) * E) := by
  -- Concatenating the columns in the order `e` preserves Lebesgue measure.
  set ψ : Matrix n (Fin a) ℂ × Matrix n (Fin b) ℂ → Matrix n (Fin c) ℂ :=
    fun X ↦ (fromCols X.1 X.2).submatrix id e.symm
  have hψ : MeasurePreserving ψ (volume.prod volume) volume :=
    (volume_preserving_submatrix (Equiv.refl n) e.symm).comp volume_preserving_fromCols
  have hψc : Continuous ψ := by
    refine continuous_matrix fun i j ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective j
    rcases x with x | x <;> simp only [ψ, submatrix_apply, id_eq, Equiv.symm_apply_apply,
      fromCols_apply_inl, fromCols_apply_inr] <;> fun_prop
  have hgram : (hermitianBlockEquiv e).symm.toHomeomorph ∘
      (fun X : Matrix n (Fin a) ℂ × Matrix n (Fin b) ℂ ↦
        (hJ.gram X.1, X.1ᴴ * J * X.2, hJ.gram X.2)) = hJ.gram ∘ ψ :=
    funext fun X ↦ (hJ.gram_submatrix_fromCols e X.1 X.2).symm
  have hE' : E = (fromCols E₁ E₂).submatrix id e.symm := by
    rw [← hE, submatrix_submatrix, Function.comp_id, Equiv.self_comp_symm, submatrix_id_id]
  have h := (isLeFiberMeasure_gramBlocks_mconv hJ hJu E₁ E₂ h₁ h₂ hfix).comp_homeomorph
    (hermitianBlockEquiv e).symm.toHomeomorph (measurePreserving_hermitianBlockEquiv_symm e)
  rw [hgram] at h
  have h' := h.map hψ.measurable hψc hJ.continuous_gram.measurable
  have hval : Measurable fun g : unitaryGroupOf J ↦
      ((g.val : Matrix n n ℂ) * E₁, (g.val : Matrix n n ℂ) * E₂) :=
    ((continuous_val.matrix_mul continuous_const).prodMk
      (continuous_val.matrix_mul continuous_const)).measurable
  rw [hψ.map_eq, Measure.map_map hψ.measurable hval] at h'
  convert h' using 2
  · rw [hE', hJ.gram_submatrix_fromCols, ContinuousLinearEquiv.coe_toHomeomorph]
  · funext g
    simp only [Function.comp_apply, ψ, hE', ← mul_fromCols]
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]

/-- **Appending one vector in Gram fibers.** Let the columns of `E` be those of `E₁` and the vector
`v`, in the order given by `e : Fin a ⊕ Fin 1 ≃ Fin c`. Suppose that `μ` is below the Gram fiber
at `E₁`, that `η` fixes the columns of `E₁` almost everywhere, and that the law of `g v` under `η`
is below the fiber measure of `y ↦ (E₁ᴴ J y, yᴴ J y)` over `(E₁ᴴ J v, vᴴ J v)`, for Lebesgue
measure on `n → ℂ` and on `(Fin a → ℂ) × ℝ`. Then `μ ∗ₘ η` is below the Gram fiber at `E`. -/
theorem isLeFiberMeasure_gram_mconv_of_mulVec {a c : ℕ} {J : Matrix n n ℂ} (hJ : J.IsHermitian)
    (hJu : IsUnit J) {E₁ : Matrix n (Fin a) ℂ} {v : n → ℂ} {E : Matrix n (Fin c) ℂ}
    (e : Fin a ⊕ Fin 1 ≃ Fin c) (hE : E.submatrix id e = fromCols E₁ (replicateCol (Fin 1) v))
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    {μ η : Measure (unitaryGroupOf J)} [SFinite μ] [SFinite η]
    (h₁ : IsLeFiberMeasure volume (hermitianLebesgue a) hJ.gram (hJ.gram E₁)
      (μ.map fun g ↦ (g.val : Matrix n n ℂ) * E₁))
    (h₂ : IsLeFiberMeasure volume volume (fun y ↦ ((E₁ᴴ * J) *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re))
      ((E₁ᴴ * J) *ᵥ v, (star v ⬝ᵥ J *ᵥ v).re) (η.map fun g ↦ (g.val : Matrix n n ℂ) *ᵥ v))
    (hfix : ∀ᵐ g ∂η, (g.val : Matrix n n ℂ) * E₁ = E₁) :
    IsLeFiberMeasure volume (hermitianLebesgue c) hJ.gram (hJ.gram E)
      ((μ ∗ₘ η).map fun g ↦ (g.val : Matrix n n ℂ) * E) := by
  -- Read vectors as one-column matrices and real numbers as `1 × 1` Hermitian matrices.
  let ρ := (replicateColHomeomorph (Fin a) (Fin 1) ℂ).prodCongr
    hermitianFinOneEquiv.symm.toHomeomorph
  have hρ_coe : ⇑ρ = Prod.map (replicateCol (Fin 1)) hermitianFinOneEquiv.symm := by
    simp only [ρ, Homeomorph.coe_prodCongr, coe_replicateColHomeomorph,
      ContinuousLinearEquiv.coe_toHomeomorph]
  have hρ : MeasurePreserving ρ volume (volume.prod (hermitianLebesgue 1)) := by
    rw [hρ_coe]
    exact (volume_preserving_replicateCol (Fin 1)).prod
      (measurePreserving_hermitianFinOneEquiv.symm
        hermitianFinOneEquiv.toHomeomorph.toMeasurableEquiv)
  have hπ (y : n → ℂ) : ρ ((E₁ᴴ * J) *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re) =
      (E₁ᴴ * J * replicateCol (Fin 1) y, hJ.gram (replicateCol (Fin 1) y)) := by
    rw [hρ_coe, Prod.map_apply]
    refine Prod.ext (replicateCol_mulVec _ _) (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    rw [coe_hermitianFinOneEquiv_symm_apply, IsHermitian.coe_gram, conjTranspose_replicateCol,
      ← replicateRow_vecMul, replicateRow_mul_replicateCol_apply, ← dotProduct_mulVec]
    exact Complex.ext (by simp)
      (by simpa using (IsHermitian.im_star_dotProduct_mulVec_self hJ y).symm)
  have hcomp : ρ ∘ (fun y ↦ ((E₁ᴴ * J) *ᵥ y, (star y ⬝ᵥ J *ᵥ y).re)) =
      (fun Y ↦ (E₁ᴴ * J * Y, hJ.gram Y)) ∘ replicateCol (Fin 1) := funext hπ
  have h := h₂.comp_homeomorph ρ hρ
  rw [hcomp, hπ] at h
  have hcol := volume_preserving_replicateCol (r := n) (A := ℂ) (Fin 1)
  have h' := h.map hcol.measurable continuous_id.matrix_replicateCol
    ((continuous_const.matrix_mul continuous_id).prodMk hJ.continuous_gram).measurable
  rw [hcol.map_eq, Measure.map_map hcol.measurable
    (continuous_val.matrix_mulVec continuous_const).measurable] at h'
  refine isLeFiberMeasure_gram_mconv hJ hJu e hE h₁ ?_ hfix
  convert h' using 2
  funext g
  simp [replicateCol_mulVec]

/-- **Appending one standard basis vector in Gram fibers.** Let `κ` enumerate a set `p` of indices
and `κ'` enumerate `p ∪ {j}` for an index `j ∉ p`, both injectively and in any order. Suppose that
`μ` is below the Gram fiber at the tuple `(e_i)_{i ∈ p}` of standard basis vectors, that `η` fixes
these `e_i` almost everywhere, and that the law of `g e_j` under `η` is below the fiber measure of
`y ↦ (((J y)_i)_{i ∈ p}, yᴴ J y)` over its value at `e_j`. Then `μ ∗ₘ η` is below the Gram fiber at
the tuple `(e_i)_{i ∈ p ∪ {j}}`. -/
theorem isLeFiberMeasure_gram_one_submatrix_mconv {a c : ℕ} {J : Matrix n n ℂ}
    (hJ : J.IsHermitian) (hJu : IsUnit J) {κ : Fin a → n} {κ' : Fin c → n}
    (hκ : Function.Injective κ) (hκ' : Function.Injective κ') {j : n} (hj : j ∉ Set.range κ)
    (hκκ' : Set.range κ' = insert j (Set.range κ))
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    {μ η : Measure (unitaryGroupOf J)} [SFinite μ] [SFinite η]
    (h₁ : IsLeFiberMeasure volume (hermitianLebesgue a) hJ.gram
      (hJ.gram ((1 : Matrix n n ℂ).submatrix id κ))
      (μ.map fun g ↦ (g.val : Matrix n n ℂ) * (1 : Matrix n n ℂ).submatrix id κ))
    (h₂ : IsLeFiberMeasure volume volume
      (fun y ↦ (fun i ↦ (J *ᵥ y) (κ i), (star y ⬝ᵥ J *ᵥ y).re))
      (fun i ↦ (J *ᵥ Pi.single j 1) (κ i), (star (Pi.single j 1) ⬝ᵥ J *ᵥ Pi.single j 1).re)
      (η.map fun g ↦ (g.val : Matrix n n ℂ) *ᵥ Pi.single j 1))
    (hfix : ∀ᵐ g ∂η, ∀ i, (g.val : Matrix n n ℂ) *ᵥ Pi.single (κ i) 1 = Pi.single (κ i) 1) :
    IsLeFiberMeasure volume (hermitianLebesgue c) hJ.gram
      (hJ.gram ((1 : Matrix n n ℂ).submatrix id κ'))
      ((μ ∗ₘ η).map fun g ↦ (g.val : Matrix n n ℂ) * (1 : Matrix n n ℂ).submatrix id κ') := by
  -- `κ'` lists the values of `κ` and `j`, in the order given by `e`.
  have hf : Function.Injective (Sum.elim κ fun _ : Fin 1 ↦ j) :=
    hκ.sumElim (Function.injective_of_subsingleton _) fun i _ h ↦ hj ⟨i, h⟩
  have hrange : Set.range (Sum.elim κ fun _ : Fin 1 ↦ j) = Set.range κ' := by
    rw [hκκ', Set.Sum.elim_range, Set.range_const, Set.union_singleton]
  let e : Fin a ⊕ Fin 1 ≃ Fin c :=
    (Equiv.ofInjective _ hf).trans ((Set.equivOfEq hrange).trans (Equiv.ofInjective κ' hκ').symm)
  have he (x : Fin a ⊕ Fin 1) : κ' (e x) = Sum.elim κ (fun _ ↦ j) x := by
    simp [e, Equiv.apply_ofInjective_symm]
  have hmulVec (y : n → ℂ) :
      (((1 : Matrix n n ℂ).submatrix id κ)ᴴ * J) *ᵥ y = fun i ↦ (J *ᵥ y) (κ i) := by
    funext i
    simp [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply]
  refine isLeFiberMeasure_gram_mconv_of_mulVec hJ hJu (v := Pi.single j 1) e ?_ h₁ ?_ ?_
  · ext x (i | i) <;> simp [he, Matrix.one_apply, Pi.single_apply]
  · simpa only [hmulVec] using h₂
  · filter_upwards [hfix] with g hg
    ext x i
    simpa [Matrix.mul_apply, Matrix.one_apply, mulVec, dotProduct, Pi.single_apply]
      using congrFun (hg i) x

/-- **Appending one standard basis vector, with the pairings indexed by a set.** This is
`Matrix.unitaryGroupOf.isLeFiberMeasure_gram_one_submatrix_mconv` for a set `{i | p i}` of indices
listed by `κ`, where the fiber bound for `g e_j` under `η` records the pairings `(J y)_i` as a
function on the subtype `{i // p i}` instead of along the list `κ`. -/
theorem isLeFiberMeasure_gram_one_submatrix_mconv_of_range_eq {a c : ℕ} {J : Matrix n n ℂ}
    (hJ : J.IsHermitian) (hJu : IsUnit J) {p : n → Prop} [Fintype {i // p i}]
    {κ : Fin a → n} {κ' : Fin c → n}
    (hκ : Function.Injective κ) (hκ' : Function.Injective κ') (hκp : Set.range κ = {i | p i})
    {j : n} (hj : ¬ p j) (hκκ' : Set.range κ' = insert j {i | p i})
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    {μ η : Measure (unitaryGroupOf J)} [SFinite μ] [SFinite η]
    (h₁ : IsLeFiberMeasure volume (hermitianLebesgue a) hJ.gram
      (hJ.gram ((1 : Matrix n n ℂ).submatrix id κ))
      (μ.map fun g ↦ (g.val : Matrix n n ℂ) * (1 : Matrix n n ℂ).submatrix id κ))
    (h₂ : IsLeFiberMeasure volume volume
      (fun y ↦ (fun i : {i // p i} ↦ (J *ᵥ y) i.val, (star y ⬝ᵥ J *ᵥ y).re))
      (fun i : {i // p i} ↦ (J *ᵥ Pi.single j 1) i.val,
        (star (Pi.single j 1) ⬝ᵥ J *ᵥ Pi.single j 1).re)
      (η.map fun g ↦ (g.val : Matrix n n ℂ) *ᵥ Pi.single j 1))
    (hfix : ∀ᵐ g ∂η, ∀ i k, p k → (g.val : Matrix n n ℂ) i k = (1 : Matrix n n ℂ) i k) :
    IsLeFiberMeasure volume (hermitianLebesgue c) hJ.gram
      (hJ.gram ((1 : Matrix n n ℂ).submatrix id κ'))
      ((μ ∗ₘ η).map fun g ↦ (g.val : Matrix n n ℂ) * (1 : Matrix n n ℂ).submatrix id κ') := by
  -- `κ` is a bijection from `Fin a` onto the subtype; relabel the pairings along it.
  let e : Fin a ≃ {i // p i} := (Equiv.ofInjective κ hκ).trans (Set.equivOfEq hκp)
  -- both sides are the value of `κ` at `i`: `Set.equivOfEq` keeps the value
  have he (i : Fin a) : (e i).val = κ i := rfl
  let ρ : ({i // p i} → ℂ) × ℝ ≃ₜ (Fin a → ℂ) × ℝ :=
    (Homeomorph.piCongrLeft (Y := fun _ ↦ ℂ) e.symm).prodCongr (Homeomorph.refl ℝ)
  have hρ_coe : ⇑ρ = Prod.map (fun x i ↦ x (e i)) id := by
    -- the second components are equal, since `Homeomorph.refl` is the identity
    funext x
    refine Prod.ext (funext fun i ↦ ?_) rfl
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    simp [ρ]
  have hρ : MeasurePreserving ρ volume volume := by
    rw [hρ_coe]
    exact (measurePreserving_pi_comp_equiv (fun _ : {i // p i} ↦ (volume : Measure ℂ)) e).prod
      (MeasurePreserving.id volume)
  refine isLeFiberMeasure_gram_one_submatrix_mconv hJ hJu hκ hκ' (j := j) (by simpa [hκp] using hj)
    (hκp ▸ hκκ') h₁ ?_ ?_
  · simpa only [hρ_coe, Function.comp_def, Prod.map_apply, id_eq, he] using h₂.comp_homeomorph ρ hρ
  · filter_upwards [hfix] with g hg i
    exact mulVec_single_one_eq_single_one_iff.2 fun k ↦ hg k _ (hκp.subset ⟨i, rfl⟩)

/-! ### Completing a tuple by a definite complement -/

/-- For a Hermitian involution, impose the orthogonality constraints first and then the
Gram constraint on the remaining columns. The resulting fiber dominates the scaled
Cayley measure on orthonormal bases of the definite complement. -/
theorem isLeFiberMeasure_prod_gram_mul_cayleyMeasure [Fintype m] [DecidableEq m]
    {b : ℕ} {J : Matrix n n ℂ}
    (hJ : J.IsHermitian) (hJJ : J * J = 1)
    {E : Matrix n m ℂ} {R : Matrix n (Fin b) ℂ}
    (hE : Eᴴ * E = 1) (hR : Rᴴ * R = 1) (hER : Eᴴ * R = 0) (hJR : J * R = R)
    (hc : Fintype.card m + b = Fintype.card n)
    [MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin b) (Fin b) ℂ))]
    [BorelSpace (unitaryGroupOf (1 : Matrix (Fin b) (Fin b) ℂ))] :
    IsLeFiberMeasure volume (volume.prod (hermitianLebesgue b))
      (fun Y ↦ (Eᴴ * J * Y, hJ.gram Y)) (Eᴴ * J * R, hJ.gram R)
      ((((2 : ℝ≥0∞) ^ b)⁻¹ • cayleyMeasure (1 : Matrix (Fin b) (Fin b) ℂ)
        (skewHermitianLebesgue b)).map fun u ↦ R * (u.val : Matrix (Fin b) (Fin b) ℂ)) := by
  have hD : (J * E)ᴴ * (J * E) = 1 := by
    simpa only [conjTranspose_mul, hJ.eq, conjTranspose_conjTranspose] using
      conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ hE
  have hDR : (J * E)ᴴ * R = 0 := by
    rw [conjTranspose_mul, hJ.eq, Matrix.mul_assoc, hJR, hER]
  have hlin := isLeFiberMeasure_conjTranspose_mul hD hR hDR (by simpa using hc)
    ((J * E)ᴴ * R)
  rw [hDR] at hlin
  simp only [Matrix.mul_zero, zero_add, conjTranspose_mul, hJ.eq] at hlin
  have hgram := isLeFiberMeasure_gram_mul_cayleyMeasure (A := 1) (R := R) hJ
    (by rw [Matrix.mul_assoc, hJR, hR]) isUnit_one
  simp only [conjTranspose_mul, hJ.eq] at hDR
  rw [hDR]
  simpa only [det_one, eNorm_one, one_pow, mul_one] using
    hlin.trans hgram hJ.continuous_gram

/-- Split the coordinate basis into tuples `E` and `R` with `J R = R`. Suppose the law of
`g E` under `μ` lies below the Gram fiber at `E`, and `η`-almost every `g` fixes `E`.
If the law of `g R` under `η` is the image of Cayley measure on `U(b)` under `u ↦ R u`,
then `μ ∗ₘ η` is bounded by `2⁻ᵃ` times Cayley measure on `U(J)`. -/
theorem mconv_le_inv_two_pow_smul_cayleyMeasure {a b r : ℕ} {J : Matrix (Fin r) (Fin r) ℂ}
    (hJ : J.IsHermitian) (hJJ : J * J = 1) (e : Fin a ⊕ Fin b ≃ Fin r)
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    [MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin b) (Fin b) ℂ))]
    [BorelSpace (unitaryGroupOf (1 : Matrix (Fin b) (Fin b) ℂ))]
    {μ η : Measure (unitaryGroupOf J)} [SFinite μ] :
    let E := (1 : Matrix (Fin r) (Fin r) ℂ).submatrix id (e ∘ Sum.inl)
    let R := (1 : Matrix (Fin r) (Fin r) ℂ).submatrix id (e ∘ Sum.inr)
    J * R = R →
    (∀ᵐ g ∂η, (g.val : Matrix (Fin r) (Fin r) ℂ) * E = E) →
    (η.map fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ) * R) =
      (cayleyMeasure (1 : Matrix (Fin b) (Fin b) ℂ) (skewHermitianLebesgue b)).map
        (fun u ↦ R * (u.val : Matrix (Fin b) (Fin b) ℂ)) →
    IsLeFiberMeasure volume (hermitianLebesgue a) hJ.gram (hJ.gram E)
      (μ.map fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ) * E) →
    μ ∗ₘ η ≤
      ((2 : ℝ≥0∞) ^ a)⁻¹ • cayleyMeasure J (skewHermitianLebesgue r) := by
  intro E R hJR hfix hact hμ
  have hc : a + b = r := by simpa using Fintype.card_congr e
  have hj : (1 : Matrix (Fin r) (Fin r) ℂ).submatrix id e = fromCols E R := by
    -- Both entries now agree by the definition of function composition.
    ext i (j | j) <;>
      simp only [E, R, fromCols_apply_inl, fromCols_apply_inr, submatrix_apply] <;> rfl
  have hsplit : (fromCols E R)ᴴ * fromCols E R = 1 := by
    rw [← hj, conjTranspose_submatrix, conjTranspose_one]
    exact submatrix_one_mul_submatrix_one e.toEmbedding
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    ← fromBlocks_one, fromBlocks_inj] at hsplit
  obtain ⟨hE, hER, _, hR⟩ := hsplit
  let ν := cayleyMeasure (1 : Matrix (Fin b) (Fin b) ℂ) (skewHermitianLebesgue b)
  have : IsFiniteMeasure ν := ⟨by simp [ν, cayleyMeasure_one_univ]⟩
  have hm : Measurable fun g : unitaryGroupOf J ↦ (g.val : Matrix (Fin r) (Fin r) ℂ) * R :=
    continuous_val.matrix_mul continuous_const |>.measurable
  have : IsFiniteMeasure η := by
    rw [← Measure.isFiniteMeasure_map_iff hm.aemeasurable, hact]
    exact Measure.isFiniteMeasure_map ν _
  have hb := isLeFiberMeasure_gram_mconv hJ (IsUnit.of_mul_eq_one J hJJ) e hj
    (η := ((2 : ℝ≥0∞) ^ b)⁻¹ • η) hμ (by
      rw [Measure.map_smul _ hm.aemeasurable, hact,
        ← Measure.map_smul _ (continuous_const.matrix_mul continuous_val).measurable.aemeasurable]
      exact isLeFiberMeasure_prod_gram_mul_cayleyMeasure hJ hJJ hE hR hER hJR
        (by simpa using hc)) (Measure.ae_smul_measure hfix _)
  simp only [Matrix.mul_one] at hb
  have h := le_inv_two_pow_smul_cayleyMeasure_of_isLeFiberMeasure hJ hJJ hb
  rw [Measure.mconv_smul_right] at h
  have hpow : (2 : ℝ≥0∞) ^ b * (2 ^ r)⁻¹ = (2 ^ a)⁻¹ := by
    simpa only [← hc, Nat.add_sub_cancel_left, ← ENNReal.inv_pow] using
      ENNReal.pow_sub_mul_inv_pow two_ne_zero ENNReal.ofNat_ne_top (j := a) (K := r) (by omega)
  simpa only [smul_smul, ENNReal.mul_inv_cancel (by positivity : (2 : ℝ≥0∞) ^ b ≠ 0)
    (by finiteness), one_smul, hpow] using smul_le_smul_left ((2 : ℝ≥0∞) ^ b) h

end unitaryGroupOf

end Matrix
