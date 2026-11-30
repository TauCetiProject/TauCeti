/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import TauCeti.Analysis.Fourier.QuadraticCharacter
public import TauCeti.NumberTheory.LocalField.AddChar.CoordinateSpace
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Order.Filter.Pi

/-!
# The Weil index of a quadratic form over a nonarchimedean local field

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K`
and `Q` a quadratic form on `K^ι` whose polar form `B_Q (x, y) = Q (x + y) - Q x - Q y` is
nondegenerate. Give `K^ι` the product `dx` of the self-dual measures of `ψ`, and write
`P ^ m = {a | valuation K a ≤ uniformizer K ^ m}`. The **quadratic Gauss integrals**

`G_m = ∫_{(P ^ m)^ι} ψ (Q x) dx`

do not depend on `m` once `m` is small enough (`AddChar.exists_quadraticGaussIntegral_eq`): if
`ψ ∘ Q` is trivial on the box `M = (P ^ k)^ι`, then `ψ (Q (x + m)) = ψ (Q x) ψ (B_Q (x, m))` on
`x + M`, and the character `m ↦ ψ (B_Q (x, m))` of `M` integrates to zero unless `x` lies in the
annihilator of `M`, which is compact because `B_Q` is nondegenerate
(`QuadraticMap.setIntegral_char_eq_of_le`).

The **Weil index** is `γ_ψ(Q) = |det B_Q|^{1/2} lim_{m → -∞} G_m` (`AddChar.weilIndex`), where
`det B_Q` is the determinant of the Gram matrix `(B_Q (e_i, e_j))` and `|·|` the normalized
absolute value of `K`. It is the scalar in the Fourier transform of the oscillatory distribution
`ψ ∘ Q`: for the positive Fourier kernel `ψ (x · y)` and the measure `dx`, that transform is
`γ_ψ(Q) |det B_Q|^{-1/2} ψ (-Q (B_Q⁻¹ y))`. Testing this identity against the indicator of a
small box, whose transform is a multiple of the indicator of a large box, recovers the formula
above. The polar form is the full one, so for `Q x = x²` the Gram matrix is `(2)`.

This file treats nonarchimedean `K` only. The distributional characterization above,
`|γ_ψ(Q)| = 1`, invariance under isometries and the Gauss-sum formula are not formalized here.

## Main definitions

* `AddChar.quadraticGaussIntegral ψ Q m`: the integral of `ψ ∘ Q` over the box `(P ^ m)^ι`.
* `AddChar.weilIndex ψ Q`: the Weil index `γ_ψ(Q)`.

## Main results

* `QuadraticMap.continuous_of_finite`: a quadratic form on `K^ι` is continuous.
* `AddChar.exists_quadraticGaussIntegral_eq`: the Gauss integrals are eventually constant.
* `AddChar.exists_weilIndex_eq`: `γ_ψ(Q) = |det B_Q|^{1/2} G_m` for all small enough `m`.
* `AddChar.weilIndex_of_isEmpty`: in dimension zero, `γ_ψ(Q) = 1`.
* `AddChar.weilIndex_proj_zero_one`: the hyperbolic plane `Q (x, y) = x y` has `γ_ψ(Q) = 1`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Measure Filter Topology ValuativeRel TauCeti Function Set LinearMap Matrix
open scoped ENNReal NNReal

namespace QuadraticMap

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {ι : Type*}
  [Finite ι]

/-- A quadratic form on `K^ι` is continuous for the product topology: it is `x ↦ x · A x` for a
matrix `A`. -/
theorem continuous_of_finite (Q : QuadraticMap K (ι → K) K) : Continuous Q := by
  classical
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let A := LinearMap.BilinForm.toMatrix' (Q.toBilin (Pi.basisFun K ι))
  have hQ : ∀ x, Q x = x ⬝ᵥ A *ᵥ x := fun x ↦ by
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
    conv_lhs => rw [← toQuadraticMap_toBilin Q (Pi.basisFun K ι)]
    rfl
  simp_rw [funext hQ]
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

end QuadraticMap

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*}

section Box

/-- The box `(P ^ m)^ι` as an additive subgroup. -/
private noncomputable abbrev box (ι : Type*) (m : ℤ) : AddSubgroup (ι → K) :=
  AddSubgroup.pi univ fun _ : ι ↦ (valuation K).leAddSubgroup (uniformizer K ^ m)

private theorem coe_box (m : ℤ) :
    ((box (K := K) ι m : AddSubgroup (ι → K)) : Set (ι → K)) =
      Set.univ.pi fun _ : ι ↦ {a : K | valuation K a ≤ uniformizer K ^ m} := by
  simp [AddSubgroup.coe_pi, Valuation.coe_leAddSubgroup]

private theorem mem_box {m : ℤ} {x : ι → K} :
    x ∈ box (K := K) ι m ↔ ∀ i, valuation K (x i) ≤ uniformizer K ^ m := by
  simp [AddSubgroup.mem_pi, Valuation.mem_leAddSubgroup_iff]

private theorem box_anti {m m' : ℤ} (h : m ≤ m') : box (K := K) ι m' ≤ box ι m :=
  fun _ hx ↦ mem_box.mpr fun i ↦ (mem_box.mp hx i).trans
    (zpow_le_zpow_right_of_le_one₀ uniformizer_pos uniformizer_lt_one.le h)

private theorem isOpen_box [Finite ι] (m : ℤ) : IsOpen ((box (K := K) ι m : Set (ι → K))) := by
  rw [coe_box]
  refine isOpen_set_pi finite_univ fun _ _ ↦ ?_
  rw [← Valuation.coe_leAddSubgroup]
  exact ((valuation K).leAddSubgroup (uniformizer K ^ m)).isOpen_of_mem_nhds
    ((hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem (i := m) trivial)

private theorem isCompact_box (m : ℤ) : IsCompact ((box (K := K) ι m : Set (ι → K))) := by
  rw [coe_box]
  exact isCompact_univ_pi fun _ ↦ by
    simpa [Valuation.coe_leAddSubgroup] using isCompact_leAddSubgroup K (uniformizer K ^ m)

/-- Every compact subset of `K^ι` lies in some box `(P ^ m)^ι`. -/
private theorem exists_subset_box [Finite ι] {s : Set (ι → K)} (hs : IsCompact s) :
    ∃ m : ℤ, s ⊆ box (K := K) ι m := by
  choose n hn using fun i : ι ↦
    (hs.image (continuous_apply i)).exists_subset_setOf_valuation_le_uniformizer_zpow
  obtain ⟨m, hm⟩ := Finite.exists_ge n
  exact ⟨m, fun x hx ↦ mem_box.mpr fun i ↦ (hn i (mem_image_of_mem _ hx)).trans
    (zpow_le_zpow_right_of_le_one₀ uniformizer_pos uniformizer_lt_one.le (hm i))⟩

end Box

variable [MeasurableSpace K] [BorelSpace K] (ψ : AddChar K Circle) [Fintype ι]
  (Q : QuadraticForm K (ι → K))

/-- The **quadratic Gauss integral** `∫_{(P ^ m)^ι} ψ (Q x) dx` of `Q` over the box of vectors whose
coordinates lie in `P ^ m = {a | valuation K a ≤ uniformizer K ^ m}`, for the product of the
self-dual measures of `ψ`. -/
noncomputable def quadraticGaussIntegral (m : ℤ) : ℂ :=
  ∫ x in Set.univ.pi fun _ : ι ↦ {a : K | valuation K a ≤ uniformizer K ^ m},
    (ψ (Q x) : ℂ) ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure

private theorem measure_box_ne_zero (m : ℤ) :
    (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure) (box (K := K) ι m) ≠ 0 := by
  rw [coe_box, Measure.pi_pi, Finset.prod_ne_zero_iff]
  intro i _
  rw [selfDualMeasure_setOf_valuation_le_uniformizer_zpow]
  exact (ENNReal.rpow_pos (by exact_mod_cast natCard_residueField_pos (K := K))
    (ENNReal.natCast_ne_top _)).ne'

variable {ψ Q}

/-- **Stabilization of the quadratic Gauss integrals.** For a continuous nontrivial `ψ` and a
quadratic form with nondegenerate polar form, `∫_{(P ^ m)^ι} ψ (Q x) dx` is the same for all small
enough `m`. -/
theorem exists_quadraticGaussIntegral_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, ψ.quadraticGaussIntegral Q m = ψ.quadraticGaussIntegral Q m₀ := by
  classical
  have h0 := setOf_eq_one_mem_nhds_zero hψ
  have hQc := QuadraticMap.continuous_of_finite Q
  -- `ψ ∘ Q` is trivial on a small box `M`.
  have hbasis : (𝓝 (0 : ι → K)).HasBasis (fun _ : ℤ ↦ True)
      (fun m ↦ (box (K := K) ι m : Set (ι → K))) := by
    simp_rw [coe_box]
    rw [nhds_pi]
    exact (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).pi_self_of_finite
  obtain ⟨k, -, hk⟩ := hbasis.mem_iff.mp (hQc.continuousAt.preimage_mem_nhds
    (by rwa [QuadraticMap.map_zero]) : Q ⁻¹' {a | ψ a = 1} ∈ 𝓝 (0 : ι → K))
  -- The annihilator of `M` is compact, hence inside a box.
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr <| by
    rwa [← Matrix.nondegenerate_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
  have hpolar : ∀ u w, QuadraticMap.polarBilin Q u w = u ⬝ᵥ A *ᵥ w := fun u w ↦ by
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  have hann : ((box (K := K) ι k).characterAnnihilator ψ (QuadraticMap.polarBilin Q) :
      Set (ι → K)) ⊆ (fun y ↦ A⁻¹ *ᵥ y) '' (box (K := K) ι (-ψ.conductorExponent - k)) := by
    intro w hw
    refine ⟨A *ᵥ w, ?_, by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA]⟩
    have hw' := AddSubgroup.mem_characterAnnihilator.mp hw
    simp only [SetLike.mem_coe, AddSubgroup.mem_pi, mem_univ, forall_const,
      Valuation.mem_leAddSubgroup_iff]
    refine (forall_dotProduct_eq_one_iff_forall_valuation_le h0 h1 k (A *ᵥ w)).mp fun u hu ↦ ?_
    rw [← hpolar]
    exact hw' u (by simpa [AddSubgroup.mem_pi, Valuation.mem_leAddSubgroup_iff] using hu)
  obtain ⟨n, hn⟩ := exists_subset_box (K := K) (ι := ι) ((isCompact_box _).image
    (Continuous.matrix_mulVec (continuous_const (y := A⁻¹)) continuous_id))
  refine ⟨min k n, fun m hm ↦ ?_⟩
  simp only [quadraticGaussIntegral, ← coe_box]
  exact QuadraticMap.setIntegral_char_eq_of_le ψ Q _ (isOpen_box k).measurableSet
    (isOpen_box _).measurableSet (isOpen_box m).measurableSet (box_anti (min_le_left _ _))
    (box_anti hm) (fun x hx ↦ hk hx)
    (fun w hw ↦ box_anti (min_le_right _ _) (hn (hann hw))) (measure_box_ne_zero ψ k)
    (isCompact_box m).measure_ne_top
    (continuous_subtypeVal.comp (hψ.comp hQc)).measurable

variable (ψ Q) [DecidableEq ι]

/-- The **Weil index** `γ_ψ(Q) = |det B_Q|^{1/2} lim_{m → -∞} ∫_{(P ^ m)^ι} ψ (Q x) dx` of a
quadratic form `Q` on `K^ι`, where `B_Q` is the full polar form of `Q`, `det B_Q` the determinant
of its Gram matrix, `|·|` the normalized absolute value of `K` and `dx` the product of the
self-dual measures of `ψ`. The integrals are eventually constant when `ψ` is continuous and
nontrivial and `B_Q` is nondegenerate (`AddChar.exists_weilIndex_eq`). -/
noncomputable def weilIndex : ℂ :=
  (√(normalizedAbsoluteValue K (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det :
      ℝ) : ℂ) *
    limUnder atTop fun n : ℕ ↦ ψ.quadraticGaussIntegral Q (-n)

variable {ψ Q}

/-- The Weil index is `|det B_Q|^{1/2} ∫_{(P ^ m)^ι} ψ (Q x) dx` for every small enough `m`. -/
theorem exists_weilIndex_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, ψ.weilIndex Q =
      (√(normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ) *
        ψ.quadraticGaussIntegral Q m := by
  obtain ⟨m₀, hm₀⟩ := exists_quadraticGaussIntegral_eq hψ h1 hQ
  refine ⟨m₀, fun m hm ↦ ?_⟩
  rw [weilIndex, hm₀ m hm]
  congr 1
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m₀.natAbs] with n hn
  exact (hm₀ _ (by omega)).symm

/-- In dimension zero the Weil index is `1`. -/
theorem weilIndex_of_isEmpty [IsEmpty ι] : ψ.weilIndex Q = 1 := by
  have hG : ∀ m, ψ.quadraticGaussIntegral Q m = 1 := fun m ↦ by
    have hx : ∀ x : ι → K, (ψ (Q x) : ℂ) = 1 := fun x ↦ by
      rw [Subsingleton.elim x 0, QuadraticMap.map_zero, AddChar.map_zero_eq_one, Circle.coe_one]
    simp only [quadraticGaussIntegral, hx, setIntegral_const, Measure.pi_of_empty (x := 0),
      dirac_apply_of_mem (mem_univ_pi.mpr isEmptyElim),
      ENNReal.toReal_one, one_smul, measureReal_def]
  simp only [weilIndex, hG, Matrix.det_isEmpty, map_one, NNRat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, one_mul]
  exact tendsto_const_nhds.limUnder_eq


/-- The integral of `y ↦ ψ (x * y)` over `P ^ m` is the volume of `P ^ m` when `x` lies in the
annihilator `P ^ (-ν - m)`, and zero otherwise. -/
private theorem setIntegral_char_mul (hψ : Continuous ψ) (h1 : ψ ≠ 1) (m : ℤ) (x : K) :
    ∫ y in {a : K | valuation K a ≤ uniformizer K ^ m}, (ψ (x * y) : ℂ) ∂ψ.selfDualMeasure =
      {a : K | valuation K a ≤ uniformizer K ^ (-ψ.conductorExponent - m)}.indicator
        (fun _ ↦ ψ.selfDualMeasure.real {a : K | valuation K a ≤ uniformizer K ^ m}) x := by
  set U := (valuation K).leAddSubgroup (uniformizer K ^ m)
  have hU : MeasurableSet (U : Set K) :=
    (U.isOpen_of_mem_nhds ((hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem
      (i := m) trivial)).measurableSet
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ ψ.selfDualMeasure
    (LinearMap.mul K K) hU (1 : ℂ)) (-x)
  rw [characterAnnihilator_leAddSubgroup (setOf_eq_one_mem_nhds_zero hψ) h1] at h
  simp only [VectorFourier.fourierIntegral, LinearMap.mul_apply', mul_neg, neg_neg,
    Circle.smul_def, smul_eq_mul] at h
  set T := (valuation K).leAddSubgroup (uniformizer K ^ (-ψ.conductorExponent - m))
  have hS : {a : K | valuation K a ≤ uniformizer K ^ m} = (U : Set K) := by
    simp [U, Valuation.coe_leAddSubgroup]
  have hT : {a : K | valuation K a ≤ uniformizer K ^ (-ψ.conductorExponent - m)} =
      (T : Set K) := by
    simp [T, Valuation.coe_leAddSubgroup]
  rw [hS, hT, ← integral_indicator hU]
  have hind : ∀ a : K, ((U : Set K).indicator (fun y ↦ (ψ (x * y) : ℂ)) a) =
      (ψ (a * x) : ℂ) * (U : Set K).indicator (fun _ ↦ (1 : ℂ)) a := fun a ↦ by
    by_cases ha : a ∈ (U : Set K)
    · rw [indicator_of_mem ha, indicator_of_mem ha, mul_one, mul_comm]
    · rw [indicator_of_notMem ha, indicator_of_notMem ha, mul_zero]
  rw [integral_congr_ae (Eventually.of_forall hind), h]
  by_cases hx : x ∈ (T : Set K)
  · rw [indicator_of_mem (show -x ∈ (T : Set K) from T.neg_mem hx), indicator_of_mem hx]
    simp
  · rw [indicator_of_notMem (show -x ∉ (T : Set K) from fun h ↦ hx (by simpa using T.neg_mem h)),
      indicator_of_notMem hx]
    simp

/-- For `2m ≤ -ν(ψ)` the Gauss integral of the hyperbolic plane `(x, y) ↦ x y` over
`P ^ m × P ^ m` is `vol(P ^ m) vol(P ^ (-ν - m)) = 1`. -/
private theorem quadraticGaussIntegral_proj_zero_one (hψ : Continuous ψ) (h1 : ψ ≠ 1) {m : ℤ}
    (hm : 2 * m ≤ -ψ.conductorExponent) :
    ψ.quadraticGaussIntegral (QuadraticMap.proj (R := K) (A := K) (0 : Fin 2) 1) m = 1 := by
  set S : Set K := {a : K | valuation K a ≤ uniformizer K ^ m}
  set T : Set K := {a : K | valuation K a ≤ uniformizer K ^ (-ψ.conductorExponent - m)}
  have hTS : T ⊆ S := fun a ha ↦ by
    simp only [T, S, mem_ofPred_eq] at ha ⊢
    exact ha.trans (zpow_le_zpow_right_of_le_one₀ uniformizer_pos uniformizer_lt_one.le
      (by omega))
  have hTm : MeasurableSet T :=
    (((valuation K).leAddSubgroup (uniformizer K ^ (-ψ.conductorExponent - m))).isOpen_of_mem_nhds
      ((hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem
        (i := -ψ.conductorExponent - m) trivial)).measurableSet
  have hpre : (Set.univ.pi fun _ : Fin 2 ↦ S) = MeasurableEquiv.finTwoArrow ⁻¹' (S ×ˢ S) := by
    ext x
    simp [Fin.forall_fin_two]
  have hSfin : ψ.selfDualMeasure S ≠ ∞ := by
    simpa [S] using (isCompact_leAddSubgroup K (uniformizer K ^ m)).measure_ne_top
  rw [quadraticGaussIntegral, hpre]
  have h2 := (measurePreserving_finTwoArrow ψ.selfDualMeasure).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding (fun p : K × K ↦ (ψ (p.1 * p.2) : ℂ)) (S ×ˢ S)
  simp only [QuadraticMap.proj_apply, Fin.isValue]
  refine (Eq.trans (by rfl) h2).trans ?_
  have hinner : ∀ x, ∫ y in S, (ψ (x * y) : ℂ) ∂ψ.selfDualMeasure =
      T.indicator (fun _ ↦ ((ψ.selfDualMeasure.real S : ℝ) : ℂ)) x := fun x ↦ by
    refine (setIntegral_char_mul hψ h1 m x).trans ?_
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, Complex.ofReal_zero]
  have hprod : ψ.selfDualMeasure.real T * ψ.selfDualMeasure.real S = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, mul_comm,
      selfDualMeasure_mul_selfDualMeasure, ENNReal.toReal_one]
  rw [setIntegral_prod]
  · simp only [hinner]
    rw [setIntegral_indicator hTm, inter_eq_right.mpr hTS, setIntegral_const, Complex.real_smul,
      ← Complex.ofReal_mul, hprod, Complex.ofReal_one]
  · exact Measure.integrableOn_of_bounded (M := 1)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hSfin hSfin)
      ((continuous_subtypeVal.comp (hψ.comp continuous_mul)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by simp)

/-- **The Weil index of the hyperbolic plane** is `1`: `γ_ψ(xy) = 1`. -/
theorem weilIndex_proj_zero_one (hψ : Continuous ψ) (h1 : ψ ≠ 1) :
    ψ.weilIndex (QuadraticMap.proj (R := K) (A := K) (0 : Fin 2) 1) = 1 := by
  set Q : QuadraticForm K (Fin 2 → K) := QuadraticMap.proj (R := K) (A := K) (0 : Fin 2) 1
  have hA : LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q) = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, LinearMap.BilinForm.toMatrix'_apply, QuadraticMap.polar, QuadraticMap.proj_apply]
  have hdet : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det = -1 := by
    simp [hA, Matrix.det_fin_two]
  have hQ : (QuadraticMap.polarBilin Q).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_toMatrix'_iff.mp
      (Matrix.nondegenerate_iff_det_ne_zero.mpr ?_)
    rw [hdet]
    exact neg_ne_zero.mpr one_ne_zero
  have habs : normalizedAbsoluteValue K (-1) = 1 := by
    have h2 : normalizedAbsoluteValue K (-1) ^ 2 = 1 ^ 2 := by
      rw [← map_pow, neg_one_sq, map_one, one_pow]
    exact (pow_left_inj₀ zero_le zero_le_one two_ne_zero).mp h2
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  set ν := ψ.conductorExponent
  have hm : 2 * min m₀ (-|ν|) ≤ -ν := by
    have := min_le_right m₀ (-|ν|)
    have := le_abs_self ν
    have := abs_nonneg ν
    omega
  rw [hm₀ _ (min_le_left _ _), hdet, habs, NNRat.cast_one, Real.sqrt_one, Complex.ofReal_one,
    one_mul, quadraticGaussIntegral_proj_zero_one hψ h1 hm]

end AddChar
