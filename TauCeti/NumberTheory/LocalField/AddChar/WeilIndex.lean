/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Analysis.Fourier.QuadraticCharacter
public import TauCeti.NumberTheory.LocalField.AddChar.CoordinateSpace
public import TauCeti.NumberTheory.LocalField.CoordinateBox
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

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

The integral of `ψ ∘ Q` over any compact subgroup containing a small enough box is the stable
value (`AddChar.exists_setIntegral_eq_quadraticGaussIntegral`). For a linear automorphism `g` of
`K^ι` the change of variables `x ↦ g x` turns the Gauss integrals of `Q ∘ g` into `|det g|⁻¹`
times integrals of `ψ ∘ Q` over the compact subgroups `g (P ^ m)^ι`, while the Gram determinant
of `Q ∘ g` is `det g ^ 2 det B_Q`; so isometric forms have the same Weil index
(`AddChar.weilIndex_eq_of_isometryEquiv`).

This file treats nonarchimedean `K` only. The identity `|γ_ψ(Q)| = 1` is
`AddChar.norm_weilIndex` in `TauCeti/NumberTheory/LocalField/AddChar/WeilIndex/Norm.lean`, and
the Gauss-sum formula is `AddChar.weilIndex_eq_finsum_div_norm` in
`TauCeti/NumberTheory/LocalField/AddChar/WeilIndex/GaussSum.lean`. The distributional
characterization above is `AddChar.integral_mul_fourierIntegral_eq_weilIndex_mul` in
`TauCeti/NumberTheory/LocalField/AddChar/WeilIndex/Distribution.lean`.

## Main definitions

* `AddChar.quadraticGaussIntegral ψ Q m`: the integral of `ψ ∘ Q` over the box `(P ^ m)^ι`.
* `AddChar.weilIndex ψ Q`: the Weil index `γ_ψ(Q)`.

## Main results

* `AddChar.coe_characterAnnihilator_polarBilin_valuationBox_subset`: the annihilator of a box for
  `ψ ∘ B_Q` lies in the image of a box under the inverse Gram matrix of `B_Q`.
* `AddChar.isCompact_characterAnnihilator_polarBilin`: the annihilator of an open subgroup for
  `ψ ∘ B_Q` is compact.
* `AddChar.exists_valuationBox_characterAnnihilator_le`: a small box `M` on which `ψ ∘ Q` is
  trivial such that every large enough box `L` contains `M` and its annihilator, while the
  annihilator of `L` lies in `M`.
* `AddChar.exists_quadraticGaussIntegral_eq`: the Gauss integrals are eventually constant.
* `AddChar.exists_setIntegral_eq_quadraticGaussIntegral`: the integral of `ψ ∘ Q` over a large
  compact subgroup is the stable Gauss integral.
* `AddChar.exists_weilIndex_eq`: `γ_ψ(Q) = |det B_Q|^{1/2} G_m` for all small enough `m`.
* `AddChar.exists_quadraticGaussIntegral_eq_weilIndex_mul`: `G_m = γ_ψ(Q) |det B_Q|^{-1/2}` for
  all small enough `m`.
* `AddChar.weilIndex_comp_linearEquiv`, `AddChar.weilIndex_comp_funCongrLeft`: invariance under
  linear automorphisms of `K^ι` and under reindexing the coordinates.
* `AddChar.weilIndex_eq_of_isometryEquiv`: isometric quadratic forms have the same Weil index.
* `AddChar.weilIndex_eq_zero_of_not_nondegenerate`: for degenerate `B_Q`, `γ_ψ(Q)` is the junk
  value `0`.
* `AddChar.weilIndex_of_isEmpty`: in dimension zero, `γ_ψ(Q) = 1`.
* `AddChar.weilIndex_proj_zero_one`: the hyperbolic plane `Q (x, y) = x y` has `γ_ψ(Q) = 1`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Measure Filter Topology ValuativeRel TauCeti Function Set LinearMap Matrix
open scoped ENNReal NNReal

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*}

variable [MeasurableSpace K] [BorelSpace K] (ψ : AddChar K Circle) [Fintype ι]
  (Q : QuadraticForm K (ι → K))

/-- The **quadratic Gauss integral** `∫_{(P ^ m)^ι} ψ (Q x) dx` of `Q` over the box of vectors whose
coordinates lie in `P ^ m = {a | valuation K a ≤ uniformizer K ^ m}`, for the product of the
self-dual measures of `ψ`. -/
noncomputable def quadraticGaussIntegral (m : ℤ) : ℂ :=
  ∫ x in Set.univ.pi fun _ : ι ↦ {a : K | valuation K a ≤ uniformizer K ^ m},
    (ψ (Q x) : ℂ) ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure

/-- Unfolding `AddChar.quadraticGaussIntegral`. -/
theorem quadraticGaussIntegral_def (m : ℤ) :
    ψ.quadraticGaussIntegral Q m =
      ∫ x in Set.univ.pi fun _ : ι ↦ {a : K | valuation K a ≤ uniformizer K ^ m},
        (ψ (Q x) : ℂ) ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure :=
  (rfl)

variable {ψ Q}

omit [MeasurableSpace K] [BorelSpace K] in
/-- For a continuous nontrivial `ψ` and a quadratic form with nondegenerate polar form `B_Q` of
Gram matrix `A`, the annihilator of the box `(P ^ j)^ι` for `ψ ∘ B_Q` lies in the image of the box
`(P ^ (-ν(ψ) - j))^ι` under `A⁻¹`. -/
theorem coe_characterAnnihilator_polarBilin_valuationBox_subset [DecidableEq ι]
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (j : ℤ) :
    ((valuationBox K ι j).characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K)) ⊆
      (fun y ↦ (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q))⁻¹ *ᵥ y) ''
        valuationBox K ι (-ψ.conductorExponent - j) := by
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  have hA : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  exact fun w hw ↦ ⟨A *ᵥ w, (coe_characterAnnihilator_valuationBox hψ h1 j).subset hw,
    by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA]⟩

omit [MeasurableSpace K] [BorelSpace K] [Fintype ι] in
/-- For a continuous nontrivial `ψ` and a quadratic form with nondegenerate polar form `B_Q`, the
annihilator of an open subgroup `L` of `K^ι` for `ψ ∘ B_Q` is compact. -/
theorem isCompact_characterAnnihilator_polarBilin [Finite ι] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) {L : AddSubgroup (ι → K)}
    (hL : IsOpen (L : Set (ι → K))) :
    IsCompact (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, -, hk⟩ := (hasBasis_nhds_zero_valuationBox K ι).mem_iff.mp
    (hL.mem_nhds L.zero_mem)
  refine ((isCompact_valuationBox _).image
    ((continuous_const (y := _)).matrix_mulVec continuous_id)).of_isClosed_subset
    (L.isClosed_characterAnnihilator fun u _ ↦
      hψ.comp (IsModuleTopology.continuous_of_linearMap (QuadraticMap.polarBilin Q u)))
    ((SetLike.coe_subset_coe.mpr
      (AddSubgroup.characterAnnihilator_anti (SetLike.coe_subset_coe.mp hk))).trans
      (coe_characterAnnihilator_polarBilin_valuationBox_subset hψ h1 hQ k))

omit [MeasurableSpace K] [BorelSpace K] [Fintype ι] in
/-- **Boxes adapted to a quadratic form.** For a continuous nontrivial `ψ` and a quadratic form with
nondegenerate polar form `B_Q`, there is a box `M = (P ^ k)^ι` on which `ψ ∘ Q` is trivial such
that every large enough box `L = (P ^ m)^ι` contains `M` and its annihilator for `ψ ∘ B_Q`, while
the annihilator of `L` lies in `M`. -/
theorem exists_valuationBox_characterAnnihilator_le [Finite ι] (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ k : ℤ, (∀ x ∈ valuationBox K ι k, ψ (Q x) = 1) ∧ ∃ m₀ ≤ k, ∀ m ≤ m₀,
      (valuationBox K ι k).characterAnnihilator ψ (QuadraticMap.polarBilin Q) ≤
          valuationBox K ι m ∧
        (valuationBox K ι m).characterAnnihilator ψ (QuadraticMap.polarBilin Q) ≤
          valuationBox K ι k := by
  classical
  have := Fintype.ofFinite ι
  -- `ψ ∘ Q` is trivial on a small box `M = (P ^ k)^ι`.
  obtain ⟨k, -, hk⟩ := (hasBasis_nhds_zero_valuationBox K ι).mem_iff.mp
    ((QuadraticMap.continuous Q).continuousAt.preimage_mem_nhds
      (by rw [QuadraticMap.map_zero]; exact setOf_eq_one_mem_nhds_zero hψ) :
      Q ⁻¹' {a | ψ a = 1} ∈ 𝓝 (0 : ι → K))
  -- The annihilator of `M` is compact, hence inside a box `(P ^ n)^ι`.
  obtain ⟨n, hn⟩ := (isCompact_characterAnnihilator_polarBilin hψ h1 hQ
    (isOpen_valuationBox k)).exists_subset_valuationBox
  -- The annihilator of `(P ^ j)^ι` lies in the image of `(P ^ (-ν(ψ) - j))^ι` under `A⁻¹`.
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  have hann := coe_characterAnnihilator_polarBilin_valuationBox_subset hψ h1 hQ
  have hA' : Continuous fun y : ι → K ↦ A⁻¹ *ᵥ y :=
    (continuous_const (y := A⁻¹)).matrix_mulVec continuous_id
  -- `A⁻¹` carries a small box `(P ^ n')^ι` into `M`.
  obtain ⟨n', -, hn'⟩ := (hasBasis_nhds_zero_valuationBox K ι).mem_iff.mp
    (hA'.continuousAt.preimage_mem_nhds
      (by simpa using (hasBasis_nhds_zero_valuationBox K ι).mem_of_mem (i := k) trivial) :
      (fun y ↦ A⁻¹ *ᵥ y) ⁻¹' (valuationBox K ι k : Set (ι → K)) ∈ 𝓝 (0 : ι → K))
  refine ⟨k, fun x hx ↦ hk hx, min k (min n (-ψ.conductorExponent - n')), min_le_left _ _,
    fun m hm ↦ ⟨fun w hw ↦ valuationBox_anti (by omega) (hn hw), fun w hw ↦ ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := hann m hw
  exact hn' (valuationBox_anti (by omega) hy)

/-- **Stabilization of the quadratic Gauss integrals over compact subgroups.** For a continuous
nontrivial `ψ` and a quadratic form with nondegenerate polar form, there is a box `(P ^ m₀)^ι` such
that `∫_L ψ (Q x) dx` is the Gauss integral over that box for every compact subgroup `L` containing
it. -/
theorem exists_setIntegral_eq_quadraticGaussIntegral (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ L : AddSubgroup (ι → K), valuationBox K ι m₀ ≤ L → IsCompact (L : Set (ι → K)) →
      ∫ x in (L : Set (ι → K)), (ψ (Q x) : ℂ) ∂Measure.pi (fun _ : ι ↦ ψ.selfDualMeasure) =
        ψ.quadraticGaussIntegral Q m₀ := by
  obtain ⟨k, hk, m₀, hm₀k, hbox⟩ := exists_valuationBox_characterAnnihilator_le hψ h1 hQ
  refine ⟨m₀, fun L hL hLc ↦ ?_⟩
  rw [quadraticGaussIntegral_def, ← coe_valuationBox]
  exact QuadraticMap.setIntegral_char_eq_of_le ψ Q _ (isOpen_valuationBox k).measurableSet
    (isOpen_valuationBox _).measurableSet hLc.isClosed.measurableSet (valuationBox_anti hm₀k) hL hk
    (hbox m₀ le_rfl).1 ((isOpen_valuationBox k).measure_ne_zero _ ⟨0, zero_mem _⟩)
    hLc.measure_ne_top (continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous Q))).measurable

/-- **Stabilization of the quadratic Gauss integrals.** For a continuous nontrivial `ψ` and a
quadratic form with nondegenerate polar form, `∫_{(P ^ m)^ι} ψ (Q x) dx` is the same for all small
enough `m`. -/
theorem exists_quadraticGaussIntegral_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, ψ.quadraticGaussIntegral Q m = ψ.quadraticGaussIntegral Q m₀ := by
  obtain ⟨m₀, hm₀⟩ := exists_setIntegral_eq_quadraticGaussIntegral hψ h1 hQ
  refine ⟨m₀, fun m hm ↦ ?_⟩
  rw [quadraticGaussIntegral_def, ← coe_valuationBox]
  exact hm₀ _ (valuationBox_anti hm) (isCompact_valuationBox m)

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

/-- Unfolding `AddChar.weilIndex`. -/
theorem weilIndex_def :
    ψ.weilIndex Q =
      (√(normalizedAbsoluteValue K (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det :
        ℝ) : ℂ) * limUnder atTop fun n : ℕ ↦ ψ.quadraticGaussIntegral Q (-n) :=
  (rfl)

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
  rw [weilIndex_def, hm₀ m hm]
  congr 1
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m₀.natAbs] with n hn
  exact (hm₀ _ (by omega)).symm

/-- The Gauss integral `∫_{(P ^ m)^ι} ψ (Q x) dx` is `γ_ψ(Q) |det B_Q|^{-1/2}` for every small
enough `m`. -/
theorem exists_quadraticGaussIntegral_eq_weilIndex_mul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, ψ.quadraticGaussIntegral Q m =
      ψ.weilIndex Q * ((√(normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ))⁻¹ := by
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hA := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ
  have hs : (√(normalizedAbsoluteValue K
      (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast (normalizedAbsoluteValue K).pos hA)).ne'
  rw [hm₀ m hm, mul_comm, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- If the polar form of `Q` is degenerate, the Weil index is the junk value `0`, because the
factor `|det B_Q|^{1/2}` vanishes. -/
theorem weilIndex_eq_zero_of_not_nondegenerate
    (hQ : ¬(QuadraticMap.polarBilin Q).Nondegenerate) : ψ.weilIndex Q = 0 := by
  have hdet := not_not.mp (mt LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr hQ)
  simp [weilIndex_def, hdet]

/-- In dimension zero the Weil index is `1`. -/
@[simp]
theorem weilIndex_of_isEmpty [IsEmpty ι] : ψ.weilIndex Q = 1 := by
  have hG : ∀ m, ψ.quadraticGaussIntegral Q m = 1 := fun m ↦ by
    have hx : ∀ x : ι → K, (ψ (Q x) : ℂ) = 1 := fun x ↦ by
      rw [Subsingleton.elim x 0, QuadraticMap.map_zero, AddChar.map_zero_eq_one, Circle.coe_one]
    simp only [quadraticGaussIntegral_def, hx, setIntegral_const, Measure.pi_of_empty (x := 0),
      dirac_apply_of_mem (mem_univ_pi.mpr isEmptyElim),
      ENNReal.toReal_one, one_smul, measureReal_def]
  simp only [weilIndex_def, hG, Matrix.det_isEmpty, map_one, NNRat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, one_mul]
  exact tendsto_const_nhds.limUnder_eq

/-- For `2m ≤ -ν(ψ)` the Gauss integral of the hyperbolic plane `(x, y) ↦ x y` over
`P ^ m × P ^ m` is `vol(P ^ m) vol(P ^ (-ν - m)) = 1`. -/
private theorem quadraticGaussIntegral_proj_zero_one (hψ : Continuous ψ) (h1 : ψ ≠ 1) {m : ℤ}
    (hm : 2 * m ≤ -ψ.conductorExponent) :
    ψ.quadraticGaussIntegral (QuadraticMap.proj (R := K) (A := K) (0 : Fin 2) 1) m = 1 := by
  set S : Set K := {a : K | valuation K a ≤ uniformizer K ^ m}
  set T : Set K := {a : K | valuation K a ≤ uniformizer K ^ (-ψ.conductorExponent - m)}
  have hTS : T ⊆ S := fun a ha ↦ by
    simp only [T, S, mem_ofPred_eq] at ha ⊢
    exact ha.trans (uniformizer_zpow_anti (by omega))
  have hTm : MeasurableSet T := by
    simpa [T, Valuation.coe_leAddSubgroup] using (isCompact_leAddSubgroup K
      (uniformizer K ^ (-ψ.conductorExponent - m))).isClosed.measurableSet
  have hpre : (Set.univ.pi fun _ : Fin 2 ↦ S) = MeasurableEquiv.finTwoArrow ⁻¹' (S ×ˢ S) := by
    ext x
    simp [Fin.forall_fin_two]
  have hSfin : ψ.selfDualMeasure S ≠ ∞ := by
    simpa [S] using (isCompact_leAddSubgroup K (uniformizer K ^ m)).measure_ne_top
  rw [quadraticGaussIntegral_def, hpre]
  have h2 := (measurePreserving_finTwoArrow ψ.selfDualMeasure).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding (fun p : K × K ↦ (ψ (p.1 * p.2) : ℂ)) (S ×ˢ S)
  simp only [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo_apply] at h2
  simp only [QuadraticMap.proj_apply, Fin.isValue]
  refine h2.trans ?_
  have hinner : ∀ x, ∫ y in S, (ψ (x * y) : ℂ) ∂ψ.selfDualMeasure =
      T.indicator (fun _ ↦ ((ψ.selfDualMeasure.real S : ℝ) : ℂ)) x := fun x ↦ by
    refine (setIntegral_apply_mul_eq_indicator hψ h1 m x).trans ?_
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
    refine LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr ?_
    rw [hdet]
    exact neg_ne_zero.mpr one_ne_zero
  have habs : normalizedAbsoluteValue K (-1) = 1 := by simp
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  set ν := ψ.conductorExponent
  have hm : 2 * min m₀ (-|ν|) ≤ -ν := by
    have := min_le_right m₀ (-|ν|)
    have := le_abs_self ν
    have := abs_nonneg ν
    omega
  rw [hm₀ _ (min_le_left _ _), hdet, habs, NNRat.cast_one, Real.sqrt_one, Complex.ofReal_one,
    one_mul, quadraticGaussIntegral_proj_zero_one hψ h1 hm]

/-! ### Invariance under linear changes of variables -/

omit [DecidableEq ι] in
/-- The quadratic Gauss integral of `Q ∘ g` over a box is `|det g|⁻¹` times the integral of
`ψ ∘ Q` over the image of the box under `g`. -/
private theorem quadraticGaussIntegral_comp_linearEquiv (g : (ι → K) ≃ₗ[K] (ι → K)) (m : ℤ) :
    ψ.quadraticGaussIntegral (Q.comp (g : (ι → K) →ₗ[K] (ι → K))) m =
      (((normalizedAbsoluteValue K (LinearMap.det (g : (ι → K) →ₗ[K] (ι → K))) : ℝ)⁻¹ : ℝ) :
        ℂ) * ∫ x in (valuationBox K ι m).map g.toAddMonoidHom, (ψ (Q x) : ℂ)
          ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure := by
  set S : Set (ι → K) := (valuationBox K ι m : Set (ι → K))
  have hS : MeasurableSet S := (isOpen_valuationBox m).measurableSet
  have hgS : MeasurableSet (g '' S) := ((isCompact_valuationBox m).image
    (IsModuleTopology.continuous_of_linearMap (R := K) g.toLinearMap)).isClosed.measurableSet
  have himg : ((valuationBox K ι m).map g.toAddMonoidHom : Set (ι → K)) = g '' S := by
    simp [S, AddSubgroup.coe_map]
  have hind : (S.indicator fun x ↦ (ψ (Q.comp (g : (ι → K) →ₗ[K] (ι → K)) x) : ℂ)) =
      fun x ↦ (g '' S).indicator (fun y ↦ (ψ (Q y) : ℂ)) (g x) := by
    ext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem g hx), QuadraticMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
    · rw [indicator_of_notMem hx, indicator_of_notMem (by rwa [g.injective.mem_set_image])]
  rw [quadraticGaussIntegral_def, ← coe_valuationBox, himg, ← integral_indicator hS,
    ← integral_indicator hgS, hind,
    Measure.integral_comp_linearEquiv_addHaar_of_isNonarchimedeanLocalField, Complex.real_smul]

/-- **Invariance of the Weil index under linear changes of variables.** For a continuous nontrivial
`ψ`, a quadratic form `Q` on `K^ι` and a linear automorphism `g` of `K^ι`, `γ_ψ(Q ∘ g) = γ_ψ(Q)`. -/
theorem weilIndex_comp_linearEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1) (g : (ι → K) ≃ₗ[K] (ι → K)) :
    ψ.weilIndex (Q.comp (g : (ι → K) →ₗ[K] (ι → K))) = ψ.weilIndex Q := by
  set g' : (ι → K) →ₗ[K] (ι → K) := g.toLinearMap
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)
  have hA' : LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (Q.comp g')) =
      (LinearMap.toMatrix' g')ᵀ * A * LinearMap.toMatrix' g' := by
    rw [QuadraticMap.polarBilin_comp]
    exact LinearMap.BilinForm.toMatrix'_comp _ _ _
  have hdet : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (Q.comp g'))).det =
      LinearMap.det g' ^ 2 * A.det := by
    rw [hA', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix']
    ring
  have hnd : ∀ Q₀ : QuadraticForm K (ι → K), (QuadraticMap.polarBilin Q₀).Nondegenerate ↔
      (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q₀)).det ≠ 0 := fun _ ↦ by
    rw [← Matrix.nondegenerate_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
  have hg0 : LinearMap.det g' ≠ 0 := (LinearEquiv.isUnit_det' g).ne_zero
  by_cases hQ : (QuadraticMap.polarBilin Q).Nondegenerate
  swap
  · -- Both Gram determinants vanish, so both Weil indices are `0`.
    rw [hnd, not_not] at hQ
    simp [weilIndex_def, hdet, A, hQ]
  have hQ' : (QuadraticMap.polarBilin (Q.comp g')).Nondegenerate := by
    rw [hnd, hdet]
    exact mul_ne_zero (pow_ne_zero 2 hg0) ((hnd Q).mp hQ)
  obtain ⟨m₀, hm₀⟩ := exists_setIntegral_eq_quadraticGaussIntegral hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₂, hm₂⟩ := exists_weilIndex_eq hψ h1 hQ'
  -- The image of a small enough box under `g` contains `(P ^ m₀)^ι`.
  obtain ⟨n, hn⟩ := IsCompact.exists_subset_valuationBox <|
    (isCompact_valuationBox (K := K) (ι := ι) m₀).image
      (IsModuleTopology.continuous_of_linearMap (R := K) g.symm.toLinearMap)
  set m := min m₂ n
  have hbox : valuationBox K ι m₀ ≤ (valuationBox K ι m).map g.toAddMonoidHom := fun x hx ↦
    ⟨g.symm x, valuationBox_anti (min_le_right _ _) (hn ⟨x, hx, rfl⟩), by simp⟩
  have hcpt : IsCompact (((valuationBox K ι m).map g.toAddMonoidHom : AddSubgroup (ι → K)) :
      Set (ι → K)) := by
    rw [AddSubgroup.coe_map]
    exact (isCompact_valuationBox m).image
      (IsModuleTopology.continuous_of_linearMap (R := K) g.toLinearMap)
  rw [hm₂ m (min_le_left _ _), quadraticGaussIntegral_comp_linearEquiv, hm₀ _ hbox hcpt,
    hm₁ _ (min_le_right m₀ m₁), quadraticGaussIntegral_def ψ Q (min m₀ m₁), ← coe_valuationBox,
    hm₀ _ (valuationBox_anti (min_le_left _ _)) (isCompact_valuationBox _), hdet, map_mul, map_pow]
  have ha : (normalizedAbsoluteValue K (LinearMap.det g') : ℂ) ≠ 0 := by
    exact_mod_cast (normalizedAbsoluteValue K).pos hg0 |>.ne'
  simp only [g', A] at ha ⊢
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  push_cast
  field_simp

omit [DecidableEq ι] in
/-- Reindexing the coordinates does not change the quadratic Gauss integrals. -/
private theorem quadraticGaussIntegral_comp_funCongrLeft {ι' : Type*} [Fintype ι'] (σ : ι ≃ ι')
    (Q : QuadraticForm K (ι' → K)) (m : ℤ) :
    ψ.quadraticGaussIntegral
        (Q.comp (LinearEquiv.funCongrLeft K K σ.symm : (ι → K) →ₗ[K] ι' → K)) m =
      ψ.quadraticGaussIntegral Q m := by
  set e : (ι → K) ≃ᵐ (ι' → K) := MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl K)
  have he : MeasurePreserving e (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure)
      (Measure.pi fun _ : ι' ↦ ψ.selfDualMeasure) :=
    measurePreserving_arrowCongr' _ _ σ _ fun _ ↦ MeasurePreserving.id _
  have he' : ∀ x : ι → K, e x = x ∘ σ.symm := fun x ↦ by
    ext i
    simp [e, MeasurableEquiv.arrowCongr', ← MeasurableEquiv.coe_toEquiv]
  have hr : ∀ x : ι → K, LinearEquiv.funCongrLeft K K σ.symm x = e x := fun x ↦ by
    ext i
    simp [he']
  have hpre : e ⁻¹' (Set.univ.pi fun _ : ι' ↦ {a : K | valuation K a ≤ uniformizer K ^ m}) =
      Set.univ.pi fun _ : ι ↦ {a : K | valuation K a ≤ uniformizer K ^ m} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, he', Function.comp_apply, Set.mem_ofPred_eq]
    exact (σ.forall_congr_left (p := fun i ↦ valuation K (x i) ≤ uniformizer K ^ m)).symm
  rw [quadraticGaussIntegral_def, quadraticGaussIntegral_def, ← hpre,
    ← he.setIntegral_preimage_emb e.measurableEmbedding]
  simp only [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, hr]

/-- **Invariance of the Weil index under reindexing.** Precomposing a quadratic form on `K^ι'` with
the coordinate permutation `K^ι ≃ K^ι'` induced by `σ : ι ≃ ι'` does not change its Weil index. -/
theorem weilIndex_comp_funCongrLeft {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (σ : ι ≃ ι')
    (Q : QuadraticForm K (ι' → K)) :
    ψ.weilIndex (Q.comp (LinearEquiv.funCongrLeft K K σ.symm : (ι → K) →ₗ[K] ι' → K)) =
      ψ.weilIndex Q := by
  have hA : LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin
      (Q.comp (LinearEquiv.funCongrLeft K K σ.symm : (ι → K) →ₗ[K] ι' → K))) =
      (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).submatrix σ σ := by
    have hs : ∀ i, (LinearEquiv.funCongrLeft K K σ.symm (Pi.single i 1 : ι → K)) =
        (Pi.single (σ i) 1 : ι' → K) := fun i ↦ by
      ext j
      simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.single_apply,
        Equiv.symm_apply_eq]
    ext i j
    simp only [LinearMap.BilinForm.toMatrix'_apply, QuadraticMap.polarBilin_comp,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, hs, Matrix.submatrix_apply]
  simp only [weilIndex_def, hA, Matrix.det_submatrix_equiv_self,
    quadraticGaussIntegral_comp_funCongrLeft]

/-- **Isometric quadratic forms have equal Weil index.** For a continuous nontrivial `ψ` and an
isometry `Q ≃ Q'` between quadratic forms on `K^ι` and `K^ι'`, `γ_ψ(Q) = γ_ψ(Q')`. -/
theorem weilIndex_eq_of_isometryEquiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) {Q' : QuadraticForm K (ι' → K)} (e : Q.IsometryEquiv Q') :
    ψ.weilIndex Q = ψ.weilIndex Q' := by
  have hcard : Fintype.card ι = Fintype.card ι' := by
    simpa only [Module.finrank_fintype_fun_eq_card] using e.toLinearEquiv.finrank_eq
  set σ : ι ≃ ι' := Fintype.equivOfCardEq hcard
  set r : (ι → K) ≃ₗ[K] (ι' → K) := LinearEquiv.funCongrLeft K K σ.symm
  have hQr : Q'.comp (r : (ι → K) →ₗ[K] ι' → K) =
      Q.comp ((r.trans e.symm.toLinearEquiv : (ι → K) ≃ₗ[K] (ι → K)) :
        (ι → K) →ₗ[K] ι → K) := by
    ext x
    simp only [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
    exact (e.symm.map_app (r x)).symm
  rw [← weilIndex_comp_funCongrLeft σ Q', ← weilIndex_comp_linearEquiv hψ h1
    (r.trans e.symm.toLinearEquiv), ← hQr]

end AddChar
