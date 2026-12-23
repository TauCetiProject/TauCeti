/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrbitalIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Charpoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.MeasureTheory.Group.OrbitCutoff.Selberg
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# The Selberg principle on adelic unitary groups

Let `V` be a framed hermitian space of signs `s` and dimension `n` over a CM field `E`, `e` a cusp
kernel of order `B > 4 n³ + 4 n²` on `G_∞(s)`, and `φ` a bounded measurable function with compact
support on the finite adelic unitary group `G_f`. If a rational point `γ` has irreducible
characteristic polynomial with a complex root off the unit circle at some infinite place, then the
orbital integral of `e ⊗ φ` at `γ` vanishes
(`TauCeti.FramedHermitianSpace.orbitalIntegral_eq_zero_of_norm_ne_one`). So an irreducible
polynomial `R` with such a root does not contribute to the geometric side of the trace formula
(`TauCeti.FramedHermitianSpace.integral_partialKernel_charpolyPreimage_eq_zero_of_norm_ne_one`).

The orbital integrals vanish by the Selberg principle for idempotents
(`TauCeti.integral_comp_conj_mul_cutoffMeasure_eq_zero`). The height is `log ‖v y_w‖`, for a left
eigenvector `v` of `γ` at the infinite place `w`. Left translation by `γ` shifts it by the logarithm
of the absolute value of the eigenvalue, and rational points that commute with `γ` shift it by
constants, because the eigenvalue is simple.

## References

* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), for the
  vanishing of orbital integrals of cusp forms at elements that are not elliptic.

## Attribution

Adapted from `New.Space.orbitalIntegral_eq_zero` and
`New.Space.geometricSide_singleton_eq_zero_of_norm_ne_one` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean`, and from
`New.Space.row_mul_eq_smul_of_commute` and `New.Space.abs_log_norm_mul_sub_le` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open MeasureTheory Matrix NumberField Subgroup Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

namespace infiniteAdelicUnitaryGroup

/-- The height `log ‖v y_w‖` of `y ∈ G_∞(s)`, for a row vector `v` and an infinite place `w`. -/
private def rowHeight (v : ι → ℂ) (w : InfinitePlace E) (y : infiniteAdelicUnitaryGroup E s) : ℝ :=
  Real.log ‖replicateRow Unit v * ((proj s w y : GL ι ℂ) : Matrix ι ι ℂ)‖

private theorem norm_replicateRow_mul_proj_pos {v : ι → ℂ} (hv : v ≠ 0) (w : InfinitePlace E)
    (y : infiniteAdelicUnitaryGroup E s) :
    0 < ‖replicateRow Unit v * ((proj s w y : GL ι ℂ) : Matrix ι ι ℂ)‖ := by
  rw [norm_pos_iff, ← replicateRow_vecMul, Ne, replicateRow_eq_zero]
  intro h
  refine hv (Matrix.vecMul_injective_of_isUnit (proj s w y : GL ι ℂ).isUnit ?_)
  simpa using h

private theorem measurable_rowHeight [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)] (v : ι → ℂ) (w : InfinitePlace E) :
    Measurable (rowHeight (s := s) v w) := by
  have h : Continuous fun y : infiniteAdelicUnitaryGroup E s ↦
      ((proj s w y : GL ι ℂ) : Matrix ι ι ℂ) :=
    Units.continuous_val.comp (continuous_subtypeVal.comp (continuous_proj w))
  exact Real.measurable_log.comp (continuous_const.matrix_mul h).norm.measurable

/-- If `v` is a left eigenvector of `t_w` with eigenvalue `a`, then `a ≠ 0` and left translation by
`t` shifts the height by `log |a|`. -/
private theorem rowHeight_mul_of_vecMul_eq {v : ι → ℂ} (hv : v ≠ 0) {w : InfinitePlace E}
    {t : infiniteAdelicUnitaryGroup E s} {a : ℂ}
    (ht : v ᵥ* ((proj s w t : GL ι ℂ) : Matrix ι ι ℂ) = a • v) :
    a ≠ 0 ∧ ∀ y, rowHeight v w (t * y) = Real.log ‖a‖ + rowHeight v w y := by
  have ha : a ≠ 0 := by
    rintro rfl
    have := norm_replicateRow_mul_proj_pos hv w t
    rw [← replicateRow_vecMul, ht, zero_smul, norm_pos_iff, Ne, replicateRow_eq_zero] at this
    exact this rfl
  refine ⟨ha, fun y ↦ ?_⟩
  have h_mul : replicateRow Unit v * ((proj s w (t * y) : GL ι ℂ) : Matrix ι ι ℂ) =
      a • (replicateRow Unit v * ((proj s w y : GL ι ℂ) : Matrix ι ι ℂ)) := by
    rw [map_mul, Subgroup.coe_mul, Units.val_mul, ← Matrix.mul_assoc, ← replicateRow_vecMul, ht,
      replicateRow_smul, Matrix.smul_mul]
  rw [rowHeight, h_mul, norm_smul, Real.log_mul (norm_ne_zero_iff.2 ha)
    (norm_replicateRow_mul_proj_pos hv w y).ne', rowHeight]

/-- The height of a nonzero row vector moves by at most the size `‖z‖` under right translation by
`z`. -/
private theorem abs_rowHeight_mul_sub_le {v : ι → ℂ} (hv : v ≠ 0) (w : InfinitePlace E)
    (y z : infiniteAdelicUnitaryGroup E s) :
    |rowHeight v w (y * z) - rowHeight v w y| ≤ size z := by
  classical
  have : Nonempty ι := (Function.ne_iff.1 hv).nonempty
  -- one bound for right translation by any `z`; the other is this bound for `z⁻¹`
  have h_le (x z : infiniteAdelicUnitaryGroup E s) :
      rowHeight v w (x * z) ≤ rowHeight v w x + size z := by
    have hz : ‖((proj s w z : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ size z := by
      rw [size_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      exact le_mul_of_one_le_right (norm_nonneg _)
        (Finset.one_le_prod₀ fun u _ ↦ one_le_norm_proj u z)
    have hz0 : 0 < ‖((proj s w z : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
      one_pos.trans_le (one_le_norm_proj w z)
    calc rowHeight v w (x * z)
        ≤ Real.log (‖replicateRow Unit v * ((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖ *
            ‖((proj s w z : GL ι ℂ) : Matrix ι ι ℂ)‖) := by
          refine Real.log_le_log (norm_replicateRow_mul_proj_pos hv w _) ?_
          rw [map_mul, Subgroup.coe_mul, Units.val_mul, ← Matrix.mul_assoc]
          exact Matrix.l2_opNorm_mul _ _
      _ = rowHeight v w x + Real.log ‖((proj s w z : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
          Real.log_mul (norm_replicateRow_mul_proj_pos hv w x).ne' hz0.ne'
      _ ≤ rowHeight v w x + size z := by
          gcongr
          exact (Real.log_le_self hz0.le).trans hz
  have h₁ := h_le y z
  have h₂ := h_le (y * z) z⁻¹
  rw [mul_inv_cancel_right, size_inv] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end infiniteAdelicUnitaryGroup

namespace FramedHermitianSpace

open infiniteAdelicUnitaryGroup

variable (V : FramedHermitianSpace E s)

private theorem discreteTopology_map_rationalEmbedding (Z : Subgroup (unitaryGroupOf V.gram)) :
    DiscreteTopology (Z.map V.rationalEmbedding) := by
  have h : (Z.map V.rationalEmbedding : Set (adelicUnitaryGroup E s)) ⊆ V.rationalPoints := by
    rw [rationalPoints_def]
    exact Subgroup.map_le_range _ _
  have : DiscreteTopology (V.rationalPoints : Set (adelicUnitaryGroup E s)) :=
    inferInstanceAs (DiscreteTopology V.rationalPoints)
  exact DiscreteTopology.of_subset this h

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  (μ : Measure (adelicUnitaryGroup E s)) [μ.IsHaarMeasure]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (finiteAdelicUnitaryGroup E ι)] [BorelSpace (finiteAdelicUnitaryGroup E ι)]
  {μs : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite μs] [μs.IsMulLeftInvariant]
  [μs.IsInvInvariant]

omit [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (finiteAdelicUnitaryGroup E ι)] [BorelSpace (finiteAdelicUnitaryGroup E ι)] in
/-- If the characteristic polynomial of `γ` is irreducible with a root `r` at `w`, then some height
on `G_∞(s)` is shifted by `log |r|` under left translation by `γ` and by constants under the
rational points that commute with `γ`, and moves by at most the size `‖z‖` under right translation
by `z`. -/
private theorem exists_height {γ : unitaryGroupOf V.gram}
    (hγ : Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly) {w : InfinitePlace E} {r : ℂ}
    (hr : (((γ : GL ι E) : Matrix ι ι E).charpoly.map w.embedding).IsRoot r) :
    r ≠ 0 ∧ ∃ H : infiniteAdelicUnitaryGroup E s → ℝ, Measurable H ∧
      (∀ y z, |H (y * z) - H y| ≤ size z) ∧
      (∀ t ∈ centralizer {γ}, ∃ a, ∀ y, H (V.infiniteRationalEmbedding t * y) = a + H y) ∧
      ∀ y, H (V.infiniteRationalEmbedding γ * y) = Real.log ‖r‖ + H y := by
  obtain ⟨v, hv, hvγ, hv_comm⟩ := Matrix.exists_vecMul_eq_smul_of_separable_charpoly
    (A := ((proj s w (V.infiniteRationalEmbedding γ) : GL ι ℂ) : Matrix ι ι ℂ)) (r := r)
    (by rw [V.charpoly_proj_infiniteRationalEmbedding]; exact hγ.separable.map)
    (by rwa [V.charpoly_proj_infiniteRationalEmbedding])
  obtain ⟨hr0, hHγ⟩ := rowHeight_mul_of_vecMul_eq hv hvγ
  refine ⟨hr0, rowHeight v w, measurable_rowHeight v w, abs_rowHeight_mul_sub_le hv w,
    fun t ht ↦ ?_, hHγ⟩
  obtain ⟨a, ha⟩ := hv_comm ((proj s w (V.infiniteRationalEmbedding t) : GL ι ℂ) : Matrix ι ι ℂ)
    (Commute.map (mem_centralizer_singleton_iff.1 ht) ((Units.coeHom (Matrix ι ι ℂ)).comp
      ((Subgroup.subtype _).comp ((proj s w).comp V.infiniteRationalEmbedding))))
  exact ⟨Real.log ‖a‖, (rowHeight_mul_of_vecMul_eq hv ha).2⟩

/-- The orbit of a rational point with irreducible characteristic polynomial is large enough for
`|φ| ‖·‖ ^ (-B)` to be integrable over it. -/
private theorem integrable_norm_mul_inv_size_pow [Nonempty ι] {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {γ : unitaryGroupOf V.gram}
    (hγ : Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly) :
    Integrable (fun x ↦
      ‖φ (adelicUnitaryGroup.finitePart E s (x⁻¹ * V.rationalEmbedding γ * x))‖ *
        (size (adelicUnitaryGroup.infinitePart E s (x⁻¹ * V.rationalEmbedding γ * x)) ^ B)⁻¹)
      (((centralizer {γ}).map V.rationalEmbedding).cutoffMeasure μ) := by
  have h := (V.integral_partialKernel_conjugatesOf_eq_orbitalIntegral μ (fun _ ↦ hB)
    (k := fun z ↦ (((size z ^ B)⁻¹ : ℝ) : ℂ))
    (by have := continuous_size (E := E) (s := s); fun_prop)
    ⟨1, fun z ↦ by
      have := pow_pos (one_pos.trans_le (one_le_size z)) B
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 this).le, inv_mul_cancel₀ this.ne']⟩
    hφ_meas hφc hφb hγ).1.norm
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [kernelTerm_def, Pi.one_apply, one_mul, norm_mul, Complex.norm_real, norm_inv,
    norm_pow, Real.norm_eq_abs, abs_of_nonneg (size_nonneg _)]
  exact mul_comm _ _

/-- **The Selberg principle for cusp kernels.** Let `e` be a cusp kernel of order
`B > 4 n³ + 4 n²`, and `φ` bounded and measurable with compact support. If the characteristic
polynomial of the rational point `γ` is irreducible and has a complex root `r` with `|r| ≠ 1` under
the embedding of an infinite place `w`, then the orbital integral of `e ⊗ φ` at `γ` vanishes. -/
theorem orbitalIntegral_eq_zero_of_norm_ne_one {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μs B e)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {γ : unitaryGroupOf V.gram}
    (hγ : Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly) {w : InfinitePlace E} {r : ℂ}
    (hr : (((γ : GL ι E) : Matrix ι ι E).charpoly.map w.embedding).IsRoot r) (hr1 : ‖r‖ ≠ 1) :
    V.orbitalIntegral μ e φ γ = 0 := by
  have : Nonempty ι := not_isEmpty_iff.1 fun _ ↦ hγ.not_isUnit <| by
    rw [Matrix.charpoly, Matrix.det_isEmpty]
    exact isUnit_one
  obtain ⟨hr0, H, hH_meas, hH, hHZ, hHγ⟩ := V.exists_height hγ hr
  have : DiscreteTopology ((centralizer {γ}).map V.rationalEmbedding) :=
    V.discreteTopology_map_rationalEmbedding _
  have : HasOrbitCutoff (Measure.count : Measure ((centralizer {γ}).map V.rationalEmbedding))
      (adelicUnitaryGroup E s) :=
    have := ((centralizer {γ}).map V.rationalEmbedding).isClosed_of_discreteTopology
    Subgroup.hasOrbitCutoff_of_isClosed _
  -- a group with a lattice is unimodular
  have : μ.IsMulRightInvariant :=
    Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure V.rationalPoints
  obtain ⟨C, hC⟩ := he.exists_mul_size_pow_le
  have h_comm (t : unitaryGroupOf V.gram) (ht : t ∈ centralizer {γ}) :
      Commute (V.rationalEmbedding t) (V.rationalEmbedding γ) :=
    Commute.map (mem_centralizer_singleton_iff.1 ht) V.rationalEmbedding
  rw [V.orbitalIntegral_eq_integral_kernelTerm μ he.continuous.measurable hφ_meas]
  simp only [kernelTerm_def, Pi.one_apply, one_mul]
  refine integral_comp_conj_mul_cutoffMeasure_eq_zero (μ := μs) (N := size) (B := B)
    (H := H) (ℓ := Real.log ‖r‖)
    (j := adelicUnitaryGroup.ofInfinite E s) (ρ := adelicUnitaryGroup.infinitePart E s)
    (ψ := fun x ↦ φ (adelicUnitaryGroup.finitePart E s (x⁻¹ * V.rationalEmbedding γ * x)))
    (γ := V.rationalEmbedding γ)
    ?_ ?_ ?_ he.continuous.measurable he.integral_mul_inv_mul one_le_size size_mul_le hC
    he.integrable_mul_size_pow ?_ ?_ ?_ ?_
    (V.integrable_norm_mul_inv_size_pow μ (hB Fintype.card_ne_zero) hφ_meas hφc hφb hγ)
    hH_meas hH ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro y
    simp
  · rintro _ ⟨t, ht, rfl⟩
    exact h_comm t ht
  · fun_prop
  · intro x y
    simp [mul_assoc]
  · rintro _ ⟨t, ht, rfl⟩ x
    have h : (V.rationalEmbedding t * x)⁻¹ * V.rationalEmbedding γ * (V.rationalEmbedding t * x) =
        x⁻¹ * V.rationalEmbedding γ * x := by
      rw [_root_.mul_inv_rev, mul_assoc _ (V.rationalEmbedding γ),
        ← mul_assoc (V.rationalEmbedding γ), ← (h_comm t ht).eq]
      simp [mul_assoc]
    rw [h]
  · rintro _ ⟨t, ht, rfl⟩
    simpa using hHZ t ht
  · exact Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.2 hr0) hr1
  · intro y
    simpa using hHγ y

/-- Let `e` be a cusp kernel of order `B > 4 n³ + 4 n²` (any order if `n = 0`), `φ` bounded and
measurable with compact support, and `R` an irreducible polynomial with a complex root `r` with
`|r| ≠ 1` at some infinite place. The integral over `Γ_V \ G(s)` of the sum of `(e ⊗ φ)(x⁻¹ γ x)`
over the rational points `γ` with characteristic polynomial `R` vanishes. -/
theorem integral_partialKernel_charpolyPreimage_eq_zero_of_norm_ne_one {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μs B e)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {R : Polynomial E} (hR : Irreducible R)
    {w : InfinitePlace E} {r : ℂ} (hr : (R.map w.embedding).IsRoot r) (hr1 : ‖r‖ ≠ 1) :
    ∫ x, V.partialKernel e φ (V.charpolyPreimage {R}) x x
      ∂V.rationalPoints.cutoffMeasure μ = 0 := by
  have h_conj (γ δ : unitaryGroupOf V.gram) (h : IsConj γ δ) :
      ((δ : GL ι E) : Matrix ι ι E).charpoly = ((γ : GL ι E) : Matrix ι ι E).charpoly := by
    obtain ⟨ν, rfl⟩ := isConj_iff.1 h
    simp
  -- the points with characteristic polynomial `R` form a union of conjugacy classes
  have h_union : ConjClasses.mk ⁻¹' (ConjClasses.mk '' V.charpolyPreimage {R}) =
      V.charpolyPreimage {R} := by
    refine (Set.subset_preimage_image _ _).antisymm' ?_
    rintro δ ⟨γ, hγ, h⟩
    exact V.mem_charpolyPreimage_iff.2 <|
      (h_conj γ δ (ConjClasses.mk_eq_mk_iff_isConj.1 h)).trans (V.mem_charpolyPreimage_iff.1 hγ)
  have h_poly (δ : unitaryGroupOf V.gram)
      (hδ : ConjClasses.mk δ ∈ ConjClasses.mk '' V.charpolyPreimage {R}) :
      ((δ : GL ι E) : Matrix ι ι E).charpoly = R := by
    rw [← Set.mem_preimage, h_union] at hδ
    exact V.mem_charpolyPreimage_iff.1 hδ
  have h := V.hasSum_orbitalIntegral μ hB he.continuous.measurable he.exists_mul_size_pow_le hφ_meas
    hφc hφb (C := ConjClasses.mk '' V.charpolyPreimage {R}) fun δ hδ ↦ by rwa [h_poly δ hδ]
  rw [h_union] at h
  refine h.unique (hasSum_zero.congr_fun fun c ↦ ?_)
  have h_out := h_poly (Quotient.out c.val) ((ConjClasses.mk_out c.val).symm ▸ c.property)
  exact V.orbitalIntegral_eq_zero_of_norm_ne_one μ hB he hφ_meas hφc hφb (by rwa [h_out])
    (w := w) (r := r) (by rwa [h_out]) hr1

end FramedHermitianSpace

end TauCeti
