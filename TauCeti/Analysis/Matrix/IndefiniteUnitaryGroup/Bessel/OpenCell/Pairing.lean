/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OpenCell.Bound
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One pairing on the open cell

Let `X` be a finite family of Bessel systems, `W` the tensor product of their full functions and
`W♭` that of their cuts (`TauCeti.BesselSystem.piKernel`, `TauCeti.BesselSystem.pairKernel`). Let
`φ` be measurable, of modulus at most `1`, invariant under the frame fixers, and such that `φ`
times the cut pairing kernel `W♭(y) ⊗ W♭(γ⁻¹ y)^*` vanishes outside the frame boxes. The open cell
bounds multiply over the family (`TauCeti.IsL2Contraction.pi`), and one shift does no worse than
the mean. Hence the integral of `φ` times the cut pairing kernel is bounded by the root of the
product of the local bounds `TauCeti.besselPairingBoundSq`, plus the integral of `‖φ‖` times the
difference of the full and cut kernels.

## Main results

* `TauCeti.BesselSystem.enorm_integral_pairKernel_cut_le`: SM 3.13.

## References

* Adapted from `New.BesselSystem.piKernel`, `New.BesselSystem.pairKernel`,
  `New.BesselSystem.adjointIsometry` and `New.BesselSystem.enorm_integral_pairKernel_cut_le`
  in `src/New/Spanning/Bessel/OpenCellPairing.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC). There the measure on the product is `volume`; here it is
  `Measure.pi fun _ ↦ μ` for the Haar measure `μ` of the Bessel systems.
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory TauCeti.Matrix ComplexConjugate ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T₁" => middleGram (κ := κ) (1 : ℂ)
local notation "G" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- The frame Gram matrix of `γ⁻¹` is the conjugate transpose of that of `γ`. -/
private theorem frameGram_inv (γ : G) : frameGram T₁ mat(γ⁻¹) = (frameGram T₁ mat(γ))ᴴ := by
  have hJ := splitGram_middleGram_one_mul_self (R := ℂ) (ϱ := ϱ) (κ := κ)
  have hJh := conjTranspose_splitGram_middleGram_one (R := ℂ) (ϱ := ϱ) (κ := κ)
  have hinv : mat(γ⁻¹) = splitGram ϱ T₁ * mat(γ)ᴴ * splitGram ϱ T₁ := by
    -- The inverse in the unitary group is its inverse in `GL`, by definition of the coercion.
    rw [show mat(γ⁻¹) = ((γ.val⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) from rfl,
      val_inv_of_mem_unitaryGroupOf (isUnit_splitGram ϱ (isUnit_middleGram isUnit_one)) γ.prop,
      inv_eq_left_inv hJ]
    rfl
  rw [← frameColumns_gram, ← frameColumns_gram, hinv]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hJh, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (splitGram ϱ T₁) (splitGram ϱ T₁), hJ, Matrix.one_mul]

/-- Inversion preserves the discriminant of the frame Gram matrix. -/
private theorem gramDisc_frameGram_inv (γ : G) :
    gramDisc 1 (frameGram T₁ mat(γ⁻¹)) = gramDisc 1 (frameGram T₁ mat(γ)) := by
  rw [frameGram_inv, gramDisc_conjTranspose]

/-- Membership in the frame box is invariant under left translation by the frame fixer. -/
private theorem mul_mem_besselFrameBox_iff {ρ : ℝ} {t : G} (ht : t ∈ frameFixingSubgroup ϱ T₁)
    (z : G) :
    t * z ∈ besselFrameBox ϱ κ ρ ↔ z ∈ besselFrameBox ϱ κ ρ := by
  simp only [mem_besselFrameBox]
  have h := col_inv_inv_mul_of_mem_frameFixingSubgroup (Subgroup.inv_mem _ ht) z
  simp only [inv_inv] at h
  simp only [h]

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]

namespace BesselSystem

variable {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  {b : ℝ} {f : ℕ} {ι : Type} [Fintype ι]

/-- The matrix of `W(γ z) ⊗ W(z)^*`, with its Hilbert–Schmidt norm, where `W` is the tensor product
over `ι` of the full functions of the Bessel systems `X v` (`full = true`) or of their cuts
(`full = false`). -/
noncomputable def piKernel (X : ι → BesselSystem ϱ 1 μ μq b f) (full : Bool) (γ z : ι → G) :
    EuclideanSpace ℂ (((v : ι) → (X v).Index) × ((v : ι) → (X v).Index)) :=
  WithLp.toLp 2 fun i ↦ ∏ v : ι, (cond full (X v).full (X v).cut) (γ v * z v) (i.1 v) *
    conj ((cond full (X v).full (X v).cut) (z v) (i.2 v))

variable (X : ι → BesselSystem ϱ 1 μ μq b f)

/-- The kernel `piKernel X full γ` is continuous. -/
theorem continuous_piKernel (full : Bool) (γ : ι → G) : Continuous (piKernel X full γ) := by
  unfold piKernel
  fun_prop

/-- Where the cut kernel does not vanish, every `γ v z v` has right coset length at most
`b ^ (6 (ϱ + 1) + 2)`. -/
theorem rightCosetLength_le_of_piKernel_ne_zero {γ z : ι → G} (h : piKernel X false γ z ≠ 0)
    (v : ι) :
    (besselS ϱ T₁).rightCosetLength (γ v * z v) ≤ b ^ (6 * (ϱ + 1) + 2) := by
  by_contra hlt
  have hz := (X v).isCutPair.apply_cut_eq_zero (γ v * z v) (not_le.1 hlt)
  refine h (PiLp.ext fun i ↦ Finset.prod_eq_zero (Finset.mem_univ v) ?_)
  simp [hz]

variable [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] [DecidableEq ι]

/-- The squared norm of a vector of `ℂ^I` is the sum of the squared norms of its coordinates. -/
private theorem enorm_sq_eq_sum {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I) :
    ‖u‖ₑ ^ 2 = ∑ i, ‖u i‖ₑ ^ 2 := by
  simp [eNorm_eq_nnNorm, u.nnNorm_eq, ← ENNReal.coe_pow]

/-- For a measurable `φ` of modulus at most `1`, `φ(t z) piKernel(t z)` is integrable on compact
sets. -/
theorem integrableOn_smul_piKernel [μ.IsHaarMeasure] (full : Bool) (γ t : ι → G)
    {φ : (ι → G) → ℂ} (hφ_meas : Measurable φ) (hφ_le : ∀ z, ‖φ z‖ ≤ 1)
    {A : Set (ι → G)} (hA : IsCompact A) :
    IntegrableOn (fun z ↦ φ (t * z) • piKernel X full γ (t * z)) A (Measure.pi fun _ ↦ μ) := by
  have h_cont : Continuous fun z : ι → G ↦ piKernel X full γ (t * z) :=
    (continuous_piKernel X full γ).comp (continuous_const_mul t)
  exact (h_cont.continuousOn.integrableOn_compact hA).bdd_smul 1
    (hφ_meas.comp (measurable_const_mul t)).aestronglyMeasurable (.of_forall fun z ↦ hφ_le (t * z))

/-- The squared Hilbert–Schmidt norm of the coordinatewise integrals of `φ` times the
`s`-translated full kernel against `Measure.pi fun v ↦ μ.restrict (A v)`. -/
private noncomputable def piKernelCoordNormSq (γ : ι → G) (A : ι → Set G)
    (φ : (ι → G) → ℂ) (s : ι → G) : ℝ≥0∞ :=
  ∑ i : (v : ι) → (X v).Index × (X v).Index, ‖∫ z : ι → G, φ z * ∏ v : ι,
    (X v).full (γ v * s v * z v) (i v).1 * conj ((X v).full (s v * z v) (i v).2)
      ∂Measure.pi fun v ↦ μ.restrict (A v)‖ₑ ^ 2

private theorem enorm_integral_smul_piKernel_sq_eq [μ.IsHaarMeasure] {γ : ι → G}
    {A : ι → Set G} (h_compact : IsCompact (Set.univ.pi A)) {s : ι → G}
    (hs : ∀ v, s v ∈ frameFixingSubgroup ϱ T₁) {φ : (ι → G) → ℂ} (hφ_meas : Measurable φ)
    (hφ_le : ∀ z, ‖φ z‖ ≤ 1)
    (hφ_inv : ∀ s z : ι → G, (∀ v, s v ∈ frameFixingSubgroup ϱ T₁) → φ (s * z) = φ z) :
    ‖∫ z in Set.univ.pi A, φ (s * z) • piKernel X true γ (s * z) ∂Measure.pi fun _ ↦ μ‖ₑ ^ 2 =
      piKernelCoordNormSq X γ A φ s := by
  rw [enorm_sq_eq_sum, ← (Equiv.arrowProdEquivProdArrow ..).sum_comp]
  simp only [eval_integral_piLp
    (integrable_piLp_iff.1 (integrableOn_smul_piKernel X true γ s hφ_meas hφ_le h_compact))]
  simp [piKernelCoordNormSq, ← Measure.restrict_pi_pi, piKernel, mul_assoc, hφ_inv s _ hs]

/-- If each `X v` has an open cell bound, some shift `s` in the frame fixers does as well as the
mean: `A v` contains the points of the boxes with short translates by `γ v s v`, and the squared
Hilbert–Schmidt norm of the pairing is at most `∫ ‖φ‖² d(∏ ν v)`. -/
private theorem exists_fixer_shift_sum_enorm_sq_le [μ.IsHaarMeasure] {T : Type*}
    [MeasurableSpace T] {γ : ι → G} {ρ : ι → ℝ} {A : ι → Set G}
    {ν : ι → Measure G} {m : ι → Measure T} {t : ι → T → G}
    (h_cell : ∀ v, (X v).IsOpenCellBound (γ v) (ρ v) (A v) (ν v) (m v) (t v))
    {φ : (ι → G) → ℂ} (hφ_meas : Measurable φ) (hφ_le : ∀ z, ‖φ z‖ ≤ 1) :
    ∃ s : ι → G, (∀ v, s v ∈ frameFixingSubgroup ϱ T₁) ∧
      (∀ v, ∀ z ∈ besselFrameBox ϱ κ (ρ v),
        (besselS ϱ T₁).rightCosetLength (γ v * s v * z) ≤ ρ v → z ∈ A v) ∧
      piKernelCoordNormSq X γ A φ s ≤ ∫⁻ z, ‖φ z‖ₑ ^ 2 ∂Measure.pi ν := by
  have ht (v : ι) : Measurable (t v) := (h_cell v).measurable
  have h_prob (v : ι) : IsProbabilityMeasure (m v) := (h_cell v).isProbabilityMeasure
  have h_fin (v : ι) : IsFiniteMeasure (ν v) := (h_cell v).isFiniteMeasure
  let N (x : ι → T) : ℝ≥0∞ := piKernelCoordNormSq X γ A φ fun v ↦ t v (x v)
  have hk (v : ι) (i : (X v).Index × (X v).Index) : Measurable (Function.uncurry
      fun (x : T) (z : G) ↦
        (X v).full (γ v * t v x * z) i.1 * conj ((X v).full (t v x * z) i.2)) := by
    fun_prop
  have hi (v : ι) (i : (X v).Index × (X v).Index) (x : T) : Integrable
      (fun z : G ↦ (X v).full (γ v * t v x * z) i.1 * conj ((X v).full (t v x * z) i.2))
      (μ.restrict (A v)) :=
    ContinuousOn.integrableOn_compact (h_cell v).isCompact (Continuous.continuousOn (by fun_prop))
  have h_mean : ∫⁻ x, N x ∂Measure.pi m ≤ ∫⁻ z, ‖φ z‖ₑ ^ 2 ∂Measure.pi ν :=
    isL2Contraction_iff.1 (IsL2Contraction.pi hk hi fun v ↦ (h_cell v).isL2Contraction) φ 1
      hφ_meas hφ_le
  have h_ae : ∀ᵐ x : ι → T ∂Measure.pi m, ∀ v, ∀ z ∈ besselFrameBox ϱ κ (ρ v),
      (besselS ϱ T₁).rightCosetLength (γ v * t v (x v) * z) ≤ ρ v → z ∈ A v :=
    Measure.ae_pi_le_pi (Filter.eventually_pi fun v ↦ (h_cell v).ae_mem)
  have hN_meas : Measurable N := by
    refine Finset.measurable_sum _ fun i _ ↦ (Measurable.eNorm ?_).pow_const 2
    refine (StronglyMeasurable.integral_prod_right' (f := fun p : (ι → T) × (ι → G) ↦
      φ p.2 * ∏ v : ι, (X v).full (γ v * t v (p.1 v) * p.2 v) (i v).1 *
        conj ((X v).full (t v (p.1 v) * p.2 v) (i v).2)) ?_).measurable
    exact Measurable.stronglyMeasurable (by fun_prop)
  obtain ⟨x, hx_mem, hx_le⟩ := exists_notMem_null_le_lintegral hN_meas.aemeasurable h_ae
  exact ⟨fun v ↦ t v (x v), fun v ↦ (h_cell v).mem_frameFixingSubgroup (x v), not_not.1 hx_mem,
    hx_le.trans h_mean⟩

section OpenCellBound

variable [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [μ.IsHaarMeasure] {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
  (μU : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μU] [μU.IsHaarMeasure]
  (hμ : μ = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ •
    cayleyMeasure (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
      ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
  (hμq : μq = μ.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ (middleGram 1)).subtype)
  {γ y : ι → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))} {ρ : ι → ℝ}
  (h_disc : ∀ v, 0 < gramDisc 1 (frameGram (middleGram (κ := κ) (1 : ℂ))
    (((γ v : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))))
  (hy_box : ∀ v, y v ∈ besselFrameBox ϱ κ (ρ v))
  (hγy_box : ∀ v, (γ v)⁻¹ * y v ∈ besselFrameBox ϱ κ (ρ v))
include e k μU hμ hμq h_disc hy_box hγy_box

/-- There are a compact `A` and a shift `t` in the frame fixers such that the integral over `A` of
`φ(t z) piKernel(t z)` for the full functions has Hilbert–Schmidt norm at most the root of the
product of the local bounds, and `A` contains the points of the boxes with short translates. -/
theorem exists_isCompact_enorm_integral_piKernel_le (h_radius : ∀ v, b ≤ ρ v)
    {φ : (ι → G) → ℂ} (hφ_meas : Measurable φ) (hφ_le : ∀ z, ‖φ z‖ ≤ 1)
    (hφ_inv : ∀ s z : ι → G, (∀ v, s v ∈ frameFixingSubgroup ϱ T₁) → φ (s * z) = φ z) :
    ∃ (A : Set (ι → G)) (t : ι → G), IsCompact A ∧ (∀ v, t v ∈ frameFixingSubgroup ϱ T₁) ∧
      (∀ z : ι → G, (∀ v, z v ∈ besselFrameBox ϱ κ (ρ v)) →
        (∀ v, (besselS ϱ T₁).rightCosetLength (γ v * t v * z v) ≤ ρ v) → z ∈ A) ∧
      ‖∫ z in A, φ (t * z) • piKernel X true γ (t * z) ∂Measure.pi fun _ ↦ μ‖ₑ ≤
        .ofReal √(∏ v, besselPairingBoundSq ϱ κ (γ v) (X v).deg (ρ v)
          (Fintype.card (X v).Index)) := by
  choose A ν m t h_cell using fun v : ι ↦ (X v).exists_isOpenCellBound e k μU hμ hμq
    (h_disc v) (hy_box v) (hγy_box v) (h_radius v)
  have h_finite (v : ι) : IsFiniteMeasure (ν v) := (h_cell v).isFiniteMeasure
  have h_mass (v : ι) : (ν v).real Set.univ ≤
      besselPairingBoundSq ϱ κ (γ v) (X v).deg (ρ v) (Fintype.card (X v).Index) :=
    (h_cell v).measureReal_univ_le
  obtain ⟨s, hs, hx_good, hs_le⟩ := exists_fixer_shift_sum_enorm_sq_le X h_cell hφ_meas hφ_le
  have h_compact : IsCompact (Set.univ.pi A) := isCompact_univ_pi fun v ↦ (h_cell v).isCompact
  refine ⟨Set.univ.pi A, s, h_compact, hs,
    fun z hz hγz v _ ↦ hx_good v (z v) (hz v) (hγz v), ?_⟩
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
  calc
    _ = piKernelCoordNormSq X γ A φ s :=
      enorm_integral_smul_piKernel_sq_eq X h_compact hs hφ_meas hφ_le hφ_inv
    _ ≤ ∫⁻ z, ‖φ z‖ₑ ^ 2 ∂Measure.pi ν := hs_le
    _ ≤ ∫⁻ _, 1 ∂Measure.pi ν :=
      lintegral_mono fun z ↦ pow_le_one (by simpa [← ofReal_norm] using hφ_le z) 2
    _ = .ofReal (∏ v, (ν v).real Set.univ) := by
      simp [Measure.pi_univ, ENNReal.ofReal_prod_of_nonneg]
    _ ≤ .ofReal (∏ v, besselPairingBoundSq ϱ κ (γ v) (X v).deg (ρ v)
          (Fintype.card (X v).Index)) :=
      ENNReal.ofReal_le_ofReal
        (Finset.prod_le_prod₀ (fun v _ ↦ measureReal_nonneg) fun v _ ↦ h_mass v)
    _ = _ := by rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.prod_nonneg fun v _ ↦ measureReal_nonneg.trans (h_mass v))]

/-- The cut pairing `φ(z) piKernel(cut, z)` has compact support, and the Hilbert–Schmidt norm of
its integral is at most the root of the product of the local bounds plus the integral of `‖φ‖`
times the norm of the difference of the full and cut kernels. -/
theorem hasCompactSupport_and_enorm_integral_piKernel_le
    (h_radius : ∀ v, b ^ (6 * (ϱ + 1) + 2) ≤ ρ v) {φ : (ι → G) → ℂ}
    (hφ_meas : Measurable φ) (hφ_le : ∀ z, ‖φ z‖ ≤ 1)
    (hφ_inv : ∀ s z : ι → G, (∀ v, s v ∈ frameFixingSubgroup ϱ T₁) → φ (s * z) = φ z)
    (hφ_box : ∀ z : ι → G, φ z • piKernel X false γ z ≠ 0 → ∀ v, z v ∈ besselFrameBox ϱ κ (ρ v)) :
    HasCompactSupport (fun z : ι → G ↦ φ z • piKernel X false γ z) ∧
    ‖∫ z, φ z • piKernel X false γ z ∂Measure.pi fun _ ↦ μ‖ₑ ≤
      .ofReal √(∏ v, besselPairingBoundSq ϱ κ (γ v) (X v).deg (ρ v) (Fintype.card (X v).Index)) +
        ∫⁻ z, ‖φ z‖ₑ * ‖piKernel X true γ z - piKernel X false γ z‖ₑ ∂Measure.pi fun _ ↦ μ := by
  have hb_radius (v : ι) : b ≤ ρ v := by
    have hb : 1 ≤ b := by linarith [(X v).eight_le]
    exact (le_self_pow₀ hb (by omega)).trans (h_radius v)
  obtain ⟨A, t, hA, ht, h_mem, h_full⟩ := exists_isCompact_enorm_integral_piKernel_le X e k μU hμ
    hμq h_disc hy_box hγy_box hb_radius hφ_meas hφ_le hφ_inv
  let F (full : Bool) (z : ι → G) :
      EuclideanSpace ℂ (((v : ι) → (X v).Index) × ((v : ι) → (X v).Index)) :=
    φ z • piKernel X full γ z
  have h_supp (z : ι → G) (hz : z ∉ A) : F false (t * z) = 0 := by
    by_contra h_ne
    refine hz (h_mem z (fun v ↦ ?_) fun v ↦ ?_)
    · exact (mul_mem_besselFrameBox_iff (ht v) (z v)).1 (hφ_box (t * z) h_ne v)
    · have h := rightCosetLength_le_of_piKernel_ne_zero X (right_ne_zero_of_smul h_ne) v
      simpa [mul_assoc] using h.trans (h_radius v)
  have h_int (full : Bool) : IntegrableOn (fun z ↦ F full (t * z)) A (Measure.pi fun _ ↦ μ) :=
    integrableOn_smul_piKernel X full γ t hφ_meas hφ_le hA
  have h_diff : ‖∫ z in A, F true (t * z) - F false (t * z) ∂Measure.pi fun _ ↦ μ‖ₑ ≤
      ∫⁻ z, ‖φ z‖ₑ * ‖piKernel X true γ z - piKernel X false γ z‖ₑ ∂Measure.pi fun _ ↦ μ := by
    rw [← lintegral_mul_left_eq_self _ t]
    refine ((eNorm_integral_le_lintegral_eNorm _).trans
      (setLIntegral_le_lintegral A _)).trans_eq ?_
    simp only [F, ← smul_sub, eNorm_smul]
  refine ⟨.intro (hA.image (continuous_const_mul t)) fun z hz ↦ ?_, ?_⟩
  · simpa [F] using h_supp (t⁻¹ * z) fun h_memA ↦ hz ⟨t⁻¹ * z, h_memA, mul_inv_cancel_left t z⟩
  · have h_translate : ∫ z, F false z ∂Measure.pi (fun _ ↦ μ) =
        ∫ z in A, F false (t * z) ∂Measure.pi fun _ ↦ μ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_supp,
        integral_mul_left_eq_self (F false) t]
    calc ‖∫ z, F false z ∂Measure.pi fun _ ↦ μ‖ₑ
      _ = ‖(∫ z in A, F true (t * z) ∂Measure.pi fun _ ↦ μ) -
          ∫ z in A, F true (t * z) - F false (t * z) ∂Measure.pi fun _ ↦ μ‖ₑ := by
        rw [h_translate, integral_sub (h_int true) (h_int false), _root_.sub_sub_cancel]
      _ ≤ _ := eNorm_sub_le.trans (add_le_add h_full h_diff)

end OpenCellBound

/-- The matrix of `W(y) ⊗ W(γ⁻¹ y)^*`, with its Hilbert–Schmidt norm: `piKernel` at `γ⁻¹ y`. -/
noncomputable def pairKernel (full : Bool) (γ y : ι → G) :
    EuclideanSpace ℂ (((v : ι) → (X v).Index) × ((v : ι) → (X v).Index)) :=
  piKernel X full γ (γ⁻¹ * y)

omit [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [DecidableEq ι] in
/-- The pairing kernel is `piKernel` at `γ⁻¹ y`. -/
theorem pairKernel_def (full : Bool) (γ y : ι → G) :
    pairKernel X full γ y = piKernel X full γ (γ⁻¹ * y) := (rfl)

/-- The conjugate transpose of a complex matrix indexed by `I × I`, a real linear isometry for the
Hilbert–Schmidt norm. -/
noncomputable def adjointIsometry (I : Type) [Fintype I] :
    EuclideanSpace ℂ (I × I) →ₗᵢ[ℝ] EuclideanSpace ℂ (I × I) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Equiv.prodComm I I)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ Complex.conjLIE)).toLinearIsometry

omit [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))] in
/-- The pairing kernel is the adjoint of `piKernel` at `γ⁻¹`. -/
private theorem pairKernel_eq_adjointIsometry (full : Bool) (γ y : ι → G) :
    pairKernel X full γ y = adjointIsometry ((v : ι) → (X v).Index) (piKernel X full γ⁻¹ y) := by
  ext
  simp [adjointIsometry, pairKernel, piKernel, mul_comm]

/-- **One pairing on the open cell** (SM 3.13). Let `μ` be the Haar measure of `G` normalized by
the Cayley measure, `μq` its quotient by `U` and `μU` a Haar probability measure on `U(κ)`. Let the
frame Gram matrix of each `γ v` have positive discriminant, let `y' v` and `(γ v)⁻¹ y' v` lie in the
frame box of size `ρ v ≥ b ^ (6 (ϱ + 1) + 2)`, and let `φ` be measurable, of modulus at most `1`,
invariant under the frame fixers, and such that `φ` times the cut pairing kernel vanishes outside
the boxes. Then this product has compact support, and the Hilbert–Schmidt norm of its integral is
at most the root of the product of the local bounds `besselPairingBoundSq` plus the integral of
`‖φ‖` times the norm of the difference of the full and cut pairing kernels. -/
theorem enorm_integral_pairKernel_cut_le
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
    [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [μ.IsHaarMeasure] {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μU : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μU] [μU.IsHaarMeasure]
    (hμ : μ = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ •
      cayleyMeasure (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
        ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    (hμq : μq = μ.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ (middleGram 1)).subtype)
    {γ y' : ι → G} {ρ : ι → ℝ} (h_disc : ∀ v, 0 < gramDisc 1 (frameGram T₁ mat(γ v)))
    (hy_box : ∀ v, y' v ∈ besselFrameBox ϱ κ (ρ v))
    (hγy_box : ∀ v, (γ v)⁻¹ * y' v ∈ besselFrameBox ϱ κ (ρ v))
    (h_radius : ∀ v, b ^ (6 * (ϱ + 1) + 2) ≤ ρ v) {φ : (ι → G) → ℂ}
    (hφ_meas : Measurable φ) (hφ_le : ∀ y, ‖φ y‖ ≤ 1)
    (hφ_inv : ∀ s y : ι → G, (∀ v, s v ∈ frameFixingSubgroup ϱ T₁) → φ (s * y) = φ y)
    (hφ_box : ∀ y : ι → G, φ y • pairKernel X false γ y ≠ 0 →
      ∀ v, y v ∈ besselFrameBox ϱ κ (ρ v)) :
    HasCompactSupport (fun y : ι → G ↦ φ y • pairKernel X false γ y) ∧
    ‖∫ y, φ y • pairKernel X false γ y ∂Measure.pi fun _ ↦ μ‖ₑ ≤
      .ofReal √(∏ v, besselPairingBoundSq ϱ κ (γ v) (X v).deg (ρ v) (Fintype.card (X v).Index)) +
        ∫⁻ y, ‖φ y‖ₑ * ‖pairKernel X true γ y - pairKernel X false γ y‖ₑ
          ∂Measure.pi fun _ ↦ μ := by
  let T := adjointIsometry ((v : ι) → (X v).Index)
  have h_adjoint (y : ι → G) :
      φ y • pairKernel X false γ y = T (conj (φ y) • piKernel X false γ⁻¹ y) := by
    ext
    simp [pairKernel_eq_adjointIsometry, T, adjointIsometry]
  obtain ⟨h_support, h_bound⟩ := hasCompactSupport_and_enorm_integral_piKernel_le X e k μU hμ hμq
    (γ := γ⁻¹) (y := γ⁻¹ * y') (φ := fun y ↦ conj (φ y))
    (fun v ↦ by simpa only [Pi.inv_apply, gramDisc_frameGram_inv] using h_disc v) hγy_box
    (fun v ↦ by simpa using hy_box v) h_radius (Complex.continuous_conj.measurable.comp hφ_meas)
    (by simpa using hφ_le) (fun s y hs ↦ by rw [hφ_inv s y hs])
    fun y _ ↦ hφ_box y (by rwa [h_adjoint, _root_.map_ne_zero_iff T T.injective])
  simp only [h_adjoint]
  refine ⟨h_support.comp_left (map_zero T), ?_⟩
  rw [T.integral_comp_comm, T.eNorm_map]
  simpa only [pairKernel_eq_adjointIsometry, ← map_sub, LinearIsometry.eNorm_map,
    besselPairingBoundSq_def, Pi.inv_apply, gramDisc_frameGram_inv, RCLike.eNorm_conj] using h_bound

end BesselSystem

end TauCeti
