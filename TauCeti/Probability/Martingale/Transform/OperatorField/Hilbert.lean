/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Martingale
public import TauCeti.Probability.Martingale.Transform.OperatorField.Lp.Path
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Martingale.Subordination.Basic
import TauCeti.Probability.Martingale.Transform.OperatorField.Sharpness
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField

/-!
# Sharp bounds for predictable contractions between Hilbert spaces

Applying a predictable contraction to each martingale difference and a separate
contraction to the initial value costs at most `max p (Real.conjExponent p) - 1` in
Lᵖ. The two Hilbert spaces can differ. The coefficient bounds are tested on each
vector separately, so a common exceptional set is unnecessary.

On integer time the bounded operator on Lᵖ realizes the terminal value of the
transformed path. The lower and upper cutoffs tend independently to infinity,
and the tail coefficient acts on the backward limit. The universal norm bound
is optimal already for deterministic rank-one fields on uniform finite cubes.

The finite estimate uses `MartingaleOnCover.eLpNorm_le_of_differential_subordination`.
The two-sided result identifies the operator from
`exists_Lp_extension_martingaleTransform_restrictScalars` with the almost everywhere
limit supplied by `exists_isTransformPath_of_finiteTest_weak_hardy`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5 and 4.5, especially pp. 344–347.
-/

public section

open MeasureTheory Filter Finset Order
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω 𝕜 H K : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {ℱ : Filtration ℤ m} {p : ℝ}

section Window

variable [NormedField 𝕜] [NormedSpace 𝕜 H] [NormedSpace 𝕜 K]
  {z : Ω → H →L[𝕜] K} {v : ℤ → Ω → H →L[𝕜] K}

/-- Predictable operator contractions between Hilbert spaces satisfy the sharp
subordination estimate on each finite window. Only the starting level must be
σ-finite, and no global integrability of the martingale is required. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_contractions
    {a b : ℤ} [SigmaFinite (μ.trim (ℱ.le a))] {f : ℤ → Ω → H}
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (hp : 1 < p)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hzB : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ ‖x‖)
    (hv : ∀ j ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvB : ∀ j ∈ Ioc a b, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ ‖x‖) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      .ofReal (max p (Real.conjExponent p) - 1) * eLpNorm (f b) (.ofReal p) μ := by
  have hg := hf.martingaleTransform_min hz hv (L := 1) (by simpa only [one_mul] using hvB)
  have hτ : Monotone (fun j : ℤ ↦ max a j) := monotone_const.max monotone_id
  have : SigmaFiniteFiltration μ (ℱ.comp hτ) :=
    Filtration.sigmaFiniteFiltration_comp_of_le hτ (le_max_left a)
  have h := (hf.comp hτ).eLpNorm_le_of_differential_subordination hg hab hp ?_ ?_
  · simpa only [min_self, max_eq_right hab] using h
  · have hfa : AEStronglyMeasurable (f a) μ :=
      ((hf.stronglyAdapted a).mono (ℱ.le a)).aestronglyMeasurable
    simpa only [min_eq_left hab, max_self, martingaleTransform_of_le z v le_rfl, one_mul]
      using hfa.ae_norm_clm_apply_le_of_forall (A := z) (c := fun _ ↦ 1)
        (by simpa only [one_mul] using hzB)
  · intro j hj hjb
    rw [succ_eq_add_one] at hjb ⊢
    have hj' : j + 1 ∈ Ioc a b := mem_Ioc.mpr ⟨by omega, hjb⟩
    have hdiff := (hf.aestronglyMeasurable_sub (j + 1) j).ae_norm_clm_apply_le_of_forall
      (A := v (j + 1)) (c := fun _ ↦ 1) (by simpa only [one_mul] using hvB _ hj')
    simpa only [min_eq_left hjb, min_eq_left (show j ≤ b by omega), max_eq_right hj,
      max_eq_right (show a ≤ j + 1 by omega), martingaleTransform_add_one z v a hj,
      add_sub_cancel_left, Pi.sub_apply, one_mul] using hdiff

end Window

section Extension

variable [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜] [NormedSpace 𝕜 H] [NormedSpace 𝕜 K]
  [IsScalarTower ℝ 𝕜 H] [IsScalarTower ℝ 𝕜 K]
  {z : Ω → H →L[𝕜] K} {v : ℤ → Ω → H →L[𝕜] K}

/-- Predictable contractions between Hilbert spaces, including a tail-measurable
initial contraction, define a linear transform of norm at most `max p p' - 1`.
For every input the operator gives the terminal value of the transformed path,
and the truncations from the backward limit converge in Lᵖ. The filtration
need not generate the ambient σ-algebra. -/
theorem exists_Lp_extension_isTransformPath_of_contractions
    [SigmaFiniteFiltration μ ℱ] (hp : 1 < p)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzB : ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvB : ∀ j x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ ‖x‖) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    ∃ T : Lp H (.ofReal p) μ →L[𝕜] Lp K (.ofReal p) μ, ‖T‖ ≤ max p (Real.conjExponent p) - 1 ∧
      ∀ (u : Lp H (.ofReal p) μ) (f : ℤ → Ω → H), (∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) →
        (∃ g, IsTransformPath μ z v f g (T u)) ∧
        ∀ c : Ω → H, (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) →
          Tendsto (fun s : ℤ × ℤ ↦ eLpNorm (fun ω ↦ z ω (c ω) +
            ∑ j ∈ Ioc s.1 s.2, v j ω (f j ω - f (j - 1) ω) - T u ω) (.ofReal p) μ)
            (atBot ×ˢ atTop) (𝓝 0) := by
  let C : ℝ≥0 := ⟨max p (Real.conjExponent p) - 1, sub_nonneg.mpr (le_max_of_le_left hp.le)⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  refine exists_Lp_extension_isTransformPath (μ := μ) (C := C)
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top hz hv ?_
  intro a b hab f hf _ _ _
  rw [ENNReal.coe_nnreal_eq]
  exact hf.eLpNorm_martingaleTransform_le_of_contractions hab hp
    (fun x ↦ (hz x).mono (iInf_le _ a)) hzB (fun j _ ↦ hv j) (fun j _ ↦ hvB j)

end Extension

open ProbabilityTheory

/-- For any two nonzero Hilbert spaces, the norm of the two-sided Lᵖ transform
can exceed any number strictly below `max p p' - 1`. Even deterministic phase
multiples of one norm-one rank-one map on uniform finite cubes suffice. -/
theorem exists_lt_norm_Lp_extension_isTransformPath
    (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 H] [NormedSpace 𝕜 K]
    [IsScalarTower ℝ 𝕜 H] [IsScalarTower ℝ 𝕜 K] [Nontrivial H] [Nontrivial K]
    (hp : 1 < p) {C : ℝ≥0} (hC : (C : ℝ) < max p (Real.conjExponent p) - 1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    ∃ (n : ℕ) (φ : StrongDual 𝕜 H) (y : K) (d : ℤ → 𝕜)
      (F : Filtration ℤ (inferInstance : MeasurableSpace (Fin n → Bool))),
      ‖φ‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ j, ‖d j‖ = 1) ∧
      let ν : Measure (Fin n → Bool) := uniformOn Set.univ
      ∃ T : Lp H (.ofReal p) ν →L[𝕜] Lp K (.ofReal p) ν,
        (C : ℝ) < ‖T‖ ∧ ‖T‖ ≤ max p (Real.conjExponent p) - 1 ∧
        ∀ (u : Lp H (.ofReal p) ν) (f : ℤ → (Fin n → Bool) → H),
          (∀ j, IsRelativeCondExp (F.le j) ν u (f j)) →
            ∃ g, IsTransformPath ν (fun _ ↦ φ.smulRight y)
              (fun j _ ↦ d j • φ.smulRight y) f g (T u) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨n, φ, y, d, f, F, hφ, hy, hd, hf, -, ha, hb, hlt⟩ :=
    exists_mul_eLpNorm_lt_martingaleTransform_of_lt_max_conjExponent_sub_one 𝕜 H K hp hC
  let ν : Measure (Fin n → Bool) := uniformOn Set.univ
  have hxy (x : H) : ‖φ.smulRight y x‖ ≤ ‖x‖ := by
    simpa only [ContinuousLinearMap.smulRight_apply, norm_smul, hy, mul_one, hφ, one_mul]
      using φ.le_opNorm x
  obtain ⟨T, hbound, hT⟩ := exists_Lp_extension_isTransformPath_of_contractions
    (μ := ν) (ℱ := F) (z := fun _ ↦ φ.smulRight y) (v := fun j _ ↦ d j • φ.smulRight y)
    hp (fun _ ↦ stronglyMeasurable_const) (fun x ↦ .of_forall fun _ ↦ hxy x)
    (fun _ _ ↦ stronglyMeasurable_const) (fun j x ↦ .of_forall fun _ ↦ by
      simpa only [_root_.smul_apply, norm_smul, hd, one_mul] using hxy x)
  refine ⟨n, φ, y, d, F, hφ, hy, hd, T, ?_, hbound, fun u w hw ↦ (hT u w hw).1⟩
  have hu : MemLp (f n) (.ofReal p) ν := MemLp.of_discrete
  have hrel (j : ℤ) : IsRelativeCondExp (F.le j) ν (hu.toLp (f n)) (f j) :=
    (hf.martingaleOnCover.isRelativeCondExp (le_max_left j (n : ℤ))).congr_left
      ((EventuallyEq.of_eq (hb _ (le_max_right j n))).trans hu.coeFn_toLp.symm)
  obtain ⟨g, hg⟩ := (hT _ _ hrel).1
  have heq := hg.ae_eq_martingaleTransform (a := 0) (b := n)
    (fun j hj ↦ .of_eq ((ha j hj).trans (ha 0 le_rfl).symm)) (fun j hj ↦ .of_eq (hb j hj))
  have hnorm := T.le_opENorm (hu.toLp (f n))
  rw [Lp.eNorm_toLp, Lp.eNorm_def, eLpNorm_congr_ae (heq.mono fun _ h ↦ h.2)] at hnorm
  by_contra! h
  have hle : ‖T‖ₑ ≤ C := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact h
  exact hlt.not_ge (hnorm.trans (mul_le_mul_left hle _))

end TauCeti
