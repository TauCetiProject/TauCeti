/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Lp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2

/-!
# `Lᵖ` boundedness of pseudodifferential operators of order at most `0` between vector bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a measure on `M`, finite on compact sets, with a
smooth positive density (`TauCeti.HasSmoothPositiveDensity`), and `E`, `F` smooth complex vector
bundles of finite rank over `M` whose fibres carry norms varying continuously
(`TauCeti.ContinuousFiberNorm`). This file shows that every classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m ≤ 0` (`TauCeti.sectionClassicalPseudodifferentialOperators`) is
bounded for the `Lᵖ` norms of sections, `‖u‖_{Lᵖ(E, μ)} = ‖x ↦ ‖u x‖‖_{Lᵖ(μ)}`, for every
`1 < p < ∞`: there is a constant `C` with

`‖P u‖_{Lᵖ(F, μ)} ≤ C ‖u‖_{Lᵖ(E, μ)}`

for every smooth section `u` of `E`
(`TauCeti.exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators`). This is the bundle
form of `TauCeti.exists_eLpNorm_le_of_mem_classicalPseudodifferentialOperators`, for operators on
functions.

Since the smooth sections are dense in `Lᵖ(E, μ)` for `p < ∞`
(`ContMDiffSection.denseRange_toLp`), `P` then extends by continuity to a bounded operator
`Lᵖ(E, μ) → Lᵖ(F, μ)` (`TauCeti.sectionLpExtension`) when the fibres of `F` carry Hermitian inner
products, which make `Lᵖ(F, μ)` complete. It agrees with `P` on smooth sections
(`TauCeti.sectionLpExtension_toLp`), and it is the only continuous linear map doing so
(`TauCeti.eq_sectionLpExtension`).

## The argument

The estimate reduces to the scalar one through the matrix entries of `P`
(`TauCeti.sectionEntry`), which are classical pseudodifferential operators of order `m` on the
complex-valued functions. Over the compact manifold, finitely many cut-off frames expand every
smooth section of `E` and of `F`
(`IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`): with trivializations
`tᵢ`, functions `ρᵢ`, `ψᵢ` supported in their base sets and a basis `(b_k)` of the model fibre,
`u = ∑ᵢ ∑ₖ fᵢₖ · ψᵢ tᵢ⁻¹ b_k` for the cut-off frame coefficients `fᵢₖ = ρᵢ b_k*(tᵢ u)`, and likewise
`P u = ∑ⱼ ∑ₗ ρ'ⱼ c_l*(t'ⱼ (P u)) · ψ'ⱼ t'ⱼ⁻¹ c_l` for `F`. By linearity, the coefficient
`ρ'ⱼ c_l*(t'ⱼ (P u))` is the sum over `i` and `k` of the entries of `P` applied to the `fᵢₖ`. The
frame sections `ψ'ⱼ t'ⱼ⁻¹ c_l` have bounded fibre norm on the compact manifold, so pointwise
`‖P u x‖` is at most a constant times the sum of the moduli of these entries at `x`. Each entry is
bounded on `Lᵖ(μ)`, and the `Lᵖ(μ)` norm of the coefficient `fᵢₖ` is bounded by a constant times
that of `x ↦ ‖u x‖`, since over the compact support of `ρᵢ`, inside the base set of `tᵢ`, the fibre
norms and the norm of the model fibre are uniformly comparable
(`Bundle.Trivialization.exists_eLpNorm_cutoffFrameCoeff_le`).

## Main results

* `TauCeti.exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators`: on a compact
  manifold, a classical pseudodifferential operator of order at most `0` between bundles is bounded
  on `Lᵖ`, `1 < p < ∞`, on smooth sections.
* `TauCeti.sectionLpExtension`: the extension of an operator between the smooth sections to
  `Lᵖ(E, μ) → Lᵖ(F, μ)` by continuity, with `TauCeti.sectionLpExtension_toLp` and the uniqueness
  `TauCeti.eq_sectionLpExtension` for operators of order at most `0`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §3 and §8.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ENNReal NNReal ContDiff Manifold

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {p : ℝ≥0∞} {μ : Measure M} {m : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

section Estimate

variable {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V E] in
/-- On a compact manifold, the `Lᵖ(μ)` norm of the fibre norm of every smooth section `h` of `F` is
controlled by the `Lᵖ(μ)` norms of finitely many cut-off frame coefficients `ρᵢ c_l*(tᵢ h)`, since
`h` is a finite sum of these coefficients times cut-off frame sections of bounded fibre norm. -/
private theorem exists_eLpNorm_le_sum_eLpNorm_cutoffFrameCoeff (hp : 1 ≤ p) :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt W F (c i)).baseSet)
      (B : ι → Fin (Module.finrank ℂ W) → ℝ≥0),
      ∀ h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, eLpNorm (fun x ↦ ‖h x‖) p μ ≤
        ∑ i, ∑ l, B i l * eLpNorm ((trivializationAt W F (c i)).cutoffFrameCoeff (ρ i) (hρ i)
          ((Module.finBasis ℂ W).coord l).toContinuousLinearMap h) p μ := by
  set b := Module.finBasis ℂ W
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hF⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) b
  -- The frame sections `ψᵢ tᵢ⁻¹ c_l` have bounded fibre norm on the compact manifold.
  have hB (i : ι) (l : Fin (Module.finrank ℂ W)) : ∃ B : ℝ≥0, ∀ x,
      ‖(trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i) (b l) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i)
        (b l)).contMDiff.continuous.norm_bundle_of_continuousFiberNorm.continuousOn
    refine ⟨B.toNNReal, fun x ↦ ?_⟩
    have hx : ‖(trivializationAt W F (c i)).cutoffFrameSection (ψ i) (hψ i) (b l) x‖ ≤ B := by
      simpa using hB x (mem_univ x)
    exact hx.trans (Real.le_coe_toNNReal B)
  choose B hB using hB
  refine ⟨ι, inferInstance, c, ρ, hρ, B, fun h ↦ ?_⟩
  set g : ι → Fin (Module.finrank ℂ W) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun i l ↦ (trivializationAt W F (c i)).cutoffFrameCoeff (ρ i) (hρ i)
      (b.coord l).toContinuousLinearMap h
  have hpt (x : M) : ‖h x‖ ≤ ∑ i, ∑ l, (B i l : ℝ) * ‖g i l x‖ := by
    rw [← hF h x (mem_univ x)]
    simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [norm_smul, mul_comm]
    gcongr
    exact hB i l x
  calc eLpNorm (fun x ↦ ‖h x‖) p μ
      ≤ eLpNorm (∑ i, ∑ l, (B i l : ℝ) • fun x ↦ ‖g i l x‖) p μ :=
        eLpNorm_mono_real
          h.contMDiff.continuous.norm_bundle_of_continuousFiberNorm.aestronglyMeasurable
          fun x ↦ by simpa [Finset.sum_apply] using hpt x
    _ ≤ ∑ i, ∑ l, eLpNorm ((B i l : ℝ) • fun x ↦ ‖g i l x‖) p μ :=
        (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ ↦ eLpNorm_sum_le hp)
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [eLpNorm_const_smul, eLpNorm_norm _ (g i l).contMDiff.continuous.aestronglyMeasurable,
          Real.eNorm_of_nonneg (B i l).coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Pseudodifferential operators of order at most `0` between bundles are bounded on `Lᵖ`.** Let
`M` be a compact manifold modelled on `ℝⁿ`, `μ` a measure on `M`, finite on compact sets, with a
smooth positive density, and `E`, `F` smooth complex vector bundles of finite rank with continuous
fibre norms. For every classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≤ 0` and
every `1 < p < ∞` there is a constant `C` with `‖P u‖_{Lᵖ(F, μ)} ≤ C ‖u‖_{Lᵖ(E, μ)}` for every
smooth section `u` of `E`, the `Lᵖ` norms being those of the fibre norms. -/
theorem exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      eLpNorm (fun x ↦ ‖P u x‖) p μ ≤ C * eLpNorm (fun x ↦ ‖u x‖) p μ := by
  -- Cut-off frames expanding every section `u` of `E` as `∑ᵢ ∑ₖ fᵢₖ(u) · ψᵢ tᵢ⁻¹ b_k`, and frame
  -- coefficients of `F` controlling the `Lᵖ` norm of every section of `F`.
  set b := Module.finBasis ℂ V
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hE⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E) b
  obtain ⟨ι', _, c', ρ', hρ', B, hF⟩ :=
    exists_eLpNorm_le_sum_eLpNorm_cutoffFrameCoeff (n := n) (W := W) (F := F) (μ := μ)
      hp.le
  set b' := Module.finBasis ℂ W
  set f : ι × Fin (Module.finrank ℂ V) → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun ik ↦
    (trivializationAt V E (c ik.1)).cutoffFrameCoeff (ρ ik.1) (hρ ik.1)
      (b.coord ik.2).toContinuousLinearMap
  -- The matrix entries of `P` between these frames are bounded on `Lᵖ(μ)`, and the frame
  -- coefficients `fᵢₖ(u)` are bounded by the fibre norm of `u`.
  set A : ι' → Fin (Module.finrank ℂ W) → ι × Fin (Module.finrank ℂ V) →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun j l ik ↦
    sectionEntry (trivializationAt V E (c ik.1)) (ψ ik.1) (hψ ik.1) (b ik.2)
      (trivializationAt W F (c' j)) (ρ' j) (hρ' j) (b'.coord l).toContinuousLinearMap P
  choose C hC using fun j l ik ↦ exists_eLpNorm_le_of_mem_classicalPseudodifferentialOperators hμ
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 _ _ _ _ _ _ _ _ :
      A j l ik ∈ classicalPseudodifferentialOperators m) hm hp hp_top
  choose D hD using fun ik : ι × Fin (Module.finrank ℂ V) ↦
    (trivializationAt V E (c ik.1)).exists_eLpNorm_cutoffFrameCoeff_le (ρ ik.1) (hρ ik.1)
      (HasCompactSupport.of_compactSpace _) (b.coord ik.2).toContinuousLinearMap p μ
  refine ⟨∑ j, ∑ l, ∑ ik, B j l * C j l ik * D ik, fun u ↦ ?_⟩
  -- The frame coefficients of `P u` are sums of entries of `P` applied to the `fᵢₖ(u)`.
  have hu : u = ∑ i, ∑ k, f (i, k) u •
      (trivializationAt V E (c i)).cutoffFrameSection (ψ i) (hψ i) (b k) :=
    ContMDiffSection.ext fun x ↦ (hE u x (mem_univ x)).symm
  have hcoeff (j : ι') (l : Fin (Module.finrank ℂ W)) :
      (trivializationAt W F (c' j)).cutoffFrameCoeff (ρ' j) (hρ' j)
        (b'.coord l).toContinuousLinearMap (P u) = ∑ ik, A j l ik (f ik u) := by
    conv_lhs => rw [hu]
    simp only [map_sum, Fintype.sum_prod_type, A, sectionEntry_apply_eq_cutoffFrameCoeff]
  calc eLpNorm (fun x ↦ ‖P u x‖) p μ
      ≤ ∑ j, ∑ l, B j l * eLpNorm (∑ ik, A j l ik (f ik u)) p μ := by
        simpa only [hcoeff, ContMDiffMap.coe_sum] using hF (P u)
    _ ≤ ∑ j, ∑ l, B j l * ∑ ik, C j l ik * (D ik * eLpNorm (fun x ↦ ‖u x‖) p μ) := by
        gcongr with j _ l
        refine (eLpNorm_sum_le hp.le).trans (Finset.sum_le_sum fun ik _ ↦ ?_)
        exact (hC j l ik (f ik u)).trans (by gcongr; exact hD ik u)
    _ = _ := by
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

end Estimate

/-! ### The extension to `Lᵖ` sections -/

section Extension

variable [SecondCountableTopology M] [Fact (1 ≤ p)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

variable (p μ) in
/-- The **extension of an operator** `P` from the smooth sections of `E` to those of `F` to a
continuous linear map `Lᵖ(E, μ) → Lᵖ(F, μ)`, by continuity from the classes of smooth sections
(`ContMDiffSection.toLp`), which are dense for `p < ∞`. The fibres of `F` carry Hermitian inner
products, which make `Lᵖ(F, μ)` complete. For a classical pseudodifferential operator of order at
most `0` and `1 < p < ∞` it agrees with `P` on smooth sections
(`TauCeti.sectionLpExtension_toLp`); for an operator without such an `Lᵖ` estimate it is a junk
value. -/
def sectionLpExtension [IsFiniteMeasure μ]
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    LpSection ℂ V E p μ →L[ℂ] LpSection ℂ W F p μ :=
  (ContMDiffSection.toLp p μ ∘ₗ P).extendOfNorm (ContMDiffSection.toLp p μ)

omit [Fact (1 ≤ p)] in
/-- The estimate of `TauCeti.exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators`
for the norms of `Lᵖ(E, μ)` and `Lᵖ(F, μ)`. -/
private theorem exists_norm_toLp_le [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, ∀ u, ‖(ContMDiffSection.toLp p μ ∘ₗ P) u‖ ≤ C * ‖ContMDiffSection.toLp p μ u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators hμ hP hm hp hp_top
  refine ⟨C, fun u ↦ ?_⟩
  have hu : eLpNorm (fun x ↦ ‖u x‖) p μ ≠ ⊤ :=
    (ContMDiffSection.memLp_norm_of_mem_compactlySupported (I := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞) (s := u) (by simp)).eLpNorm_ne_top
  rw [LinearMap.comp_apply, ContMDiffSection.norm_toLp, ContMDiffSection.norm_toLp,
    ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) (hC u)

/-- **`Lᵖ` extensions of pseudodifferential operators of order at most `0`.** On a compact
manifold, the extension `Lᵖ(E, μ) → Lᵖ(F, μ)` of a classical pseudodifferential operator `P` of
order `m ≤ 0`, for `1 < p < ∞`, agrees with `P` on the classes of smooth sections. -/
theorem sectionLpExtension_toLp [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionLpExtension p μ P (ContMDiffSection.toLp p μ u) = ContMDiffSection.toLp p μ (P u) :=
  LinearMap.extendOfNorm_eq (ContMDiffSection.denseRange_toLp p μ hp_top)
    (exists_norm_toLp_le hμ hP hm hp hp_top) u

/-- **Uniqueness of the `Lᵖ` extension.** On a compact manifold, a continuous linear map
`Lᵖ(E, μ) → Lᵖ(F, μ)` which agrees with a classical pseudodifferential operator `P` of order
`m ≤ 0` on the classes of smooth sections, for `1 < p < ∞`, is the extension of `P`. -/
theorem eq_sectionLpExtension [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (T : LpSection ℂ V E p μ →L[ℂ] LpSection ℂ W F p μ)
    (hT : ∀ u, T (ContMDiffSection.toLp p μ u) = ContMDiffSection.toLp p μ (P u)) :
    T = sectionLpExtension p μ P := by
  obtain ⟨C, hC⟩ := exists_norm_toLp_le hμ hP hm hp hp_top
  exact (LinearMap.extendOfNorm_unique (ContMDiffSection.denseRange_toLp p μ hp_top) C hC T
    (LinearMap.ext hT)).symm

end Extension

end TauCeti
