/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HolderEmbedding

/-!
# Morrey's embedding into the little Hölder spaces of sections

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, let `V → M` be a
smooth real vector bundle with finite-dimensional model fibre `F`, and let `B` be another finite
bundle atlas. When the continuous representative of every element of `W^{k,p}(V)` lies in the
Hölder space `C^{m,α}(V)` of sections, Morrey's embedding is the bounded operator
`T : W^{k,p}(V) → C^{m,α}(V)` of `TauCeti.SobolevSection.toHolderSectionL`. For instance this is
the case for `W^{k+m,p}(V)` with the Morrey exponent `α = k - n/p` when `(k - 1) p < n < k p`
(`TauCeti.SobolevSection.memHolderSection_toSection_of_mul_lt_of_lt_mul`).

For a finite exponent `p`, this file shows that `T` takes its values in the little Hölder space
`h^{m,α}(V)` (`TauCeti.HolderSection.littleHolder`), the closure of the smooth sections in
`C^{m,α}(V)`, and that its range is dense there:

* `T` maps `W^{k,p}(V)` into `h^{m,α}(V)`
  (`TauCeti.SobolevSection.toHolderSectionL_mem_littleHolder`). Indeed `T` sends a smooth section
  to itself, the smooth sections are dense in `W^{k,p}(V)` for `p < ∞`
  (`TauCeti.SobolevSection.dense_ofContMDiffSection_contMDiff`), and `h^{m,α}(V)` is closed.
* Every smooth element of `C^{m,α}(V)` is the image of a smooth Sobolev section, whatever `p`
  (`TauCeti.SobolevSection.smoothSections_le_range_toHolderSectionL`), so the closure of the range
  of `T` is exactly `h^{m,α}(V)`
  (`TauCeti.SobolevSection.topologicalClosure_range_toHolderSectionL`).
* Hence `T` restricts to a bounded operator `W^{k,p}(V) → h^{m,α}(V)`
  (`TauCeti.SobolevSection.toLittleHolderSectionL`) with dense range
  (`TauCeti.SobolevSection.denseRange_toLittleHolderSectionL`): the Banach space `h^{m,α}(V)` is
  the completion of the image of `W^{k,p}(V)` in the `C^{m,α}` norm.

For instance, in dimension `3`, `W^{2,2}(V)` maps continuously, with dense range, into
`h^{0,1/2}(V)`.

The exponent must be finite: the argument rests on the density of the smooth sections in
`W^{k,p}(V)`, which fails for `p = ∞`.

## Main declarations

* `TauCeti.SobolevSection.toHolderSectionL_mem_littleHolder`: for `p < ∞` the operator
  `W^{k,p}(V) → C^{m,α}(V)` takes values in `h^{m,α}(V)`.
* `TauCeti.SobolevSection.topologicalClosure_range_toHolderSectionL`: for `p < ∞` the closure of
  its range is `h^{m,α}(V)`.
* `TauCeti.SobolevSection.toLittleHolderSectionL`: the bounded operator `W^{k,p}(V) → h^{m,α}(V)`,
  and `TauCeti.SobolevSection.denseRange_toLittleHolderSectionL`: its range is dense.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0, for little Hölder spaces as closures of smooth functions.
* M. E. Taylor, *Partial Differential Equations III*, Chapter 13.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Topology
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  (B : FiniteBundleAtlas E M F V) {m : ℕ} {α : ℝ≥0}

namespace SobolevSection

/-- **Smooth Hölder sections come from Sobolev sections.** Every smooth element of the Hölder space
`C^{m,α}(V)` is the image under `TauCeti.SobolevSection.toHolderSectionL` of the Sobolev section of
its underlying smooth section. -/
theorem smoothSections_le_range_toHolderSectionL (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w)) :
    HolderSection.smoothSections B m α ≤ LinearMap.range (toHolderSectionL B h hs).toLinearMap := by
  intro w hw
  refine ⟨ofContMDiffSection A μ p k
    ⟨HolderSection.toSection w, (HolderSection.mem_smoothSections_iff.1 hw).of_le
      (by exact_mod_cast le_top)⟩, HolderSection.ext ?_⟩
  rw [ContinuousLinearMap.coe_coe, toSection_toHolderSectionL, toSection_ofContMDiffSection,
    ContMDiffSection.coeFn_mk]

variable [T2Space M]

/-- **Morrey's embedding takes values in the little Hölder space.** For `1 ≤ p < ∞`, if the
continuous representative of every element of `W^{k,p}(V)` lies in `C^{m,α}(V)`, then it even lies
in the little Hölder space `h^{m,α}(V)`, the closure of the smooth sections in `C^{m,α}(V)`. -/
theorem toHolderSectionL_mem_littleHolder (hp : p ≠ ⊤) (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w))
    (w : SobolevSection A μ p k) :
    toHolderSectionL B h hs w ∈ HolderSection.littleHolder B m α := by
  refine (dense_ofContMDiffSection_contMDiff A μ p k hp).induction ?_
    ((HolderSection.isClosed_littleHolder B m α).preimage (toHolderSectionL B h hs).continuous) w
  rintro _ ⟨s, hs', rfl⟩
  refine HolderSection.smoothSections_le_littleHolder ?_
  rwa [HolderSection.mem_smoothSections_iff, toSection_toHolderSectionL,
    toSection_ofContMDiffSection]

/-- **The closure of the range of Morrey's embedding is the little Hölder space.** For
`1 ≤ p < ∞`, if the continuous representative of every element of `W^{k,p}(V)` lies in
`C^{m,α}(V)`, then the closure in `C^{m,α}(V)` of the range of
`TauCeti.SobolevSection.toHolderSectionL` is `h^{m,α}(V)`. -/
theorem topologicalClosure_range_toHolderSectionL (hp : p ≠ ⊤)
    (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w)) :
    (LinearMap.range (toHolderSectionL B h hs).toLinearMap).topologicalClosure =
      HolderSection.littleHolder B m α := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_
    (HolderSection.isClosed_littleHolder B m α)) ?_
  · rintro _ ⟨w, rfl⟩
    exact toHolderSectionL_mem_littleHolder B hp h hs w
  · rw [HolderSection.littleHolder_def]
    exact Submodule.topologicalClosure_mono (smoothSections_le_range_toHolderSectionL B h hs)

/-- **Morrey's embedding into the little Hölder space.** For `1 ≤ p < ∞`, if the continuous
representative of every element of `W^{k,p}(V)` lies in `C^{m,α}(V)`, then sending an element to
its continuous representative is a bounded operator `W^{k,p}(V) → h^{m,α}(V)` into the little
Hölder space. Its range is dense
(`TauCeti.SobolevSection.denseRange_toLittleHolderSectionL`). -/
def toLittleHolderSectionL (hp : p ≠ ⊤) (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w)) :
    SobolevSection A μ p k →L[ℝ] HolderSection.littleHolder B m α :=
  (toHolderSectionL B h hs).codRestrict _ (toHolderSectionL_mem_littleHolder B hp h hs)

/-- The operator `TauCeti.SobolevSection.toLittleHolderSectionL` is
`TauCeti.SobolevSection.toHolderSectionL` with values in the little Hölder space. -/
@[simp]
theorem coe_toLittleHolderSectionL_apply (hp : p ≠ ⊤) (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w))
    (w : SobolevSection A μ p k) :
    (toLittleHolderSectionL B hp h hs w : HolderSection B m α) = toHolderSectionL B h hs w :=
  (toHolderSectionL B h hs).coe_codRestrict_apply _ _ w

/-- **Dense range.** For `1 ≤ p < ∞`, the operator `W^{k,p}(V) → h^{m,α}(V)` of
`TauCeti.SobolevSection.toLittleHolderSectionL` has dense range: the little Hölder space is the
completion of the image of `W^{k,p}(V)` in the `C^{m,α}` norm. -/
theorem denseRange_toLittleHolderSectionL (hp : p ≠ ⊤) (h : HasContinuousRepresentatives A μ p k)
    (hs : ∀ w : SobolevSection A μ p k, B.MemHolderSection m α (toSection w)) :
    DenseRange (toLittleHolderSectionL B hp h hs) := by
  refine IsInducing.subtypeVal.dense_iff.2 fun w ↦ ?_
  have hw : (w : HolderSection B m α) ∈
      ((LinearMap.range (toHolderSectionL B h hs).toLinearMap).topologicalClosure : Set _) := by
    rw [topologicalClosure_range_toHolderSectionL B hp h hs]
    exact w.property
  rw [Submodule.topologicalClosure_coe, LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hw
  refine closure_mono ?_ hw
  rintro _ ⟨v, rfl⟩
  exact ⟨_, mem_range_self v, coe_toLittleHolderSectionL_apply B hp h hs v⟩

/-- **Check.** In dimension `3`, `W^{2,2}(V)` maps continuously, with dense range, into the little
Hölder space `h^{0,1/2}(V)` of sections, for every finite bundle atlas `B`: the Morrey exponent is
`2 - 3/2 = 1/2`. -/
example [Fact (1 ≤ (2 : ℝ≥0∞))] (hE : finrank ℝ E = 3) :
    ∃ T : SobolevSection A μ 2 2 →L[ℝ] HolderSection.littleHolder B 0 (1 / 2),
      DenseRange T ∧ ∀ w, HolderSection.toSection (T w : HolderSection B 0 (1 / 2)) =
        toSection w := by
  have hk : (((2 - 1 : ℕ) : ℝ≥0∞)) * 2 < finrank ℝ E := by rw [hE]; norm_num
  have hkp : (finrank ℝ E : ℝ≥0∞) < (2 : ℕ) * 2 := by rw [hE]; norm_num
  have hα : (((2 : ℕ) : ℝ≥0∞) - finrank ℝ E / 2).toNNReal = 1 / 2 := by
    rw [hE, ← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le] <;>
      norm_num [ENNReal.div_le_iff, ENNReal.toReal_div]
  have hs := memHolderSection_toSection_of_mul_lt_of_lt_mul (μ := μ) (A := A) B hk hkp 0
  rw [hα] at hs
  have h : HasContinuousRepresentatives A μ 2 2 := .of_finrank_lt_mul (by norm_num) hkp
  exact ⟨toLittleHolderSectionL B (by norm_num) h hs,
    denseRange_toLittleHolderSectionL B (by norm_num) h hs, fun w ↦ by
      rw [coe_toLittleHolderSectionL_apply, toSection_toHolderSectionL]⟩

end SobolevSection

end TauCeti
