/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.Complex.ReImTopology
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Smooth functions on relatively open subsets of the closed upper half-plane

For an open `Ω ⊆ ℂ`, a map that is `Cᵏ` on the relatively open subset `Ω ∩ {z | 0 ≤ z.im}` of the
closed upper half-plane is in the local Sobolev class `TauCeti.MemWkpLoc p (Ω ∩ {z | 0 ≤ z.im}) k`
for every exponent, with `Lᵖ` bounds on compact sets reaching the real axis, since
`Ω ∩ {z | 0 ≤ z.im}` is a set of unique differentiability. Near a point of the real axis such a
map also extends to a `Cᵏ` map across the axis, by
`TauCeti.HalfSpaceExtension.exists_local_contDiff_extension_halfSpace` read in the coordinates
`(im z, re z)`.

## Main declarations

* `TauCeti.exists_contDiffOn_eqOn_inter_setOf_im_nonneg`: near each point, a `Cᵏ` map on
  `Ω ∩ {z | 0 ≤ z.im}` agrees with a map that is `Cᵏ` on an open neighbourhood of the point.
* `TauCeti.exists_contDiffOn_eqOn_inter_setOf_fst_im_nonneg`: the same for maps on relatively open
  subsets `W ∩ {q | 0 ≤ q.1.im}` of `ℂ × E`, whenever `ℝ × (ℝ × E)` has smooth bump functions
  (for instance, for finite-dimensional `E`).
* `IsOpen.measurableSet_inter_setOf_im_nonneg`: such relatively open sets are measurable.
* `ContDiffOn.memWkpLoc_inter_setOf_im_nonneg`: `Cᵏ` maps on `Ω ∩ {z | 0 ≤ z.im}` are in the
  local Sobolev class of order `k` there, as maps that are `Cᵏ` on any set of unique
  differentiability are (`ContDiffOn.memWkpLoc_of_uniqueDiffOn`).
* `TauCeti.exists_forall_hasWeakFDerivOn_upperHalf_eLpNorm_le_of_norm_fderivWithin_le`: bounds on
  the derivatives of a family of `C¹` maps up to the real axis bound their weak derivatives in
  `Lᵖ` on upper halves.
-/

public section

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal

noncomputable section

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} {k : ℕ}

section Product

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Near every point of a relatively open subset `W ∩ {q | 0 ≤ q.1.im}` of `ℂ × E`, a `Cᵏ` map on
it agrees with a map that is `Cᵏ` on an open neighbourhood of the point. The only hypothesis on `E`
is that `ℝ × (ℝ × E)` has smooth bump functions, as it does for finite-dimensional `E`. At a point
with `q.1.im = 0` the extension reflects across `{q | q.1.im = 0}`. This is the form of
`TauCeti.exists_contDiffOn_eqOn_inter_setOf_im_nonneg` for maps that also depend on a point of `E`,
such as the coefficients of a Cauchy-Riemann operator in a boundary chart. -/
theorem exists_contDiffOn_eqOn_inter_setOf_fst_im_nonneg [HasContDiffBump (ℝ × (ℝ × E))]
    {g : ℂ × E → G} {W : Set (ℂ × E)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ k g (W ∩ {q | 0 ≤ q.1.im})) {q₀ : ℂ × E} (hq₀ : q₀ ∈ W ∩ {q | 0 ≤ q.1.im}) :
    ∃ T : Set (ℂ × E), IsOpen T ∧ q₀ ∈ T ∧ ∃ G' : ℂ × E → G, ContDiffOn ℝ k G' T ∧
      EqOn G' g ((W ∩ {q | 0 ≤ q.1.im}) ∩ T) := by
  rcases (mem_ofPred.1 hq₀.2).lt_or_eq with hpos | hzero
  · exact ⟨W ∩ {q | 0 < q.1.im},
      hW.inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)),
      ⟨hq₀.1, hpos⟩, g, hg.mono fun q hq => ⟨hq.1, (mem_ofPred.1 hq.2).le⟩, fun _ _ => rfl⟩
  · have hge : ContDiffOn ℝ k (g ∘ (imReProdEquiv E).symm)
        (HalfSpaceExtension.upperHalfSpace (ℝ × E) ∩ (imReProdEquiv E).symm ⁻¹' W) := by
      refine hg.comp (imReProdEquiv E).symm.contDiff.contDiffOn fun w hw => ⟨hw.2, ?_⟩
      simpa only [mem_ofPred_eq, imReProdEquiv_symm_apply] using
        HalfSpaceExtension.mem_upperHalfSpace.1 hw.1
    have hq₀W : ((0 : ℝ), (q₀.1.re, q₀.2)) ∈ (imReProdEquiv E).symm ⁻¹' W := by
      rw [mem_preimage, hzero, ← imReProdEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact hq₀.1
    obtain ⟨G', hG', hGg⟩ := HalfSpaceExtension.exists_local_contDiff_extension_halfSpace k
      (g ∘ (imReProdEquiv E).symm) (hW.preimage (imReProdEquiv E).symm.continuous) hge _ hq₀W
    obtain ⟨T, hT, hTo, hq₀T⟩ := eventually_nhds_iff.1 hGg
    refine ⟨imReProdEquiv E ⁻¹' T, hTo.preimage (imReProdEquiv E).continuous, ?_,
      G' ∘ imReProdEquiv E, (hG'.comp (imReProdEquiv E).contDiff).contDiffOn, fun q hq => ?_⟩
    · rw [mem_preimage, imReProdEquiv_apply, ← hzero]
      exact hq₀T
    · simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
        hT _ hq.2 (by simpa only [imReProdEquiv_apply] using mem_ofPred.1 hq.1.2)

end Product

/-- Near every point of a relatively open subset `Ω ∩ {z | 0 ≤ z.im}` of the closed upper
half-plane, a `Cᵏ` map on it agrees with a map that is `Cᵏ` on an open neighbourhood of the
point. At a point of the real axis the extension reflects across the axis. This is the case
`E = ℝ` of `TauCeti.exists_contDiffOn_eqOn_inter_setOf_fst_im_nonneg`, applied to `f ∘ Prod.fst`
and restricted to `ℂ × {0}`. -/
theorem exists_contDiffOn_eqOn_inter_setOf_im_nonneg {f : ℂ → F} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ k f (Ω ∩ {z | 0 ≤ z.im})) {x : ℂ}
    (hx : x ∈ Ω ∩ {z | 0 ≤ z.im}) :
    ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ ∃ g : ℂ → F, ContDiffOn ℝ k g W ∧
      EqOn g f ((Ω ∩ {z | 0 ≤ z.im}) ∩ W) := by
  have hfst : ContDiffOn ℝ k (f ∘ Prod.fst) ((Ω ×ˢ (univ : Set ℝ)) ∩ {q | 0 ≤ q.1.im}) :=
    hf.comp contDiffOn_fst fun q hq => ⟨hq.1.1, hq.2⟩
  obtain ⟨T, hTo, hxT, G', hG', hGf⟩ := exists_contDiffOn_eqOn_inter_setOf_fst_im_nonneg
    (hΩ.prod isOpen_univ) hfst (q₀ := (x, 0)) ⟨⟨hx.1, mem_univ _⟩, hx.2⟩
  exact ⟨{z | (z, (0 : ℝ)) ∈ T}, hTo.preimage (continuous_id.prodMk continuous_const), hxT,
    fun z => G' (z, 0), hG'.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz => hz,
    fun z hz => hGf ⟨⟨⟨hz.1.1, mem_univ _⟩, hz.1.2⟩, hz.2⟩⟩

/-- A relatively open subset `Ω ∩ {z | 0 ≤ z.im}` of the closed upper half-plane, for an open
`Ω`, is measurable. -/
theorem _root_.IsOpen.measurableSet_inter_setOf_im_nonneg {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    MeasurableSet (Ω ∩ {z | 0 ≤ z.im}) :=
  hΩ.measurableSet.inter (isClosed_le continuous_const Complex.continuous_im).measurableSet

/-- A map that is `Cᵏ` on a relatively open subset `Ω ∩ {z | 0 ≤ z.im}` of the closed upper
half-plane, for an open `Ω`, is in the local Sobolev class of order `k` there, for every
exponent, with `Lᵖ` bounds reaching the real axis. This is the case of
`ContDiffOn.memWkpLoc_of_uniqueDiffOn` for the set `Ω ∩ {z | 0 ≤ z.im}` of unique
differentiability. -/
theorem _root_.ContDiffOn.memWkpLoc_inter_setOf_im_nonneg [CompleteSpace F] {f : ℂ → F}
    {Ω : Set ℂ} (hf : ContDiffOn ℝ k f (Ω ∩ {z | 0 ≤ z.im})) (hΩ : IsOpen Ω) :
    MemWkpLoc p (Ω ∩ {z | 0 ≤ z.im}) k f :=
  hf.memWkpLoc_of_uniqueDiffOn hΩ.uniqueDiffOn_inter_setOf_im_nonneg

/-- **Gradient bounds up to the real axis bound the weak derivatives in `Lᵖ`.** If the maps `u n`
are `C¹` on `Ω ∩ {0 ≤ im}`, for an open `Ω`, and their derivatives within `{0 ≤ im}` are bounded
on each compact subset of `Ω ∩ {0 ≤ im}` uniformly in `n`, then on the upper half `W⁺` of each
open `W` with compact closure in `Ω` the `u n` have weak derivatives bounded in `Lᵖ(W⁺)`
uniformly in `n`, namely their classical derivatives. This is the derivative hypothesis of the
compactness theorems for the Cauchy–Riemann equation up to the real axis. -/
theorem exists_forall_hasWeakFDerivOn_upperHalf_eLpNorm_le_of_norm_fderivWithin_le
    [CompleteSpace F] {κ : Type*} {Ω : Opens ℂ} {u : κ → ℂ → F}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hb : ∀ C, IsCompact C → C ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} →
      ∃ M, ∀ n, ∀ y ∈ C, ‖fderivWithin ℝ (u n) {z | 0 ≤ z.im} y‖ ≤ M)
    (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ))) (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W.upperHalf (u n) D ∧
      eLpNorm D p (volume.restrict W.upperHalf) ≤ c := by
  obtain ⟨M, hM⟩ := hb (closure (W : Set ℂ) ∩ {z | 0 ≤ z.im})
    (hWc.inter_right (Complex.isClosed_setOfPred_le_im 0)) (inter_subset_inter_left _ hWΩ)
  have hW : (W.upperHalf : Set ℂ) ⊆ closure (W : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    (Opens.coe_upperHalf_subset W).trans (inter_subset_inter_left _ subset_closure)
  obtain ⟨c, hc⟩ := exists_eLpNorm_le_of_ae_norm_le (μ := volume) (F := ℂ →L[ℝ] F) (p := p)
    ((measure_mono (hW.trans inter_subset_left)).trans_lt hWc.measure_lt_top).ne M
  have huW (n : κ) : ContDiffOn ℝ 1 (u n) W.upperHalf :=
    (hu n).mono (hW.trans (inter_subset_inter_left _ hWΩ))
  refine ⟨c, fun n => ⟨fderiv ℝ (u n), (huW n).hasWeakFDerivOn_fderiv, hc _
    (((huW n).continuousOn_fderiv_of_isOpen W.upperHalf.isOpen le_rfl).aestronglyMeasurable
      W.upperHalf.isOpen.measurableSet)
    ((ae_restrict_mem W.upperHalf.isOpen.measurableSet).mono fun z hz => ?_)⟩⟩
  -- Off the real axis the derivative within the half-plane is the derivative.
  rw [← fderivWithin_of_mem_nhds (setOfPred_le_im_mem_nhds (Opens.mem_upperHalf.1 hz).2)]
  exact hM n z (hW hz)

end TauCeti
