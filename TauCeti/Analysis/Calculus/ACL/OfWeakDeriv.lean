/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.WeakDeriv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.ACL.Fubini
import TauCeti.Analysis.Calculus.ACL.Measurable
import TauCeti.Analysis.Calculus.ACL.PartialDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Continuous weakly differentiable maps are `ACL`

Let `Ω ⊆ ℝⁿ` be open and `u : ℝⁿ → F` continuous on `Ω`, with values in a Banach space `F`. If
`u` has a weak derivative `g` on `Ω` in the direction of the `i`-th basis vector `eᵢ`, then on every
closed coordinate box `Q = Π_j [a_j, b_j] ⊆ Ω`, along almost every segment of `Q` parallel to
`eᵢ`, the function `g` is integrable and `u` is the primitive of `g`
(`TauCeti.HasWeakLineDerivOn.ae_eq_add_intervalIntegral_lineFunction`). Consequently:

* `u` is `ACL` on `Ω` as soon as it has a weak derivative in every coordinate direction
  (`TauCeti.isACLOn_of_forall_hasWeakLineDerivOn`, `TauCeti.HasWeakFDerivOn.isACLOn`);
* the weak derivative in the direction `eᵢ` is almost everywhere the classical partial derivative
  `∂ᵢu = lineDeriv ℝ u · eᵢ` (`TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv_of_continuousOn`), so a
  weak derivative `Du` of `u` is almost everywhere the formal derivative `u'`
  (`TauCeti.HasWeakFDerivOn.ae_eq_formalDeriv`), and for finite-dimensional `F` the partial
  derivatives `∂ᵢu(x)` exist and equal `Du(x) eᵢ` at almost every `x ∈ Ω`
  (`TauCeti.HasWeakFDerivOn.ae_hasLineDerivAt`);
* for `1 ≤ p` and finite-dimensional `F`, a map continuous on `Ω` is `ACL^p` on `Ω` if and only if
  it has a weak derivative that lies in `L^p` on every compact subset of `Ω`
  (`TauCeti.isACLpOn_iff_exists_hasWeakFDerivOn`). The forward implication is
  `TauCeti.IsACLpOn.hasWeakFDerivOn_formalDeriv`.

## Proof

Split off the `i`-th coordinate of `ℝⁿ` (`TauCeti.euclideanSpaceEquivProd`), writing points of
`Q` as `(t, y)` with `t ∈ [aᵢ, bᵢ]` and `y` in the face `Π_{j ≠ i} [a_j, b_j]`. Testing the weak
identity against products `φ(y) ψ(t)` and applying Fubini's theorem shows, for each fixed test
function `ψ` on `(aᵢ, bᵢ)`, that `∫ ψ'(t) u(t, y) dt = -∫ ψ(t) g(t, y) dt` for almost every `y`,
by the fundamental lemma of the calculus of variations in `y`
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). Countably many `ψ` are enough: the
antiderivatives of the differences `ρ_k(s - ·) - ρ_k(s' - ·)` of normalized bumps of radius
`1 / (k + 1)` centred at rational points `s, s'`
(`ContDiff.exists_contDiff_deriv_eq_of_integral_eq_zero`). On a line where all of them satisfy
the identity, the continuous function `w = u(·, y) - ∫_{aᵢ}^· g(·, y)` has
`∫ (ρ_k(s - ·) - ρ_k(s' - ·)) w = 0`, and letting `k → ∞`
(`ContDiffBump.convolution_tendsto_right`) gives `w(s) = w(s')`, so `w` is constant on
`[aᵢ, bᵢ]`. The primitive is absolutely continuous, which gives `ACL`, and differentiable almost
everywhere with derivative `g(·, y)` by Lebesgue's differentiation theorem, which identifies `g`
with `∂ᵢu` after a second application of Fubini's theorem.

## References

* J. Väisälä, *Lectures on n-dimensional quasiconformal mappings*, Lecture Notes in Math. 229,
  Springer, 1971, Chapter 3.
* S. Rickman, *Quasiregular mappings*, Ergeb. Math. Grenzgeb. (3) 26, Springer, 1993,
  Chapter I.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology ContDiff Convolution
open ContDiffBump (shrinking tendsto_rOut_shrinking)

noncomputable section

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Averages against bumps on the line -/

/-- The difference `t ↦ ρ_k(s - t) - ρ_k(s' - t)` of the normalized bumps
`ρ_k = ContDiffBump.shrinking one_pos k` of radius `1 / (k + 1)` centred at `s` and `s'`: a smooth
function of integral `0`. -/
private def bumpDiff (k : ℕ) (s s' t : ℝ) : ℝ :=
  (shrinking (c := (0 : ℝ)) one_pos k).normed volume (s - t) -
    (shrinking (c := (0 : ℝ)) one_pos k).normed volume (s' - t)

private theorem contDiff_bumpDiff (k : ℕ) (s s' : ℝ) : ContDiff ℝ ∞ (bumpDiff k s s') :=
  ((shrinking (c := (0 : ℝ)) one_pos k).contDiff_normed.comp
    (contDiff_const.sub contDiff_id)).sub
    ((shrinking (c := (0 : ℝ)) one_pos k).contDiff_normed.comp (contDiff_const.sub contDiff_id))

private theorem integral_bumpDiff (k : ℕ) (s s' : ℝ) : ∫ t, bumpDiff k s s' t = 0 := by
  have hi (c : ℝ) :
      Integrable fun t ↦ (shrinking (c := (0 : ℝ)) one_pos k).normed volume (c - t) :=
    (shrinking (c := (0 : ℝ)) one_pos k).integrable_normed.comp_sub_left c
  simp only [bumpDiff]
  rw [integral_sub (hi s) (hi s'), integral_sub_left_eq_self, integral_sub_left_eq_self, sub_self]

/-- A smooth function supported in `(α, β)` that is an antiderivative of the bump difference
whenever the bump difference is supported in `(α, β)`. -/
private theorem exists_deriv_eq_bumpDiff (α β : ℝ) (k : ℕ) (s s' : ℝ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo α β ∧
      (tsupport (bumpDiff k s s') ⊆ Ioo α β → deriv ψ = bumpDiff k s s') := by
  by_cases h : tsupport (bumpDiff k s s') ⊆ Ioo α β
  · obtain ⟨ψ, h₁, h₂, h₃⟩ :=
      (contDiff_bumpDiff k s s').exists_contDiff_deriv_eq_of_integral_eq_zero h
        (integral_bumpDiff k s s')
    exact ⟨ψ, h₁, h₂, fun _ ↦ h₃⟩
  · exact ⟨0, contDiff_const, by simp, fun h' ↦ absurd h' h⟩

/-- For `s, s' ∈ (α, β)` and `k` large, the bump difference is supported in `(α, β)`. -/
private theorem eventually_tsupport_bumpDiff_subset {α β s s' : ℝ} (hs : s ∈ Ioo α β)
    (hs' : s' ∈ Ioo α β) : ∀ᶠ k in atTop, tsupport (bumpDiff k s s') ⊆ Ioo α β := by
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ioo_mem_nhds hs.1 hs.2)
  obtain ⟨ε', hε', hεs'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ioo_mem_nhds hs'.1 hs'.2)
  filter_upwards [(tendsto_rOut_shrinking (c := (0 : ℝ)) one_pos).eventually
    (ge_mem_nhds (lt_min hε hε'))] with k hk
  have hsupp (c : ℝ) :
      Function.support (fun t ↦ (shrinking (c := (0 : ℝ)) one_pos k).normed volume (c - t)) ⊆
        Metric.closedBall c (min ε ε') := fun t ht ↦ by
    have h := (shrinking (c := (0 : ℝ)) one_pos k).support_normed_eq (μ := volume) ▸
      Function.mem_support.2 ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_sub_comm] at h
    exact Metric.mem_closedBall.2 (h.le.trans hk)
  refine (closure_minimal ((Function.support_sub _ _).trans (union_subset_union (hsupp s)
    (hsupp s'))) (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)).trans
    (union_subset ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hεs)
      ((Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hεs'))

/-- Averages against the bumps `ρ_k` centred at `c` recover the value at `c` of a locally
integrable function continuous at `c`. -/
private theorem tendsto_integral_shrinking_smul [CompleteSpace F] {w : ℝ → F}
    (hw : LocallyIntegrable w) {c : ℝ} (hc : ContinuousAt w c) :
    Tendsto (fun k ↦ ∫ t, (shrinking (c := (0 : ℝ)) one_pos k).normed volume (c - t) • w t)
      atTop (𝓝 (w c)) := by
  have := ContDiffBump.convolution_tendsto_right (μ := volume) (g := fun _ ↦ w)
    (k := fun _ ↦ c) (φ := shrinking one_pos) (tendsto_rOut_shrinking one_pos)
    (Eventually.of_forall fun _ ↦ hw.aestronglyMeasurable) (hc.tendsto.comp tendsto_snd)
    tendsto_const_nhds
  simpa [convolution_eq_swap] using this

/-- A function continuous on `[α, β]` whose integrals against the bump differences centred at
rational points of `(α, β)` eventually vanish is constant on `[α, β]`. -/
private theorem eq_of_forall_integral_bumpDiff_smul_eq_zero [CompleteSpace F] {α β : ℝ}
    (hαβ : α < β) {w : ℝ → F} (hw : ContinuousOn w (Icc α β)) (hwi : LocallyIntegrable w)
    (h : ∀ s s' : ℚ, (s : ℝ) ∈ Ioo α β → (s' : ℝ) ∈ Ioo α β →
      ∀ᶠ k in atTop, ∫ t, bumpDiff k s s' t • w t = 0) :
    ∀ t ∈ Icc α β, w t = w α := by
  -- `w` takes the same value at any two rational points of `(α, β)`.
  have hrat (s s' : ℚ) (hs : (s : ℝ) ∈ Ioo α β) (hs' : (s' : ℝ) ∈ Ioo α β) : w s = w s' := by
    have hc (r : ℚ) (hr : (r : ℝ) ∈ Ioo α β) := tendsto_integral_shrinking_smul hwi
      ((hw.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))
    have hint (c : ℝ) (k : ℕ) :
        Integrable fun t ↦ (shrinking (c := (0 : ℝ)) one_pos k).normed volume (c - t) • w t :=
      hwi.integrable_smul_left_of_hasCompactSupport
        ((shrinking (c := (0 : ℝ)) one_pos k).continuous_normed.comp
          (continuous_const.sub continuous_id))
        ((shrinking (c := (0 : ℝ)) one_pos k).hasCompactSupport_normed.comp_homeomorph
          ((Homeomorph.subLeft c)))
    rw [← sub_eq_zero]
    refine tendsto_nhds_unique ((hc s hs).sub (hc s' hs')) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h s s' hs hs'] with k hk
    rw [← hk, ← integral_sub (hint s k) (hint s' k)]
    simp [bumpDiff, sub_smul]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℚ, (s₀ : ℝ) ∈ Ioo α β :=
    let ⟨q, h₁, h₂⟩ := exists_rat_btwn hαβ
    ⟨q, h₁, h₂⟩
  -- The rational points of `(α, β)` are dense in `[α, β]`.
  have heq : EqOn w (fun _ ↦ w s₀) (Icc α β) := by
    refine EqOn.of_subset_closure (s := Ioo α β ∩ range ((↑) : ℚ → ℝ)) ?_ hw continuousOn_const
      (inter_subset_left.trans Ioo_subset_Icc_self) ?_
    · rintro _ ⟨ht, s, rfl⟩
      exact hrat s s₀ ht hs₀
    · rw [← closure_Ioo hαβ.ne, ← closure_closure (s := Ioo α β ∩ _)]
      exact closure_mono (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
  intro t ht
  rw [heq ht, heq (left_mem_Icc.2 hαβ.le)]

/-- **The fundamental theorem of calculus from countably many tests.** Let `v` be continuous on
`[α, β]` and integrable, and `G` integrable. If, for rational `s, s' ∈ (α, β)` and all large `k`,
some antiderivative `ψ` of the bump difference, supported in `(α, β)`, satisfies the weak identity
`∫ ψ' v = -∫ ψ G`, then `v` is the primitive of `G` on `[α, β]`. -/
private theorem eq_add_intervalIntegral_of_forall_bumpDiff [CompleteSpace F] {α β : ℝ}
    (hαβ : α < β) {v G : ℝ → F} (hv : ContinuousOn v (Icc α β)) (hvi : Integrable v)
    (hG : Integrable G)
    (h : ∀ s s' : ℚ, (s : ℝ) ∈ Ioo α β → (s' : ℝ) ∈ Ioo α β → ∀ᶠ k in atTop,
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo α β ∧ deriv ψ = bumpDiff k s s' ∧
        (∫ t, deriv ψ t • v t) + ∫ t, ψ t • G t = 0) :
    ∀ t ∈ Icc α β, v t = v α + ∫ r in α..t, G r := by
  have hP : Continuous fun t ↦ ∫ r in α..t, G r := hG.continuous_primitive α
  have hPw := hasWeakLineDerivOn_intervalIntegral_left (a := α) (b := β) hG.integrableOn
  have hW := eq_of_forall_integral_bumpDiff_smul_eq_zero (w := fun t ↦ v t - ∫ r in α..t, G r) hαβ
    (hv.sub hP.continuousOn) (hvi.locallyIntegrable.sub hP.locallyIntegrable) fun s s' hs hs' ↦ by
      filter_upwards [h s s' hs hs'] with k ⟨ψ, hψ, hψs, hψd, hid⟩
      have hψc : HasCompactSupport ψ :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
      have hd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
      have hPid := (hasWeakLineDerivOn_iff hPw.locallyIntegrableOn
        hPw.locallyIntegrableOn_deriv).1 hPw ψ hψ hψc hψs
      simp only [lineDeriv_one] at hPid
      rw [← hψd]
      simp only [smul_sub]
      rw [integral_sub (hvi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hd
        hψc.deriv) (hP.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hd hψc.deriv),
        hPid, sub_neg_eq_add]
      exact hid
  intro t ht
  have := hW t ht
  simp only [intervalIntegral.integral_same, sub_zero] at this
  rw [← this, sub_add_cancel]

section Box

variable {m : ℕ} {u g : EuclideanSpace ℝ (Fin (m + 1)) → F}
  {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {i : Fin (m + 1)} {a b : Fin (m + 1) → ℝ}

/-- The face `Π_{j ≠ i} [a_j, b_j]` of the box `Π_j [a_j, b_j]` orthogonal to `eᵢ`. -/
local notation "face" => Icc (fun k ↦ a (Fin.succAbove i k)) (fun k ↦ b (Fin.succAbove i k))

/-- The open face `Π_{j ≠ i} (a_j, b_j)`. -/
local notation "openFace" =>
  Set.pi univ fun k ↦ Ioo (a (Fin.succAbove i k)) (b (Fin.succAbove i k))

/-! ### Fubini's theorem on a box -/

/-- The coordinates `((x_j)_{j ≠ i}, xᵢ)` of a point of a box carry the restricted volume to the
product of the restricted volumes of the face and of the side `[aᵢ, bᵢ]`. -/
private theorem map_restrict_coordinateBox :
    (volume.restrict (coordinateBox a b)).map
        ((euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm) =
      (volume.restrict face).prod (volume.restrict (Icc (a i) (b i))) := by
  set e := (euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (Measure.measurePreserving_swap).comp (measurePreserving_euclideanSpaceEquivProd i)
  have hpre : e ⁻¹' (face ×ˢ Icc (a i) (b i)) = coordinateBox a b := by
    ext x
    simp [e, MeasurableEquiv.prodComm, mem_coordinateBox, Fin.forall_iff_succAbove i, and_comm,
      Pi.le_def, forall_and, Fin.removeNth]
  rw [Measure.prod_restrict, ← hmp.map_eq,
    Measure.restrict_map e.measurable (measurableSet_Icc.prod measurableSet_Icc), hpre]

/-- An almost-everywhere statement on a box holds, over almost every point of the face, at almost
every point of the segment through it. -/
private theorem ae_ae_of_ae_restrict_coordinateBox {P : EuclideanSpace ℝ (Fin (m + 1)) → Prop}
    (h : ∀ᵐ x ∂volume.restrict (coordinateBox a b), P x) :
    ∀ᵐ y ∂volume.restrict face, ∀ᵐ t ∂volume.restrict (Icc (a i) (b i)),
      P ((euclideanSpaceEquivProd i).symm (t, y)) := by
  set e := (euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm
  have hsymm (q : (Fin m → ℝ) × ℝ) : e.symm q = (euclideanSpaceEquivProd i).symm (q.2, q.1) := rfl
  have : ∀ᵐ q ∂(volume.restrict (coordinateBox a b)).map e, P (e.symm q) :=
    e.measurableEmbedding.ae_map_iff.2 (by simpa using h)
  rw [map_restrict_coordinateBox] at this
  simpa only [hsymm] using Measure.ae_ae_of_ae_prod this

/-- A measurable property holding, over almost every point of the face, at almost every point of
the segment through it, holds almost everywhere on the box. -/
private theorem ae_restrict_coordinateBox_of_ae_ae {P : EuclideanSpace ℝ (Fin (m + 1)) → Prop}
    (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ y ∂volume.restrict face, ∀ᵐ t ∂volume.restrict (Icc (a i) (b i)),
      P ((euclideanSpaceEquivProd i).symm (t, y))) :
    ∀ᵐ x ∂volume.restrict (coordinateBox a b), P x := by
  set e := (euclideanSpaceEquivProd i).trans MeasurableEquiv.prodComm
  have hsymm (q : (Fin m → ℝ) × ℝ) : e.symm q = (euclideanSpaceEquivProd i).symm (q.2, q.1) := rfl
  have : ∀ᵐ q ∂(volume.restrict (coordinateBox a b)).map e, P (e.symm q) := by
    rw [map_restrict_coordinateBox,
      Measure.ae_prod_iff_ae_ae (p := fun q ↦ P (e.symm q)) (hP.preimage e.symm.measurable)]
    simpa only [hsymm] using h
  simpa using e.measurableEmbedding.ae_map_iff.1 this

/-! ### The weak identity along coordinate lines -/

/-- The coordinates `(x_j)_{j ≠ i}` of a point of `ℝⁿ⁺¹` depend smoothly on it. -/
private theorem contDiff_removeNth_ofLp (i : Fin (m + 1)) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ i.removeNth (WithLp.ofLp x) :=
  contDiff_pi.2 fun k ↦ by
    simpa [Fin.removeNth] using (EuclideanSpace.proj (𝕜 := ℝ) (i.succAbove k)).contDiff

omit [NormedSpace ℝ F] in
/-- A function integrable on `ℝⁿ⁺¹` is integrable in the coordinates `(t, y)`. -/
private theorem integrable_comp_euclideanSpaceEquivProd_symm
    {w : EuclideanSpace ℝ (Fin (m + 1)) → F} (hw : Integrable w) :
    Integrable (fun p : ℝ × (Fin m → ℝ) ↦ w ((euclideanSpaceEquivProd i).symm p))
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact ((measurePreserving_euclideanSpaceEquivProd i).symm.integrable_comp_emb
    (euclideanSpaceEquivProd i).symm.measurableEmbedding).2 hw

omit [NormedSpace ℝ F] in
/-- Over a point `y` of the face, the cut-off of `f` to the box, read along the line through `y`,
is the cut-off of the line function to the side `[aᵢ, bᵢ]`. -/
private theorem indicator_coordinateBox_symm_apply {y : Fin m → ℝ} (hy : y ∈ face)
    (f : EuclideanSpace ℝ (Fin (m + 1)) → F) (t : ℝ) :
    (coordinateBox a b).indicator f ((euclideanSpaceEquivProd i).symm (t, y)) =
      (Icc (a i) (b i)).indicator (fun t ↦ f ((euclideanSpaceEquivProd i).symm (t, y))) t := by
  by_cases ht : t ∈ Icc (a i) (b i)
  · rw [indicator_of_mem ht, indicator_of_mem]
    rw [euclideanSpaceEquivProd_symm_apply, toLp_insertNth_mem_coordinateBox_iff]
    exact ⟨ht, hy⟩
  · rw [indicator_of_notMem ht, indicator_of_notMem]
    rw [euclideanSpaceEquivProd_symm_apply, toLp_insertNth_mem_coordinateBox_iff]
    exact fun h ↦ ht h.1

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The line function through the point with `i`-th coordinate `t₀` and other coordinates `y`. -/
private theorem lineFunction_toLp_insertNth (f : EuclideanSpace ℝ (Fin (m + 1)) → F)
    (y : Fin m → ℝ) (t₀ : ℝ) :
    lineFunction f (WithLp.toLp 2 (i.insertNth t₀ y)) i =
      fun t ↦ f ((euclideanSpaceEquivProd i).symm (t, y)) := by
  funext t
  rw [lineFunction_apply, euclideanSpaceEquivProd_symm_apply,
    EuclideanSpace.toLp_insertNth_eq_add_sub_smul_single i t₀ t y]

/-- Moving along `eᵢ` from the point `(t, y)` by `s` gives the point `(t + s, y)`. -/
private theorem euclideanSpaceEquivProd_symm_add_smul_single (y : Fin m → ℝ) (t s : ℝ) :
    (euclideanSpaceEquivProd i).symm (t, y) + s • EuclideanSpace.single i 1 =
      (euclideanSpaceEquivProd i).symm (t + s, y) := by
  rw [euclideanSpaceEquivProd_symm_eq_add_smul_single,
    euclideanSpaceEquivProd_symm_eq_add_smul_single, add_assoc, add_smul]

/-- The partial derivative in the direction `eᵢ` of `x ↦ φ((x_j)_{j ≠ i}) ψ(xᵢ)`. -/
private theorem lineDeriv_mul_removeNth {φ : (Fin m → ℝ) → ℝ} {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    lineDeriv ℝ (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ φ (i.removeNth (WithLp.ofLp x)) * ψ (x i))
        x (EuclideanSpace.single i 1) =
      φ (i.removeNth (WithLp.ofLp x)) * deriv ψ (x i) := by
  have hrem (t : ℝ) : i.removeNth (WithLp.ofLp x + t • Pi.single i 1) =
      i.removeNth (WithLp.ofLp x) := by
    ext k
    simp [Fin.removeNth, Fin.succAbove_ne]
  have : (fun t : ℝ ↦ φ (i.removeNth (WithLp.ofLp (x + t • EuclideanSpace.single i 1))) *
      ψ ((x + t • EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin (m + 1))) i)) =
        fun t ↦ φ (i.removeNth (WithLp.ofLp x)) * ψ (x i + t) := by
    funext t
    simp [hrem]
  simp only [lineDeriv]
  rw [this, deriv_const_mul _ (by fun_prop), deriv_comp_const_add, add_zero]

/-- **The weak identity against a product test function.** For test functions `φ` on the open
face and `ψ` on `(aᵢ, bᵢ)`, the weak identity of `g` as the derivative of `u` along `eᵢ`, tested
against `x ↦ φ((x_j)_{j ≠ i}) ψ(xᵢ)`, with `u` and `g` cut off outside the box. -/
private theorem HasWeakLineDerivOn.integral_mul_smul_indicator_eq_neg
    (hg : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1))
    (hQ : coordinateBox a b ⊆ Ω) {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ openFace) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Ioo (a i) (b i)) :
    ∫ x, (φ (i.removeNth (WithLp.ofLp x)) * deriv ψ (x i)) • (coordinateBox a b).indicator u x =
      -∫ x, (φ (i.removeNth (WithLp.ofLp x)) * ψ (x i)) • (coordinateBox a b).indicator g x := by
  have := hg.completeSpace
  set Q := coordinateBox a b
  set Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ φ (i.removeNth (WithLp.ofLp x)) * ψ (x i)
  -- `Φ` is supported in the closed set `C` of points over `tsupport φ` and `tsupport ψ`, in `Q`.
  set C : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x | i.removeNth (WithLp.ofLp x) ∈ tsupport φ ∧ x i ∈ tsupport ψ}
  have hCQ : C ⊆ Q := fun x hx ↦ mem_coordinateBox.2 ((Fin.forall_iff_succAbove i).2
    ⟨Ioo_subset_Icc_self (hψs hx.2), fun k ↦ Ioo_subset_Icc_self (hφs hx.1 k (mem_univ k))⟩)
  have hC : IsClosed C :=
    ((isClosed_tsupport φ).preimage (contDiff_removeNth_ofLp i).continuous).inter
      ((isClosed_tsupport ψ).preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
  have hΦC : tsupport Φ ⊆ C := closure_minimal (fun x hx ↦ ⟨subset_tsupport _
    (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩) hC
  have hΦ : ContDiff ℝ ∞ Φ := (hφ.comp (contDiff_removeNth_ofLp i)).mul
    (hψ.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  have hΦc : HasCompactSupport Φ := (isCompact_coordinateBox a b).of_isClosed_subset
    (isClosed_tsupport Φ) (hΦC.trans hCQ)
  have hline := lineDeriv_mul_removeNth (φ := φ) (i := i) (hψ.differentiable (by simp))
  have hid := (hasWeakLineDerivOn_iff hg.locallyIntegrableOn hg.locallyIntegrableOn_deriv).1 hg Φ
    hΦ hΦc (hΦC.trans (hCQ.trans hQ))
  -- Off `Q` the test function and its partial derivative vanish, so the cut-offs change nothing.
  have hout (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∉ Q) :
      φ (i.removeNth (WithLp.ofLp x)) * deriv ψ (x i) = 0 ∧ Φ x = 0 := by
    have hxC : x ∉ C := fun h ↦ hx (hCQ h)
    refine ⟨?_, image_eq_zero_of_notMem_tsupport fun h ↦ hxC (hΦC h)⟩
    by_cases h₁ : i.removeNth (WithLp.ofLp x) ∈ tsupport φ
    · rw [Function.notMem_support.1 fun h ↦ hxC ⟨h₁, support_deriv_subset h⟩, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h₁, zero_mul]
  calc ∫ x, (φ (i.removeNth (WithLp.ofLp x)) * deriv ψ (x i)) • Q.indicator u x
      = ∫ x, lineDeriv ℝ Φ x (EuclideanSpace.single i 1) • u x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ Q
        · rw [indicator_of_mem hx, hline]
        · rw [indicator_of_notMem hx, smul_zero, hline, (hout x hx).1, zero_smul]
    _ = -∫ x, Φ x • g x := hid
    _ = _ := by
        refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
        dsimp only
        by_cases hx : x ∈ Q
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, smul_zero, (hout x hx).2, zero_smul]

/-- **The weak identity on almost every line, for one test function.** For a test function `ψ`
on `(aᵢ, bᵢ)`, over almost every point `y` of the open face, `∫ ψ'(t) u(t, y) dt` and
`∫ ψ(t) g(t, y) dt` add up to `0`, with `u` and `g` cut off outside the box. -/
private theorem HasWeakLineDerivOn.ae_integral_deriv_smul_add_integral_smul_eq_zero
    (hg : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1))
    (hu : ContinuousOn u (coordinateBox a b)) (hQ : coordinateBox a b ⊆ Ω) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Ioo (a i) (b i)) :
    ∀ᵐ y, y ∈ openFace →
      (∫ t, deriv ψ t • (coordinateBox a b).indicator u ((euclideanSpaceEquivProd i).symm (t, y))) +
        ∫ t, ψ t • (coordinateBox a b).indicator g ((euclideanSpaceEquivProd i).symm (t, y)) =
          0 := by
  have := hg.completeSpace
  set Q := coordinateBox a b
  have hQc := isCompact_coordinateBox a b
  have huQ : Integrable (Q.indicator u) := (integrable_indicator_iff
    (measurableSet_coordinateBox a b)).2 (hu.integrableOn_compact hQc)
  have hgQ : Integrable (Q.indicator g) := (integrable_indicator_iff
    (measurableSet_coordinateBox a b)).2
    (hg.locallyIntegrableOn_deriv.integrableOn_compact_subset hQ hQc)
  have hψc : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  -- The integrands `ψ'(xᵢ) u(x)` and `ψ(xᵢ) g(x)`, cut off outside `Q`, are integrable.
  obtain ⟨C₁, hC₁⟩ := hψ'.bounded_above_of_compact_support hψc.deriv
  obtain ⟨C₂, hC₂⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hw₁ : Integrable fun x ↦ deriv ψ (x i) • Q.indicator u x :=
    huQ.bdd_smul C₁ (hψ'.comp hproj).aestronglyMeasurable (ae_of_all _ fun _ ↦ hC₁ _)
  have hw₂ : Integrable fun x ↦ ψ (x i) • Q.indicator g x :=
    hgQ.bdd_smul C₂ (hψ.continuous.comp hproj).aestronglyMeasurable (ae_of_all _ fun _ ↦ hC₂ _)
  have he (p : ℝ × (Fin m → ℝ)) : (euclideanSpaceEquivProd i).symm p i = p.1 := by simp
  have h₁ := integrable_comp_euclideanSpaceEquivProd_symm (i := i) hw₁
  have h₂ := integrable_comp_euclideanSpaceEquivProd_symm (i := i) hw₂
  simp only [he] at h₁ h₂
  refine (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
    ).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((h₁.integral_prod_right.add h₂.integral_prod_right).locallyIntegrable.locallyIntegrableOn _)
    fun φ hφ hφc hφs ↦ ?_
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  -- Write each integral over the face as an integral over `ℝⁿ⁺¹`.
  have hfub {w : EuclideanSpace ℝ (Fin (m + 1)) → F} (hw : Integrable w) :
      ∫ y, φ y • ∫ t, w ((euclideanSpaceEquivProd i).symm (t, y)) =
        ∫ x, φ (i.removeNth (WithLp.ofLp x)) • w x := by
    have hint : Integrable fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        φ (i.removeNth (WithLp.ofLp x)) • w x := hw.bdd_smul Cφ
      (hφ.continuous.comp (contDiff_removeNth_ofLp i).continuous).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hCφ _)
    rw [integral_eq_integral_euclideanSpaceEquivProd_symm i hint]
    simp [← integral_smul]
  have hφb {w : (Fin m → ℝ) → F} (hw : Integrable w) : Integrable fun y ↦ φ y • w y :=
    hw.bdd_smul Cφ hφ.continuous.aestronglyMeasurable (ae_of_all _ hCφ)
  simp only [smul_add]
  rw [integral_add (hφb h₁.integral_prod_right) (hφb h₂.integral_prod_right)]
  have k₁ := hfub hw₁
  have k₂ := hfub hw₂
  simp only [he] at k₁ k₂
  rw [k₁, k₂, eq_neg_iff_add_eq_zero.1]
  simpa only [smul_smul] using hg.integral_mul_smul_indicator_eq_neg hQ hφ hφs hψ hψs

/-- **The fundamental theorem of calculus on almost every line of a box, in coordinates.** Over
almost every point `y` of the face, `g(·, y)` is integrable on `[aᵢ, bᵢ]` and `u(·, y)` is its
primitive there. -/
private theorem HasWeakLineDerivOn.ae_face_eq_add_intervalIntegral
    (hg : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1))
    (hu : ContinuousOn u (coordinateBox a b)) (hab : a i < b i) (hQ : coordinateBox a b ⊆ Ω) :
    ∀ᵐ y ∂volume.restrict face,
      IntegrableOn (fun t ↦ g ((euclideanSpaceEquivProd i).symm (t, y))) (Icc (a i) (b i)) ∧
        ∀ t ∈ Icc (a i) (b i), u ((euclideanSpaceEquivProd i).symm (t, y)) =
          u ((euclideanSpaceEquivProd i).symm (a i, y)) +
            ∫ r in a i..t, g ((euclideanSpaceEquivProd i).symm (r, y)) := by
  have := hg.completeSpace
  set Q := coordinateBox a b with hQdef
  -- The tests: antiderivatives, supported in `(aᵢ, bᵢ)`, of the bump differences.
  choose ψ hψ hψs hψd using fun p : ℚ × ℚ × ℕ ↦ exists_deriv_eq_bumpDiff (a i) (b i) p.2.2 p.1 p.2.1
  -- Over almost every point of the open face, `g` is integrable along the line and every test of
  -- the family satisfies the weak identity there.
  have hgood : ∀ᵐ y, y ∈ openFace →
      Integrable (fun t ↦ Q.indicator g ((euclideanSpaceEquivProd i).symm (t, y))) ∧
        ∀ p, (∫ t, deriv (ψ p) t • Q.indicator u ((euclideanSpaceEquivProd i).symm (t, y))) +
          ∫ t, ψ p t • Q.indicator g ((euclideanSpaceEquivProd i).symm (t, y)) = 0 := by
    filter_upwards [(integrable_comp_euclideanSpaceEquivProd_symm (i := i)
        ((integrable_indicator_iff (measurableSet_coordinateBox a b)).2
          (hg.locallyIntegrableOn_deriv.integrableOn_compact_subset hQ
            (isCompact_coordinateBox a b)))).prod_left_ae,
      ae_all_iff.2 fun p ↦
        hg.ae_integral_deriv_smul_add_integral_smul_eq_zero hu hQ (hψ p) (hψs p)] with y h₁ h₂ hy
    exact ⟨h₁, fun p ↦ h₂ p hy⟩
  have hUI : (openFace : Set (Fin m → ℝ)) =ᵐ[volume] face := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [← ae_restrict_congr_set hUI,
    ae_restrict_iff' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
  filter_upwards [hgood] with y hy hyU
  obtain ⟨hgy, hyp⟩ := hy hyU
  have hyface : y ∈ face :=
    ⟨fun k ↦ (hyU k (mem_univ k)).1.le, fun k ↦ (hyU k (mem_univ k)).2.le⟩
  have hline : Continuous fun t : ℝ ↦ (euclideanSpaceEquivProd i).symm (t, y) := by
    simp_rw [euclideanSpaceEquivProd_symm_eq_add_smul_single]
    fun_prop
  have hucont : ContinuousOn (fun t ↦ u ((euclideanSpaceEquivProd i).symm (t, y)))
      (Icc (a i) (b i)) :=
    hu.comp hline.continuousOn fun t ht ↦ by
      rw [euclideanSpaceEquivProd_symm_apply, toLp_insertNth_mem_coordinateBox_iff]
      exact ⟨ht, hyface⟩
  simp only [hQdef, indicator_coordinateBox_symm_apply hyface] at hgy hyp
  have hint := (integrable_indicator_iff measurableSet_Icc).1 hgy
  refine ⟨hint, fun t ht ↦ ?_⟩
  have key := eq_add_intervalIntegral_of_forall_bumpDiff hab
    (hucont.congr fun t ht ↦ indicator_of_mem ht _)
    ((integrable_indicator_iff measurableSet_Icc).2 (hucont.integrableOn_Icc)) hgy
    (fun s s' hs hs' ↦ by
      filter_upwards [eventually_tsupport_bumpDiff_subset hs hs'] with k hk
      exact ⟨ψ (s, s', k), hψ _, hψs _, hψd _ hk, hyp _⟩) t ht
  rw [indicator_of_mem ht, indicator_of_mem (left_mem_Icc.2 hab.le)] at key
  rw [key, intervalIntegral.integral_congr fun r hr ↦ indicator_of_mem
    (uIcc_subset_Icc (left_mem_Icc.2 hab.le) ht hr) _]

end Box

section Main

variable {n : ℕ} {u g : EuclideanSpace ℝ (Fin n) → F} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {i : Fin n} {a b : Fin n → ℝ}

/-- **The fundamental theorem of calculus on almost every line of a box.** Let `u` have weak
derivative `g` on `Ω` in the direction `eᵢ`, and let `u` be continuous on a closed coordinate box
`Q = Π_j [a_j, b_j] ⊆ Ω`. Along the segment of `Q` parallel to `eᵢ` through almost every point
`x ∈ Q`, the function `g` is integrable on `[aᵢ, bᵢ]` and `u` is its primitive. -/
theorem HasWeakLineDerivOn.ae_eq_add_intervalIntegral_lineFunction
    (hg : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1))
    (hu : ContinuousOn u (coordinateBox a b)) (hQ : coordinateBox a b ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict (coordinateBox a b),
      IntegrableOn (lineFunction g x i) (Icc (a i) (b i)) ∧
        ∀ t ∈ Icc (a i) (b i), lineFunction u x i t =
          lineFunction u x i (a i) + ∫ r in a i..t, lineFunction g x i r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rcases lt_or_ge (a i) (b i) with hab | hab
  swap
  · simp [Measure.restrict_eq_zero.2 (volume_coordinateBox_eq_zero hab)]
  rw [ae_restrict_coordinateBox_iff_ae_face hab (fun x t ↦ by rw [lineFunction_add_smul_single,
    lineFunction_add_smul_single]) (a i)]
  filter_upwards [hg.ae_face_eq_add_intervalIntegral hu hab hQ] with y hy
  simpa only [lineFunction_toLp_insertNth] using hy

/-- **Continuous weakly differentiable maps are absolutely continuous on lines.** If `u` has a
weak derivative on `Ω` in the direction `eᵢ` and is continuous on a closed coordinate box
`Q ⊆ Ω`, then the line function of `u` in the direction `eᵢ` is absolutely continuous on
`[aᵢ, bᵢ]` through almost every point of `Q`. -/
theorem HasWeakLineDerivOn.ae_absolutelyContinuousOnInterval_lineFunction
    (hg : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1))
    (hu : ContinuousOn u (coordinateBox a b)) (hQ : coordinateBox a b ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict (coordinateBox a b),
      AbsolutelyContinuousOnInterval (lineFunction u x i) (a i) (b i) := by
  rcases lt_or_ge (a i) (b i) with hab | hab
  swap
  · simp [Measure.restrict_eq_zero.2 (volume_coordinateBox_eq_zero hab)]
  filter_upwards [hg.ae_eq_add_intervalIntegral_lineFunction hu hQ] with x ⟨hint, hftc⟩
  refine ((LipschitzWith.const (lineFunction u x i (a i))
    ).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hint
      ).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab.le] at ht
  exact (hftc t ht).symm

/-- **Continuous weakly differentiable maps are `ACL`.** A map continuous on the open set `Ω` with
a weak derivative on `Ω` in every coordinate direction is `ACL` on `Ω`. -/
theorem isACLOn_of_forall_hasWeakLineDerivOn (hu : ContinuousOn u Ω)
    (h : ∀ i, ∃ g, HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1)) :
    IsACLOn u Ω where
  continuousOn := hu
  ae_absolutelyContinuousOnInterval _ _ _ hQ i :=
    let ⟨_, hg⟩ := h i
    hg.ae_absolutelyContinuousOnInterval_lineFunction (hu.mono hQ) hQ

/-- **Continuous weakly differentiable maps are `ACL`.** A map continuous on the open set `Ω` with
a weak derivative on `Ω` is `ACL` on `Ω`. -/
theorem HasWeakFDerivOn.isACLOn {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume Ω u Du) (hu : ContinuousOn u Ω) : IsACLOn u Ω :=
  isACLOn_of_forall_hasWeakLineDerivOn hu fun _ ↦ ⟨_, hDu.hasWeakLineDerivOn _⟩

/-- On a box, the weak derivative in the direction `eᵢ` of a continuous map is almost everywhere
its `i`-th partial derivative. -/
private theorem HasWeakLineDerivOn.ae_eq_lineDeriv_coordinateBox
    (hg : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1)) (hu : ContinuousOn u Ω)
    (hQ : coordinateBox a b ⊆ Ω) :
    g =ᵐ[volume.restrict (coordinateBox a b)]
      fun x ↦ lineDeriv ℝ u x (EuclideanSpace.single i 1) := by
  have := hg.completeSpace
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rcases lt_or_ge (a i) (b i) with hab | hab
  swap
  · simp [EventuallyEq, Measure.restrict_eq_zero.2 (volume_coordinateBox_eq_zero hab)]
  set e := euclideanSpaceEquivProd i
  set L : EuclideanSpace ℝ (Fin (m + 1)) → F := fun x ↦ lineDeriv ℝ u x (EuclideanSpace.single i 1)
  have hgm : AEStronglyMeasurable g (volume.restrict (coordinateBox a b)) :=
    (hg.locallyIntegrableOn_deriv.integrableOn_compact_subset hQ
      (isCompact_coordinateBox a b)).aestronglyMeasurable
  have hLm : AEStronglyMeasurable L (volume.restrict (coordinateBox a b)) := by
    have := (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i (1 : ℝ))
      ).continuous.comp_aestronglyMeasurable
        (hu.aestronglyMeasurable_formalDeriv (μ := volume) Ω.isOpen)
    simp only [ContinuousLinearMap.apply_apply, formalDeriv_apply_single] at this
    exact this.mono_measure (Measure.restrict_mono hQ le_rfl)
  -- Along almost every line, `u` has derivative `g` at almost every point.
  have hderiv : ∀ᵐ y ∂volume.restrict (Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))),
      ∀ᵐ t ∂volume.restrict (Icc (a i) (b i)), g (e.symm (t, y)) = L (e.symm (t, y)) := by
    filter_upwards [hg.ae_face_eq_add_intervalIntegral (hu.mono hQ) hab hQ] with y ⟨hint, hftc⟩
    have hii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hint
    filter_upwards [ae_restrict_of_ae hii.ae_hasDerivAt_integral,
      ae_restrict_of_ae (volume.ae_ne (a i)), ae_restrict_of_ae (volume.ae_ne (b i)),
      ae_restrict_mem measurableSet_Icc] with t ht hta htb htI
    have htI' : t ∈ Ioo (a i) (b i) := ⟨lt_of_le_of_ne htI.1 hta.symm, lt_of_le_of_ne htI.2 htb⟩
    rw [uIcc_of_le hab.le] at ht
    have hd := ((ht htI (a i) (left_mem_Icc.2 hab.le)).const_add
      (u (e.symm (a i, y)))).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds htI'.1 htI'.2] with s hs
        exact hftc s (Ioo_subset_Icc_self hs))
    refine ((hd.hasLineDerivAt_of_add_smul (c := t)
      (Eventually.of_forall fun s ↦ ?_)).lineDeriv).symm
    rw [euclideanSpaceEquivProd_symm_add_smul_single]
  -- Pass to strongly measurable representatives, for which the equality set is measurable.
  have hmk : ∀ᵐ x ∂volume.restrict (coordinateBox a b), hgm.mk g x = hLm.mk L x := by
    refine ae_restrict_coordinateBox_of_ae_ae (i := i)
      (hgm.stronglyMeasurable_mk.measurableSet_eq_fun hLm.stronglyMeasurable_mk) ?_
    filter_upwards [ae_ae_of_ae_restrict_coordinateBox (i := i) hgm.ae_eq_mk,
      ae_ae_of_ae_restrict_coordinateBox (i := i) hLm.ae_eq_mk, hderiv] with y h₁ h₂ h₃
    filter_upwards [h₁, h₂, h₃] with t ht₁ ht₂ ht₃
    rw [← ht₁, ← ht₂, ht₃]
  filter_upwards [hgm.ae_eq_mk, hLm.ae_eq_mk, hmk] with x h₁ h₂ h₃
  rw [h₁, h₃, ← h₂]

/-- **The weak derivative of a continuous map is its partial derivative.** If `u` is continuous on
`Ω` with weak derivative `g` on `Ω` in the direction `eᵢ`, then `g` is almost everywhere on `Ω` the
`i`-th partial derivative `∂ᵢu = lineDeriv ℝ u · eᵢ`. -/
theorem HasWeakLineDerivOn.ae_eq_lineDeriv_of_continuousOn
    (hg : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single i 1)) (hu : ContinuousOn u Ω) :
    g =ᵐ[volume.restrict Ω] fun x ↦ lineDeriv ℝ u x (EuclideanSpace.single i 1) :=
  ae_restrict_of_ae_restrict_of_subset Ω.isOpen.subset_iUnion_coordinateBox_rat
    ((ae_restrict_biUnion_iff _ (to_countable _) _).2 fun _ hs ↦
      hg.ae_eq_lineDeriv_coordinateBox hu hs.2)

/-- **The weak derivative of a continuous map is its formal derivative.** If `u` is continuous on
`Ω` with weak derivative `Du` on `Ω`, then `Du` agrees almost everywhere on `Ω` with the formal
derivative `u'`, the linear map whose columns are the partial derivatives of `u`. -/
theorem HasWeakFDerivOn.ae_eq_formalDeriv
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume Ω u Du) (hu : ContinuousOn u Ω) :
    Du =ᵐ[volume.restrict Ω] formalDeriv u := by
  filter_upwards [ae_all_iff.2 fun i ↦
    (hDu.hasWeakLineDerivOn (EuclideanSpace.single i 1)).ae_eq_lineDeriv_of_continuousOn hu]
    with x hx
  exact EuclideanSpace.ext_continuousLinearMap_single fun i ↦ by
    rw [formalDeriv_apply_single, hx i]

/-- **The weak derivative of a continuous map is its derivative along coordinate lines.** If `u`
is continuous on `Ω`, with values in a finite-dimensional space, and `Du` is a weak derivative of
`u` on `Ω`, then at almost every `x ∈ Ω`, for every `i`, the partial derivative `∂ᵢu(x)` exists and
equals `Du(x) eᵢ`. -/
theorem HasWeakFDerivOn.ae_hasLineDerivAt [FiniteDimensional ℝ F]
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume Ω u Du) (hu : ContinuousOn u Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ i,
      HasLineDerivAt ℝ u (Du x (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
  filter_upwards [(hDu.isACLOn hu).ae_hasLineDerivAt Ω.isOpen, hDu.ae_eq_formalDeriv hu]
    with x hx hD i
  rw [hD]
  exact hx i

/-- **Continuous Sobolev maps are `ACL^p`.** A map continuous on the open set `Ω ⊆ ℝⁿ` with a weak
derivative on `Ω` that lies in `L^p` on every compact subset of `Ω` is `ACL^p` on `Ω`, for every
exponent `p`. -/
theorem HasWeakFDerivOn.isACLpOn {p : ℝ≥0∞}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hDu : HasWeakFDerivOn volume Ω u Du) (hu : ContinuousOn u Ω)
    (hp : ∀ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
      MemLp Du p (volume.restrict K)) :
    IsACLpOn u p Ω where
  isACLOn := hDu.isACLOn hu
  memLp_formalDeriv K hK hKc := (hp K hK hKc).ae_eq
    (ae_restrict_of_ae_restrict_of_subset hK (hDu.ae_eq_formalDeriv hu))

/-- **`ACL^p` maps are the continuous Sobolev maps.** For `1 ≤ p`, a map `u` continuous on the
open set `Ω ⊆ ℝⁿ`, with values in a finite-dimensional space, is `ACL^p` on `Ω` if and only if it
has a weak derivative on `Ω` that lies in `L^p` on every compact subset of `Ω`. -/
theorem isACLpOn_iff_exists_hasWeakFDerivOn [FiniteDimensional ℝ F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : ContinuousOn u Ω) :
    IsACLpOn u p Ω ↔
      ∃ Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F,
        HasWeakFDerivOn volume Ω u Du ∧
          ∀ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
            MemLp Du p (volume.restrict K) :=
  ⟨fun h ↦ ⟨formalDeriv u, h.hasWeakFDerivOn_formalDeriv hp, h.memLp_formalDeriv⟩,
    fun ⟨_, hDu, hDup⟩ ↦ hDu.isACLpOn hu hDup⟩

end Main

end TauCeti
