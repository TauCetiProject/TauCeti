/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moduli of smoothness on boxes

For a box `Q = Icc a b` in a finite product of real lines, `boxModulus p r a b s f t`
takes differences with steps of sup norm at most `t` supported in the coordinates `s`.
Taking `s = univ` gives the isotropic modulus and `s = {i}` the modulus in coordinate `i`.
In particular, `a = 0` and `b = 1` give the unit cube.

The seminorm of each difference is taken only where both endpoints lie in the box.
This convention lets us compare isotropic and coordinate smoothness without imposing
boundary conditions on the function. We use Mathlib's iterated `fwdDiff` and the
whole-space estimates of `TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness`.
As for `TauCeti.intervalModulus`, the bounds use `ρ = min 1 p` and allow quasi-norms.

## Main results

* `boxModulus_one_rpow_min_le_sum` bounds the first isotropic modulus to the power `ρ`
  by the sum of the corresponding powers along the axes.
* `eLpNorm_two_rpow_mul_boxModulus_one_lt_top_iff` gives the resulting equivalence of
  the isotropic and coordinate tests for dyadic Besov smoothness of first order.
* `boxModulus_mul_rpow_min_le` and `boxModulus_mul_le` control changes of scale.
  After subdivision by `TauCeti.fwdDiff_iter_nsmul_eq_sum`, the zero extension of the
  shorter difference allows the use of `TauCeti.eLpNorm_sum_comp_add_le` on the whole space.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapter 2, §7.
* R. A. DeVore and V. A. Popov, *Interpolation of Besov spaces*, §4.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal fwdDiff

namespace TauCeti

variable {ι F : Type*} [NormedAddCommGroup F] {a b x h : ι → ℝ} {r k : ℕ}

/-- The base points of segments in the box `[a,b]` with total displacement `v`.
For a difference of order `r` with step `h`, take `v = r • h`. -/
def boxDiffDomain (a b v : ι → ℝ) : Set (ι → ℝ) :=
  Icc a b ∩ (· + v) ⁻¹' Icc a b

/-- The admissible domain as an intersection with a translated box. -/
theorem boxDiffDomain_def (a b v : ι → ℝ) :
    boxDiffDomain a b v = Icc a b ∩ (· + v) ⁻¹' Icc a b :=
  (rfl)

/-- Both endpoints must belong to the box. -/
@[simp]
theorem mem_boxDiffDomain : x ∈ boxDiffDomain a b h ↔ x ∈ Icc a b ∧ x + h ∈ Icc a b :=
  Iff.rfl

/-- With no displacement the whole box is available. -/
@[simp]
theorem boxDiffDomain_zero (a b : ι → ℝ) : boxDiffDomain a b 0 = Icc a b := by
  ext
  simp

/-- Every intermediate point of a difference stencil lies in the box. -/
theorem add_nsmul_mem_Icc_of_mem_boxDiffDomain (hx : x ∈ boxDiffDomain a b (r • h))
    (hk : k ≤ r) : x + k • h ∈ Icc a b := by
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := mem_boxDiffDomain.mp hx
  have hk' : (k : ℝ) ≤ r := by exact_mod_cast hk
  constructor <;> intro i <;>
    specialize ha i <;> specialize hb i <;> specialize hc i <;> specialize hd i <;>
    simp only [Pi.add_apply, Pi.smul_apply] at hc hd ⊢ <;>
    simp only [nsmul_eq_mul] at hc hd ⊢ <;>
    rcases le_total 0 (h i) with hi | hi <;> nlinarith

/-- Translating by `j` steps leaves room for a further `k` steps if `j + k ≤ r`. -/
theorem mapsTo_add_nsmul_boxDiffDomain {j : ℕ} (hjk : j + k ≤ r) :
    MapsTo (· + j • h) (boxDiffDomain a b (r • h)) (boxDiffDomain a b (k • h)) := by
  intro x hx
  refine mem_boxDiffDomain.mpr ⟨add_nsmul_mem_Icc_of_mem_boxDiffDomain hx (by omega), ?_⟩
  rw [add_assoc, ← add_smul]
  exact add_nsmul_mem_Icc_of_mem_boxDiffDomain hx hjk

variable [Fintype ι] {p : ℝ≥0∞} {s : Set ι} {f g : (ι → ℝ) → F} {t : ℝ}

omit [Fintype ι] in
/-- The admissible base points form a measurable set. -/
@[measurability]
theorem measurableSet_boxDiffDomain [Countable ι] : MeasurableSet (boxDiffDomain a b h) :=
  measurableSet_Icc.inter (measurableSet_Icc.preimage (measurable_id.add_const h))

/-- Changing representatives on the box preserves differences almost everywhere on their
respective domains. -/
theorem _root_.Filter.EventuallyEq.fwdDiff_iter_boxDiffDomain {G : Type*} [AddCommGroup G]
    {u v : (ι → ℝ) → G} (huv : u =ᵐ[volume.restrict (Icc a b)] v) (h : ι → ℝ) (r : ℕ) :
    Δ_[h]^[r] u =ᵐ[volume.restrict (boxDiffDomain a b (r • h))] Δ_[h]^[r] v := by
  induction r with
  | zero => simpa using huv
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hshift : MapsTo (· + h) (boxDiffDomain a b ((r + 1) • h))
        (boxDiffDomain a b (r • h)) := by
      simpa using mapsTo_add_nsmul_boxDiffDomain (a := a) (b := b) (h := h) (j := 1)
        (k := r) (r := r + 1) (by omega)
    refine (ih.comp_add_right_restrict_of_mapsTo hshift).sub
      (ae_restrict_of_ae_restrict_of_subset (fun x hx ↦ ?_) ih)
    exact ⟨hx.1, add_nsmul_mem_Icc_of_mem_boxDiffDomain hx r.le_succ⟩

section Modulus

variable (p : ℝ≥0∞) (r : ℕ) (a b : ι → ℝ) (s : Set ι) (f : (ι → ℝ) → F)

/-- The order-`r` modulus of smoothness on `[a,b]` in the coordinates `s`. The steps can
have either sign in each coordinate. Use `univ` for all directions and `{i}` for one axis. -/
def boxModulus (t : ℝ) : ℝ≥0∞ :=
  ⨆ (h : ι → ℝ) (_ : Function.support h ⊆ s ∧ ‖h‖ ≤ t),
    eLpNorm (Δ_[h]^[r] f) p (volume.restrict (boxDiffDomain a b (r • h)))

/-- The supremum formula for the box modulus. -/
theorem boxModulus_def (t : ℝ) :
    boxModulus p r a b s f t = ⨆ (h : ι → ℝ) (_ : Function.support h ⊆ s ∧ ‖h‖ ≤ t),
      eLpNorm (Δ_[h]^[r] f) p (volume.restrict (boxDiffDomain a b (r • h))) :=
  (rfl)

/-- On a single axis the steps are precisely `u eᵢ` with `|u| ≤ t`. -/
theorem boxModulus_singleton [DecidableEq ι] (i : ι) (t : ℝ) :
    boxModulus p r a b {i} f t = ⨆ (u : ℝ) (_ : |u| ≤ t),
      eLpNorm (Δ_[Pi.single i u]^[r] f) p
        (volume.restrict (boxDiffDomain a b (r • Pi.single i u))) := by
  rw [boxModulus_def]
  apply le_antisymm
  · refine iSup₂_le fun h hh ↦ ?_
    have he : Pi.single i (h i) = h := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · rw [Pi.single_eq_of_ne hj, Function.support_subset_iff'.mp hh.1 j hj]
    have ht : |h i| ≤ t := (norm_le_pi_norm h i).trans hh.2
    exact le_iSup₂_of_le (h i) ht (by rw [he])
  · refine iSup₂_le fun u hu ↦ le_iSup₂_of_le (Pi.single i u) ⟨?_, ?_⟩ le_rfl
    · exact Function.support_subset_iff'.mpr fun j hj ↦ Pi.single_eq_of_ne hj _
    · simpa [Pi.norm_single, Real.norm_eq_abs] using hu

variable {p r a b s f}

/-- A bound for the modulus is equivalent to the same bound for every admissible difference. -/
theorem boxModulus_le_iff {c : ℝ≥0∞} :
    boxModulus p r a b s f t ≤ c ↔ ∀ h : ι → ℝ, Function.support h ⊆ s ∧ ‖h‖ ≤ t →
      eLpNorm (Δ_[h]^[r] f) p (volume.restrict (boxDiffDomain a b (r • h))) ≤ c :=
  iSup₂_le_iff

/-- Each admissible difference is bounded by the box modulus. -/
theorem eLpNorm_fwdDiff_iter_le_boxModulus (hs : Function.support h ⊆ s) (ht : ‖h‖ ≤ t) :
    eLpNorm (Δ_[h]^[r] f) p (volume.restrict (boxDiffDomain a b (r • h))) ≤
      boxModulus p r a b s f t :=
  boxModulus_le_iff.mp le_rfl h ⟨hs, ht⟩

/-- A positive power of the modulus is bounded exactly when each powered seminorm is. -/
theorem boxModulus_rpow_le_iff {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ≥0∞} :
    boxModulus p r a b s f t ^ ρ ≤ c ↔ ∀ h : ι → ℝ, Function.support h ⊆ s ∧ ‖h‖ ≤ t →
      eLpNorm (Δ_[h]^[r] f) p (volume.restrict (boxDiffDomain a b (r • h))) ^ ρ ≤ c := by
  simp only [boxModulus_def, ENNReal.iSup_rpow_of_pos hρ, iSup₂_le_iff]

/-- Enlarging the allowed set of coordinates can only increase the modulus.
In particular, each coordinate modulus is bounded by the isotropic one. -/
theorem boxModulus_mono_set {s' : Set ι} (hss' : s ⊆ s') :
    boxModulus p r a b s f t ≤ boxModulus p r a b s' f t :=
  boxModulus_le_iff.mpr fun _ hh ↦ eLpNorm_fwdDiff_iter_le_boxModulus (hh.1.trans hss') hh.2

/-- The modulus is monotone in its scale. -/
theorem boxModulus_mono : Monotone (boxModulus p r a b s f) :=
  fun _ _ htu ↦ boxModulus_le_iff.mpr fun _ hh ↦
    eLpNorm_fwdDiff_iter_le_boxModulus hh.1 (hh.2.trans htu)

/-- The box modulus depends only on the almost everywhere class on the box. -/
theorem boxModulus_congr_ae (hfg : f =ᵐ[volume.restrict (Icc a b)] g) (t : ℝ) :
    boxModulus p r a b s f t = boxModulus p r a b s g t := by
  simp only [boxModulus_def]
  exact iSup_congr fun h ↦ iSup_congr fun _ ↦
    eLpNorm_congr_ae (hfg.fwdDiff_iter_boxDiffDomain h r)

/-- Restricting the base points and the steps only decreases the whole-space modulus. -/
theorem boxModulus_le_modulusOfSmoothness (t : ℝ) :
    boxModulus p r a b s f t ≤ volume.modulusOfSmoothness p r f t :=
  boxModulus_le_iff.mpr fun _ hh ↦
    Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness hh.2 _

/-- Every positive-order modulus vanishes at nonpositive scales. -/
@[simp]
theorem boxModulus_of_nonpos (hr : r ≠ 0) (ht : t ≤ 0) : boxModulus p r a b s f t = 0 :=
  le_bot_iff.mp ((boxModulus_le_modulusOfSmoothness t).trans_eq
    (Measure.modulusOfSmoothness_of_nonpos hr ht))

/-- At order zero the modulus is the seminorm on the whole box. -/
@[simp]
theorem boxModulus_order_zero (ht : 0 ≤ t) :
    boxModulus p 0 a b s f t = eLpNorm f p (volume.restrict (Icc a b)) := by
  refine le_antisymm (boxModulus_le_iff.mpr fun _ _ ↦ by simp) ?_
  simpa using eLpNorm_fwdDiff_iter_le_boxModulus (r := 0) (a := a) (b := b) (p := p)
    (h := 0) (s := s) (f := f) (by simp) (by simpa using ht)

/-- The modulus tends to zero with the scale for finite exponents and positive orders. -/
theorem tendsto_boxModulus_zero (hp : p ≠ ∞) (hr : r ≠ 0)
    (hf : MemLp f p (volume.restrict (Icc a b))) :
    Tendsto (boxModulus p r a b s f) (𝓝 0) (𝓝 0) := by
  have hg := (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hf
  have he : (Icc a b).indicator f =ᵐ[volume.restrict (Icc a b)] f :=
    indicator_ae_eq_restrict measurableSet_Icc.nullMeasurableSet
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Measure.tendsto_modulusOfSmoothness_zero hp hr hg) (fun _ ↦ bot_le) fun u ↦ ?_
  rw [← boxModulus_congr_ae he]
  exact boxModulus_le_modulusOfSmoothness u

end Modulus

section Estimates

variable (f)

/-- Subadditivity of the `ρ`-th power, for `ρ = min 1 p`. -/
theorem boxModulus_add_rpow_min_le (g : (ι → ℝ) → F) (t : ℝ) :
    boxModulus p r a b s (f + g) t ^ (min 1 p).toReal ≤
      boxModulus p r a b s f t ^ (min 1 p).toReal +
        boxModulus p r a b s g t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (boxModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).mpr fun h hh ↦ ?_
  rw [fwdDiff_iter_add]
  refine (eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ?_) <;>
    gcongr <;> exact eLpNorm_fwdDiff_iter_le_boxModulus hh.1 hh.2

/-- Homogeneity under scalar multiplication. -/
@[simp]
theorem boxModulus_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (c : 𝕜) (t : ℝ) :
    boxModulus p r a b s (c • f) t = ‖c‖ₑ * boxModulus p r a b s f t := by
  simp only [boxModulus_def, fwdDiff_iter_const_smul, eLpNorm_const_smul, ENNReal.mul_iSup]

/-- Negation preserves the modulus. -/
@[simp]
theorem boxModulus_neg (t : ℝ) :
    boxModulus p r a b s (-f) t = boxModulus p r a b s f t := by
  have hneg (h : ι → ℝ) : Δ_[h]^[r] (-f) = -Δ_[h]^[r] f := by
    simpa using fwdDiff_iter_const_smul h (-1 : ℤ) f r
  simp only [boxModulus_def, hneg, eLpNorm_neg]

/-- Raising the order by `k` costs at most the factor `2^(k/ρ)`, where `ρ = min 1 p`. -/
theorem boxModulus_order_add_le (r k : ℕ) (t : ℝ) :
    boxModulus p (r + k) a b s f t ≤
      (2 ^ k) ^ (min 1 p).toReal⁻¹ * boxModulus p r a b s f t := by
  refine boxModulus_le_iff.mpr fun h hh ↦ ?_
  -- Extend the order-r difference by zero. On the smaller domain every term
  -- of its order-k difference still sees the original values.
  let u := (boxDiffDomain a b (r • h)).indicator (Δ_[h]^[r] f)
  have he : EqOn (Δ_[h]^[r + k] f) (Δ_[h]^[k] u) (boxDiffDomain a b ((r + k) • h)) := by
    intro x hx
    rw [add_comm r k, Function.iterate_add_apply, fwdDiff_iter_eq_sum_shift,
      fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    dsimp only [u]
    rw [indicator_of_mem
      (mapsTo_add_nsmul_boxDiffDomain (j := j) (k := r) (by omega) hx) _]
  rw [eLpNorm_congr_ae (he.aeEq_restrict measurableSet_boxDiffDomain)]
  refine (Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness hh.2 _).trans
    ((Measure.modulusOfSmoothness_le_two_pow_rpow_inv_mul u k t).trans ?_)
  dsimp only [u]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_boxDiffDomain.nullMeasurableSet]
  gcongr
  exact eLpNorm_fwdDiff_iter_le_boxModulus hh.1 hh.2

/-- The modulus is bounded in terms of the seminorm on the box. -/
theorem boxModulus_le_two_pow_rpow_inv_mul (r : ℕ) (t : ℝ) :
    boxModulus p r a b s f t ≤
      (2 ^ r) ^ (min 1 p).toReal⁻¹ * eLpNorm f p (volume.restrict (Icc a b)) := by
  refine (boxModulus_mono (le_max_right 0 t)).trans ?_
  simpa only [zero_add, boxModulus_order_zero (le_max_left 0 t)] using
    boxModulus_order_add_le (a := a) (b := b) (s := s) (p := p) f 0 r (max 0 t)

/-- The zero function has zero modulus in every order. -/
@[simp]
theorem boxModulus_zero (t : ℝ) : boxModulus p r a b s (0 : (ι → ℝ) → F) t = 0 := by
  refine le_bot_iff.mp ((boxModulus_le_two_pow_rpow_inv_mul _ r t).trans ?_)
  rw [eLpNorm_zero, mul_zero]
  exact le_rfl

end Estimates

section Coordinates

omit [Fintype ι] in
/-- Moving just a subset of the coordinates from one endpoint to the other stays in the box. -/
theorem add_indicator_mem_Icc_of_mem_boxDiffDomain (hx : x ∈ boxDiffDomain a b h) (s : Set ι) :
    x + s.indicator h ∈ Icc a b := by
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := mem_boxDiffDomain.mp hx
  constructor <;> intro i <;> by_cases hi : i ∈ s
  · simpa [hi] using hc i
  · simpa [hi] using ha i
  · simpa [hi] using hd i
  · simpa [hi] using hb i

private theorem eLpNorm_fwdDiff_indicator_rpow_min_le_sum (hp : p ≠ 0) (f : (ι → ℝ) → F)
    (ht : ‖h‖ ≤ t) (u : Finset ι) :
    eLpNorm (Δ_[(u : Set ι).indicator h] f) p (volume.restrict (boxDiffDomain a b h)) ^
      (min 1 p).toReal ≤ ∑ i ∈ u, boxModulus p 1 a b {i} f t ^ (min 1 p).toReal := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have hz : Δ_[(0 : ι → ℝ)] f = 0 := by ext; simp [fwdDiff]
    simp only [Finset.coe_empty, indicator_empty', hz, eLpNorm_zero, Finset.sum_empty,
      ENNReal.zero_rpow_of_pos (ENNReal.toReal_min_one_pos hp), le_refl]
  | insert i u hi ih =>
    let v := (u : Set ι).indicator h
    let w := ({i} : Set ι).indicator h
    have he : (↑(insert i u) : Set ι).indicator h = v + w := by
      rw [Finset.coe_insert, ← singleton_union, union_comm, indicator_union_of_disjoint]
      · rw [← Pi.add_def]
      · simpa using hi
    have hm : MapsTo (· + v) (boxDiffDomain a b h) (boxDiffDomain a b w) := by
      intro x hx
      refine mem_boxDiffDomain.mpr ⟨add_indicator_mem_Icc_of_mem_boxDiffDomain hx _, ?_⟩
      rw [add_assoc, ← he]
      exact add_indicator_mem_Icc_of_mem_boxDiffDomain hx _
    have hsplit : Δ_[v + w] f = (Δ_[w] f) ∘ (· + v) + Δ_[v] f := by
      ext x
      simp [fwdDiff, add_assoc]
    rw [Finset.sum_insert hi, he, hsplit]
    refine (eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ih)
    apply ENNReal.rpow_le_rpow _ ENNReal.toReal_nonneg
    refine ((measurePreserving_add_right volume v).eLpNorm_comp_restrict_le_of_mapsTo
      measurableSet_boxDiffDomain hm _ p).trans ?_
    have hw : ‖w‖ ≤ t := by
      simpa [w, Pi.norm_single] using (norm_le_pi_norm h i).trans ht
    simpa only [one_smul, Function.iterate_one] using
      eLpNorm_fwdDiff_iter_le_boxModulus (r := 1) (f := f) (a := a) (b := b) (p := p)
        (s := {i}) support_indicator_subset hw

/-- The first isotropic modulus to the power `ρ = min 1 p` is bounded by the sum of the
corresponding powers of the coordinate moduli. Together with `boxModulus_mono_set`, this
compares first-order smoothness in all directions with smoothness along the axes. -/
theorem boxModulus_one_rpow_min_le_sum (hp : p ≠ 0) (f : (ι → ℝ) → F) (t : ℝ) :
    boxModulus p 1 a b univ f t ^ (min 1 p).toReal ≤
      ∑ i, boxModulus p 1 a b {i} f t ^ (min 1 p).toReal := by
  refine (boxModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).mpr fun h hh ↦ ?_
  simpa only [one_smul, Function.iterate_one, Finset.coe_univ, indicator_univ] using
    eLpNorm_fwdDiff_indicator_rpow_min_le_sum (a := a) (b := b) hp f hh.2 Finset.univ

/-- The first-order dyadic Besov condition on a box holds exactly when it holds along
each coordinate axis. This includes the supremum condition at `q = ∞`. -/
theorem eLpNorm_two_rpow_mul_boxModulus_one_lt_top_iff (hp : p ≠ 0) (q : ℝ≥0∞)
    (f : (ι → ℝ) → F) (σ : ℝ) :
    eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * σ) *
      boxModulus p 1 a b univ f ((2 ^ n)⁻¹)) q .count < ∞ ↔
    ∀ i : ι, eLpNorm (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ ((n : ℝ) * σ) *
      boxModulus p 1 a b {i} f ((2 ^ n)⁻¹)) q .count < ∞ := by
  constructor
  · intro h i
    refine lt_of_le_of_lt (eLpNorm_mono_eNorm .of_discrete fun n ↦ ?_) h
    simp only [eNorm_eq_self]
    gcongr
    exact boxModulus_mono_set (subset_univ _)
  intro h
  rcases eq_or_ne q 0 with rfl | hq
  · rw [eLpNorm_exponent_zero .of_discrete]
    exact ENNReal.zero_lt_top
  let u (i : ι) (n : ℕ) := (2 : ℝ≥0∞) ^ ((n : ℝ) * σ) *
    boxModulus p 1 a b {i} f ((2 ^ n)⁻¹)
  have hu : MemLp (fun n ↦ ∑ i, u i n) q .count :=
    memLp_finsetSum (f := u) Finset.univ fun i _ ↦ (memLp_iff_eLpNorm_of_ne_zero hq).mpr (h i)
  let ρ := (min 1 p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_min_one_pos hp
  have hC : (Fintype.card ι : ℝ≥0∞) ^ ρ⁻¹ < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC hu.eLpNorm_lt_top)
  rw [← eLpNorm_const_mul_ennreal .of_discrete]
  refine eLpNorm_mono_eNorm .of_discrete fun n ↦ ?_
  simp only [eNorm_eq_self]
  apply ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow hρ
  rw [ENNReal.mul_rpow_of_nonneg _ _ hρ.le]
  refine (mul_le_mul_right (boxModulus_one_rpow_min_le_sum hp f _) _).trans ?_
  rw [Finset.mul_sum, ← Finset.card_univ, ← nsmul_eq_mul (Finset.univ : Finset ι).card]
  apply Finset.sum_le_card_nsmul
  intro i _
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hρ.le]
  exact ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j ↦ u j n)
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)) hρ.le

end Coordinates

section Dilation

open Finset

-- After subdivision we may extend the shorter difference by zero. Each translate
-- in the sum still has both endpoints inside the original box.
private theorem eLpNorm_fwdDiff_iter_nsmul_boxDiffDomain_le_sum
    (f : (ι → ℝ) → F) (h : ι → ℝ) (m r : ℕ) :
    eLpNorm (Δ_[m • h]^[r] f) p (volume.restrict (boxDiffDomain a b (r • m • h))) ≤
      eLpNorm (∑ i : Fin r → Fin m, fun x ↦
        (boxDiffDomain a b (r • h)).indicator (Δ_[h]^[r] f) (x + (∑ j, (i j : ℕ)) • h))
        p volume := by
  refine le_trans ?_ (eLpNorm_restrict_le _ _ _ (boxDiffDomain a b (r • m • h)))
  apply le_of_eq
  apply eLpNorm_congr_ae
  refine ae_restrict_of_forall_mem measurableSet_boxDiffDomain fun x hx ↦ ?_
  rw [fwdDiff_iter_nsmul_eq_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  have hs : ∑ j, ((i j : ℕ) + 1) ≤ ∑ _j : Fin r, m :=
    sum_le_sum fun j _ ↦ (i j).isLt
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  rw [← mul_smul] at hx
  exact (indicator_of_mem (mapsTo_add_nsmul_boxDiffDomain hs hx) _).symm

-- A common reduction for the two dilation bounds. They differ in how they count
-- the translates of the extended difference.
private theorem boxModulus_mul_le_of_sum_le {m : ℕ} (hm : m ≠ 0) {C : ℝ≥0∞}
    (hC : ∀ v : ι → ℝ, Function.support v ⊆ s → ‖v‖ ≤ t →
      eLpNorm (∑ i : Fin r → Fin m, fun x ↦
        (boxDiffDomain a b (r • v)).indicator (Δ_[v]^[r] f) (x + (∑ j, (i j : ℕ)) • v))
        p volume ≤ C) :
    boxModulus p r a b s f (m * t) ≤ C := by
  refine boxModulus_le_iff.mpr fun h hh ↦ ?_
  obtain ⟨v, rfl, hv⟩ := exists_nsmul_eq_and_norm_eq_div h hm
  rw [Function.support_const_smul_of_ne_zero m v hm] at hh
  refine (eLpNorm_fwdDiff_iter_nsmul_boxDiffDomain_le_sum f v m r).trans (hC v hh.1 ?_)
  rw [hv, div_le_iff₀ (by positivity : (0 : ℝ) < m), mul_comm]
  exact hh.2

/-- Integer dilation costs at most `m^r` in the `ρ`-th power of the modulus, `ρ = min 1 p`. -/
theorem boxModulus_mul_rpow_min_le (f : (ι → ℝ) → F) (r : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    boxModulus p r a b s f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * boxModulus p r a b s f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm) : (1 : ℝ≥0∞) ≤ m)
  have hρ := ENNReal.toReal_min_one_pos hp
  rw [← ENNReal.le_rpow_inv_iff hρ]
  refine boxModulus_mul_le_of_sum_le hm fun v hs ht ↦ ?_
  rw [ENNReal.le_rpow_inv_iff hρ]
  refine (eLpNorm_sum_rpow_min_le hp _ _).trans ?_
  simp only [eLpNorm_comp_add_right, eLpNorm_indicator_eq_eLpNorm_restrict
    measurableSet_boxDiffDomain.nullMeasurableSet, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin]
  rw [nsmul_eq_mul, Nat.cast_pow]
  gcongr
  exact eLpNorm_fwdDiff_iter_le_boxModulus hs ht

/-- Real dilation for positive orders, with exponent `r + (1/p - 1)₊`. The improvement over
`r/p` for `p < 1` and `r > 1` comes from counting distinct translates after subdivision. -/
theorem boxModulus_mul_le (f : (ι → ℝ) → F) (hr : r ≠ 0) (c : ℝ≥0) (t : ℝ) :
    boxModulus p r a b s f (c * t) ≤
      (r : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * (1 + (c : ℝ≥0∞)) ^ ((r : ℝ) + (p⁻¹ - 1).toReal) *
        boxModulus p r a b s f t := by
  classical
  rcases le_total t 0 with ht | ht
  · rw [boxModulus_of_nonpos hr (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg ht)]
    exact bot_le
  let m := ⌊c⌋₊ + 1
  have hcm : (c : ℝ) ≤ m := by exact_mod_cast (Nat.lt_succ_floor c).le
  have hmc : (m : ℝ≥0∞) ≤ 1 + c := by
    rw [add_comm]
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    gcongr
    exact_mod_cast Nat.floor_le c.coe_nonneg
  refine (boxModulus_mono (mul_le_mul_of_nonneg_right hcm ht)).trans ?_
  refine boxModulus_mul_le_of_sum_le (m := m) (Nat.succ_ne_zero _) fun v hs hv ↦ ?_
  let w := fun i : Fin r → Fin m ↦ (∑ j, (i j : ℕ)) • v
  have hcard : (#(univ.image w) : ℝ≥0∞) ≤ r * (1 + c : ℝ≥0∞) := by
    have hsub : Finset.univ.image w ⊆ (Finset.range (r * m)).image (· • v) := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      refine mem_image_of_mem (· • v) (mem_range.mpr ?_)
      have hi : ∑ j, (i j : ℕ) ≤ ∑ _j : Fin r, ⌊c⌋₊ := sum_le_sum fun j _ ↦
        Nat.le_of_lt_succ (i j).isLt
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hi
      exact hi.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pos_of_ne_zero hr))
    have hle := (Finset.card_le_card hsub).trans (card_image_le.trans (card_range _).le)
    calc (#(univ.image w) : ℝ≥0∞) ≤ ((r * m : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
      _ ≤ _ := by rw [Nat.cast_mul]; gcongr
  refine (eLpNorm_sum_comp_add_le _ univ w).trans ?_
  simp only [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_boxDiffDomain.nullMeasurableSet,
    card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  calc
    _ ≤ (r * (1 + (c : ℝ≥0∞))) ^ (p⁻¹ - 1).toReal * (1 + (c : ℝ≥0∞)) ^ r *
        boxModulus p r a b s f t := by
      gcongr
      exact eLpNorm_fwdDiff_iter_le_boxModulus hs hv
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
        ENNReal.rpow_add _ _ (by positivity) (by simp), ENNReal.rpow_natCast]
      ring

end Dilation

end TauCeti
