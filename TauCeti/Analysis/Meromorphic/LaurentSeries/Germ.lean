/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Normed.Group.Lemmas
public import Mathlib.RingTheory.LaurentSeries

/-!
# Convergent Laurent germs

A Laurent germ stores only its Laurent series and proofs that the canonical sum converges and is
meromorphic near the puncture. Thus arbitrary representative values away from that neighbourhood
are not part of the data.
-/

noncomputable section

public section

open scoped BigOperators
open scoped Topology

namespace TauCeti.CuspDiagonalTransport

/-- A Laurent series whose canonical sum is meromorphic on a punctured neighbourhood of zero. -/
structure LaurentGerm where
  /-- The formal Laurent expansion. -/
  series : LaurentSeries ℂ
  /-- Convergence on some punctured disc. -/
  summable : ∃ R : ℝ, 0 < R ∧ ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R →
    Summable (fun n : ℤ => series.coeff n * q ^ n)
  /-- Meromorphicity of the canonical sum at the puncture. -/
  meromorphicAt_zero :
    MeromorphicAt (fun q : ℂ => ∑' n : ℤ, series.coeff n * q ^ n) 0

namespace LaurentGerm

/-- The canonical function determined by a Laurent germ's series. -/
@[expose] def toFun (f : LaurentGerm) (q : ℂ) : ℂ :=
  ∑' n : ℤ, f.series.coeff n * q ^ n

/-- The canonical function is represented by the Laurent series on a punctured convergence disc. -/
theorem expansion (f : LaurentGerm) :
    ∃ R : ℝ, 0 < R ∧ ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R →
      Summable (fun n : ℤ => f.series.coeff n * q ^ n) ∧
        f.toFun q = ∑' n : ℤ, f.series.coeff n * q ^ n := by
  obtain ⟨R, hR, hf⟩ := f.summable
  exact ⟨R, hR, fun q hq hqR => ⟨hf q hq hqR, rfl⟩⟩

/-- The zero Laurent germ. -/
@[expose] protected def zero : TauCeti.CuspDiagonalTransport.LaurentGerm where
  series := 0
  summable := by
    refine ⟨1, zero_lt_one, fun q _ _ => ?_⟩
    simp
  meromorphicAt_zero := by
    simp

instance : Zero TauCeti.CuspDiagonalTransport.LaurentGerm := ⟨LaurentGerm.zero⟩

/-- The sum of two Laurent germs, represented on their common punctured disc. -/
@[expose] protected def add (f g : TauCeti.CuspDiagonalTransport.LaurentGerm) :
    TauCeti.CuspDiagonalTransport.LaurentGerm where
  series := f.series + g.series
  summable := by
    obtain ⟨Rf, hRf, hf⟩ := f.summable
    obtain ⟨Rg, hRg, hg⟩ := g.summable
    refine ⟨min Rf Rg, lt_min hRf hRg, fun q hq hqR => ?_⟩
    have hsf := hf q hq (hqR.trans_le (min_le_left _ _))
    have hsg := hg q hq (hqR.trans_le (min_le_right _ _))
    simpa only [HahnSeries.coeff_add, add_mul] using hsf.add hsg
  meromorphicAt_zero := by
    apply (f.meromorphicAt_zero.add g.meromorphicAt_zero).congr
    obtain ⟨Rf, hRf, hf⟩ := f.summable
    obtain ⟨Rg, hRg, hg⟩ := g.summable
    have hR : 0 < min Rf Rg := lt_min hRf hRg
    filter_upwards [(eventually_norm_sub_lt 0 hR).filter_mono inf_le_left,
      self_mem_nhdsWithin] with q hqR hq0
    have hq : 0 < ‖q‖ := norm_pos_iff.mpr (by simpa using hq0)
    have hqmin : ‖q‖ < min Rf Rg := by simpa only [sub_zero] using hqR
    have hsf := hf q hq (hqmin.trans_le (min_le_left _ _))
    have hsg := hg q hq (hqmin.trans_le (min_le_right _ _))
    change f.toFun q + g.toFun q =
      ∑' n : ℤ, (f.series + g.series).coeff n * q ^ n
    simpa only [toFun, HahnSeries.coeff_add, add_mul] using (hsf.tsum_add hsg).symm

instance : Add TauCeti.CuspDiagonalTransport.LaurentGerm := ⟨LaurentGerm.add⟩

/-- Laurent germs are determined by their Laurent series. -/
@[ext] theorem ext {f g : TauCeti.CuspDiagonalTransport.LaurentGerm}
    (hseries : f.series = g.series) : f = g := by
  cases f
  cases g
  cases hseries
  rfl

/-- Pointwise addition holds on a common punctured convergence disc. -/
theorem eventuallyEq_add_toFun (f g : LaurentGerm) :
    (f + g).toFun =ᶠ[𝓝[≠] 0] fun q => f.toFun q + g.toFun q := by
  obtain ⟨Rf, hRf, hf⟩ := f.summable
  obtain ⟨Rg, hRg, hg⟩ := g.summable
  have hR : 0 < min Rf Rg := lt_min hRf hRg
  filter_upwards [(eventually_norm_sub_lt 0 hR).filter_mono inf_le_left,
    self_mem_nhdsWithin] with q hqR hq0
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (by simpa using hq0)
  have hqmin : ‖q‖ < min Rf Rg := by simpa only [sub_zero] using hqR
  have hsf := hf q hq (hqmin.trans_le (min_le_left _ _))
  have hsg := hg q hq (hqmin.trans_le (min_le_right _ _))
  change (∑' n : ℤ, (f.series + g.series).coeff n * q ^ n) =
    (∑' n : ℤ, f.series.coeff n * q ^ n) +
      ∑' n : ℤ, g.series.coeff n * q ^ n
  simpa only [toFun, HahnSeries.coeff_add, add_mul] using hsf.tsum_add hsg

instance : AddCommMonoid TauCeti.CuspDiagonalTransport.LaurentGerm where
  add_assoc f g h := by
    apply ext
    change (f.series + g.series) + h.series = f.series + (g.series + h.series)
    exact add_assoc _ _ _
  zero_add f := by
    apply ext
    change 0 + f.series = f.series
    exact zero_add _
  add_zero f := by
    apply ext
    change f.series + 0 = f.series
    exact add_zero _
  add_comm f g := by
    apply ext
    change f.series + g.series = g.series + f.series
    exact add_comm _ _
  nsmul := nsmulRec

/-- Constant scalar multiplication of a Laurent germ. -/
@[expose] protected def smul (c : ℂ) (f : TauCeti.CuspDiagonalTransport.LaurentGerm) :
    TauCeti.CuspDiagonalTransport.LaurentGerm where
  series := c • f.series
  summable := by
    obtain ⟨R, hR, hf⟩ := f.summable
    refine ⟨R, hR, fun q hq hqR => ?_⟩
    simpa [smul_eq_mul, mul_assoc] using (hf q hq hqR).mul_left c
  meromorphicAt_zero := by
    apply ((MeromorphicAt.const c 0).mul f.meromorphicAt_zero).congr
    obtain ⟨R, hR, hf⟩ := f.summable
    filter_upwards [(eventually_norm_sub_lt 0 hR).filter_mono inf_le_left,
      self_mem_nhdsWithin] with q hqR hq0
    have hq : 0 < ‖q‖ := norm_pos_iff.mpr (by simpa using hq0)
    have hs := hf q hq (by simpa only [sub_zero] using hqR)
    change c * f.toFun q = ∑' n : ℤ, (c • f.series).coeff n * q ^ n
    simpa only [toFun, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc] using
      (hs.tsum_mul_left c).symm

instance : SMul ℂ TauCeti.CuspDiagonalTransport.LaurentGerm := ⟨LaurentGerm.smul⟩

/-- Scalar multiplication is pointwise on a punctured convergence disc. -/
theorem eventuallyEq_smul_toFun (c : ℂ) (f : LaurentGerm) :
    (c • f).toFun =ᶠ[𝓝[≠] 0] fun q => c * f.toFun q := by
  obtain ⟨R, hR, hf⟩ := f.summable
  filter_upwards [(eventually_norm_sub_lt 0 hR).filter_mono inf_le_left,
    self_mem_nhdsWithin] with q hqR hq0
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (by simpa using hq0)
  have hs := hf q hq (by simpa only [sub_zero] using hqR)
  change (∑' n : ℤ, (c • f.series).coeff n * q ^ n) =
    c * ∑' n : ℤ, f.series.coeff n * q ^ n
  simpa only [toFun, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc] using
    hs.tsum_mul_left c

private theorem shift_data (d : ℤ) (f : LaurentGerm) {q : ℂ} (hq : 0 < ‖q‖)
    (hs : Summable (fun n : ℤ => f.series.coeff n * q ^ n)) :
    Summable (fun n : ℤ => (HahnSeries.single d 1 * f.series).coeff n * q ^ n) ∧
      q ^ d * f.toFun q =
        ∑' n : ℤ, (HahnSeries.single d 1 * f.series).coeff n * q ^ n := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp hq
  let e : ℤ ≃ ℤ := Equiv.addRight d
  let a : ℤ → ℂ := fun n => f.series.coeff n * q ^ n
  let b : ℤ → ℂ := fun n => f.series.coeff (n - d) * q ^ n
  have hsa : Summable a := by simpa [a] using hs
  have heb (n : ℤ) : b (e n) = q ^ d * a n := by
    simp [a, b, e, zpow_add₀ hq0]
    ring
  have hcomp : Summable (b ∘ e) := by
    have hfun : b ∘ e = fun n => q ^ d * a n := funext heb
    rw [hfun]
    exact hsa.mul_left (q ^ d)
  have hsb : Summable b := e.summable_iff.mp hcomp
  constructor
  · simpa only [b, HahnSeries.coeff_single_mul, one_mul] using hsb
  · have hmul : q ^ d * f.toFun q = ∑' n : ℤ, q ^ d * a n := by
      simpa only [toFun, a] using (hsa.tsum_mul_left (q ^ d)).symm
    have hshift : (∑' n : ℤ, q ^ d * a n) = ∑' n : ℤ, b (e n) :=
      tsum_congr fun n => (heb n).symm
    have hreindex : (∑' n : ℤ, b (e n)) = ∑' n : ℤ, b n := e.tsum_eq b
    have hfun : b = fun n : ℤ =>
        (HahnSeries.single d 1 * f.series).coeff n * q ^ n := by
      funext n
      simp [b, HahnSeries.coeff_single_mul]
    exact hmul.trans (hshift.trans (hreindex.trans (congrArg tsum hfun)))

/-- Multiply a Laurent germ by the integer power `qᵈ`, shifting every Laurent degree. -/
@[expose] def shift (d : ℤ) (f : TauCeti.CuspDiagonalTransport.LaurentGerm) :
    TauCeti.CuspDiagonalTransport.LaurentGerm where
  series := HahnSeries.single d 1 * f.series
  summable := by
    obtain ⟨R, hR, hf⟩ := f.summable
    refine ⟨R, hR, fun q hq hqR => (shift_data d f hq (hf q hq hqR)).1⟩
  meromorphicAt_zero := by
    apply (((MeromorphicAt.id (0 : ℂ)).zpow d).mul f.meromorphicAt_zero).congr
    obtain ⟨R, hR, hf⟩ := f.summable
    filter_upwards [(eventually_norm_sub_lt 0 hR).filter_mono inf_le_left,
      self_mem_nhdsWithin] with q hqR hq0
    have hq : 0 < ‖q‖ := norm_pos_iff.mpr (by simpa using hq0)
    exact (shift_data d f hq (hf q hq (by simpa only [sub_zero] using hqR))).2

@[simp] theorem zero_series : (0 : LaurentGerm).series = 0 := rfl

@[simp] theorem zero_toFun (q : ℂ) : (0 : LaurentGerm).toFun q = 0 := by
  simp [toFun]

@[simp] theorem add_series (f g : LaurentGerm) :
    (f + g).series = f.series + g.series := rfl

@[simp] theorem smul_series (c : ℂ) (f : LaurentGerm) :
    (c • f).series = c • f.series := rfl

@[simp] theorem shift_series (d : ℤ) (f : LaurentGerm) :
    (shift d f).series = HahnSeries.single d 1 * f.series := rfl

/-- Shifting is pointwise multiplication by `qᵈ` on a punctured convergence disc. -/
theorem eventuallyEq_shift_toFun (d : ℤ) (f : LaurentGerm) :
    (shift d f).toFun =ᶠ[𝓝[≠] 0] fun q => q ^ d * f.toFun q := by
  obtain ⟨R, hR, hf⟩ := f.summable
  filter_upwards [(eventually_norm_sub_lt 0 hR).filter_mono inf_le_left,
    self_mem_nhdsWithin] with q hqR hq0
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (by simpa using hq0)
  exact (shift_data d f hq (hf q hq (by simpa only [sub_zero] using hqR))).2.symm

/-- A finite sum of Laurent germs is pointwise the corresponding sum sufficiently near the
puncture. -/
theorem eventuallyEq_sum_toFun {ι : Type*} (s : Finset ι) (f : ι → LaurentGerm) :
    (∑ i ∈ s, f i).toFun =ᶠ[𝓝[≠] 0] fun q => ∑ i ∈ s, (f i).toFun q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine Filter.Eventually.of_forall fun q => ?_
      simp [toFun]
  | @insert a s ha ih =>
      filter_upwards [eventuallyEq_add_toFun (f a) (∑ i ∈ s, f i), ih] with q hadd hsum
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hadd.trans (congrArg (fun z => (f a).toFun q + z) hsum)

end LaurentGerm

end TauCeti.CuspDiagonalTransport

