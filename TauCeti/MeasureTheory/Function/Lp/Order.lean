/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.PartialSups
import Mathlib.Analysis.Convex.Integral
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# `Lᵖ` is an ordered module

Mathlib orders `Lᵖ` almost everywhere (`MeasureTheory.Lp.coeFn_le`); in particular a class is
nonpositive exactly when it is nonpositive almost everywhere (`MeasureTheory.Lp.coeFn_nonpos`).
If scalar multiplication on the values is monotone, then so is scalar multiplication on `Lᵖ`
classes, since it is computed almost everywhere pointwise. In particular real `Lᵖ` is an ordered
real module, which is the hypothesis under which Mathlib's Bochner integral of almost everywhere
nonnegative functions is nonnegative (`MeasureTheory.integral_nonneg_of_ae`), now applicable to
`Lᵖ`-valued functions.
Finite running suprema and positive parts also preserve `MemLp`
(`MeasureTheory.MemLp.partialSups`, `MeasureTheory.MemLp.posPart`).

The positive part of a real `Lᵖ` class is nonnegative (`MeasureTheory.Lp.posPart_nonneg`), and it
vanishes exactly when the class is nonpositive (`MeasureTheory.Lp.posPart_eq_zero_iff`).

More generally, for a level `k ≥ 0` the truncation `f ↦ (f - k)⁺` maps `Lᵖ` to itself
(`MeasureTheory.Lp.posPartAbove`), since `x ↦ (x - k)⁺` is `1`-Lipschitz and vanishes at `0`. It is
continuous, nonnegative, vanishes exactly when `f ≤ k` almost everywhere
(`MeasureTheory.Lp.posPartAbove_eq_zero_iff`), and is the positive part at the level `0`
(`MeasureTheory.Lp.posPartAbove_zero`). Truncation at a level `k` is how bounds `u ≤ k` are
proved for weak solutions of elliptic and parabolic equations.

Truncation does not increase the norm (`MeasureTheory.Lp.norm_posPartAbove_le`), and since
`x ↦ (x - k)⁺` is convex it satisfies **Jensen's inequality** for Bochner integrals of
`Lᵖ`-valued functions against a probability measure,
`(∫ F - k)⁺ ≤ ∫ (F - k)⁺` almost everywhere (`MeasureTheory.Lp.posPartAbove_integral_le`).
An average of functions that are at most `k` on a set, such as a mollification in a time variable,
is therefore again at most `k` there.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- The positive part of an `Lᵖ` function is in `Lᵖ`. -/
theorem MemLp.posPart {α E : Type*} {m : MeasurableSpace α} {μ : Measure[m] α}
    {p : ℝ≥0∞} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] {f : α → E} (hf : MemLp f p μ) : MemLp (f⁺) p μ :=
  hf.sup .zero

/-- The supremum of a nonempty finite family of `Lᵖ` functions is in `Lᵖ`. -/
theorem memLp_finset_sup' {α E ι : Type*} {m : MeasurableSpace α} {μ : Measure[m] α}
    {p : ℝ≥0∞} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] {s : Finset ι} (hs : s.Nonempty) {f : ι → α → E}
    (hf : ∀ j ∈ s, MemLp (f j) p μ) : MemLp (s.sup' hs f) p μ :=
  Finset.sup'_induction _ _ (p := fun g ↦ MemLp g p μ)
    (fun _ hf _ hg ↦ hf.sup hg) hf

/-- A finite running supremum of `Lᵖ` functions is in `Lᵖ`. -/
theorem MemLp.partialSups {α E ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [Preorder ι] [LocallyFiniteOrderBot ι]
    {f : ι → α → E} {i : ι} (hf : ∀ j ≤ i, MemLp (f j) p μ) :
    MemLp (partialSups f i) p μ := by
  rw [partialSups_apply]
  exact memLp_finset_sup' _ (fun j hj ↦ hf j (Finset.mem_Iic.mp hj))

end MeasureTheory

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [NormedRing 𝕜]
  [PartialOrder 𝕜] [NormedAddCommGroup E] [PartialOrder E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- An `Lᵖ` class is nonpositive exactly when it is nonpositive almost everywhere. -/
theorem coeFn_nonpos (f : Lp E p μ) : f ≤ᵐ[μ] 0 ↔ f ≤ 0 := by
  rw [← coeFn_le]
  exact ⟨fun h ↦ h.trans_eq (Lp.coeFn_zero E p μ).symm, fun h ↦ h.trans_eq (Lp.coeFn_zero E p μ)⟩

/-- Multiplying an `Lᵖ` class by a nonnegative scalar is monotone if it is so on the values. -/
instance [PosSMulMono 𝕜 E] : PosSMulMono 𝕜 (Lp E p μ) where
  smul_le_smul_of_nonneg_left c hc f g hfg := by
    rw [← coeFn_le] at hfg ⊢
    filter_upwards [coeFn_smul c f, coeFn_smul c g, hfg] with x hf hg hx
    rw [hf, hg]
    exact smul_le_smul_of_nonneg_left hx hc

/-- Multiplying a nonnegative `Lᵖ` class by scalars is monotone if it is so on the values. -/
instance [SMulPosMono 𝕜 E] : SMulPosMono 𝕜 (Lp E p μ) where
  smul_le_smul_of_nonneg_right f hf c d hcd := by
    rw [← coeFn_nonneg] at hf
    rw [← coeFn_le]
    filter_upwards [coeFn_smul c f, coeFn_smul d f, hf] with x hc hd hx
    rw [hc, hd]
    exact smul_le_smul_of_nonneg_right hcd hx

/-- `Lᵖ` with values in an ordered module is an ordered module, ordered almost everywhere. -/
instance [IsOrderedModule 𝕜 E] : IsOrderedModule 𝕜 (Lp E p μ) where

/-- The positive part of a real `Lᵖ` class is nonnegative. -/
@[simp]
theorem posPart_nonneg (f : Lp ℝ p μ) : 0 ≤ Lp.posPart f := by
  rw [← coeFn_nonneg]
  filter_upwards [coeFn_posPart f] with x hx
  rw [Pi.zero_apply, hx]
  exact le_max_right _ _

/-- The positive part of a real `Lᵖ` class vanishes exactly when the class is nonpositive. -/
@[simp]
theorem posPart_eq_zero_iff {f : Lp ℝ p μ} : Lp.posPart f = 0 ↔ f ≤ 0 := by
  rw [← coeFn_le]
  constructor
  · intro h
    have hpos : Lp.posPart f =ᵐ[μ] 0 := by
      rw [h]
      exact coeFn_zero ℝ p μ
    filter_upwards [coeFn_posPart f, hpos, coeFn_zero ℝ p μ] with x hx h₀ h₀'
    rw [h₀', Pi.zero_apply, ← max_eq_right_iff, ← hx, h₀, Pi.zero_apply]
  · intro h
    refine Lp.ext ?_
    filter_upwards [coeFn_posPart f, coeFn_zero ℝ p μ, h] with x hx h₀ hle
    rw [hx, h₀, Pi.zero_apply, max_eq_right_iff]
    exact hle.trans_eq h₀

/-! ### Truncation above a nonnegative level -/

/-- **Truncation above a level `k ≥ 0`**: the class of `x ↦ (f x - k)⁺` for a real `Lᵖ` class `f`.
It lies in `Lᵖ` because `x ↦ (x - k)⁺` is `1`-Lipschitz and vanishes at `0`. At the level `0` it
is the positive part `MeasureTheory.Lp.posPart` (`MeasureTheory.Lp.posPartAbove_zero`). -/
def posPartAbove {k : ℝ} (hk : 0 ≤ k) (f : Lp ℝ p μ) : Lp ℝ p μ :=
  (TauCeti.lipschitzWith_max_sub_const_zero k).compLp (max_eq_right (by linarith)) f

/-- The truncation `(f - k)⁺` is computed almost everywhere pointwise. -/
theorem coeFn_posPartAbove {k : ℝ} (hk : 0 ≤ k) (f : Lp ℝ p μ) :
    ⇑(posPartAbove hk f) =ᵐ[μ] fun x ↦ max (f x - k) 0 :=
  LipschitzWith.coeFn_compLp _ _ f

/-- At the level `0`, truncation is the positive part. -/
@[simp]
theorem posPartAbove_zero (f : Lp ℝ p μ) : posPartAbove le_rfl f = Lp.posPart f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_posPartAbove le_rfl f, coeFn_posPart f] with x h₁ h₂
  rw [h₁, h₂, sub_zero]

/-- Truncation above a nonnegative level is continuous on `Lᵖ`, `1 ≤ p`. -/
theorem continuous_posPartAbove [Fact (1 ≤ p)] {k : ℝ} (hk : 0 ≤ k) :
    Continuous (posPartAbove (μ := μ) (p := p) hk) :=
  LipschitzWith.continuous_compLp (TauCeti.lipschitzWith_max_sub_const_zero k)
    (max_eq_right (by linarith))

/-- The truncation of a real `Lᵖ` class above a nonnegative level is nonnegative. -/
@[simp]
theorem posPartAbove_nonneg {k : ℝ} (hk : 0 ≤ k) (f : Lp ℝ p μ) : 0 ≤ posPartAbove hk f := by
  rw [← coeFn_nonneg]
  filter_upwards [coeFn_posPartAbove hk f] with x hx
  rw [Pi.zero_apply, hx]
  exact le_max_right _ _

/-- The truncation of a real `Lᵖ` class above a level `k ≥ 0` vanishes exactly when the class is
at most `k` almost everywhere. -/
@[simp]
theorem posPartAbove_eq_zero_iff {k : ℝ} (hk : 0 ≤ k) {f : Lp ℝ p μ} :
    posPartAbove hk f = 0 ↔ ∀ᵐ x ∂μ, f x ≤ k := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [coeFn_posPartAbove hk f, h] with x hx h₀
    rw [← sub_nonpos, ← max_eq_right_iff, ← hx, h₀, Pi.zero_apply]
  · intro h
    filter_upwards [coeFn_posPartAbove hk f, h] with x hx hle
    rw [hx, Pi.zero_apply, max_eq_right_iff, sub_nonpos]
    exact hle

/-- Truncation above a nonnegative level does not increase the `Lᵖ` norm. -/
theorem norm_posPartAbove_le {k : ℝ} (hk : 0 ≤ k) (f : Lp ℝ p μ) :
    ‖posPartAbove hk f‖ ≤ ‖f‖ :=
  Lp.norm_le_norm_of_ae_le <| (coeFn_posPartAbove hk f).mono fun x hx ↦ by
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (f x)]) (abs_nonneg _)

/-- **Jensen's inequality for truncation.** For an integrable family `F` of real `Lᵖ` classes,
`1 ≤ p`, a probability measure `ν` on its parameters and a level `k ≥ 0`,
`(∫ F - k)⁺ ≤ ∫ (F - k)⁺` almost everywhere, since `x ↦ (x - k)⁺` is convex. -/
theorem posPartAbove_integral_le [Fact (1 ≤ p)] {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {k : ℝ} (hk : 0 ≤ k) {F : β → Lp ℝ p μ} (hF : Integrable F ν) :
    posPartAbove hk (∫ y, F y ∂ν) ≤ ∫ y, posPartAbove hk (F y) ∂ν := by
  have hG : Integrable (fun y ↦ posPartAbove hk (F y)) ν :=
    hF.mono ((continuous_posPartAbove hk).comp_aestronglyMeasurable hF.1)
      (Filter.Eventually.of_forall fun y ↦ norm_posPartAbove_le hk (F y))
  -- The classes at most `k` form a closed convex set, which contains `F - (F - k)⁺ = min F k`.
  set C : Set (Lp ℝ p μ) := posPartAbove hk ⁻¹' {0}
  have hCc : IsClosed C := isClosed_singleton.preimage (continuous_posPartAbove hk)
  have hCv : Convex ℝ C := by
    intro f hf g hg a b ha hb hab
    simp only [C, Set.mem_preimage, Set.mem_singleton_iff, posPartAbove_eq_zero_iff] at hf hg ⊢
    filter_upwards [hf, hg, coeFn_add (a • f) (b • g), coeFn_smul a f, coeFn_smul b g]
      with x hfx hgx h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hM : ∫ y, (F y - posPartAbove hk (F y)) ∂ν ∈ C := by
    refine hCv.integral_mem hCc (Filter.Eventually.of_forall fun y ↦ ?_) (hF.sub hG)
    simp only [C, Set.mem_preimage, Set.mem_singleton_iff, posPartAbove_eq_zero_iff]
    filter_upwards [coeFn_sub (F y) (posPartAbove hk (F y)), coeFn_posPartAbove hk (F y)]
      with x h₁ h₂
    rw [h₁, Pi.sub_apply, h₂]
    linarith [le_max_left (F y x - k) 0]
  rw [integral_sub hF hG] at hM
  simp only [C, Set.mem_preimage, Set.mem_singleton_iff, posPartAbove_eq_zero_iff] at hM
  have hGnn := (coeFn_nonneg _).2 (integral_nonneg fun y ↦ posPartAbove_nonneg hk (F y) :
    (0 : Lp ℝ p μ) ≤ ∫ y, posPartAbove hk (F y) ∂ν)
  rw [← coeFn_le]
  filter_upwards [coeFn_posPartAbove hk (∫ y, F y ∂ν), hM, hGnn,
    coeFn_sub (∫ y, F y ∂ν) (∫ y, posPartAbove hk (F y) ∂ν)] with x h₁ h₂ h₃ h₄
  rw [h₄, Pi.sub_apply] at h₂
  rw [h₁]
  exact max_le (by linarith) h₃

end MeasureTheory.Lp
