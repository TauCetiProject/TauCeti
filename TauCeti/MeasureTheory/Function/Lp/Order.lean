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
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.Norm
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
    ‖posPartAbove hk f‖ ≤ ‖f‖ := by
  simpa [posPartAbove] using (TauCeti.lipschitzWith_max_sub_const_zero k).norm_compLp_le _ f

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

/-! ### Suprema of directed families -/

section DirectedSup

open Filter Topology

variable [Fact (1 ≤ p)]

/-- For `0 ≤ f ≤ g` in real `Lᵖ`, `1 ≤ p < ∞`, the `p`-th powers of the norms are superadditive:
`‖g - f‖ ^ p + ‖f‖ ^ p ≤ ‖g‖ ^ p`. -/
theorem norm_sub_rpow_add_norm_rpow_le (hp : p ≠ ∞) {f g : Lp ℝ p μ} (hf : 0 ≤ f)
    (hfg : f ≤ g) : ‖g - f‖ ^ p.toReal + ‖f‖ ^ p.toReal ≤ ‖g‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hint (h : Lp ℝ p μ) : Integrable (fun x ↦ ‖h x‖ ^ p.toReal) μ :=
    (Lp.memLp h).integrable_norm_rpow hp0 hp
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp,
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp, ← integral_add (hint _) (hint _)]
  refine integral_mono_ae ((hint _).add (hint _)) (hint _) ?_
  filter_upwards [(coeFn_nonneg f).2 hf, (coeFn_le f g).2 hfg, coeFn_sub g f] with x h₀ h₁ h₂
  simp only [h₂, Pi.sub_apply, Pi.zero_apply, Real.norm_eq_abs] at h₀ h₁ ⊢
  rw [abs_of_nonneg (sub_nonneg.2 h₁), abs_of_nonneg h₀, abs_of_nonneg (h₀.trans h₁)]
  simpa using Real.add_rpow_le_rpow_add (sub_nonneg.2 h₁) h₀ hr

/-- If `0 ≤ y ≤ x` and `‖x‖ ≤ s` in real `Lᵖ`, `1 ≤ p < ∞`, then
`‖x - y‖ ≤ (s ^ p - ‖y‖ ^ p) ^ (1 / p)`. -/
private theorem norm_sub_le_rpow_sub_rpow (hp : p ≠ ∞) {x y : Lp ℝ p μ} {s : ℝ} (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : ‖x‖ ≤ s) :
    ‖x - y‖ ≤ (s ^ p.toReal - ‖y‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hsub := norm_sub_rpow_add_norm_rpow_le hp hy hyx
  have hxs : ‖x‖ ^ p.toReal ≤ s ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) hx hr.le
  rw [← Real.rpow_rpow_inv (norm_nonneg (x - y)) hr.ne', one_div]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (inv_nonneg.2 hr.le)

/-- **Directed suprema in `Lᵖ`.** For `1 ≤ p < ∞`, a nonempty upward directed family of
nonnegative real `Lᵖ` classes with bounded norms has a least upper bound, and this supremum lies
in the closure of the family: it is the limit in `Lᵖ` of an increasing sequence of members. -/
theorem exists_isLUB_mem_closure_of_directedOn (hp : p ≠ ∞) {F : Set (Lp ℝ p μ)}
    (hne : F.Nonempty) (hdir : DirectedOn (· ≤ ·) F) (hnn : ∀ f ∈ F, 0 ≤ f)
    (hbdd : BddAbove (norm '' F)) : ∃ g, IsLUB F g ∧ g ∈ closure F := by
  have hr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  set s := sSup (norm '' F)
  have hs : ∀ f ∈ F, ‖f‖ ≤ s := fun f hf ↦ le_csSup hbdd ⟨f, hf, rfl⟩
  -- A sequence in `F` whose norms tend to `s`, made increasing by directedness.
  obtain ⟨u, -, ha, hu⟩ := exists_seq_tendsto_sSup (hne.image norm) hbdd
  choose a haF haeq using hu
  choose! up hupF hup₁ hup₂ using hdir
  obtain ⟨b, hb0, hbsucc⟩ : ∃ b : ℕ → Lp ℝ p μ, b 0 = a 0 ∧ ∀ n, b (n + 1) = up (b n) (a (n + 1)) :=
    ⟨fun n ↦ Nat.rec (a 0) (fun n bn ↦ up bn (a (n + 1))) n, rfl, fun _ ↦ rfl⟩
  have hbF : ∀ n, b n ∈ F := fun n ↦ by
    induction n with
    | zero => exact hb0 ▸ haF 0
    | succ n ih => exact hbsucc n ▸ hupF _ ih _ (haF _)
  have hab : ∀ n, a n ≤ b n := fun n ↦ by
    cases n with
    | zero => exact hb0.ge
    | succ n => exact hbsucc n ▸ hup₂ _ (hbF n) _ (haF _)
  have hbmono : Monotone b :=
    monotone_nat_of_le_succ fun n ↦ hbsucc n ▸ hup₁ _ (hbF n) _ (haF _)
  have hbs : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ha.congr fun n ↦ (haeq n).symm)
      tendsto_const_nhds (fun n ↦ ?_) fun n ↦ hs _ (hbF n)
    exact norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg (hnn _ (haF n)), abs_of_nonneg (hnn _ (hbF n))]
      exact hab n)
  -- Members above `b n` are within `c n` of `b n`, and `c n → 0`.
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ,
      ∀ n, c n = (s ^ p.toReal - ‖b n‖ ^ p.toReal) ^ (1 / p.toReal) := ⟨_, fun _ ↦ rfl⟩
  have hnear : ∀ n, ∀ x ∈ F, b n ≤ x → ‖x - b n‖ ≤ c n := fun n x hx hbx ↦ by
    rw [hcdef]
    exact norm_sub_le_rpow_sub_rpow hp (hnn _ (hbF n)) hbx (hs x hx)
  have hc : Tendsto c atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := s ^ p.toReal)).sub (hbs.rpow_const (Or.inr hr.le))
    rw [sub_self] at h0
    have h1 := h0.rpow_const (p := 1 / p.toReal) (Or.inr (one_div_pos.2 hr).le)
    rwa [Real.zero_rpow (one_div_pos.2 hr).ne', ← funext hcdef] at h1
  have hdist : ∀ n m, n ≤ m → dist (b n) (b m) ≤ c n := fun n m hnm ↦ by
    rw [dist_comm, dist_eq_norm_sub]
    exact hnear n _ (hbF m) (hbmono hnm)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' c hdist hc)
  refine ⟨g, ⟨fun x hx ↦ ?_, fun u hu ↦ le_of_tendsto' hg fun n ↦ hu (hbF n)⟩,
    mem_closure_of_tendsto hg (Eventually.of_forall hbF)⟩
  -- `up (b n) x` lies above `x` and converges to `g`.
  have hz : Tendsto (fun n ↦ up (b n) x) atTop (𝓝 g) := by
    have hd : Tendsto (fun n ↦ up (b n) x - b n) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ hnear n _ (hupF _ (hbF n) _ hx) (hup₁ _ (hbF n) _ hx)) hc
    simpa using hd.add hg
  exact ge_of_tendsto' hz fun n ↦ hup₂ _ (hbF n) _ hx

omit [Fact (1 ≤ p)] in
/-- **Common refinements in `Lᵖ`.** Two decompositions `∑ i, u i = ∑ k, w k` of a real `Lᵖ` class
into finitely many nonnegative parts have a common nonnegative refinement `x i k`, with
`∑ k, x i k = u i` and `∑ i, x i k = w k`. -/
theorem exists_nonneg_sum_eq_of_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → Lp ℝ p μ} {w : κ → Lp ℝ p μ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ k, 0 ≤ w k)
    (h : ∑ i, u i = ∑ k, w k) :
    ∃ x : ι → κ → Lp ℝ p μ, (∀ i k, 0 ≤ x i k) ∧ (∀ i, ∑ k, x i k = u i) ∧
      ∀ k, ∑ i, x i k = w k := by
  -- The refinement is `x i k = u i * w k / V` with `V = ∑ i, u i`, computed pointwise.
  set V := ⇑(∑ i, u i)
  have hpt : ∀ᵐ a ∂μ, (∀ i, 0 ≤ u i a) ∧ (∀ k, 0 ≤ w k a) ∧ V a = ∑ i, u i a ∧
      V a = ∑ k, w k a := by
    filter_upwards [ae_all_iff.2 fun i ↦ (coeFn_nonneg (u i)).2 (hu i),
      ae_all_iff.2 fun k ↦ (coeFn_nonneg (w k)).2 (hw k), coeFn_finsetSum Finset.univ u,
      h ▸ coeFn_finsetSum Finset.univ w] with a h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃.trans (Finset.sum_apply _ _ _), h₄.trans (Finset.sum_apply _ _ _)⟩
  have hle : ∀ᵐ a ∂μ, ∀ i k, ‖u i a * w k a / V a‖ ≤ ‖w k a‖ := by
    filter_upwards [hpt] with a ha i k
    obtain ⟨hu₀, hw₀, hV, -⟩ := ha
    have hui : u i a ≤ V a := hV ▸ Finset.single_le_sum (fun j _ ↦ hu₀ j) (Finset.mem_univ i)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hu₀ i) (hw₀ k)) ((hu₀ i).trans hui)),
      Real.norm_of_nonneg (hw₀ k), mul_comm (u i a), mul_div_assoc]
    exact mul_le_of_le_one_right (hw₀ k) (div_le_one_of_le₀ hui ((hu₀ i).trans hui))
  have hmem (i : ι) (k : κ) : MemLp (fun a ↦ u i a * w k a / V a) p μ :=
    (Lp.memLp (w k)).of_le (((Lp.aestronglyMeasurable (u i)).mul
      (Lp.aestronglyMeasurable (w k))).div₀ (Lp.aestronglyMeasurable _))
      (hle.mono fun a ha ↦ ha i k)
  have hx : ∀ᵐ a ∂μ, ∀ i k, (hmem i k).toLp _ a = u i a * w k a / V a :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ (hmem i k).coeFn_toLp
  refine ⟨fun i k ↦ (hmem i k).toLp _, fun i k ↦ ?_, fun i ↦ Lp.ext ?_, fun k ↦ Lp.ext ?_⟩
  · rw [← coeFn_nonneg]
    filter_upwards [hx, hpt] with a hxa ha
    obtain ⟨hu₀, hw₀, hV, -⟩ := ha
    rw [hxa, Pi.zero_apply, hV]
    exact div_nonneg (mul_nonneg (hu₀ i) (hw₀ k)) (Finset.sum_nonneg fun j _ ↦ hu₀ j)
  · filter_upwards [coeFn_finsetSum Finset.univ fun k ↦ (hmem i k).toLp _, hx, hpt]
      with a hs hxa ha
    obtain ⟨hu₀, -, hV, hW⟩ := ha
    rw [hs, Finset.sum_apply]
    simp only [hxa]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← hW]
    rcases eq_or_ne (V a) 0 with hV0 | hV0
    · rw [hV0, div_zero, (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hu₀ j).1 (hV.symm.trans hV0) i
        (Finset.mem_univ i)]
    · exact mul_div_cancel_right₀ _ hV0
  · filter_upwards [coeFn_finsetSum Finset.univ fun i ↦ (hmem i k).toLp _, hx, hpt]
      with a hs hxa ha
    obtain ⟨-, hw₀, hV, hW⟩ := ha
    rw [hs, Finset.sum_apply]
    simp only [hxa]
    rw [← Finset.sum_div, ← Finset.sum_mul, ← hV]
    rcases eq_or_ne (V a) 0 with hV0 | hV0
    · rw [hV0, div_zero, (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw₀ j).1 (hW.symm.trans hV0) k
        (Finset.mem_univ k)]
    · exact mul_div_cancel_left₀ _ hV0

end DirectedSup

end MeasureTheory.Lp
