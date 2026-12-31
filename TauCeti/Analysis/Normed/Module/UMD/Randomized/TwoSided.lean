/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.DifferenceTests
public import TauCeti.Probability.Martingale.Transform.OperatorField.OrderedLimits
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Order.Filter.AtTopBot.Prod
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Process.Filtration.BackwardLimit
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Randomizing integer-time martingale differences

For a two-sided expansion, randomize the backward limit together with any finite set
of jumps. Every fixed selection eventually lies in the window as the two cutoffs
tend independently to infinity. The extra sign, indexed by `none`, always multiplies
the backward limit, even when the window omits early jumps.

The upper bound controls the supremum of these randomized norms by the supremum
of the level norms. For a fixed selection, apply Fatou's lemma on the product with
the sign cube as the starting value tends to the backward limit. This works even
at p = 1 on an infinite measure space.

The lower bound controls the terminal norm of a predictable transform by the
supremum for its transformed jumps. Fatou's lemma now applies on the original
space, before integrability of the terminal value has been established. Together
the estimates reduce the terminal comparison to comparing two finite randomized
sums at a time. The input and output spaces can differ.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5.a and 4.2, especially pp. 300–301.
-/

public noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti.UMD

variable {E Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {c u : Ω → E} {d : ℤ → Ω → E} {F : Filtration ℤ m} [SigmaFiniteFiltration μ F]
  {C : ℝ≥0} {upper : Bool}

-- All three estimates are automatic when the norm on the right is infinite.
-- A zero randomized constant is possible only for a trivial space.
private theorem RandomBound.le_mul_of_lt_top (h : RandomBound E upper p C) (hp : 1 ≤ p)
    {X Y : ℝ≥0∞} (hY : Subsingleton E → Y = 0)
    (hfin : Y < ∞ → X ≤ C * Y) : X ≤ C * Y := by
  rcases eq_top_or_lt_top Y with htop | hlt
  · have : Nontrivial E := by
      by_contra! hE
      exact ENNReal.zero_ne_top ((hY hE).symm.trans htop)
    have hC := (zero_lt_one.trans_le (h.one_le (zero_lt_one.trans_le hp).ne')).ne'
    rw [htop, ENNReal.mul_top hC]
    exact le_top
  exact hfin hlt

private theorem RandomBound.le_Ioc (h : RandomBound E upper p C) (hp : 1 ≤ p) (ht : p ≠ ∞)
    {a b : ℤ} (hc : AEStronglyMeasurable[F a] c μ)
    (hd : ∀ j, AEStronglyMeasurable[F j] (d j) μ) (hL : ∀ j, MemLp (d j) p μ)
    (hzero : ∀ j, IsRelativeCondExp (F.le (j - 1)) μ (d j) 0)
    (hab : a ≤ b) :
    let R := rademacherELpNorm (fun i : Option (Ioc a b) ↦ i.elim c fun j ↦ d j) p μ
    let D := eLpNorm (c + ∑ j ∈ Ioc a b, d j) p μ
    (if upper then R else D) ≤ C * (if upper then D else R) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  let G := F.comp (Nat.mono_cast.const_add a)
  have hG (i : ℕ) : G i = F (a + i) := Filtration.comp_apply _ _ _
  let D (i : Fin n) := d (a + i + 1)
  have hD : LpDifferences μ G p D := by
    rw [lpDifferences_iff]
    intro i
    refine ⟨?_, hL _, fun s hs hμ ↦ ?_⟩
    · rw [hG, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact hd _
    rw [hG] at hs
    have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμ.ne
    have hi := ((hL (a + i + 1)).restrict s).integrable hp
    have hz := hzero (a + i + 1)
    rw [add_sub_cancel_right] at hz
    exact ⟨hi, by simpa only [Pi.zero_apply, integral_zero] using
      (hz.setIntegral_eq_of_integrableOn hs hi).symm⟩
  have hw := h.le_of_lpDifferences_with_initial_value hD hp ht (x := c)
    (by rw [hG, Nat.cast_zero, add_zero]; exact hc)
  -- Coordinate zero corresponds to the tail and successor coordinates to (a, a + n].
  let e : Fin n ≃ ↥(Ioc a (a + n)) :=
    { toFun i := ⟨a + i + 1, mem_Ioc.mpr (by omega)⟩
      invFun j := ⟨(j.val - a - 1).toNat, by have := mem_Ioc.mp j.property; omega⟩
      left_inv i := by ext; simp; omega
      right_inv j := by ext; have := mem_Ioc.mp j.property; simp; omega }
  let σ := (finSuccEquiv n).trans (Equiv.optionCongr e)
  have hr : Function.extend σ.toEmbedding (Fin.cons c D) 0 =
      (fun i : Option (Ioc a (a + n)) ↦ i.elim c fun j ↦ d j) := by
    funext i
    obtain ⟨k, rfl⟩ := σ.surjective i
    refine (σ.toEmbedding.injective.extend_apply _ _ k).trans ?_
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [σ, D, e]
  have hs : (fun ω ↦ c ω + ∑ i, D i ω) = c + ∑ j ∈ Ioc a (a + n), d j := by
    rw [sum_Ioc_add_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp only [D, Finset.sum_fn, Pi.add_def]
  dsimp only at hw ⊢
  rwa [← rademacherELpNorm_extend_zero _ _ _ σ.toEmbedding, hr, hs] at hw

/-- The lower randomized estimate for a two-sided martingale expansion converging
almost everywhere. Neither the terminal value nor the tail term needs an Lᵖ hypothesis. -/
theorem RandomBound.eLpNorm_le_mul_iSup_rademacherELpNorm_of_tendsto_sum_Ioc
    (h : RandomBound E false p C) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hc : AEStronglyMeasurable[⨅ j, F j] c μ)
    (hd : ∀ j, AEStronglyMeasurable[F j] (d j) μ)
    (hzero : ∀ j, IsRelativeCondExp (F.le (j - 1)) μ (d j) 0)
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun t : ℤ × ℤ ↦ c ω + ∑ j ∈ Ioc t.1 t.2, d j ω)
      (atBot ×ˢ atTop) (𝓝 (u ω))) :
    eLpNorm u p μ ≤ C * ⨆ s : Finset ℤ,
      rademacherELpNorm (fun i : Option s ↦ i.elim c fun j ↦ d j) p μ := by
  let R (s : Finset ℤ) := rademacherELpNorm (fun i : Option s ↦ i.elim c fun j ↦ d j) p μ
  refine h.le_mul_of_lt_top hp (fun hE ↦ ?_) fun hfin ↦ ?_
  · refine le_antisymm (iSup_le fun s ↦ ?_) zero_le
    simp only [Subsingleton.elim (fun i : Option s ↦ i.elim c fun j ↦ d j) 0,
      rademacherELpNorm_zero, le_refl]
  -- Selecting one jump from the window consisting of that jump and the tail recovers Lᵖ.
  have hL (j : ℤ) : MemLp (d j) p μ := by
    have hm := (hd j).mono (F.le j)
    let s : Finset ℤ := {j}
    let e : Unit ↪ Option s := ⟨fun _ ↦ some ⟨j, by simp [s]⟩, Function.injective_of_subsingleton _⟩
    have hle := rademacherELpNorm_comp_embedding_le p μ
      (fun i : Option s ↦ i.elim c fun k ↦ d k) e hp
    rw [rademacherELpNorm_of_unique _ _ _ hm] at hle
    exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
      (hle.trans_lt ((le_iSup R s).trans_lt hfin))
  refine eLpNorm_le_of_ae_tendsto_of_frequently_le
    (Φ := fun t : ℤ × ℤ ↦ c + ∑ j ∈ Ioc t.1 t.2, d j) (u := atBot ×ˢ atTop)
    (by simpa only [Pi.add_apply, Finset.sum_apply] using hu) ?_
  refine (eventually_fst_le_snd_atBot_prod_atTop.mono fun t hab ↦ ?_).frequently
  refine (h.le_Ioc hp ht (hc.mono (iInf_le F t.1)) hd hL hzero hab).trans ?_
  exact mul_le_mul_right (le_iSup R (Ioc t.1 t.2)) _

variable {f : ℤ → Ω → E}

/-- The upper randomized estimate for any finite selection of jumps together with
the backward limit. Almost everywhere backward convergence suffices, even at p = 1.
No forward limit is required. -/
theorem RandomBound.iSup_rademacherELpNorm_le_of_martingaleOnCover
    (h : RandomBound E true p C) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hf : MartingaleOnCover f F μ) (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    (⨆ s : Finset ℤ, rademacherELpNorm
      (fun i : Option s ↦ i.elim c fun j ↦ f j - f (j.val - 1)) p μ) ≤
      C * ⨆ j, eLpNorm (f j) p μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  refine h.le_mul_of_lt_top hp (fun hE ↦ by simp [Subsingleton.elim f 0]) fun hfin ↦ ?_
  have hL (j : ℤ) := (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
    ((le_iSup (fun k ↦ eLpNorm (f k) p μ) j).trans_lt hfin)
  have hd (j : ℤ) : AEStronglyMeasurable[F j] (f j - f (j - 1)) μ :=
    ((hf.stronglyAdapted j).sub ((hf.stronglyAdapted _).mono
      (F.mono (sub_le_self j zero_le_one)))).aestronglyMeasurable
  -- On the fixed sign cube only the initial coordinate varies with the window.
  refine iSup_le fun s ↦ ?_
  let D (x : Ω → E) (i : Option s) := i.elim x fun j ↦ f j - f (j.val - 1)
  have hm {x : Ω → E} (hx : AEStronglyMeasurable x μ) (i : Option s) :
      AEStronglyMeasurable (D x i) μ := by
    cases i with
    | none => exact hx
    | some j => exact (hd j).mono (F.le _)
  rw [rademacherELpNorm_eq_eLpNorm_prod _ _ _ (hm (aestronglyMeasurable_of_tendsto_ae
    atBot (fun j ↦ (hL j).aestronglyMeasurable) hc))]
  refine eLpNorm_le_of_ae_tendsto_of_frequently_le (u := atBot ×ˢ atTop)
    (Φ := fun (t : ℤ × ℤ) (z : (Option s → ℤˣ) × Ω) ↦ ∑ i, z.1 i • D (f t.1) i z.2) ?_ ?_
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hc] with z hz
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    cases i with
    | none => exact (hz.comp tendsto_fst).const_smul (z.1 none)
    | some j => exact tendsto_const_nhds
  -- Once the window contains s, suppress all jumps outside s.
  refine Eventually.frequently ?_
  filter_upwards [eventually_fst_le_snd_atBot_prod_atTop,
    Finset.tendsto_Ioc_atBot_prod_atTop.eventually (eventually_ge_atTop s)] with t hab hst
  rw [← rademacherELpNorm_eq_eLpNorm_prod _ _ _ (hm (hL t.1).aestronglyMeasurable)]
  have hw := h.le_Ioc hp ht (hf.stronglyAdapted t.1).aestronglyMeasurable hd
    (fun j ↦ (hL j).sub (hL _)) (fun j ↦ hf.isRelativeCondExp_sub (sub_le_self j zero_le_one)) hab
  simp only [↓reduceIte, sum_Ioc_sub_sub_one f hab, add_sub_cancel] at hw
  refine le_trans ?_ (hw.trans (mul_le_mul_right (le_iSup (fun j ↦ eLpNorm (f j) p μ) t.2) _))
  let e : s ↪ ↥(Ioc t.1 t.2) := ⟨Set.inclusion hst, Set.inclusion_injective hst⟩
  refine le_trans (le_of_eq ?_) (rademacherELpNorm_comp_embedding_le p μ
    (fun i : Option (Ioc t.1 t.2) ↦ i.elim (f t.1) fun j ↦ f j - f (j.val - 1)) e.optionMap hp)
  apply congrArg (fun x : Option s → Ω → E ↦ rademacherELpNorm x p μ)
  funext i
  cases i <;> rfl

/-- For a generated martingale the upper estimate uses the norm of the generator,
even when the filtration does not generate the ambient σ-algebra. -/
theorem RandomBound.iSup_rademacherELpNorm_le_of_isRelativeCondExp
    (h : RandomBound E true p C) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hf : ∀ j, IsRelativeCondExp (F.le j) μ u (f j))
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    (⨆ s : Finset ℤ, rademacherELpNorm
      (fun i : Option s ↦ i.elim c fun j ↦ f j - f (j.val - 1)) p μ) ≤ C * eLpNorm u p μ := by
  refine h.le_mul_of_lt_top hp (fun hE ↦ by simp [Subsingleton.elim u 0]) fun hfin ↦ ?_
  have hu := (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr hfin
  obtain ⟨g, hg, hgrel, hfg⟩ := hu.exists_martingaleOnCover_ae_eq hp hf
  have hgc : ∀ᵐ ω ∂μ, Tendsto (g · ω) atBot (𝓝 (c ω)) := by
    filter_upwards [hc, ae_all_iff.mpr hfg] with ω hω he
    simpa only [he] using hω
  refine le_trans ?_ ((h.iSup_rademacherELpNorm_le_of_martingaleOnCover hp ht hg hgc).trans
    (mul_le_mul_right (iSup_le fun j ↦ (hgrel j).eLpNorm_le hp) _))
  refine iSup_mono fun s ↦ le_of_eq (rademacherELpNorm_congr_ae _ _ _ fun i ↦ ?_)
  cases i with
  | none => exact .rfl
  | some j => exact (hfg j).sub (hfg _)

/-- The lower randomized estimate bounds the terminal value of a predictable transform
by the randomized transformed jumps, including the transformed backward limit. Only
measurability of the coefficient orbits is required, with no uniform bound. -/
theorem RandomBound.eLpNorm_le_mul_iSup_rademacherELpNorm_of_isTransformPath
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {g : ℤ → Ω → Y} {t : Ω → Y}
    (h : RandomBound Y false p C) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hf : MartingaleOnCover f F μ) (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω)))
    (hz : ∀ x, StronglyMeasurable[⨅ j, F j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[F (j - 1)] fun ω ↦ v j ω x)
    (hpath : IsTransformPath μ z v f g t) :
    eLpNorm t p μ ≤ C * ⨆ s : Finset ℤ, rademacherELpNorm
      (fun i : Option s ↦ i.elim (fun ω ↦ z ω (c ω)) fun j ω ↦
        v j ω (f j ω - f (j.val - 1) ω)) p μ := by
  refine h.eLpNorm_le_mul_iSup_rademacherELpNorm_of_tendsto_sum_Ioc (F := F)
    (c := fun ω ↦ z ω (c ω)) (d := fun j ω ↦ v j ω (f j ω - f (j - 1) ω))
    hp ht ?_ ?_ ?_ (hpath.tendsto_sum_Ioc hc)
  · refine ⟨_, hf.stronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot.clm_apply_of_forall hz,
      hc.mono fun ω hω ↦ ?_⟩
    exact congrArg (z ω) hω.limUnder_eq.symm
  · intro j
    have hle := F.mono (sub_le_self j zero_le_one)
    exact (((hf.stronglyAdapted j).sub ((hf.stronglyAdapted _).mono hle)).clm_apply_of_forall
      (fun x ↦ (hv j x).mono hle)).aestronglyMeasurable
  · intro j
    have hle := sub_le_self j zero_le_one
    simpa only [Pi.zero_def, map_zero, Pi.sub_apply] using
      (hf.isRelativeCondExp_sub hle).clm_apply_of_forall
        ((hf.sigmaIntegrable hle).sub (hf.sigmaIntegrable le_rfl)) (hv j)

end TauCeti.UMD
