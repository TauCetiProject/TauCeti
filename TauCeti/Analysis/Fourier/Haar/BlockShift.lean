/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Martingale
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import TauCeti.Probability.Distributions.Rademacher.Moment

/-!
# Haar shifts with bounded real generators on one generation

Replace each cancellative Haar function by a linear combination of its descendants at a
fixed depth, with real coefficients of absolute value at most one. These shifts have
randomized upper bound given by the upper real-sign randomized martingale bound, and
finite shift bound at most the product of the lower and upper bounds. The estimates are
independent of the depth and of the choice of coefficients at different parent cells.
These estimates allow unconditional convergence of the associated series in Bochner `Lᵖ`
for finite `p ≥ 1`.

Depth zero includes the even Haar generator; depth one includes Petermichl's odd generator.
Real signs are used also for complex fibres regarded as real spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

/-- The replacement for the Haar function at index `n + 1`, using its descendants at depth
`r`. The coefficients may vary freely between parent cells. -/
def haarBlockGenerator (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : I) : ℝ :=
  ∑ j ∈ Finset.Ico (2 ^ r * (n + 1)) (2 ^ r * (n + 2)), a j * haarFun j x

/-- The descendant expansion of a Haar-shift generator. -/
theorem haarBlockGenerator_def (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockGenerator r a n x =
      ∑ j ∈ Finset.Ico (2 ^ r * (n + 1)) (2 ^ r * (n + 2)), a j * haarFun j x := (rfl)

/-- Zero descendant coefficients give the zero generator. -/
@[simp]
theorem haarBlockGenerator_zero (r n : ℕ) : haarBlockGenerator r 0 n = 0 := by
  ext x
  simp [haarBlockGenerator_def]

/-- Haar block generators preserve addition of descendant coefficients. -/
@[simp]
theorem haarBlockGenerator_add (r : ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    haarBlockGenerator r (a + b) n = haarBlockGenerator r a n + haarBlockGenerator r b n := by
  ext x
  simp [haarBlockGenerator_def, add_mul, Finset.sum_add_distrib]

/-- Haar block generators preserve real scalar multiplication of descendant coefficients. -/
@[simp]
theorem haarBlockGenerator_smul (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (b : ℝ) :
    haarBlockGenerator r (b • a) n = b • haarBlockGenerator r a n := by
  ext x
  simp [haarBlockGenerator_def, mul_assoc, Finset.mul_sum]

/-- A depth-zero shift multiplies each cancellative Haar function by its coefficient. -/
@[simp]
theorem haarBlockGenerator_zero_depth (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockGenerator 0 a n x = a (n + 1) * haarFun (n + 1) x := by
  simp [haarBlockGenerator_def, Nat.Ico_succ_singleton]

/-- A depth-one block is a linear combination of the two child Haar functions.
Coefficients `1` and `-1` give Petermichl's generator. -/
theorem haarBlockGenerator_one_depth (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockGenerator 1 a n x = a (2 * (n + 1)) * haarFun (2 * (n + 1)) x +
      a (2 * (n + 1) + 1) * haarFun (2 * (n + 1) + 1) x := by
  rw [haarBlockGenerator_def]
  simp only [pow_one]
  have he : 2 * (n + 2) = 2 * (n + 1) + 1 + 1 := by omega
  rw [he, Finset.sum_Ico_succ_top (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- Petermichl's generator is the depth-one Haar block generator with alternating signs. -/
theorem haarBlockGenerator_one_neg_one_pow (n : ℕ) (x : I) :
    haarBlockGenerator 1 (fun j ↦ (-1 : ℝ) ^ j) n x =
      haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x := by
  simp only [haarBlockGenerator_one_depth, pow_mul, neg_one_sq, one_pow, pow_add,
    pow_one, one_mul, neg_one_mul, sub_eq_add_neg]

/-- A Haar block generator is measurable once all its descendants have been revealed. -/
theorem measurable_haarBlockGenerator_dyadicFiltration (r : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable[dyadicFiltration (2 ^ r * (n + 2))] (haarBlockGenerator r a n) := by
  unfold haarBlockGenerator
  apply Finset.measurable_fun_sum
  intro j hj
  exact measurable_const.mul ((measurable_haarFun_dyadicFiltration j).mono
    (dyadicFiltration.mono (Finset.mem_Ico.mp hj).2) le_rfl)

/-- A Haar block generator has zero integral on any event measurable before the
first Haar function in its depth-`r` descendant block is revealed. -/
theorem setIntegral_haarBlockGenerator_eq_zero (r : ℕ) (a : ℕ → ℝ) (n : ℕ)
    {k : ℕ} (hk : k ≤ 2 ^ r * (n + 1)) {A : Set I}
    (hA : MeasurableSet[dyadicFiltration k] A) :
    ∫ x in A, haarBlockGenerator r a n x = 0 := by
  simp only [haarBlockGenerator_def]
  rw [integral_finsetSum _ (fun j _ ↦
    (((memLp_haarFun 1 j).integrable le_rfl).const_mul (a j)).integrableOn)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul, setIntegral_haarFun_eq_zero
    (lt_of_lt_of_le (by positivity : 0 < 2 ^ r * (n + 1)) (Finset.mem_Ico.mp hj).1)
    (hk.trans (Finset.mem_Ico.mp hj).1) hA, mul_zero]

/-- Haar block generators are measurable. -/
@[fun_prop]
theorem measurable_haarBlockGenerator (r : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (haarBlockGenerator r a n) := by
  unfold haarBlockGenerator
  fun_prop

/-- Haar block generators belong to every `Lᵖ` on the unit interval. -/
theorem memLp_haarBlockGenerator (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (haarBlockGenerator r a n) p :=
  memLp_finsetSum _ fun j _ ↦ (memLp_haarFun p j).const_mul (a j)

/-- A Haar block generator vanishes outside its parent cell. -/
theorem haarBlockGenerator_eq_zero_of_notMem (r : ℕ) (a : ℕ → ℝ) (n : ℕ) {x : I}
    (hx : x ∉ dyadicCell (n + 1)) : haarBlockGenerator r a n x = 0 := by
  rw [haarBlockGenerator_def]
  apply Finset.sum_eq_zero
  intro j hj
  have hq : 0 < 2 ^ r := by positivity
  have hlow := (Finset.mem_Ico.mp hj).1
  have hhigh := (Finset.mem_Ico.mp hj).2
  have hdiv : j / 2 ^ r = n + 1 := by
    apply Nat.div_eq_of_lt_le <;> nlinarith
  have hnot : x ∉ dyadicCell j := by
    intro h
    have := mem_dyadicCell_div_two_pow (by nlinarith : 2 ^ r ≤ j) h
    exact hx (hdiv ▸ this)
  rw [haarFun_eq_zero (by nlinarith) hnot, mul_zero]

private theorem haarBlockGenerator_eq_atom (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockGenerator r a n x =
      if dyadicAtom (2 ^ r * (n + 1)) x < 2 ^ r * (n + 2) then
        a (dyadicAtom (2 ^ r * (n + 1)) x) *
          haarFun (dyadicAtom (2 ^ r * (n + 1)) x) x else 0 := by
  rw [haarBlockGenerator_def, sum_Ico_eq_dyadicAtom (by positivity)
    (by nlinarith [pow_pos (by decide : 0 < 2) r])
    (fun j x ↦ a j * haarFun j x) (fun j hj _ _ hx ↦ by
      rw [haarFun_eq_zero (lt_of_lt_of_le (by positivity) hj) hx, mul_zero])]

/-- Bounded descendant coefficients give pointwise domination by the parent Haar function.
There is no loss depending on the depth or the number of descendants. -/
theorem norm_haarBlockGenerator_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (n : ℕ) (x : I) :
    ‖haarBlockGenerator r a n x‖ ≤ ‖haarFun (n + 1) x‖ := by
  by_cases hx : x ∈ dyadicCell (n + 1)
  · have hh : ‖haarFun (n + 1) x‖ = 1 := by
      rw [dyadicCell_eq_union (by omega : 0 < n + 1)] at hx
      rcases hx with hx | hx
      · simp [haarFun_eq_one (by omega) hx]
      · simp [haarFun_eq_neg_one (by omega) hx]
    rw [hh, haarBlockGenerator_eq_atom]
    split_ifs
    · rw [norm_mul]
      have hpos : 0 < dyadicAtom (2 ^ r * (n + 1)) x :=
        lt_of_lt_of_le (by positivity) (dyadicAtom_mem_Ico (by positivity) x).1
      exact (mul_le_mul_of_nonneg_right (ha _ hpos) (norm_nonneg _)).trans
        (by simpa using norm_haarFun_le (dyadicAtom (2 ^ r * (n + 1)) x) x)
    · simp
  · simp [haarBlockGenerator_eq_zero_of_notMem r a n hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} {N : ℕ}

/-- On a block contained in one dyadic partition, a bounded Haar block shift is a
pointwise real contraction of the corresponding Haar block. The scalar is common to
all vector coefficients because at most one parent cell contributes. -/
private theorem sum_Ico_haarBlockGenerator_smul_eq_smul {r m n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (hm : 0 < m) (hn : n ≤ 2 * m)
    (c : ℕ → E) (x : I) :
    ∃ t : ℝ, |t| ≤ 1 ∧
      (∑ j ∈ Finset.Ico m n, haarBlockGenerator r a (j - 1) x • c j) =
        t • ∑ j ∈ Finset.Ico m n, haarFun j x • c j := by
  have hgen := sum_Ico_eq_dyadicAtom hm hn
    (fun j x ↦ haarBlockGenerator r a (j - 1) x • c j)
    (fun j hj _ x hx ↦ by
      rw [haarBlockGenerator_eq_zero_of_notMem r a (j - 1) (by
        simpa only [Nat.sub_add_cancel (hm.trans_le hj)] using hx), zero_smul]) x
  have hhaar := sum_Ico_eq_dyadicAtom hm hn (fun j x ↦ haarFun j x • c j)
    (fun j hj _ _ hx ↦ by rw [haarFun_eq_zero (hm.trans_le hj) hx, zero_smul]) x
  rw [hgen, hhaar]
  by_cases h : dyadicAtom m x < n
  · simp only [h, ↓reduceIte]
    let j := dyadicAtom m x
    have hj : 0 < j := hm.trans_le (dyadicAtom_mem_Ico hm x).1
    have hb : ‖haarBlockGenerator r a (j - 1) x‖ ≤ ‖haarFun j x‖ := by
      simpa only [Nat.sub_add_cancel hj] using norm_haarBlockGenerator_le ha (j - 1) x
    refine ⟨haarBlockGenerator r a (j - 1) x / haarFun j x, ?_, ?_⟩
    · simpa only [← Real.norm_eq_abs, norm_div] using
        div_le_one_of_le₀ hb (norm_nonneg _)
    · by_cases hz : haarFun j x = 0
      · have hg : haarBlockGenerator r a (j - 1) x = 0 :=
          norm_le_zero_iff.mp (by simpa [hz] using hb)
        simp [j, hz, hg]
      · simp [j, smul_smul, hz]
  · exact ⟨0, by norm_num, by simp [h]⟩

/-- Independent signs on arbitrary parent blocks give a contraction from the original
Haar blocks to their bounded descendant replacements. No martingale bound is needed here. -/
theorem rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le {ι : Type*} [Fintype ι]
    {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (m n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, n i ≤ 2 * m i)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : ι → ℕ → E) :
    rademacherELpNorm (fun i x ↦ ∑ j ∈ Finset.Ico (m i) (n i),
      haarBlockGenerator r a (j - 1) x • c i j) p volume ≤
    rademacherELpNorm (fun i x ↦ ∑ j ∈ Finset.Ico (m i) (n i),
      haarFun j x • c i j) p volume := by
  classical
  have hmg (i : ι) : AEStronglyMeasurable
      (fun x ↦ ∑ j ∈ Finset.Ico (m i) (n i),
        haarBlockGenerator r a (j - 1) x • c i j) volume := by
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (measurable_haarBlockGenerator r a (j - 1)).stronglyMeasurable
        |>.aestronglyMeasurable.smul_const (c i j)
  have hmh (i : ι) : AEStronglyMeasurable
      (fun x ↦ ∑ j ∈ Finset.Ico (m i) (n i), haarFun j x • c i j) volume := by
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (measurable_haarFun j).stronglyMeasurable.aestronglyMeasurable.smul_const (c i j)
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hmg,
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hmh]
  apply eLpNorm_mono_eNorm
    ((aestronglyMeasurable_sum_units_smul_prod _ volume hmg).eLpNorm_prod_left)
  intro x
  simp only [eNorm_eq_self]
  choose t ht he using fun i ↦
    sum_Ico_haarBlockGenerator_smul_eq_smul (r := r) ha (hm i) (hn i) (c i) x
  have hp' : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hp_top hp
  rw [← ENNReal.ofReal_toReal hp_top]
  simp_rw [eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment (by positivity : 0 < p.toReal)]
  simp_rw [he]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [one_mul] using rademacherMoment_smul_le hp' ht
      (fun i ↦ ∑ j ∈ Finset.Ico (m i) (n i), haarFun j x • c i j))

/-- The randomization of bounded Haar block generators is dominated by that of the
original Haar functions, with sharp contraction constant one. -/
theorem rademacherELpNorm_haarBlockGenerator_smul_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    rademacherELpNorm (fun i x ↦ haarBlockGenerator r a i.val x • c i) p volume ≤
      rademacherELpNorm (fun i x ↦ haarFun (i.val + 1) x • c i) p volume := by
  simpa only [Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.add_sub_cancel] using
    rademacherELpNorm_sum_Ico_haarBlockGenerator_smul_le ha
      (fun i : Fin N ↦ i.val + 1) (fun i ↦ i.val + 2)
      (fun _ ↦ by omega) (fun _ ↦ by omega) hp hp_top (fun i _ ↦ c i)

variable [CompleteSpace E]

/-- Haar block outputs with arbitrary real coefficients are martingale differences,
for the filtration sampled at the descendant block boundaries. -/
theorem lpDifferences_haarBlockGenerator_smul (r : ℕ) (a : ℕ → ℝ) (c : Fin N → E)
    (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp
      (τ := fun n : ℕ ↦ 2 ^ r * (n + 1))
      ((monotone_id.add_const 1).const_mul (Nat.zero_le _))) p
      (fun i x ↦ haarBlockGenerator r a i.val x • c i) := by
  convert lpDifferences_sum_Ico_haarFun_smul
    ((monotone_id.add_const 1).const_mul (Nat.zero_le (2 ^ r)))
    (by positivity) (fun i j ↦ a j • c i) p using 3
  simp only [haarBlockGenerator_def, Finset.sum_smul, mul_smul, id_eq]
  apply Finset.sum_congr
  · congr 1
  · intro j _
    exact smul_comm _ _ _

/-- The upper real-sign randomized martingale bound controls the randomized block shift. -/
theorem rademacherELpNorm_haarBlockGenerator_smul_le_of_randomBound {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    rademacherELpNorm (fun i x ↦ haarBlockGenerator r a i.val x • c i) p volume ≤
      B * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume :=
  (rademacherELpNorm_haarBlockGenerator_smul_le ha hp hp_top c).trans
    (hB.le_of_lpDifferences (lpDifferences_haarFun_smul c p) hp hp_top)

/-- The finite block shift has norm bounded by the product of the lower and upper real-sign
randomized martingale bounds, independently of the depth. -/
theorem eLpNorm_sum_haarBlockGenerator_smul_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    eLpNorm (fun x ↦ ∑ i, haarBlockGenerator r a i.val x • c i) p volume ≤
      (A * B : ℝ≥0) * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume := by
  have hl := hA.le_of_lpDifferences (lpDifferences_haarBlockGenerator_smul r a c p) hp hp_top
  have hu := rademacherELpNorm_haarBlockGenerator_smul_le_of_randomBound (r := r) ha hB hp hp_top c
  exact hl.trans (by
    simpa only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_mul, mul_assoc] using
      mul_le_mul' (le_refl (A : ℝ≥0∞)) hu)

/-- Randomized finite block shifts of an arbitrary Bochner input are bounded by its full
norm times the upper real-sign randomized martingale bound. No lower bound is needed,
and suppression of the mean costs no factor. -/
theorem rademacherELpNorm_haarBlockGenerator_smul_haarCoeff_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p) (N : ℕ) :
    rademacherELpNorm (fun i : Fin N ↦ fun x ↦
      haarBlockGenerator r a i.val x • haarCoeff f (i.val + 1)) p volume ≤
      B * eLpNorm f p volume := by
  let F := dyadicFiltration.comp (τ := fun j : ℕ ↦ j + 1) (monotone_id.add_const 1)
  have heq (j : ℕ) :
      (fun x : I ↦ ∑ k ∈ Finset.range (j + 1), haarFun k x • haarCoeff f k) =ᵐ[volume]
        volume[f | F j] := by
    simpa only [F, Filtration.comp_apply] using
      sum_range_haarFun_smul_haarCoeff_ae_eq_condExp (hf.integrable hp) (Nat.succ_pos j)
  have hd (i : Fin N) : (fun x : I ↦ haarFun (i.val + 1) x • haarCoeff f (i.val + 1)) =ᵐ[volume]
      volume[f | F (i.val + 1)] - volume[f | F i.val] := by
    filter_upwards [heq (i.val + 1), heq i.val] with x hx hx'
    simp only [Pi.sub_apply, ← hx, ← hx', Finset.sum_range_succ, add_sub_cancel_left]
  have hu := hB.rademacherELpNorm_le_with_initial_value (martingale_condExp f F volume)
    hp hp_top (n := N) (hf.condExp hp)
  rw [← rademacherELpNorm_congr_ae _ p volume hd] at hu
  exact (rademacherELpNorm_haarBlockGenerator_smul_le (r := r) ha hp hp_top _).trans
    (hu.trans (mul_le_mul' le_rfl (eLpNorm_condExp_le_eLpNorm f hp)))

/-- Ordered finite block shifts satisfy the product estimate with respect to the full
input norm. The input may have nonzero mean, and suppressing its mean costs no factor. -/
theorem eLpNorm_sum_haarBlockGenerator_smul_haarCoeff_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p) (N : ℕ) :
    eLpNorm (fun x ↦ ∑ i : Fin N,
      haarBlockGenerator r a i.val x • haarCoeff f (i.val + 1)) p volume ≤
      (A * B : ℝ≥0) * eLpNorm f p volume := by
  have hl := hA.le_of_lpDifferences
    (lpDifferences_haarBlockGenerator_smul r a (fun i : Fin N ↦ haarCoeff f (i.val + 1)) p)
    hp hp_top
  have hu := rademacherELpNorm_haarBlockGenerator_smul_haarCoeff_le (r := r)
    ha hB hp hp_top hf N
  exact hl.trans (by
    simpa only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_mul, mul_assoc] using
      mul_le_mul' (le_refl (A : ℝ≥0∞)) hu)

end TauCeti.unitInterval
