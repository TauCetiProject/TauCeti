/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Colored multiplicities of bounded size

Finite colored multiplicity boxes count genuine finitely supported functions of bounded
`Finsupp.weight`. Finite geometric products give the explicit bound
`pcountLe g n * t ^ n ≤ exp (g * t / (1 - t) ^ 2)` and subexponential growth.

Adapted and changed from Fedor K. Popov's `VOA/Modularity/GrowthBound.lean` in Lean_VOA,
commit faedf8eb9e3fe275d3ac09e645aac694e496e965, and its maintained port
72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. Informal mathematics: Leonardo Rastelli.
The companion book discloses Claude assistance; this adaptation was
 aided by Muse Spark, Codex, and Claude.

The VOA spanning half is out of scope. In particular this file does not assert that
C₂-cofiniteness supplies ordered spanning data for every module.
-/

@[expose] public section
namespace TauCeti.Partition
open scoped BigOperators

/-- If `a n · tⁿ ≤ K t` for every `t ∈ (0,1)`, then `a` is subexponential. -/
theorem subexponential_of_mul_pow_le {a : ℕ → ℝ} (K : ℝ → ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → ∀ n, a n * t ^ n ≤ K t) :
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n, a n ≤ C * r ^ n := by
  intro r hr
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  refine ⟨K r⁻¹, fun n => ?_⟩
  have ht0 : 0 < r⁻¹ := inv_pos.mpr hr0
  have ht1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have := h r⁻¹ ht0 ht1 n
  have hpow : (r⁻¹) ^ n * r ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow]
  calc a n = a n * (r⁻¹) ^ n * r ^ n := by rw [mul_assoc, hpow, mul_one]
    _ ≤ K r⁻¹ * r ^ n := mul_le_mul_of_nonneg_right this (pow_nonneg hr0.le n)

/-- Multiplicity functions on `Fin g × Fin n` (generator, mode `m+1`) with values `≤ n` and total
size `Σ μ(p)·(p.2+1) ≤ n`. -/
def partMultsLe (g n : ℕ) : Finset (Fin g × Fin n → Fin (n + 1)) :=
  Finset.univ.filter (fun μ => ∑ p, (μ p : ℕ) * (p.2 + 1) ≤ n)

/-- The number of `g`-colored multiplicity functions of size `≤ n`. -/
def pcountLe (g n : ℕ) : ℕ := (partMultsLe g n).card

/-- The reciprocal is bounded by the exponential, including the junk value at `x = 1`. -/
theorem inv_one_sub_le_exp (x : ℝ) :
    (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
  by_cases hx : x = 1
  · subst x
    simp
  have h := Real.add_one_le_exp (x / (1 - x))
  have heq : x / (1 - x) + 1 = (1 - x)⁻¹ := by field_simp; ring
  rwa [heq] at h

private theorem finiteLambertSum_le (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    (∑ k : Fin n, t ^ (k + 1 : ℕ) / (1 - t ^ (k + 1 : ℕ))) ≤ t / (1 - t) ^ 2 := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hle : ∀ k : Fin n, t ^ (k + 1 : ℕ) / (1 - t ^ (k + 1 : ℕ)) ≤
        t ^ (k + 1 : ℕ) / (1 - t) := by
      intro k
      refine div_le_div_of_nonneg_left (by positivity) h1t ?_
      have : t ^ (k + 1 : ℕ) ≤ t := by
        calc t ^ (k + 1 : ℕ) = t ^ (k : ℕ) * t := pow_succ _ _
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1.le) ht0
          _ = t := one_mul t
      linarith
    refine le_trans (Finset.sum_le_sum (fun k _ => hle k)) ?_
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => t ^ (k + 1)) n]
    have hgeom : (∑ k ∈ Finset.range n, t ^ (k + 1)) ≤ t / (1 - t) := by
      have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) ht0 ht1
      rw [pow_one] at h
      refine le_trans (le_of_eq ?_) h
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => t ^ i) 0 n 1]
    rw [div_le_div_iff₀ h1t (by positivity)]
    have := mul_le_mul_of_nonneg_right hgeom h1t.le
    rw [div_mul_cancel₀ _ h1t.ne'] at this
    nlinarith [this]
  · have hsum : (∑ k : Fin n, t ^ (k + 1 : ℕ) / (1 - t ^ (k + 1 : ℕ))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k _
      exact div_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0 _)
        (sub_nonpos.mpr (one_le_pow₀ ht1))
    exact hsum.trans (div_nonneg ht0 (sq_nonneg _))

private theorem coloredGeomProduct_le_exp (g n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∏ p : Fin g × Fin n, ∑ j : Fin (n + 1), (t ^ (p.2 + 1 : ℕ)) ^ (j : ℕ)) ≤
      Real.exp (g * ∑ k : Fin n, t ^ (k + 1 : ℕ) / (1 - t ^ (k + 1 : ℕ))) := by
  -- Step 3: each factor `≤ (1 − t^{p.2+1})⁻¹`
  have hstep3 : (∏ p : Fin g × Fin n, ∑ j : Fin (n + 1), (t ^ (p.2 + 1 : ℕ)) ^ (j : ℕ))
      ≤ ∏ p : Fin g × Fin n, (1 - t ^ (p.2 + 1 : ℕ))⁻¹ := by
    -- Lean 4.35 port: `Finset.prod_le_prod` changed signature; `gcongr` is version-stable.
    gcongr with p _
    have hx0 : 0 ≤ t ^ (p.2 + 1 : ℕ) := by positivity
    have hx1 : t ^ (p.2 + 1 : ℕ) < 1 := pow_lt_one₀ ht0 ht1 (Nat.succ_ne_zero _)
    rw [Fin.sum_univ_eq_sum_range (fun j => (t ^ (p.2 + 1 : ℕ)) ^ j) (n + 1),
      Finset.range_eq_Ico]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hx0 hx1
    rw [pow_zero, one_div] at this
    exact this
  -- Bound the finite Euler product by its Lambert exponential.
  have hstep4 : (∏ p : Fin g × Fin n, (1 - t ^ (p.2 + 1 : ℕ))⁻¹)
      ≤ Real.exp (g * ∑ k : Fin n, t ^ (k + 1 : ℕ) / (1 - t ^ (k + 1 : ℕ))) := by
    rw [Fintype.prod_prod_type_right, Finset.mul_sum, Real.exp_sum]
    dsimp only
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∏ _x : Fin g, (1 - t ^ (k + 1 : ℕ))⁻¹ := fun k _ =>
      Finset.prod_nonneg fun _ _ =>
        inv_nonneg.mpr (sub_pos.mpr (pow_lt_one₀ ht0 ht1 (Nat.succ_ne_zero _))).le
    have hle : ∀ k ∈ (Finset.univ : Finset (Fin n)), ∏ _x : Fin g, (1 - t ^ (k + 1 : ℕ))⁻¹
        ≤ Real.exp ((g : ℝ) * (t ^ (k + 1 : ℕ) / (1 - t ^ (k + 1 : ℕ)))) := by
      intro k _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_natCast_mul]
      have hx1 : t ^ (k + 1 : ℕ) < 1 := pow_lt_one₀ ht0 ht1 (Nat.succ_ne_zero _)
      exact pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr hx1).le)
        (inv_one_sub_le_exp _) g
    -- Lean 4.35 port: `Finset.prod_le_prod` changed signature; `gcongr` is version-stable.
    gcongr with k hk
    all_goals first | exact hnn | exact hle k hk
  exact hstep3.trans hstep4

/-- **The generating-function bound**, also valid at `t = 0`:
`pcountLe g n · tⁿ ≤ exp(g·t/(1−t)²)` for every `t ∈ (0,1)`.

The finite sum factors into geometric series, bounded by the Euler product
and then its Lambert exponential. -/
theorem pcountLe_mul_pow_le (g n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (pcountLe g n : ℝ) * t ^ n ≤ Real.exp (g * (t / (1 - t) ^ 2)) := by
  -- Step 1: `pcountLe·tⁿ ≤ Σ_μ t^{|μ|}` over all `μ`
  have hstep1 : (pcountLe g n : ℝ) * t ^ n
      ≤ ∑ μ : Fin g × Fin n → Fin (n + 1), t ^ (∑ p, (μ p : ℕ) * (p.2 + 1)) := by
    rw [pcountLe, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (fun μ hμ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => pow_nonneg ht0 _))
    rw [partMultsLe, Finset.mem_filter] at hμ
    rw [Nat.cast_one, one_mul]
    exact pow_le_pow_of_le_one ht0 ht1.le hμ.2
  -- Step 2: `Σ_μ t^{|μ|} = Π_p Σ_j t^{j(p.2+1)}`
  have hstep2 : (∑ μ : Fin g × Fin n → Fin (n + 1), t ^ (∑ p, (μ p : ℕ) * (p.2 + 1)))
      = ∏ p : Fin g × Fin n, ∑ j : Fin (n + 1), (t ^ (p.2 + 1 : ℕ)) ^ (j : ℕ) := by
    rw [Finset.prod_univ_sum (fun _ : Fin g × Fin n => (Finset.univ : Finset (Fin (n + 1))))
      (fun (p : Fin g × Fin n) (j : Fin (n + 1)) => (t ^ (p.2 + 1 : ℕ)) ^ (j : ℕ)),
      Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← pow_mul, mul_comm]
  calc (pcountLe g n : ℝ) * t ^ n ≤ _ := hstep1
    _ = _ := hstep2
    _ ≤ _ := coloredGeomProduct_le_exp g n ht0 ht1
    _ ≤ Real.exp (g * (t / (1 - t) ^ 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (finiteLambertSum_le n ht0) (Nat.cast_nonneg g))

/-- **Colored multiplicity counts are subexponential.** -/
theorem pcountLe_subexponential (g : ℕ) :
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n, (pcountLe g n : ℝ) ≤ C * r ^ n :=
  subexponential_of_mul_pow_le (fun t => Real.exp (g * (t / (1 - t) ^ 2)))
    (fun _ ht0 ht1 n => pcountLe_mul_pow_le g n ht0.le ht1)

/-! ## Multiplicity functions as finitely supported maps -/

/-- Restriction of a multiplicity function to the box `Fin g × Fin n`, values clipped at `n`. -/
def multRestrict {g : ℕ} (n : ℕ) (μ : Fin g × ℕ →₀ ℕ) : Fin g × Fin n → Fin (n + 1) :=
  fun p => ⟨min (μ (p.1, p.2)) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Restriction is injective on multiplicity functions of size `≤ n`. -/
theorem multRestrict_injOn {g n : ℕ} {μ ν : Fin g × ℕ →₀ ℕ}
    (hμ : Finsupp.weight (fun p => p.2 + 1) μ ≤ n)
    (hν : Finsupp.weight (fun p => p.2 + 1) ν ≤ n)
    (h : multRestrict n μ = multRestrict n ν) : μ = ν := by
  refine Finsupp.ext (fun p => ?_)
  rcases p with ⟨i, m⟩
  by_cases hm : m < n
  · have heq := congrFun h (i, ⟨m, hm⟩)
    simp only [multRestrict, Fin.mk.injEq] at heq
    have h1 := (Finsupp.le_weight (s := (i, m)) (fun p : Fin g × ℕ => p.2 + 1)
      (Nat.succ_ne_zero m) μ).trans hμ
    have h2 := (Finsupp.le_weight (s := (i, m)) (fun p : Fin g × ℕ => p.2 + 1)
      (Nat.succ_ne_zero m) ν).trans hν
    rwa [min_eq_left h1, min_eq_left h2] at heq
  · have hz (d : Fin g × ℕ →₀ ℕ) (hd : Finsupp.weight (fun p => p.2 + 1) d ≤ n) :
        d (i, m) = 0 := by
      by_contra hc
      have := (Finsupp.le_weight_of_ne_zero' (fun p : Fin g × ℕ => p.2 + 1) hc).trans hd
      omega
    rw [hz μ hμ, hz ν hν]

/-- The restriction of a multiplicity function of size `≤ n` lands in `partMultsLe g n`. -/
theorem multRestrict_mem {g n : ℕ} {μ : Fin g × ℕ →₀ ℕ}
    (hμ : Finsupp.weight (fun p => p.2 + 1) μ ≤ n) :
    multRestrict n μ ∈ partMultsLe g n := by
  rw [partMultsLe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  refine le_trans ?_ hμ
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
  -- the box sum is a sub-sum of the support sum
  have hsub : ∀ p : Fin g × Fin n, ((multRestrict n μ p : ℕ)) * (p.2 + 1)
      = μ (p.1, (p.2 : ℕ)) * ((p.1, (p.2 : ℕ)).2 + 1) := by
    intro p
    simp only [multRestrict]
    have h1 := (Finsupp.le_weight (s := (p.1, (p.2 : ℕ))) (fun q : Fin g × ℕ => q.2 + 1)
      (Nat.succ_ne_zero (p.2 : ℕ)) μ).trans hμ
    rw [min_eq_left h1]
  simp_rw [hsub]
  have hinj : Function.Injective (fun p : Fin g × Fin n => (p.1, (p.2 : ℕ))) := by
    intro a b h
    simp only [Prod.mk.injEq, Fin.val_inj] at h
    exact Prod.ext h.1 h.2
  rw [← Finset.sum_image (f := fun q : Fin g × ℕ => μ q * (q.2 + 1)) (fun a _ b _ h => hinj h)]
  refine Finset.sum_le_sum_of_ne_zero (fun q _ hne => ?_)
  rw [Finsupp.mem_support_iff]
  intro h0
  rw [h0, zero_mul] at hne
  exact hne rfl


/-- The box restriction embeds the genuine bounded-weight multiplicities into the finite box. -/
def boundedMultiplicityEmbedding (g n : ℕ) :
    {μ : Fin g × ℕ →₀ ℕ // Finsupp.weight (fun p => p.2 + 1) μ ≤ n} ↪
      {μ // μ ∈ partMultsLe g n} where
  toFun μ := ⟨multRestrict n μ.val, multRestrict_mem μ.property⟩
  inj' := fun μ ν h => Subtype.ext (multRestrict_injOn μ.property ν.property
    (congrArg Subtype.val h))

/-- Genuine colored multiplicity functions of bounded size form a finite type. -/
instance instFiniteBoundedMultiplicity (g n : ℕ) :
    Finite {μ : Fin g × ℕ →₀ ℕ // Finsupp.weight (fun p => p.2 + 1) μ ≤ n} :=
  Finite.of_injective (boundedMultiplicityEmbedding g n)
    (boundedMultiplicityEmbedding g n).injective

/-- The finite-box count bounds the actual number of genuine bounded-size multiplicities. -/
theorem natCard_boundedMultiplicity_le (g n : ℕ) :
    Nat.card {μ : Fin g × ℕ →₀ ℕ // Finsupp.weight (fun p => p.2 + 1) μ ≤ n} ≤ pcountLe g n := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, pcountLe] using
    Nat.card_le_card_of_injective (boundedMultiplicityEmbedding g n)
      (boundedMultiplicityEmbedding g n).injective

/-- Positive color weights dominate the size weight used in the counting bound. -/
theorem sizeWeight_le_colorWeight {g : ℕ} (wt : Fin g → ℕ) (hwt : ∀ i, 1 ≤ wt i)
    (μ : Fin g × ℕ →₀ ℕ) :
    Finsupp.weight (fun p => p.2 + 1) μ ≤ Finsupp.weight (fun p => wt p.1 + p.2) μ := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  simp only [smul_eq_mul]
  refine Finset.sum_le_sum (fun p _ => Nat.mul_le_mul_left _ ?_)
  have := hwt p.1
  omega

end TauCeti.Partition
