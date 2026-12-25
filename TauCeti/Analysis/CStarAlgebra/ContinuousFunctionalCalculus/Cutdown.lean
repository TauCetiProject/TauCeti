/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Norm estimates for cutdowns and compressions in the functional calculus

For a function `f` that is nonnegative on the quasispectrum of `a` and `ε ≥ 0`, truncating `f` by
`max (f · - ε) 0` moves `cfcₙ f a` by at most `ε` (`TauCeti.norm_cfcₙ_sub_cfcₙ_max_sub_zero_le`).
In particular, for a positive element `a` of a (possibly nonunital) C⋆-algebra, the cutdown
`(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` lies within `ε` of `a`
(`TauCeti.norm_sub_cfcₙ_max_sub_zero_le`).

For a positive `b` and a function `μ` with `μ 0 = 0`, `0 ≤ μ ≤ 1` on the quasispectrum of `b` and
`μ = 1` on `[η, ∞)`, the element `m = cfcₙ μ b` acts as a right unit on `b` up to `η`:
`‖b - b m‖ ≤ η` (`TauCeti.norm_sub_mul_cfcₙ_le`).

For any nonunital continuous functional calculus, compressions are given by the functional
calculus: `cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a`
(`TauCeti.cfcₙ_mul_id_mul`). In a unital C⋆-algebra, compressing `f(c)` by elements dominated by
`c` is controlled by `t f(t)`: if `x x⋆ ≤ c` and `y y⋆ ≤ c`, then `‖x⋆ f(c) y‖` is at most the
supremum of `|t f(t)|` on the spectrum of `c` (`TauCeti.norm_star_mul_cfc_mul_le`). Indeed,
`P = cfc (fun t ↦ √t f(t)) c` has `P P = f(c) c f(c)`, so `‖x⋆ f(c) y‖²` is at most
`‖P (y y⋆) P‖ ≤ ‖P c P‖`, and `P c P` is the functional calculus of `(t f(t))²`.

For a positive `x`, `ε ≥ 0` and a cut-off `k` with `|k| ≤ 1` that vanishes on `(-∞, ε]` and equals
`1` on `[2ε, ∞)`, the element `w = c x c - ε c²` with `c = cfcₙ k x` is positive and lies within
`2ε` of `x`, and `‖c c‖ ≤ 1` (`TauCeti.cfcₙ_mul_mul_sub_smul_mul_spec`).
-/

public section

namespace TauCeti

section Algebra

variable {R A : Type*} {p : A → Prop} [CommSemiring R] [Nontrivial R] [StarRing R]
  [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A]
  [TopologicalSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalContinuousFunctionalCalculus R A p]

/-- The compression of `a` by `cfcₙ g a` is given by the functional calculus:
`cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a`. -/
theorem cfcₙ_mul_id_mul (g : R → R) (a : A)
    (hg : ContinuousOn g (quasispectrum R a) := by cfc_cont_tac)
    (hg0 : g 0 = 0 := by cfc_zero_tac) (ha : p a := by cfc_tac) :
    cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a := by
  rw [cfcₙ_mul (fun t ↦ g t * t) g a (hf0 := by simp [hg0]), cfcₙ_mul g (fun t ↦ t) a,
    cfcₙ_id' R a]

end Algebra

section Unital

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Compression estimate.** If `x x⋆ ≤ c` and `y y⋆ ≤ c` in a unital C⋆-algebra, then
`‖x⋆ f(c) y‖ ≤ M` for every bound `M ≥ 0` of `|t f(t)|` on the spectrum of `c`. -/
theorem norm_star_mul_cfc_mul_le {c x y : A} (hx : x * star x ≤ c) (hy : y * star y ≤ c)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ t ∈ spectrum ℝ c, |t * f t| ≤ M) :
    ‖star x * cfc f c * y‖ ≤ M := by
  by_cases hf : ContinuousOn f (spectrum ℝ c)
  swap
  · rwa [cfc_apply_of_not_continuousOn c hf, mul_zero, zero_mul, norm_zero]
  have hc : 0 ≤ c := (mul_star_self_nonneg x).trans hx
  have hsqrt : ContinuousOn (fun t : ℝ ↦ √t * f t) (spectrum ℝ c) :=
    Real.continuous_sqrt.continuousOn.mul hf
  set F := cfc f c
  set P := cfc (fun t : ℝ ↦ √t * f t) c
  have hF : IsSelfAdjoint F := cfc_predicate f c
  have hP : IsSelfAdjoint P := cfc_predicate _ c
  -- `P = c^{1/2} F`, so `P P = F c F`.
  have hFcF : cfc (fun t : ℝ ↦ f t * t * f t) c = F * c * F := cfc_mul_id_mul f c hf
  have hPP : P * P = F * c * F := by
    rw [← cfc_mul _ _ c hsqrt hsqrt, ← hFcF]
    refine cfc_congr fun t ht ↦ ?_
    have := Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hc ht)
    linear_combination f t * f t * this
  have hPcP : P * c * P = cfc (fun t : ℝ ↦ √t * f t * t * (√t * f t)) c :=
    (cfc_mul_id_mul _ c hsqrt).symm
  have hFP : star (F * y) * c * (F * y) = star (P * y) * (P * y) := by
    simp only [star_mul, hF.star_eq, hP.star_eq]
    rw [show star y * P * (P * y) = star y * (P * P) * y by noncomm_ring, hPP]
    noncomm_ring
  have hsq : ‖star x * F * y‖ ^ 2 ≤ M ^ 2 := calc
    ‖star x * F * y‖ ^ 2 = ‖star (F * y) * (x * star x) * (F * y)‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      simp only [star_mul, star_star, hF.star_eq, mul_assoc]
    _ ≤ ‖star (F * y) * c * (F * y)‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (star_left_conjugate_le_conjugate hx _)
        (star_left_conjugate_nonneg (mul_star_self_nonneg x) _)
    _ = ‖P * (y * star y) * P‖ := by
      rw [hFP, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
      congr 1
      simp only [star_mul, hP.star_eq]
      noncomm_ring
    _ ≤ ‖P * c * P‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (hP.conjugate_le_conjugate hy)
        (hP.conjugate_nonneg (mul_star_self_nonneg y))
    _ ≤ M ^ 2 := by
      rw [hPcP]
      refine norm_cfc_le (sq_nonneg M) fun t ht ↦ ?_
      have := Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hc ht)
      rw [Real.norm_eq_abs, show √t * f t * t * (√t * f t) = (t * f t) ^ 2 by
        linear_combination t * f t * f t * this, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).mp hsq

end Unital

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Truncating a function `f ≥ 0` by `max (f · - ε) 0`, for `ε ≥ 0`, moves `cfcₙ f a` by at most
`ε`: `‖cfcₙ f a - cfcₙ (fun t ↦ max (f t - ε) 0) a‖ ≤ ε`. -/
theorem norm_cfcₙ_sub_cfcₙ_max_sub_zero_le {a : A} {f : ℝ → ℝ}
    (hfnn : ∀ t ∈ quasispectrum ℝ a, 0 ≤ f t) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ContinuousOn f (quasispectrum ℝ a) := by cfc_cont_tac)
    (hf0 : f 0 = 0 := by cfc_zero_tac) :
    ‖cfcₙ f a - cfcₙ (fun t ↦ max (f t - ε) 0) a‖ ≤ ε := by
  rw [← cfcₙ_sub f (fun t ↦ max (f t - ε) 0) a
    (hg0 := show max (f 0 - ε) 0 = 0 from max_eq_right (by linarith))]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have h1 := le_max_left (f t - ε) 0
  have h2 : max (f t - ε) 0 ≤ f t := max_le (by linarith) (hfnn t ht)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

variable [PartialOrder A] [StarOrderedRing A]

/-- For positive `a` and `ε ≥ 0`, the cutdown `(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` lies
within `ε` of `a`. -/
theorem norm_sub_cfcₙ_max_sub_zero_le {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖a - cfcₙ (fun t : ℝ ↦ max (t - ε) 0) a‖ ≤ ε := by
  simpa only [cfcₙ_id' ℝ a] using norm_cfcₙ_sub_cfcₙ_max_sub_zero_le (f := fun t ↦ t)
    (fun t ht ↦ NonnegSpectrumClass.nonneg_of_mem_quasispectrum ha ht) hε

/-- Let `b` be positive and let `μ` satisfy `μ 0 = 0`, be continuous with `0 ≤ μ ≤ 1` on the
quasispectrum of `b`, and equal `1` on the part of the quasispectrum in `[η, ∞)`, where `η ≥ 0`.
Then `m = cfcₙ μ b` is a right unit for `b` up to `η`: `‖b - b m‖ ≤ η`. -/
theorem norm_sub_mul_cfcₙ_le {b : A} (hb : 0 ≤ b) {μ : ℝ → ℝ}
    (hμc : ContinuousOn μ (quasispectrum ℝ b)) (hμ0 : μ 0 = 0)
    (hμnn : ∀ t ∈ quasispectrum ℝ b, 0 ≤ μ t) (hμ1 : ∀ t ∈ quasispectrum ℝ b, μ t ≤ 1) {η : ℝ}
    (hη : 0 ≤ η) (hμη : ∀ t ∈ quasispectrum ℝ b, η ≤ t → μ t = 1) :
    ‖b - b * cfcₙ μ b‖ ≤ η := by
  have he : b - b * cfcₙ μ b = cfcₙ (fun t ↦ t - t * μ t) b := by
    rw [cfcₙ_sub (fun t ↦ t) (fun t ↦ t * μ t) b, cfcₙ_mul (fun t ↦ t) μ b, cfcₙ_id' ℝ b]
  rw [he]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := NonnegSpectrumClass.nonneg_of_mem_quasispectrum hb ht
  rw [show t - t * μ t = t * (1 - μ t) by ring,
    Real.norm_of_nonneg (mul_nonneg ht0 (sub_nonneg.mpr (hμ1 t ht)))]
  rcases le_or_gt η t with htη | htη
  · rw [hμη t ht htη, sub_self, mul_zero]
    exact hη
  · nlinarith [hμnn t ht]

/-- Pointwise estimates behind `TauCeti.cfcₙ_mul_mul_sub_smul_mul_spec`: for `t ≥ 0`, `ε ≥ 0` and
`|K| ≤ 1` with `K = 0` if `t ≤ ε` and `K = 1` if `2ε ≤ t`, the value `K² (t - ε)` is nonnegative
and lies between `t - 2ε` and `t`. -/
private theorem sq_mul_sub_bounds {t ε K : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hK : |K| ≤ 1)
    (hKε : t ≤ ε → K = 0) (hK2ε : 2 * ε ≤ t → K = 1) :
    0 ≤ K ^ 2 * (t - ε) ∧ t - 2 * ε ≤ K ^ 2 * (t - ε) ∧ K ^ 2 * (t - ε) ≤ t := by
  have hK2 : K ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one K).2 hK
  rcases le_total t ε with htε | htε
  · rw [hKε htε]
    refine ⟨by simp, by nlinarith, by simpa using ht⟩
  · refine ⟨mul_nonneg (sq_nonneg K) (sub_nonneg.2 htε), ?_,
      by nlinarith [mul_le_of_le_one_left (sub_nonneg.2 htε) hK2]⟩
    rcases le_total t (2 * ε) with ht2 | ht2
    · nlinarith [sq_nonneg K]
    · rw [hK2ε ht2]
      linarith

/-- Let `x` be positive and `ε ≥ 0`, and let `k` be continuous on the quasispectrum of `x` with
`|k| ≤ 1` there, vanishing on its part in `(-∞, ε]` and equal to `1` on its part in `[2ε, ∞)`.
Then for `c = cfcₙ k x`, the element `c x c - ε c²` is positive and lies within `2ε` of `x`,
and `‖c c‖ ≤ 1`. -/
theorem cfcₙ_mul_mul_sub_smul_mul_spec {x : A} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 ≤ ε) {k : ℝ → ℝ}
    (hkc : ContinuousOn k (quasispectrum ℝ x)) (hk1 : ∀ t ∈ quasispectrum ℝ x, |k t| ≤ 1)
    (hkε : ∀ t ∈ quasispectrum ℝ x, t ≤ ε → k t = 0)
    (hk2ε : ∀ t ∈ quasispectrum ℝ x, 2 * ε ≤ t → k t = 1) :
    0 ≤ cfcₙ k x * x * cfcₙ k x - ε • (cfcₙ k x * cfcₙ k x) ∧
      ‖cfcₙ k x * x * cfcₙ k x - ε • (cfcₙ k x * cfcₙ k x) - x‖ ≤ 2 * ε ∧
      ‖cfcₙ k x * cfcₙ k x‖ ≤ 1 := by
  have hk0 : k 0 = 0 := hkε 0 (quasispectrum.zero_mem ℝ x) hε
  have hσ : ∀ t ∈ quasispectrum ℝ x, 0 ≤ t :=
    fun t ht ↦ NonnegSpectrumClass.nonneg_of_mem_quasispectrum hx ht
  have hb : ∀ t ∈ quasispectrum ℝ x, 0 ≤ k t ^ 2 * (t - ε) ∧ t - 2 * ε ≤ k t ^ 2 * (t - ε) ∧
      k t ^ 2 * (t - ε) ≤ t := fun t ht ↦
    sq_mul_sub_bounds (hσ t ht) hε (hk1 t ht) (hkε t ht) (hk2ε t ht)
  have hkk : cfcₙ (fun t ↦ k t * k t) x = cfcₙ k x * cfcₙ k x :=
    cfcₙ_mul k k x (hf0 := hk0) (hg0 := hk0)
  have hw : cfcₙ k x * x * cfcₙ k x - ε • (cfcₙ k x * cfcₙ k x) =
      cfcₙ (fun t ↦ k t ^ 2 * (t - ε)) x := by
    rw [← cfcₙ_mul_id_mul k x, ← hkk, ← cfcₙ_const_mul ε (fun t ↦ k t * k t) x,
      ← cfcₙ_sub (fun t ↦ k t * t * k t) (fun t ↦ ε * (k t * k t)) x]
    congr 1
    ext t
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]
    exact cfcₙ_nonneg fun t ht ↦ (hb t ht).1
  · have hsub : cfcₙ (fun t ↦ k t ^ 2 * (t - ε)) x - x =
        cfcₙ (fun t ↦ k t ^ 2 * (t - ε) - t) x := by
      rw [cfcₙ_sub _ (fun t ↦ t) x, cfcₙ_id' ℝ x]
    rw [hw, hsub]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    obtain ⟨-, h₁, h₂⟩ := hb t ht
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [← hkk]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (k t), hk1 t ht]

end TauCeti
