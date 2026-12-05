/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.Real.Sqrt

/-!
# Cuntz subequivalence

For positive elements `a, b` of a C⋆-algebra `A`, `a` is **Cuntz subequivalent** to `b`,
`TauCeti.CuntzLE a b`, if there are `xₙ ∈ A` with `xₙ⋆ b xₙ → a` in norm (Rørdam, §4.1). The
relation lives on the positive-element subtype `{a : A // 0 ≤ a}`; we define it as membership of
`a` in the closure of `{x⋆ b x : x ∈ A}` and prove the sequential form
(`TauCeti.cuntzLE_iff_exists_tendsto`). Below, `a ≼ b` is informal shorthand for `CuntzLE a b`;
no Lean notation is defined, since the relation is not the order on positive elements. Mutual
subequivalence is `AntisymmRel CuntzLE`.

* It is a preorder (`TauCeti.CuntzLE.refl`, `TauCeti.CuntzLE.trans`): reflexivity uses the
  compressions `e a e → a` along an increasing approximate unit, and transitivity holds because
  `x⋆ (y⋆ c y) x = (yx)⋆ c (yx)`, so `{x⋆ b x}` lies in the closure of `{y⋆ c y}` once `b` does.
* Star homomorphisms preserve it (`TauCeti.CuntzLE.map`).
* Only `0` is subequivalent to `0` (`TauCeti.cuntzLE_zero_right_iff`).
* For fixed `b`, the set of `a` with `a ≼ b` is closed (`TauCeti.isClosed_setOf_cuntzLE`,
  `TauCeti.cuntzLE_of_forall_exists_norm_sub_lt`).
* `cfcₙ f b ≼ b` for every `f` with `f 0 = 0` that is nonnegative on the quasispectrum of `b`
  (`TauCeti.cuntzLE_cfcₙ`): when `f` vanishes near `0`, `cfcₙ f b = x⋆ b x` for
  `x = cfcₙ (fun t ↦ √(f t / t)) b`, and every `f` is a uniform limit of such functions. In
  particular the cutdowns `(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` satisfy `(a - ε)₊ ≼ a`
  (`TauCeti.cuntzLE_cfcₙ_max_sub_zero`), and `‖a - (a - ε)₊‖ ≤ ε`
  (`TauCeti.norm_sub_cfcₙ_max_sub_zero_le`).
* The order implies subequivalence: `a ≤ b` gives `a ≼ b` (`TauCeti.CuntzLE.of_le`).
* Perturbation: `‖a - b‖ < ε` gives `(a - ε)₊ ≼ b`
  (`TauCeti.cuntzLE_cfcₙ_max_sub_zero_of_norm_sub_lt`).
* Hence `a ≼ b` holds iff `(a - ε)₊ ≼ b` for every `ε > 0`
  (`TauCeti.cuntzLE_iff_forall_cfcₙ_max_sub_zero`), iff for every `ε > 0` some `δ > 0` has
  `(a - ε)₊ ≼ (b - δ)₊` (`TauCeti.cuntzLE_iff_forall_exists_cfcₙ_max_sub_zero`).

In `ℂ`, `a ≼ b` holds exactly when `b ≠ 0` or `a = 0` (`TauCeti.cuntzLE_complex_iff`), so all
nonzero positive scalars are mutually subequivalent (`TauCeti.antisymmRel_cuntzLE_complex`); for
instance `1` and `2` are mutually subequivalent (`TauCeti.antisymmRel_cuntzLE_one_two`).

## References

* Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C*-Algebras. Entropy in Operator
  Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer, 2002, §4.1.
* E. Kirchberg and M. Rørdam, *Non-simple purely infinite C*-algebras*, Amer. J. Math. 122
  (2000), 637–666, Lemma 2.2 and Proposition 2.6.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- **Cuntz subequivalence** `CuntzLE a b` of positive elements: `a` is a norm limit of elements
`x⋆ b x` (Rørdam, §4.1). -/
def CuntzLE (a b : {a : A // 0 ≤ a}) : Prop :=
  (a : A) ∈ closure (Set.range fun x : A ↦ star x * b * x)

theorem cuntzLE_def {a b : {a : A // 0 ≤ a}} :
    CuntzLE a b ↔ (a : A) ∈ closure (Set.range fun x : A ↦ star x * b * x) :=
  Iff.rfl

/-- The sequential form of Cuntz subequivalence: `CuntzLE a b` iff `xₙ⋆ b xₙ → a` for some
sequence. -/
theorem cuntzLE_iff_exists_tendsto {a b : {a : A // 0 ≤ a}} :
    CuntzLE a b ↔ ∃ x : ℕ → A, Tendsto (fun n ↦ star (x n) * b * x n) atTop (𝓝 (a : A)) := by
  rw [cuntzLE_def, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨y, hy, hya⟩
    choose x hx using hy
    exact ⟨x, by simpa [hx] using hya⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, fun n ↦ ⟨x n, rfl⟩, hx⟩

/-- Only `0` is Cuntz subequivalent to `0`. -/
@[simp]
theorem cuntzLE_zero_right_iff {a : {a : A // 0 ≤ a}} : CuntzLE a 0 ↔ a = 0 := by
  simp [cuntzLE_def, Subtype.ext_iff]

/-- The positive elements Cuntz subequivalent to a fixed `b` form a closed set. -/
theorem isClosed_setOf_cuntzLE (b : {a : A // 0 ≤ a}) : IsClosed {a | CuntzLE a b} :=
  isClosed_closure.preimage continuous_subtypeVal

/-- A positive element approximated in norm by positive elements Cuntz subequivalent to `b` is
Cuntz subequivalent to `b`. -/
theorem cuntzLE_of_forall_exists_norm_sub_lt {a b : {a : A // 0 ≤ a}}
    (h : ∀ ε > 0, ∃ c, CuntzLE c b ∧ ‖(a : A) - c‖ < ε) : CuntzLE a b := by
  rw [cuntzLE_def, ← closure_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c, hc, hac⟩ := h ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm]⟩

variable [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- For positive `b` and any `x`, the compression `x⋆ b x` is Cuntz subequivalent to `b`. -/
theorem cuntzLE_star_mul_mul (x : A) (b : {a : A // 0 ≤ a}) :
    CuntzLE ⟨star x * b * x, star_left_conjugate_nonneg b.property x⟩ b :=
  subset_closure ⟨x, rfl⟩

/-- Every positive element is Cuntz subequivalent to itself. -/
@[refl]
theorem CuntzLE.refl (a : {a : A // 0 ≤ a}) : CuntzLE a a := by
  have hl := CStarAlgebra.increasingApproximateUnit (A := A)
  have : Tendsto (fun e ↦ star e * (a : A) * e) (CStarAlgebra.approximateUnit A) (𝓝 (a : A)) :=
    (hl.tendsto_mul_self (a : A)).congr' <| hl.eventually_star_eq.mono fun e he ↦ by
      simp only [he]
  exact mem_closure_of_tendsto this (.of_forall fun e ↦ ⟨e, rfl⟩)

/-- If `b` is Cuntz subequivalent to `c`, so is every compression `x⋆ b x`. -/
theorem CuntzLE.star_mul_mul {b c : {a : A // 0 ≤ a}} (h : CuntzLE b c) (x : A) :
    CuntzLE ⟨star x * b * x, star_left_conjugate_nonneg b.property x⟩ c := by
  have hcont : Continuous fun z : A ↦ star x * z * x := by fun_prop
  have h1 : star x * (b : A) * x ∈ closure ((fun z : A ↦ star x * z * x) ''
      Set.range fun y : A ↦ star y * c * y) :=
    map_mem_closure (f := fun z : A ↦ star x * z * x) hcont h (Set.mapsTo_image _ _)
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact ⟨y * x, by simp [star_mul, mul_assoc]⟩

/-- Cuntz subequivalence is transitive. -/
theorem CuntzLE.trans {a b c : {a : A // 0 ≤ a}} (hab : CuntzLE a b) (hbc : CuntzLE b c) :
    CuntzLE a c := by
  rw [cuntzLE_def] at hab ⊢
  refine closure_minimal ?_ isClosed_closure hab
  rintro _ ⟨x, rfl⟩
  exact hbc.star_mul_mul x

instance : IsPreorder {a : A // 0 ≤ a} CuntzLE where
  refl := CuntzLE.refl
  trans _ _ _ := CuntzLE.trans

/-- Star homomorphisms preserve Cuntz subequivalence. -/
theorem CuntzLE.map {F : Type*} [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B]
    [StarHomClass F A B] {a b : {a : A // 0 ≤ a}} (h : CuntzLE a b) (φ : F) :
    CuntzLE ⟨φ a, map_nonneg φ a.property⟩ ⟨φ b, map_nonneg φ b.property⟩ := by
  have h1 : φ a ∈ closure (φ '' Set.range fun x : A ↦ star x * b * x) :=
    map_mem_closure (map_continuous φ) h (Set.mapsTo_image _ _)
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨φ x, by simp [map_star]⟩

/-- `0` is Cuntz subequivalent to every positive element. -/
@[simp]
theorem cuntzLE_zero_left (b : {a : A // 0 ≤ a}) : CuntzLE 0 b := by
  convert cuntzLE_star_mul_mul 0 b
  simp

/-- For `f ≥ 0` on the quasispectrum of `b` and vanishing near `0` there, `cfcₙ f b = x⋆ b x` for
`x = cfcₙ (fun t ↦ √(f t / t)) b`. -/
private theorem cuntzLE_cfcₙ_of_eventuallyEq_zero (b : {a : A // 0 ≤ a}) {f : ℝ → ℝ}
    (hfnn : ∀ t ∈ quasispectrum ℝ (b : A), 0 ≤ f t) (hf : ContinuousOn f (quasispectrum ℝ (b : A)))
    (hf0 : f =ᶠ[𝓝[quasispectrum ℝ (b : A)] 0] 0) :
    CuntzLE ⟨cfcₙ f (b : A), cfcₙ_nonneg hfnn⟩ b := by
  set g : ℝ → ℝ := fun t ↦ √(f t / t)
  have hg0 : g 0 = 0 := by simp [g]
  have hg : ContinuousOn g (quasispectrum ℝ (b : A)) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ hg0
      filter_upwards [hf0] with s hs
      simp [g, hs]
    · exact ((hf t ht).div continuousWithinAt_id ht0).sqrt
  have hx : IsSelfAdjoint (cfcₙ g (b : A)) := cfcₙ_predicate _ _
  have hprod : cfcₙ (fun t ↦ g t * t * g t) (b : A) =
      cfcₙ g (b : A) * b * cfcₙ g (b : A) := by
    rw [cfcₙ_mul (fun t ↦ g t * t) g (b : A) (hf := hg.mul continuousOn_id) (hf0 := by simp [hg0]),
      cfcₙ_mul g (fun t ↦ t) (b : A), cfcₙ_id' ℝ (b : A)]
  convert cuntzLE_star_mul_mul (cfcₙ g (b : A)) b using 2
  rw [hx.star_eq, ← hprod]
  refine cfcₙ_congr fun t ht ↦ ?_
  rcases (NonnegSpectrumClass.nonneg_of_mem_quasispectrum b.property ht).eq_or_lt with rfl | htpos
  · simp [hg0, hf0.self_of_nhdsWithin (quasispectrum.zero_mem ℝ _)]
  · exact (Real.sqrt_div_mul_mul_sqrt_div (div_nonneg (hfnn t ht) htpos.le) htpos.ne').symm

/-- **Functional calculus**: for positive `b` and a function `f` with `f 0 = 0`, continuous and
nonnegative on the quasispectrum of `b`, the positive element `cfcₙ f b` is Cuntz subequivalent
to `b`. -/
theorem cuntzLE_cfcₙ (b : {a : A // 0 ≤ a}) {f : ℝ → ℝ}
    (hfnn : ∀ t ∈ quasispectrum ℝ (b : A), 0 ≤ f t)
    (hf : ContinuousOn f (quasispectrum ℝ (b : A)) := by cfc_cont_tac)
    (hf0 : f 0 = 0 := by cfc_zero_tac) :
    CuntzLE ⟨cfcₙ f (b : A), cfcₙ_nonneg hfnn⟩ b := by
  refine cuntzLE_of_forall_exists_norm_sub_lt fun δ hδ ↦ ?_
  -- Truncate `f` below `δ / 2`: the result vanishes near `0` and is uniformly `δ / 2`-close to `f`.
  set fδ : ℝ → ℝ := fun t ↦ max (f t - δ / 2) 0
  have hfδ : ContinuousOn fδ (quasispectrum ℝ (b : A)) := by fun_prop
  have hfδ0 : fδ 0 = 0 := max_eq_right (by linarith)
  have hfδ0' : fδ =ᶠ[𝓝[quasispectrum ℝ (b : A)] 0] 0 := by
    have : ∀ᶠ t in 𝓝[quasispectrum ℝ (b : A)] 0, f t < δ / 2 :=
      (hf 0 (quasispectrum.zero_mem ℝ _)).eventually (gt_mem_nhds (by rw [hf0]; positivity))
    filter_upwards [this] with t ht
    exact max_eq_right (by linarith)
  refine ⟨_, cuntzLE_cfcₙ_of_eventuallyEq_zero b (fun _ _ ↦ le_max_right _ _) hfδ hfδ0', ?_⟩
  calc ‖cfcₙ f (b : A) - cfcₙ fδ (b : A)‖ = ‖cfcₙ (fun t ↦ f t - fδ t) (b : A)‖ := by
        rw [cfcₙ_sub f fδ (b : A)]
    _ ≤ δ / 2 := norm_cfcₙ_le fun t ht ↦ by
        have h1 := le_max_left (f t - δ / 2) 0
        have h2 : fδ t ≤ f t := max_le (by linarith) (hfnn t ht)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    _ < δ := half_lt_self hδ

/-- **Cutdown**: for positive `a` and `ε ≥ 0`, the cutdown
`(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` is Cuntz subequivalent to `a`. -/
theorem cuntzLE_cfcₙ_max_sub_zero (a : {a : A // 0 ≤ a}) {ε : ℝ} (hε : 0 ≤ ε) :
    CuntzLE ⟨cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩
      a :=
  cuntzLE_cfcₙ a (fun _ _ ↦ le_max_right _ _) (hf0 := max_eq_right (by linarith))

/-- The cutdown `(a - ε)₊` lies within `ε` of `a`. -/
theorem norm_sub_cfcₙ_max_sub_zero_le (a : {a : A // 0 ≤ a}) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(a : A) - cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A)‖ ≤ ε := by
  nth_rw 1 [← cfcₙ_id' ℝ (a : A)]
  rw [← cfcₙ_sub (fun t ↦ t) (fun t ↦ max (t - ε) 0) (a : A) (hg0 := max_eq_right (by linarith))]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := NonnegSpectrumClass.nonneg_of_mem_quasispectrum a.property ht
  have h1 := le_max_left (t - ε) 0
  have h2 : max (t - ε) 0 ≤ t := max_le (by linarith) ht0
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- For `0 ≤ a ≤ b` and self-adjoint `m`, the compression of `a` by `1 - m` is controlled by that
of `b`: `‖a - √a (2m - m²) √a‖ ≤ ‖b - m b - b m + m b m‖`. With `w = √a - √a m`, the left side is
`‖w w⋆‖ = ‖w⋆ w‖`, and the right side minus `w⋆ w` is `(s - s m)⋆ (s - s m)` for `s = √(b - a)`. -/
private theorem norm_sub_sqrt_mul_mul_sqrt_le {a b m : A} (ha : 0 ≤ a) (hab : a ≤ b)
    (hm : IsSelfAdjoint m) :
    ‖a - CFC.sqrt a * (m + m - m * m) * CFC.sqrt a‖ ≤ ‖b - m * b - b * m + m * b * m‖ := by
  set r := CFC.sqrt a
  set s := CFC.sqrt (b - a)
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hs : IsSelfAdjoint s := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hrr : r * r = a := CFC.sqrt_mul_sqrt_self _ ha
  have hb : b = r * r + s * s := by rw [hrr, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hab)]; abel
  set w := r - r * m
  have hw₁ : a - r * (m + m - m * m) * r = w * star w := by
    simp only [w, star_sub, star_mul, hr.star_eq, hm.star_eq, ← hrr]
    noncomm_ring
  have hw₂ : star w * w ≤ b - m * b - b * m + m * b * m := by
    rw [← sub_nonneg]
    convert star_mul_self_nonneg (s - s * m) using 1
    simp only [w, star_sub, star_mul, hr.star_eq, hm.star_eq, hs.star_eq]
    rw [hb]
    noncomm_ring
  rw [hw₁, CStarRing.norm_self_mul_star, ← CStarRing.norm_star_mul_self]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hw₂ (star_mul_self_nonneg w)

/-- If `0 ≤ μ ≤ 1` and `μ = 1` on `[η, ∞)`, then `m = μ(b)` satisfies
`‖b - m b - b m + m b m‖ ≤ η`: this element is `cfcₙ (fun t ↦ t (1 - μ t)²) b`. -/
private theorem norm_sub_cfcₙ_mul_sub_mul_cfcₙ_le (b : {a : A // 0 ≤ a}) {μ : ℝ → ℝ}
    (hμc : Continuous μ) (hμ0 : μ 0 = 0) (hμnn : ∀ t, 0 ≤ μ t) (hμ1 : ∀ t, μ t ≤ 1) {η : ℝ}
    (hη : 0 ≤ η) (hμη : ∀ t, η ≤ t → μ t = 1) :
    ‖(b : A) - cfcₙ μ (b : A) * b - b * cfcₙ μ (b : A) + cfcₙ μ (b : A) * b * cfcₙ μ (b : A)‖ ≤
      η := by
  have hmb : cfcₙ (fun t ↦ μ t * t) (b : A) = cfcₙ μ (b : A) * b := by
    rw [cfcₙ_mul μ (fun t ↦ t) (b : A), cfcₙ_id' ℝ (b : A)]
  have hbm : cfcₙ (fun t ↦ t * μ t) (b : A) = b * cfcₙ μ (b : A) := by
    rw [cfcₙ_mul (fun t ↦ t) μ (b : A), cfcₙ_id' ℝ (b : A)]
  have hmbm : cfcₙ (fun t ↦ μ t * t * μ t) (b : A) = cfcₙ μ (b : A) * b * cfcₙ μ (b : A) := by
    rw [cfcₙ_mul (fun t ↦ μ t * t) μ (b : A), hmb]
  have he : (b : A) - cfcₙ μ (b : A) * b - b * cfcₙ μ (b : A) +
      cfcₙ μ (b : A) * b * cfcₙ μ (b : A) =
      cfcₙ (fun t ↦ t - μ t * t - t * μ t + μ t * t * μ t) (b : A) := by
    rw [cfcₙ_add (fun t ↦ t - μ t * t - t * μ t) (fun t ↦ μ t * t * μ t) (b : A),
      cfcₙ_sub (fun t ↦ t - μ t * t) (fun t ↦ t * μ t) (b : A),
      cfcₙ_sub (fun t ↦ t) (fun t ↦ μ t * t) (b : A), cfcₙ_id' ℝ (b : A), hmb, hbm, hmbm]
  rw [he]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := NonnegSpectrumClass.nonneg_of_mem_quasispectrum b.property ht
  have hsq : t - μ t * t - t * μ t + μ t * t * μ t = t * (1 - μ t) ^ 2 := by ring
  rw [hsq, Real.norm_of_nonneg (by have := hμ1 t; positivity)]
  rcases le_or_gt η t with htη | htη
  · rw [hμη t htη, sub_self, zero_pow two_ne_zero, mul_zero]
    exact hη
  · have h1 : (1 - μ t) ^ 2 ≤ 1 := by nlinarith [hμnn t, hμ1 t]
    nlinarith

/-- **Order implies subequivalence**: if `a ≤ b` then `a` is Cuntz subequivalent to `b`.

For a ramp `μ` vanishing on `(-∞, ε / 4]` and equal to `1` on `[ε / 2, ∞)`, the element
`√a (2m - m²) √a` with `m = μ(b)` is Cuntz subequivalent to `2m - m² = (2μ - μ²)(b)`, hence to
`b`, and lies within `ε / 2` of `a`. -/
theorem CuntzLE.of_le {a b : {a : A // 0 ≤ a}} (h : a ≤ b) : CuntzLE a b := by
  refine cuntzLE_of_forall_exists_norm_sub_lt fun ε hε ↦ ?_
  obtain ⟨μ, hμc, hμ0, hμnn, hμ1, hμ2⟩ : ∃ μ : ℝ → ℝ, Continuous μ ∧ μ 0 = 0 ∧
      (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≤ 1) ∧ ∀ t, ε / 2 ≤ t → μ t = 1 := by
    refine ⟨fun t ↦ min (max (t - ε / 4) 0 / (ε / 4)) 1, by fun_prop, ?_, fun t ↦ ?_,
      fun t ↦ min_le_right _ _, fun t ht ↦ min_eq_right ?_⟩
    · simp only [zero_sub]
      rw [max_eq_right (by linarith), zero_div, min_eq_left zero_le_one]
    · positivity
    · rw [le_div_iff₀ (by positivity), max_eq_left (by linarith)]
      linarith
  have hνnn : ∀ t, 0 ≤ μ t + μ t - μ t * μ t := fun t ↦ by nlinarith [hμnn t, hμ1 t]
  have hν : cfcₙ (fun t ↦ μ t + μ t - μ t * μ t) (b : A) =
      cfcₙ μ (b : A) + cfcₙ μ (b : A) - cfcₙ μ (b : A) * cfcₙ μ (b : A) := by
    rw [cfcₙ_sub (fun t ↦ μ t + μ t) (fun t ↦ μ t * μ t) (b : A), cfcₙ_add μ μ (b : A),
      cfcₙ_mul μ μ (b : A)]
  refine ⟨_, (cuntzLE_star_mul_mul (CFC.sqrt (a : A)) ⟨_, cfcₙ_nonneg fun t _ ↦ hνnn t⟩).trans
    (cuntzLE_cfcₙ b fun t _ ↦ hνnn t), ?_⟩
  dsimp only
  rw [(CFC.sqrt_nonneg (a : A)).isSelfAdjoint.star_eq, hν]
  exact (norm_sub_sqrt_mul_mul_sqrt_le a.property h (cfcₙ_predicate _ _)).trans_lt
    ((norm_sub_cfcₙ_mul_sub_mul_cfcₙ_le b hμc hμ0 hμnn hμ1 (by positivity) hμ2).trans_lt
      (half_lt_self hε))

/-- **Perturbation**: if `‖a - b‖ < ε`, the cutdown `(a - ε)₊` is Cuntz subequivalent to `b`.
Kirchberg–Rørdam, Lemma 2.2, sharpen this to `(a - ε)₊ = d⋆ b d` for a contraction `d`.

With `ε' = ‖a - b‖` and `x = f(a)` for `f(t) = √((t - ε)₊ / (t - ε'))`, one has
`(a - ε)₊ = x a x - ε' x² ≤ x b x`. -/
theorem cuntzLE_cfcₙ_max_sub_zero_of_norm_sub_lt {a b : {a : A // 0 ≤ a}} {ε : ℝ}
    (h : ‖(a : A) - b‖ < ε) :
    CuntzLE ⟨cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩
      b := by
  set ε' := ‖(a : A) - b‖
  have hε' : 0 ≤ ε' := norm_nonneg _
  have hε : 0 < ε := hε'.trans_lt h
  obtain ⟨f, hfc, hf0, hfx⟩ : ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧
      ∀ t, max (t - ε) 0 = f t * t * f t - ε' * (f t * f t) := by
    refine ⟨fun t ↦ √(max (t - ε) 0 / (t - ε')), ?_, by simp [hε.le], fun t ↦ ?_⟩
    · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      rcases lt_or_ge t ε with ht | ht
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp [max_eq_right (sub_nonpos.mpr hs.le)]
      · have : t - ε' ≠ 0 := by linarith
        fun_prop (disch := assumption)
    rcases le_or_gt t ε with ht | ht
    · simp [max_eq_right (sub_nonpos.mpr ht)]
    have h1 : 0 < t - ε' := by linarith
    have h2 : √(max (t - ε) 0 / (t - ε')) * √(max (t - ε) 0 / (t - ε')) =
        (t - ε) / (t - ε') := by
      rw [max_eq_left (sub_nonneg.mpr ht.le)]
      exact Real.mul_self_sqrt (div_nonneg (by linarith) h1.le)
    calc max (t - ε) 0 = t - ε := max_eq_left (by linarith)
      _ = (t - ε) / (t - ε') * (t - ε') := (div_mul_cancel₀ _ h1.ne').symm
      _ = _ := by rw [← h2]; ring
  set x := cfcₙ f (a : A)
  have hx : IsSelfAdjoint x := cfcₙ_predicate _ _
  have hcut : cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A) = x * a * x - ε' • (x * x) := by
    rw [cfcₙ_congr fun t _ ↦ hfx t,
      cfcₙ_sub (fun t ↦ f t * t * f t) (fun t ↦ ε' * (f t * f t)) (a : A),
      cfcₙ_const_mul ε' (fun t ↦ f t * f t) (a : A), cfcₙ_mul f f (a : A),
      cfcₙ_mul (fun t ↦ f t * t) f (a : A), cfcₙ_mul f (fun t ↦ t) (a : A), cfcₙ_id' ℝ (a : A)]
  have hle : x * a * x - ε' • (x * x) ≤ x * b * x := by
    have := CStarAlgebra.star_left_conjugate_le_norm_smul x ((a : A) - b)
    rw [hx.star_eq, mul_sub, sub_mul] at this
    exact sub_le_comm.mp this
  refine (CuntzLE.of_le (b := ⟨x * b * x, ?_⟩) ?_).trans ?_
  · simpa [hx.star_eq] using star_left_conjugate_nonneg b.property x
  · rw [Subtype.mk_le_mk, hcut]
    exact hle
  · convert cuntzLE_star_mul_mul x b using 2
    rw [hx.star_eq]

/-- `a` is Cuntz subequivalent to `b` exactly when every cutdown `(a - ε)₊`, `ε > 0`, is. -/
theorem cuntzLE_iff_forall_cfcₙ_max_sub_zero {a b : {a : A // 0 ≤ a}} :
    CuntzLE a b ↔ ∀ ε > 0, CuntzLE
      ⟨cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩ b := by
  refine ⟨fun h ε hε ↦ (cuntzLE_cfcₙ_max_sub_zero a hε.le).trans h, fun h ↦
    cuntzLE_of_forall_exists_norm_sub_lt fun ε hε ↦ ⟨_, h (ε / 2) (by positivity), ?_⟩⟩
  exact (norm_sub_cfcₙ_max_sub_zero_le a (by positivity)).trans_lt (half_lt_self hε)

/-- If `a` is Cuntz subequivalent to `b`, then for every `ε > 0` some `δ > 0` has
`(a - ε)₊` Cuntz subequivalent to `(b - δ)₊` (Kirchberg–Rørdam, Proposition 2.6). -/
theorem CuntzLE.exists_cfcₙ_max_sub_zero {a b : {a : A // 0 ≤ a}} (h : CuntzLE a b) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, CuntzLE
      ⟨cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩
      ⟨cfcₙ (fun t : ℝ ↦ max (t - δ) 0) (b : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩ := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (cuntzLE_def.mp h) (ε / 2) (by positivity)
  rw [dist_eq_norm] at hx
  set δ := ε / (2 * (‖x‖ ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  set bδ : {a : A // 0 ≤ a} :=
    ⟨cfcₙ (fun t : ℝ ↦ max (t - δ) 0) (b : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩
  refine ⟨δ, hδ, (cuntzLE_cfcₙ_max_sub_zero_of_norm_sub_lt
    (b := ⟨star x * bδ * x, star_left_conjugate_nonneg bδ.property x⟩) ?_).trans
    (cuntzLE_star_mul_mul x bδ)⟩
  have hbδ : ‖star x * b * x - star x * bδ * x‖ ≤ ‖x‖ ^ 2 * δ := by
    calc ‖star x * b * x - star x * bδ * x‖ = ‖star x * ((b : A) - bδ) * x‖ := by
          rw [mul_sub, sub_mul]
      _ ≤ ‖star x‖ * ‖(b : A) - bδ‖ * ‖x‖ := norm_mul₃_le
      _ ≤ ‖x‖ * δ * ‖x‖ := by
          rw [norm_star]
          gcongr
          exact norm_sub_cfcₙ_max_sub_zero_le b hδ.le
      _ = ‖x‖ ^ 2 * δ := by ring
  have hδε : ‖x‖ ^ 2 * δ < ε / 2 := by
    rw [show ‖x‖ ^ 2 * δ = ε / 2 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + 1)) by simp only [δ]; field_simp]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  calc ‖(a : A) - star x * bδ * x‖
        ≤ ‖(a : A) - star x * b * x‖ + ‖star x * b * x - star x * bδ * x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hx (hbδ.trans hδε.le)
    _ = ε := add_halves ε

/-- `a` is Cuntz subequivalent to `b` exactly when for every `ε > 0` some `δ > 0` has
`(a - ε)₊` Cuntz subequivalent to `(b - δ)₊` (Kirchberg–Rørdam, Proposition 2.6). -/
theorem cuntzLE_iff_forall_exists_cfcₙ_max_sub_zero {a b : {a : A // 0 ≤ a}} :
    CuntzLE a b ↔ ∀ ε > 0, ∃ δ > 0, CuntzLE
      ⟨cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩
      ⟨cfcₙ (fun t : ℝ ↦ max (t - δ) 0) (b : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩ := by
  refine ⟨fun h ε hε ↦ h.exists_cfcₙ_max_sub_zero hε, fun h ↦
    cuntzLE_iff_forall_cfcₙ_max_sub_zero.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hab⟩ := h ε hε
  exact hab.trans (cuntzLE_cfcₙ_max_sub_zero b hδ.le)

/-- In `ℂ`, a positive scalar `a` is Cuntz subequivalent to a positive scalar `b` exactly when
`b ≠ 0` or `a = 0`. -/
theorem cuntzLE_complex_iff {a b : {z : ℂ // 0 ≤ z}} : CuntzLE a b ↔ (b : ℂ) ≠ 0 ∨ a = 0 := by
  rcases eq_or_ne (b : ℂ) 0 with hb | hb
  · obtain rfl : b = 0 := Subtype.ext hb
    simp
  refine iff_of_true ?_ (.inl hb)
  obtain ⟨r, hr, hra⟩ := RCLike.nonneg_iff_exists_ofReal.mp a.property
  obtain ⟨s, hs, hsb⟩ := RCLike.nonneg_iff_exists_ofReal.mp b.property
  have hs0 : s ≠ 0 := fun h ↦ hb (by simp [← hsb, h])
  convert cuntzLE_star_mul_mul (((√(r / s) : ℝ) : ℂ)) b using 2
  rw [← hra, ← hsb]
  simpa using congrArg Complex.ofReal (Real.sqrt_div_mul_mul_sqrt_div (div_nonneg hr hs) hs0).symm

/-- In `ℂ`, any two nonzero positive scalars are mutually Cuntz subequivalent. -/
theorem antisymmRel_cuntzLE_complex {a b : {z : ℂ // 0 ≤ z}} (ha : (a : ℂ) ≠ 0)
    (hb : (b : ℂ) ≠ 0) : AntisymmRel CuntzLE a b :=
  ⟨cuntzLE_complex_iff.mpr (.inl hb), cuntzLE_complex_iff.mpr (.inl ha)⟩

/-- In `ℂ`, the positive scalars `1` and `2` are mutually Cuntz subequivalent, so mutual
subequivalence is coarser than equality. -/
theorem antisymmRel_cuntzLE_one_two :
    AntisymmRel CuntzLE (⟨1, zero_le_one⟩ : {z : ℂ // 0 ≤ z}) ⟨2, zero_le_two⟩ :=
  antisymmRel_cuntzLE_complex one_ne_zero two_ne_zero

end TauCeti
