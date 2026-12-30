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
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Cutdown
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
* Star homomorphisms preserve it (`TauCeti.CuntzLE.map`), and reflect it when they have a
  continuous left inverse compatible with compressions (`TauCeti.cuntzLE_map_iff_of_leftInverse`).
* Only `0` is subequivalent to `0` (`TauCeti.cuntzLE_zero_right_iff`).
* For fixed `b`, the set of `a` with `a ≼ b` is closed (`TauCeti.isClosed_setOf_cuntzLE`,
  `TauCeti.cuntzLE_of_forall_exists_norm_sub_lt`).
* `cfcₙ f b ≼ b` for every `f` with `f 0 = 0` that is continuous and nonnegative on the
  quasispectrum of `b` (`TauCeti.cuntzLE_cfcₙ`): when `f` vanishes near `0`, `cfcₙ f b = x⋆ b x`
  for `x = cfcₙ (fun t ↦ √(f t / t)) b`, and every such `f` is a uniform limit of functions
  vanishing near `0`. In particular the cutdowns `(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a`
  satisfy `(a - ε)₊ ≼ a` (`TauCeti.cuntzLE_cfcₙ_max_sub_zero`).
* Nonnegative multiples satisfy `c • a ≼ a` (`TauCeti.cuntzLE_smul`).
* `a` and `a²` are mutually subequivalent (`TauCeti.antisymmRel_cuntzLE_mul_self`), and so are
  `x⋆ x` and `x x⋆` (`TauCeti.antisymmRel_cuntzLE_star_mul_self_mul_star_self`), since
  `x⋆ x ≼ (x⋆ x)² = x⋆ (x x⋆) x ≼ x x⋆`.
* The order implies subequivalence: `a ≤ b` gives `a ≼ b` (`TauCeti.CuntzLE.of_le`). Hence
  Murray–von Neumann subequivalence implies Cuntz subequivalence: if `v⋆ v = a` and `v v⋆ ≤ b`,
  then `a ≼ b` (`TauCeti.cuntzLE_of_star_mul_self_eq_of_mul_star_self_le`).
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
theorem cuntzLE_zero_right_iff {a : {a : A // 0 ≤ a}} :
    CuntzLE a ⟨0, le_rfl⟩ ↔ a = ⟨0, le_rfl⟩ := by
  simp [cuntzLE_def, Subtype.ext_iff]

/-- The positive elements Cuntz subequivalent to a fixed `b` form a closed set. -/
theorem isClosed_setOf_cuntzLE (b : {a : A // 0 ≤ a}) : IsClosed {a | CuntzLE a b} := by
  simp_rw [cuntzLE_def]
  exact isClosed_closure.preimage continuous_subtypeVal

/-- A positive element approximated in norm by positive elements Cuntz subequivalent to `b` is
Cuntz subequivalent to `b`. -/
theorem cuntzLE_of_forall_exists_norm_sub_lt {a b : {a : A // 0 ≤ a}}
    (h : ∀ ε > 0, ∃ c, CuntzLE c b ∧ ‖(a : A) - c‖ < ε) : CuntzLE a b := by
  rw [cuntzLE_def, ← closure_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c, hc, hac⟩ := h ε hε
  exact ⟨c, cuntzLE_def.mp hc, by rwa [dist_eq_norm]⟩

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

/-- A star homomorphism `φ` reflects Cuntz subequivalence if it has a continuous left inverse `r`
that turns compressions of `φ b` into compressions of `b`: `r (x⋆ φ(b) x) = r(x)⋆ b r(x)`. This
applies to the embedding of a corner, with `r` the compression to the corner. -/
theorem cuntzLE_map_iff_of_leftInverse {F : Type*} [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B]
    [StarHomClass F A B] {a b : {a : A // 0 ≤ a}} (φ : F) {r : B → A} (hr : Continuous r)
    (hrφ : Function.LeftInverse r φ) (hrb : ∀ x, r (star x * φ b * x) = star (r x) * b * r x) :
    CuntzLE ⟨φ a, map_nonneg φ a.property⟩ ⟨φ b, map_nonneg φ b.property⟩ ↔ CuntzLE a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map φ⟩
  obtain ⟨x, hx⟩ := cuntzLE_iff_exists_tendsto.mp h
  refine cuntzLE_iff_exists_tendsto.mpr ⟨fun k ↦ r (x k), ?_⟩
  simpa only [Function.comp_def, hrb, hrφ (a : A)] using (hr.tendsto _).comp hx

/-- `0` is Cuntz subequivalent to every positive element. -/
@[simp]
theorem cuntzLE_zero_left (b : {a : A // 0 ≤ a}) : CuntzLE ⟨0, le_rfl⟩ b := by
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
  convert cuntzLE_star_mul_mul (cfcₙ g (b : A)) b using 2
  rw [hx.star_eq, ← cfcₙ_mul_id_mul g (b : A) hg hg0]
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
  have hfδ0' : fδ =ᶠ[𝓝[quasispectrum ℝ (b : A)] 0] 0 := by
    have : ∀ᶠ t in 𝓝[quasispectrum ℝ (b : A)] 0, f t < δ / 2 :=
      (hf 0 (quasispectrum.zero_mem ℝ _)).eventually (gt_mem_nhds (by rw [hf0]; positivity))
    filter_upwards [this] with t ht
    exact max_eq_right (by linarith)
  refine ⟨_, cuntzLE_cfcₙ_of_eventuallyEq_zero b (fun _ _ ↦ le_max_right _ _) hfδ hfδ0', ?_⟩
  exact (norm_cfcₙ_sub_cfcₙ_max_sub_zero_le hfnn (by positivity)).trans_lt (half_lt_self hδ)

/-- **Cutdown**: for positive `a` and `ε ≥ 0`, the cutdown
`(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` is Cuntz subequivalent to `a`. -/
theorem cuntzLE_cfcₙ_max_sub_zero (a : {a : A // 0 ≤ a}) {ε : ℝ} (hε : 0 ≤ ε) :
    CuntzLE ⟨cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩
      a :=
  cuntzLE_cfcₙ a (fun _ _ ↦ le_max_right _ _) (hf0 := max_eq_right (by linarith))

/-- A nonnegative multiple `c • a` of a positive element `a` is Cuntz subequivalent to `a`. -/
theorem cuntzLE_smul (a : {a : A // 0 ≤ a}) {c : ℝ} (hc : 0 ≤ c) :
    CuntzLE ⟨c • (a : A), smul_nonneg hc a.property⟩ a := by
  convert cuntzLE_cfcₙ a (f := (c * ·)) (fun t ht ↦ mul_nonneg hc
    (NonnegSpectrumClass.nonneg_of_mem_quasispectrum a.property ht)) using 2
  exact (cfcₙ_const_mul_id c (a : A)).symm

/-- A positive element `a` and its square `a * a` are mutually Cuntz subequivalent. -/
theorem antisymmRel_cuntzLE_mul_self (a : {a : A // 0 ≤ a}) :
    AntisymmRel CuntzLE ⟨(a : A) * a, a.property.isSelfAdjoint.mul_self_nonneg⟩ a := by
  refine ⟨?_, ?_⟩
  · convert cuntzLE_cfcₙ a (f := fun t ↦ t * t) (fun t _ ↦ mul_self_nonneg t) using 2
    rw [cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) (a : A), cfcₙ_id' ℝ (a : A)]
  · convert cuntzLE_cfcₙ ⟨(a : A) * a, a.property.isSelfAdjoint.mul_self_nonneg⟩ (f := Real.sqrt)
      (fun t _ ↦ Real.sqrt_nonneg t) using 2
    rw [← CFC.sqrt_eq_real_sqrt _ a.property.isSelfAdjoint.mul_self_nonneg,
      CFC.sqrt_mul_self _ a.property]

/-- For every `x`, the positive element `x⋆ x` is Cuntz subequivalent to `x x⋆`. -/
theorem cuntzLE_star_mul_self_mul_star_self (x : A) :
    CuntzLE ⟨star x * x, star_mul_self_nonneg x⟩ ⟨x * star x, mul_star_self_nonneg x⟩ := by
  -- `x⋆ x ≼ (x⋆ x)² = x⋆ (x x⋆) x ≼ x x⋆`.
  refine (antisymmRel_cuntzLE_mul_self ⟨star x * x, star_mul_self_nonneg x⟩).2.trans ?_
  convert cuntzLE_star_mul_mul x ⟨x * star x, mul_star_self_nonneg x⟩ using 2
  simp only [mul_assoc]

/-- For every `x`, the positive elements `x⋆ x` and `x x⋆` are mutually Cuntz subequivalent. -/
theorem antisymmRel_cuntzLE_star_mul_self_mul_star_self (x : A) :
    AntisymmRel CuntzLE (⟨star x * x, star_mul_self_nonneg x⟩ : {a : A // 0 ≤ a})
      ⟨x * star x, mul_star_self_nonneg x⟩ := by
  refine ⟨cuntzLE_star_mul_self_mul_star_self x, ?_⟩
  convert cuntzLE_star_mul_self_mul_star_self (star x) using 2 <;> simp

/-- **Order implies subequivalence**: if `a ≤ b` then `a` is Cuntz subequivalent to `b`. -/
theorem CuntzLE.of_le {a b : {a : A // 0 ≤ a}} (h : a ≤ b) : CuntzLE a b := by
  refine cuntzLE_of_forall_exists_norm_sub_lt fun ε hε ↦ ?_
  -- For a ramp `μ` vanishing on `(-∞, ε / 8]` and equal to `1` on `[ε / 4, ∞)`, the element
  -- `√a (2m - m²) √a` with `m = μ(b)` is Cuntz subequivalent to `2m - m² = (2μ - μ²)(b)`, hence
  -- to `b`. With `w = √a - √a m`, its distance to `a` is `‖w‖²`, which is at most
  -- `2 ‖b - b m‖ ≤ ε / 2` since `a ≤ b`.
  obtain ⟨μ, hμc, hμ0, hμnn, hμ1, hμ2⟩ : ∃ μ : ℝ → ℝ, Continuous μ ∧ μ 0 = 0 ∧
      (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≤ 1) ∧ ∀ t, ε / 4 ≤ t → μ t = 1 := by
    refine ⟨fun t ↦ min (max (t - ε / 8) 0 / (ε / 8)) 1, by fun_prop, ?_, fun t ↦ ?_,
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
  rw [hν]
  set m := cfcₙ μ (b : A)
  set r := CFC.sqrt (a : A)
  have hm : IsSelfAdjoint m := cfcₙ_predicate _ _
  have hm1 : ‖m‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by rw [Real.norm_of_nonneg (hμnn t)]; exact hμ1 t
  have hr : IsSelfAdjoint r := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hrr : r * r = a := CFC.sqrt_mul_sqrt_self _ a.property
  have hcmp : ‖r - r * m‖ ^ 2 ≤ 2 * ‖(b : A) - b * m‖ :=
    CStarAlgebra.norm_sub_mul_sq_le_of_star_mul_self_le hm hm1 (by rwa [hr.star_eq, hrr])
  have hra : ‖(a : A) - star r * (m + m - m * m) * r‖ = ‖r - r * m‖ ^ 2 := by
    rw [sq, ← CStarRing.norm_self_mul_star]
    congr 1
    simp only [star_sub, star_mul, hr.star_eq, hm.star_eq, ← hrr]
    noncomm_ring
  have hbm : ‖(b : A) - b * m‖ ≤ ε / 4 := norm_sub_mul_cfcₙ_le b.property hμc.continuousOn hμ0
    (fun t _ ↦ hμnn t) (fun t _ ↦ hμ1 t) (by positivity) fun t _ ↦ hμ2 t
  rw [hra]
  linarith

/-- **Murray–von Neumann subequivalence implies Cuntz subequivalence**: if some `v` has
`v⋆ v = a` and `v v⋆ ≤ b`, then `a ≼ b`, since `v⋆ v ≼ v v⋆ ≤ b`. -/
theorem cuntzLE_of_star_mul_self_eq_of_mul_star_self_le {a b : {a : A // 0 ≤ a}} {v : A}
    (hv : star v * v = a) (hvb : v * star v ≤ b) : CuntzLE a b := by
  obtain rfl : a = ⟨star v * v, star_mul_self_nonneg v⟩ := Subtype.ext hv.symm
  exact (cuntzLE_star_mul_self_mul_star_self v).trans (CuntzLE.of_le hvb)

/-- **Perturbation**: if `‖a - b‖ < ε`, the cutdown `(a - ε)₊` is Cuntz subequivalent to `b`.
Kirchberg–Rørdam, Lemma 2.2, sharpen this to `(a - ε)₊ = d⋆ b d` for a contraction `d`. -/
theorem cuntzLE_cfcₙ_max_sub_zero_of_norm_sub_lt {a b : {a : A // 0 ≤ a}} {ε : ℝ}
    (h : ‖(a : A) - b‖ < ε) :
    CuntzLE ⟨cfcₙ (fun t : ℝ ↦ max (t - ε) 0) (a : A), cfcₙ_nonneg fun _ _ ↦ le_max_right _ _⟩
      b := by
  -- With `ε' = ‖a - b‖` and `x = f(a)` for `f(t) = √((t - ε)₊ / (t - ε'))`, one has
  -- `(a - ε)₊ = x a x - ε' x² ≤ x b x`.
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
      cfcₙ_mul_id_mul f (a : A)]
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
  exact (norm_sub_cfcₙ_max_sub_zero_le a.property (by positivity)).trans_lt (half_lt_self hε)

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
          exact norm_sub_cfcₙ_max_sub_zero_le b.property hδ.le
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
theorem cuntzLE_complex_iff {a b : {z : ℂ // 0 ≤ z}} :
    CuntzLE a b ↔ (b : ℂ) ≠ 0 ∨ a = ⟨0, le_rfl⟩ := by
  rcases eq_or_ne (b : ℂ) 0 with hb | hb
  · obtain rfl : b = ⟨0, le_rfl⟩ := Subtype.ext hb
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
