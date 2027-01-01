/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NoncommRing

/-!
# Norm estimates for cutdowns and compressions in the functional calculus

For a function `f` that is nonnegative on the quasispectrum of `a` and `ε ≥ 0`, truncating `f` by
`max (f · - ε) 0` moves `cfcₙ f a` by at most `ε` (`TauCeti.norm_cfcₙ_sub_cfcₙ_max_sub_zero_le`).
In particular, for a positive element `a` of a (possibly nonunital) C⋆-algebra, the cutdown
`(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` lies within `ε` of `a`
(`TauCeti.norm_sub_cfcₙ_max_sub_zero_le`).
Hence `a` is a norm limit of elements `0 ≤ cfcₙ f a ≤ a` with `f` vanishing near `0`
(`TauCeti.mem_closure_setOf_cfcₙ_of_eventuallyEq_zero`).

For a positive `b` and a function `μ` with `μ 0 = 0`, `0 ≤ μ ≤ 1` on the quasispectrum of `b` and
`μ = 1` on `[η, ∞)`, the element `m = cfcₙ μ b` acts as a right unit on `b` up to `η`:
`‖b - b m‖ ≤ η` (`TauCeti.norm_sub_mul_cfcₙ_le`).

For any nonunital continuous functional calculus, compressions are given by the functional
calculus: `cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a`
(`TauCeti.cfcₙ_mul_id_mul`).

For `s ≥ 0` and `r > 0` there is a continuous `g` vanishing on `(-∞, r]` such that the
compression `(1 - g(s)) s (1 - g(s))` has norm at most `r`
(`TauCeti.exists_continuous_norm_compress_cfcₙ_le`). Applied to `s = c⋆c` with `r ^ 2` in place of
`r`, this gives the norm cutoff `‖c - c * g(c⋆c)‖ ≤ r` for an arbitrary element `c`
(`TauCeti.exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le`). Since `g` vanishes on
`(-∞, r ^ 2]`, a `⋆`-homomorphism `φ` with `‖φ c‖ ≤ r` sends `c - c * g(c⋆c)` to `φ c`; this is how
`NonUnitalStarAlgHom.exists_apply_eq_norm_eq` lifts elements without increasing their norm.

For a positive `x`, `ε ≥ 0` and a cut-off `k` with `|k| ≤ 1` that vanishes on `(-∞, ε]` and equals
`1` on `[2ε, ∞)`, the element `w = c x c - ε c²` with `c = cfcₙ k x` is positive and lies within
`2ε` of `x`, and `‖c c‖ ≤ 1` (`TauCeti.cfcₙ_mul_mul_sub_smul_mul_spec`).

For a positive element `b` of a unital C⋆-algebra and `δ > 0`, there is an element `0 ≤ g ≤ 1` with
`1 ≤ g + δ⁻¹ b`, so that `g` is close to `1` where `b` is small, and `‖g b g‖ ≤ δ`
(`TauCeti.exists_one_le_add_inv_smul_and_norm_mul_mul_le`).
-/

public section

open scoped NNReal Topology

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

section Cutoff

/-- The cutoff `t ↦ 1 - √(r / max r t)` vanishes on `(-∞, r]`. -/
private noncomputable def cutoff (r t : ℝ) : ℝ := 1 - √(r / max r t)

private theorem continuous_cutoff {r : ℝ} (hr : 0 < r) : Continuous (cutoff r) := by
  refine continuous_const.sub (Continuous.sqrt (continuous_const.div (by fun_prop) fun t ↦ ?_))
  exact (lt_max_of_lt_left hr).ne'

private theorem cutoff_of_le {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) : cutoff r t = 0 := by
  simp [cutoff, max_eq_left ht, hr.ne']

/-- For `t ≥ 0` and `r > 0`, damping `t` by the cutoff gives `(1 - h t) * t * (1 - h t) = min t r`,
which is at most `r`. -/
private theorem norm_one_sub_cutoff_mul_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ‖(1 - cutoff r t) * t * (1 - cutoff r t)‖ ≤ r := by
  have hm : 0 < max r t := lt_max_of_lt_left hr
  have h : (1 - cutoff r t) * t * (1 - cutoff r t) = r * (t / max r t) := by
    have := Real.mul_self_sqrt (div_nonneg hr.le hm.le)
    rw [cutoff, sub_sub_cancel, mul_right_comm, this]
    ring
  rw [h, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hr.le (div_le_one_of_le₀ (le_max_right r t) hm.le)

/-- **Compression by a cutoff.** For `s ≥ 0` and `r > 0`, there is a continuous function `g`
vanishing on `(-∞, r]` such that the compression of `s` by `1 - u` with `u = cfcₙ g s`, computed
in the unitization, has norm at most `r`. -/
theorem exists_continuous_norm_compress_cfcₙ_le [PartialOrder A] [StarOrderedRing A] {s : A}
    (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ≤ r, g t = 0) ∧
      ‖s - cfcₙ g s * s - s * cfcₙ g s + cfcₙ g s * s * cfcₙ g s‖ ≤ r := by
  refine ⟨cutoff r, continuous_cutoff hr, fun t ht ↦ cutoff_of_le hr ht, ?_⟩
  have hc : ContinuousOn (cutoff r) (quasispectrum ℝ s) := (continuous_cutoff hr).continuousOn
  have h0 : cutoff r 0 = 0 := cutoff_of_le hr hr.le
  have key : cfcₙ (fun t ↦ t - cutoff r t * t - t * cutoff r t + cutoff r t * t * cutoff r t) s =
      s - cfcₙ (cutoff r) s * s - s * cfcₙ (cutoff r) s +
        cfcₙ (cutoff r) s * s * cfcₙ (cutoff r) s := by
    rw [cfcₙ_add _ _ s, cfcₙ_sub _ _ s, cfcₙ_sub _ _ s, cfcₙ_mul_id_mul (cutoff r) s,
      cfcₙ_mul _ _ s, cfcₙ_mul _ _ s, cfcₙ_id' ℝ s]
  rw [← key]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  convert norm_one_sub_cutoff_mul_le hr (quasispectrum_nonneg_of_nonneg s hs t ht) using 2
  ring

/-- **Norm cutoff.** For an element `c` of a C⋆-algebra and `r > 0`, there is a continuous
function `g` vanishing on `(-∞, r ^ 2]` such that `c - c * g(c⋆c)` has norm at most `r`. Since
`g` vanishes on `(-∞, r ^ 2]`, a `⋆`-homomorphism `φ` with `‖φ c‖ ≤ r` sends `c - c * g(c⋆c)` to
`φ c`. -/
theorem exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le (c : A) {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ≤ r ^ 2, g t = 0) ∧
      ‖c - c * cfcₙ g (star c * c)‖ ≤ r := by
  -- `A` carries no order here; the spectral order makes `c⋆c` positive.
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨g, hg, hg₀, hnorm⟩ :=
    exists_continuous_norm_compress_cfcₙ_le (star_mul_self_nonneg c) (pow_pos hr 2)
  refine ⟨g, hg, hg₀, ?_⟩
  have hu : IsSelfAdjoint (cfcₙ g (star c * c)) := cfcₙ_predicate _ _
  -- By the C⋆-identity, `‖c - c u‖ ^ 2` is the norm of the compression of `c⋆c` by `1 - u`.
  rw [← sq_le_sq₀ (norm_nonneg _) hr.le, sq, ← CStarRing.norm_star_mul_self]
  convert hnorm using 2
  simp only [star_sub, star_mul, hu.star_eq]
  noncomm_ring

end Cutoff

variable [PartialOrder A] [StarOrderedRing A]

/-- For positive `a` and `ε ≥ 0`, the cutdown `(a - ε)₊ = cfcₙ (fun t ↦ max (t - ε) 0) a` lies
within `ε` of `a`. -/
theorem norm_sub_cfcₙ_max_sub_zero_le {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖a - cfcₙ (fun t : ℝ ↦ max (t - ε) 0) a‖ ≤ ε := by
  simpa only [cfcₙ_id' ℝ a] using norm_cfcₙ_sub_cfcₙ_max_sub_zero_le (f := fun t ↦ t)
    (fun t ht ↦ NonnegSpectrumClass.nonneg_of_mem_quasispectrum ha ht) hε

/-- Every positive `a` is a norm limit of elements `0 ≤ cfcₙ f a ≤ a` with `f` vanishing near `0`,
namely of `cfcₙ (fun t ↦ max (t - ε) 0) a` as `ε → 0`. -/
theorem mem_closure_setOf_cfcₙ_of_eventuallyEq_zero {a : A} (ha : 0 ≤ a) :
    a ∈ closure {x : A | ∃ f : ℝ → ℝ, (0 ≤ x ∧ x ≤ a) ∧ f =ᶠ[𝓝 0] 0 ∧ cfcₙ f a = x} := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hf : (fun t : ℝ ↦ max (t - ε / 2) 0) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Iio_mem_nhds (half_pos hε)] with t ht
    simp [sub_nonpos.mpr ht.le]
  refine ⟨_, ⟨_, ⟨cfcₙ_nonneg fun _ _ => le_max_right _ _, ?_⟩, hf, rfl⟩,
    (dist_eq_norm a _).trans_lt
      ((norm_sub_cfcₙ_max_sub_zero_le ha (half_pos hε).le).trans_lt (half_lt_self hε))⟩
  refine (cfcₙ_mono (hf0 := by simp [(half_pos hε).le]) fun t ht => ?_).trans_eq (cfcₙ_id' ℝ a)
  have := NonnegSpectrumClass.nonneg_of_mem_quasispectrum ha ht
  exact max_le (by linarith) this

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

/-- For `0 ≤ b` and `0 < δ`, an element `0 ≤ g ≤ 1` that is close to `1` where `b` is small and
cuts `b` down to norm at most `δ`. -/
theorem exists_one_le_add_inv_smul_and_norm_mul_mul_le {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {b : A} (hb : 0 ≤ b) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ g : A, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ 1 ≤ g + δ⁻¹ • b ∧ ‖g * b * g‖ ≤ δ := by
  let f : ℝ≥0 → ℝ≥0 := fun t ↦ 1 - δ⁻¹ * t
  refine ⟨cfc f b, cfc_nonneg_of_predicate, ?_, ?_, ?_⟩
  · exact_mod_cast nnNorm_cfc_nnreal_le (f := f) (a := b) (c := 1) fun t _ ↦ tsub_le_self
  · have h : cfc (fun _ : ℝ≥0 ↦ (1 : ℝ≥0)) b ≤ cfc (fun t ↦ f t + δ⁻¹ • t) b :=
      cfc_mono (fun t _ ↦ by simpa [f] using le_tsub_add) (by fun_prop) (by fun_prop)
    rwa [cfc_const_one ℝ≥0 b, cfc_add (a := b) f (fun t ↦ δ⁻¹ • t) (by fun_prop) (by fun_prop),
      cfc_smul δ⁻¹ (fun t : ℝ≥0 ↦ t) b (by fun_prop), cfc_id' ℝ≥0 b] at h
  · have h : cfc f b * b * cfc f b = cfc (fun t ↦ f t * t * f t) b := by
      rw [cfc_mul (fun t ↦ f t * t) f b (by fun_prop) (by fun_prop),
        cfc_mul f (fun t ↦ t) b (by fun_prop) (by fun_prop), cfc_id' ℝ≥0 b]
    rw [h]
    refine NNReal.coe_le_coe.mpr (nnNorm_cfc_nnreal_le fun t _ ↦ ?_)
    rcases le_total t δ with ht | ht
    · calc f t * t * f t ≤ 1 * δ * 1 := by gcongr <;> exact tsub_le_self
        _ = δ := by simp
    · have h₀ : f t = 0 := tsub_eq_zero_of_le (by
        rw [← inv_mul_cancel₀ hδ.ne']
        gcongr)
      simp [h₀]

end TauCeti
