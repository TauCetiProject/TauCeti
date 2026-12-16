/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# The Rademacher maximal norm of a finite family

For a finite family `x : ι → E` in a normed space over a normed field `𝕜`, the Rademacher maximal
norm is
`R(x) = sup { R₂(a₀ x₀, …, aₙ xₙ) : ∑ i, ‖aᵢ‖² ≤ 1 }`,
where `R₂ = TauCeti.rademacherSecondMoment` is the quadratic mean of the norms of the signed sums
and the coefficients `a` range over the closed unit ball of `ℓ²(ι; 𝕜)`. Equivalently, `R(x)` is the
operator norm of the column map `a ↦ ∑ i, εᵢ aᵢ xᵢ` from `ℓ²(ι; 𝕜)` into the quadratic mean over
the real sign cube. The signs are real even when `𝕜 = ℂ`; only the coefficients are scalars of `𝕜`.

Evaluated along the path `(f₀(ω), …, f_N(ω))` of a martingale, `R` is the Rademacher maximal
function of Hytönen, McIntosh and Portal, studied further by Kemppainen. It lies between the two
classical maximal quantities: every member satisfies `‖xᵢ‖ ≤ R(x)`, while Cauchy–Schwarz gives
`R(x) ≤ (∑ i, ‖xᵢ‖²)^(1/2)`. In an inner product space the lower bound is attained,
`R(x) = ⨆ i, ‖xᵢ‖`, because distinct signs are orthogonal on average.

## Main declarations

* `TauCeti.rademacherMaximalNorm`: the Rademacher maximal norm `R(x)`.
* `TauCeti.rademacherSecondMoment_smul_le_rademacherMaximalNorm` and
  `TauCeti.rademacherMaximalNorm_le_iff`: `R(x)` is the least upper bound of the tested second
  moments.
* `TauCeti.norm_le_rademacherMaximalNorm`, `TauCeti.iSup_norm_le_rademacherMaximalNorm` and
  `TauCeti.rademacherMaximalNorm_le_sqrt_sum_norm_sq`: the comparison with the maximum and with the
  `ℓ²` norm of the members.
* `TauCeti.rademacherMaximalNorm_add_le`, `TauCeti.rademacherMaximalNorm_smul` and
  `TauCeti.continuous_rademacherMaximalNorm`: `R` is a continuous seminorm on `ι → E`.
* `TauCeti.rademacherMaximalNorm_comp_le_of_injective` and
  `TauCeti.rademacherMaximalNorm_comp_equiv`: passing to a subfamily can only decrease `R`, and
  reindexing preserves it.
* `TauCeti.rademacherSecondMoment_smul_le_sqrt_mul_rademacherMaximalNorm`: `R₂(a₀ x₀, …, aₙ xₙ)` is
  at most `‖a‖₂ R(x)` over `ℝ` or `ℂ`.
* `TauCeti.rademacherMaximalNorm_comp_le`: over `ℝ` or `ℂ`, `R(x ∘ e) ≤ R(x)` for every map `e`,
  not necessarily injective, so repeating or merging members can only decrease `R`.
* `TauCeti.rademacherMaximalNorm_eq_iSup_norm`: in an inner product space `R(x) = ⨆ i, ‖xᵢ‖`.

## References

* T. Hytönen, A. McIntosh and P. Portal, *Kato's square root problem in Banach spaces*,
  J. Funct. Anal. 254 (2008), 675–726.
* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer, 2016,
  §3.6.b.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section NormedSpace

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The Rademacher maximal norm `R(x) = sup ‖a‖₂ ≤ 1, R₂(a₀ x₀, …, aₙ xₙ)` of a finite family: the
largest Rademacher second moment of the family with coefficients from the closed unit ball of
`ℓ²(ι; 𝕜)`. -/
def rademacherMaximalNorm (x : ι → E) : ℝ :=
  ⨆ a : {a : ι → 𝕜 // ∑ i, ‖a i‖ ^ 2 ≤ 1}, rademacherSecondMoment fun i ↦ a.val i • x i

variable (𝕜) in
/-- The defining supremum of the Rademacher maximal norm. -/
theorem rademacherMaximalNorm_def (x : ι → E) :
    rademacherMaximalNorm 𝕜 x =
      ⨆ a : {a : ι → 𝕜 // ∑ i, ‖a i‖ ^ 2 ≤ 1}, rademacherSecondMoment fun i ↦ a.val i • x i :=
  (rfl)

/-- Every tested second moment is at most the `ℓ²` norm of the members, by Cauchy–Schwarz. -/
private theorem rademacherSecondMoment_smul_le_sqrt {a : ι → 𝕜} (ha : ∑ i, ‖a i‖ ^ 2 ≤ 1)
    (x : ι → E) : rademacherSecondMoment (fun i ↦ a i • x i) ≤ √(∑ i, ‖x i‖ ^ 2) := by
  refine (rademacherSecondMoment_le_sum_norm _).trans ?_
  simp only [norm_smul]
  exact (Real.sum_mul_le_sqrt_mul_sqrt univ (‖a ·‖) (‖x ·‖)).trans <|
    mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 ha)

private theorem bddAbove_rademacherSecondMoment_smul (x : ι → E) :
    BddAbove (Set.range fun a : {a : ι → 𝕜 // ∑ i, ‖a i‖ ^ 2 ≤ 1} ↦
      rademacherSecondMoment fun i ↦ a.val i • x i) :=
  ⟨_, Set.forall_mem_range.2 fun a ↦ rademacherSecondMoment_smul_le_sqrt a.property x⟩

/-- Each Rademacher second moment with coefficients in the closed unit ball of `ℓ²(ι; 𝕜)` is at
most the Rademacher maximal norm. -/
theorem rademacherSecondMoment_smul_le_rademacherMaximalNorm (x : ι → E) {a : ι → 𝕜}
    (ha : ∑ i, ‖a i‖ ^ 2 ≤ 1) :
    rademacherSecondMoment (fun i ↦ a i • x i) ≤ rademacherMaximalNorm 𝕜 x :=
  le_ciSup (f := fun a : {a : ι → 𝕜 // ∑ i, ‖a i‖ ^ 2 ≤ 1} ↦
    rademacherSecondMoment fun i ↦ a.val i • x i) (bddAbove_rademacherSecondMoment_smul x) ⟨a, ha⟩

/-- The Rademacher maximal norm is at most `c` exactly when every Rademacher second moment with
coefficients in the closed unit ball of `ℓ²(ι; 𝕜)` is at most `c`. -/
theorem rademacherMaximalNorm_le_iff {x : ι → E} {c : ℝ} :
    rademacherMaximalNorm 𝕜 x ≤ c ↔
      ∀ a : ι → 𝕜, ∑ i, ‖a i‖ ^ 2 ≤ 1 → rademacherSecondMoment (fun i ↦ a i • x i) ≤ c := by
  refine ⟨fun h a ha ↦ (rademacherSecondMoment_smul_le_rademacherMaximalNorm x ha).trans h,
    fun h ↦ Real.iSup_le (fun a ↦ h a.val a.property) ?_⟩
  simpa [← Pi.zero_def] using h 0 (by simp)

/-- The Rademacher maximal norm is nonnegative. -/
theorem rademacherMaximalNorm_nonneg (x : ι → E) : 0 ≤ rademacherMaximalNorm 𝕜 x :=
  (rademacherSecondMoment_nonneg _).trans
    (rademacherSecondMoment_smul_le_rademacherMaximalNorm x (a := 0) (by simp))

/-- **Cauchy–Schwarz bound**: the Rademacher maximal norm is at most the `ℓ²` norm of the
members. -/
theorem rademacherMaximalNorm_le_sqrt_sum_norm_sq (x : ι → E) :
    rademacherMaximalNorm 𝕜 x ≤ √(∑ i, ‖x i‖ ^ 2) :=
  rademacherMaximalNorm_le_iff.2 fun _ ha ↦ rademacherSecondMoment_smul_le_sqrt ha x

/-- The Rademacher maximal norm is at most the sum of the norms of the members. -/
theorem rademacherMaximalNorm_le_sum_norm (x : ι → E) :
    rademacherMaximalNorm 𝕜 x ≤ ∑ i, ‖x i‖ :=
  (rademacherMaximalNorm_le_sqrt_sum_norm_sq x).trans <|
    (Real.sqrt_le_left (sum_nonneg fun i _ ↦ norm_nonneg (x i))).2 <|
    sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (x i)

/-- The Rademacher maximal norm is at most `√(card ι)` times the supremum norm of the family. -/
theorem rademacherMaximalNorm_le_sqrt_card_mul_norm (x : ι → E) :
    rademacherMaximalNorm 𝕜 x ≤ √(Fintype.card ι) * ‖x‖ := by
  refine (rademacherMaximalNorm_le_sqrt_sum_norm_sq x).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  gcongr
  simpa using sum_le_sum fun i (_ : i ∈ univ) ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2

/-- Every member of a family has norm at most the Rademacher maximal norm of the family. -/
theorem norm_le_rademacherMaximalNorm (x : ι → E) (i : ι) :
    ‖x i‖ ≤ rademacherMaximalNorm 𝕜 x := by
  have h := rademacherSecondMoment_smul_le_rademacherMaximalNorm x (a := Pi.single i (1 : 𝕜))
    (by simp [Pi.single_apply, apply_ite])
  have hx : (fun j ↦ (Pi.single i (1 : 𝕜) : ι → 𝕜) j • x j) = Pi.single i (x i) := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rwa [hx, rademacherSecondMoment_single] at h

/-- The maximum of the norms of the members is at most the Rademacher maximal norm. -/
theorem iSup_norm_le_rademacherMaximalNorm (x : ι → E) :
    ⨆ i, ‖x i‖ ≤ rademacherMaximalNorm 𝕜 x :=
  Real.iSup_le (norm_le_rademacherMaximalNorm x) (rademacherMaximalNorm_nonneg x)

/-- The zero family has Rademacher maximal norm zero. -/
@[simp]
theorem rademacherMaximalNorm_zero : rademacherMaximalNorm 𝕜 (0 : ι → E) = 0 :=
  le_antisymm ((rademacherMaximalNorm_le_sqrt_sum_norm_sq _).trans_eq (by simp))
    (rademacherMaximalNorm_nonneg _)

/-- The Rademacher maximal norm is subadditive. -/
theorem rademacherMaximalNorm_add_le (x y : ι → E) :
    rademacherMaximalNorm 𝕜 (x + y) ≤ rademacherMaximalNorm 𝕜 x + rademacherMaximalNorm 𝕜 y := by
  refine rademacherMaximalNorm_le_iff.2 fun a ha ↦ ?_
  have h := rademacherMoment_add_le one_le_two (fun i ↦ a i • x i) (fun i ↦ a i • y i)
  simp only [rademacherMoment_two] at h
  simp only [Pi.add_apply, smul_add]
  exact h.trans (add_le_add (rademacherSecondMoment_smul_le_rademacherMaximalNorm x ha)
    (rademacherSecondMoment_smul_le_rademacherMaximalNorm y ha))

/-- Multiplying a family by a scalar multiplies its Rademacher maximal norm by the norm of that
scalar. -/
theorem rademacherMaximalNorm_smul (c : 𝕜) (x : ι → E) :
    rademacherMaximalNorm 𝕜 (c • x) = ‖c‖ * rademacherMaximalNorm 𝕜 x := by
  have hsmul (a : ι → 𝕜) :
      rademacherSecondMoment (fun i ↦ a i • (c • x) i) =
        ‖c‖ * rademacherSecondMoment fun i ↦ a i • x i := by
    simp only [Pi.smul_apply, smul_comm (a _) c, rademacherSecondMoment_smul]
  refine le_antisymm (rademacherMaximalNorm_le_iff.2 fun a ha ↦ ?_) ?_
  · rw [hsmul]
    exact mul_le_mul_of_nonneg_left (rademacherSecondMoment_smul_le_rademacherMaximalNorm x ha)
      (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← le_div_iff₀' (norm_pos_iff.2 hc), rademacherMaximalNorm_le_iff]
    intro a ha
    rw [le_div_iff₀' (norm_pos_iff.2 hc), ← hsmul]
    exact rademacherSecondMoment_smul_le_rademacherMaximalNorm _ ha

/-- Negating a family preserves its Rademacher maximal norm. -/
@[simp]
theorem rademacherMaximalNorm_neg (x : ι → E) :
    rademacherMaximalNorm 𝕜 (-x) = rademacherMaximalNorm 𝕜 x := by
  simpa using rademacherMaximalNorm_smul (-1 : 𝕜) x

/-- Reverse triangle inequality for the Rademacher maximal norm. -/
theorem abs_rademacherMaximalNorm_sub_le (x y : ι → E) :
    |rademacherMaximalNorm 𝕜 x - rademacherMaximalNorm 𝕜 y| ≤ rademacherMaximalNorm 𝕜 (x - y) := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have h := rademacherMaximalNorm_add_le (𝕜 := 𝕜) (x - y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := rademacherMaximalNorm_add_le (𝕜 := 𝕜) (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, rademacherMaximalNorm_neg] at h
    linarith

variable (𝕜) in
/-- The Rademacher maximal norm is Lipschitz for the supremum norm on families, with constant
`√(card ι)`. -/
theorem lipschitzWith_rademacherMaximalNorm :
    LipschitzWith (NNReal.sqrt (Fintype.card ι)) (rademacherMaximalNorm 𝕜 : (ι → E) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_sqrt, NNReal.coe_natCast]
  exact (abs_rademacherMaximalNorm_sub_le x y).trans
    (rademacherMaximalNorm_le_sqrt_card_mul_norm _)

variable (𝕜) in
/-- The Rademacher maximal norm is continuous on families. -/
@[fun_prop]
theorem continuous_rademacherMaximalNorm :
    Continuous (rademacherMaximalNorm 𝕜 : (ι → E) → ℝ) :=
  (lipschitzWith_rademacherMaximalNorm 𝕜).continuous

/-- Passing to a subfamily along an injection does not increase the Rademacher maximal norm. Over
`ℝ` and `ℂ` injectivity is not needed: see `TauCeti.rademacherMaximalNorm_comp_le`. -/
theorem rademacherMaximalNorm_comp_le_of_injective {e : κ → ι} (he : Function.Injective e)
    (x : ι → E) :
    rademacherMaximalNorm 𝕜 (x ∘ e) ≤ rademacherMaximalNorm 𝕜 x := by
  refine rademacherMaximalNorm_le_iff.2 fun a ha ↦ ?_
  set b : ι → 𝕜 := Function.extend e a 0
  have hb : ∑ i, ‖b i‖ ^ 2 ≤ 1 := by
    have hext : (fun i ↦ ‖b i‖ ^ 2) = Function.extend e (fun k ↦ ‖a k‖ ^ 2) 0 := by
      ext i
      rw [Function.apply_extend (‖·‖ ^ 2)]
      congr 1
      ext
      simp
    rwa [hext, sum_extend_zero_of_injective _ he fun _ ↦ mem_univ _]
  have hbx : (fun i ↦ b i • x i) = Function.extend e (fun k ↦ a k • (x ∘ e) k) 0 := by
    ext i
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      simp [b, he.extend_apply]
    · simp [b, Function.extend_apply' _ _ _ hi]
  have h := rademacherSecondMoment_smul_le_rademacherMaximalNorm x hb
  rwa [hbx, rademacherSecondMoment_extend_zero he] at h

/-- Reindexing a family along an equivalence preserves its Rademacher maximal norm. -/
theorem rademacherMaximalNorm_comp_equiv (e : κ ≃ ι) (x : ι → E) :
    rademacherMaximalNorm 𝕜 (x ∘ e) = rademacherMaximalNorm 𝕜 x := by
  refine le_antisymm (rademacherMaximalNorm_comp_le_of_injective e.injective x) ?_
  simpa [Function.comp_assoc] using
    rademacherMaximalNorm_comp_le_of_injective (𝕜 := 𝕜) e.symm.injective (x ∘ e)

end NormedSpace

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The Rademacher second moment of `(a₀ x₀, …, aₙ xₙ)` is at most the `ℓ²` norm of the
coefficients times the Rademacher maximal norm of `x`. -/
theorem rademacherSecondMoment_smul_le_sqrt_mul_rademacherMaximalNorm (a : ι → 𝕜) (x : ι → E) :
    rademacherSecondMoment (fun i ↦ a i • x i) ≤
      √(∑ i, ‖a i‖ ^ 2) * rademacherMaximalNorm 𝕜 x := by
  have hsq : 0 ≤ ∑ i, ‖a i‖ ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg ‖a i‖
  rcases (Real.sqrt_nonneg (∑ i, ‖a i‖ ^ 2)).eq_or_lt with hs | hs
  · have ha : a = 0 := by
      ext i
      have hsum := (Real.sqrt_eq_zero hsq).1 hs.symm
      simpa using (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖a i‖).1 hsum i (mem_univ i)
    simp [ha, ← Pi.zero_def]
  set s := √(∑ i, ‖a i‖ ^ 2)
  have hs0 : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hs.ne'
  have hb : ∑ i, ‖(s : 𝕜)⁻¹ * a i‖ ^ 2 ≤ 1 := by
    have hs2 : s ^ 2 = ∑ i, ‖a i‖ ^ 2 := Real.sq_sqrt hsq
    simp_rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hs, mul_pow, ← mul_sum, inv_pow,
      ← hs2]
    exact (inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')).le
  have hax : (fun i ↦ a i • x i) = fun i ↦ (s : 𝕜) • (((s : 𝕜)⁻¹ * a i) • x i) := by
    ext i
    rw [smul_smul, mul_inv_cancel_left₀ hs0]
  rw [hax, rademacherSecondMoment_smul, RCLike.norm_ofReal, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (rademacherSecondMoment_smul_le_rademacherMaximalNorm x hb)
    hs.le

/-- **Repeating members does not increase the Rademacher maximal norm.** For every map
`e : κ → ι`, not necessarily injective, the family `x ∘ e` has Rademacher maximal norm at most
that of `x`. For instance, listing a member of a family twice does not increase `R`, although
two copies of a vector `y` have Rademacher second moment `√2 ‖y‖`. -/
theorem rademacherMaximalNorm_comp_le (e : κ → ι) (x : ι → E) :
    rademacherMaximalNorm 𝕜 (x ∘ e) ≤ rademacherMaximalNorm 𝕜 x := by
  refine rademacherMaximalNorm_le_iff.2 fun a ha ↦
    rademacherSecondMoment_le_of_sq_le (rademacherMaximalNorm_nonneg x) ?_
  set R := rademacherMaximalNorm 𝕜 x
  -- The members with a common index `i` contribute `ηᵢ xᵢ`, where `ηᵢ = ∑_(e k = i) εₖ aₖ`.
  -- Flipping all the signs with `e k = i` together flips `ηᵢ`, so the second moment is the
  -- average over `ε` of the second moments of `(ηᵢ xᵢ)ᵢ`. Each is at most `‖η‖₂ R`, and `‖η‖₂²`
  -- has average `‖a‖₂²`.
  let y : ι → κ → 𝕜 := fun i k ↦ if e k = i then a k else 0
  let η : (κ → ℤˣ) → ι → 𝕜 := fun ε i ↦ ∑ k, ε k • y i k
  have hsum (ε : κ → ℤˣ) : ∑ k, ε k • (a k • (x ∘ e) k) = ∑ i, η ε i • x i := by
    simp_rw [η, sum_smul, smul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [y, ite_smul]
  -- Flipping the signs of the members with a common index flips their coefficient.
  have hflip (δ : ι → ℤˣ) (ε : κ → ℤˣ) :
      ∑ i, η ((δ ∘ e) * ε) i • x i = ∑ i, δ i • (η ε i • x i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp_rw [η, sum_smul, smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hk : e k = i
    · rw [Pi.mul_apply, Function.comp_apply, hk, mul_smul, smul_assoc]
    · simp [y, hk]
  have havg : 𝔼 ε : κ → ℤˣ, ‖∑ i, η ε i • x i‖ ^ 2 =
      𝔼 ε : κ → ℤˣ, rademacherSecondMoment (fun i ↦ η ε i • x i) ^ 2 := by
    simp_rw [rademacherSecondMoment_sq]
    rw [expect_comm]
    refine (expect_const univ_nonempty _).symm.trans (expect_congr rfl fun δ _ ↦ ?_)
    rw [← Fintype.expect_equiv (Equiv.mulLeft (δ ∘ e)) _ _ fun _ ↦ rfl]
    simp only [Equiv.coe_mulLeft, hflip]
  -- The squared `ℓ²` norm of the coefficients has average `‖a‖₂²`.
  have hη : 𝔼 ε : κ → ℤˣ, ∑ i, ‖η ε i‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
    rw [expect_sum_comm]
    simp_rw [η, expect_norm_sum_units_smul_sq 𝕜]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [y, apply_ite (‖·‖ ^ 2)]
  calc 𝔼 ε : κ → ℤˣ, ‖∑ k, ε k • (a k • (x ∘ e) k)‖ ^ 2
      = 𝔼 ε : κ → ℤˣ, rademacherSecondMoment (fun i ↦ η ε i • x i) ^ 2 := by
        simp_rw [hsum, havg]
    _ ≤ 𝔼 ε : κ → ℤˣ, (∑ i, ‖η ε i‖ ^ 2) * R ^ 2 := by
        refine expect_le_expect fun ε _ ↦ ?_
        calc rademacherSecondMoment (fun i ↦ η ε i • x i) ^ 2
            ≤ (√(∑ i, ‖η ε i‖ ^ 2) * R) ^ 2 := pow_le_pow_left₀ (rademacherSecondMoment_nonneg _)
              (rademacherSecondMoment_smul_le_sqrt_mul_rademacherMaximalNorm _ x) 2
          _ = (∑ i, ‖η ε i‖ ^ 2) * R ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)]
    _ = (∑ k, ‖a k‖ ^ 2) * R ^ 2 := by rw [← expect_mul, hη]
    _ ≤ R ^ 2 := mul_le_of_le_one_left (sq_nonneg R) ha

end RCLike

section InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- In an inner product space the Rademacher maximal norm of a family is the maximum of the norms
of its members. -/
theorem rademacherMaximalNorm_eq_iSup_norm (x : ι → H) :
    rademacherMaximalNorm 𝕜 x = ⨆ i, ‖x i‖ := by
  refine le_antisymm (rademacherMaximalNorm_le_iff.2 fun a ha ↦ ?_)
    (iSup_norm_le_rademacherMaximalNorm x)
  set M := ⨆ i, ‖x i‖
  have hM : 0 ≤ M := Real.iSup_nonneg fun i ↦ norm_nonneg (x i)
  have hxM (i : ι) : ‖x i‖ ≤ M := le_ciSup (f := fun i ↦ ‖x i‖) (Finite.bddAbove_range _) i
  rw [rademacherSecondMoment_eq_norm_toLp_two 𝕜, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨hM, ?_⟩
  calc ∑ i, ‖a i • x i‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 * M ^ 2 := by
        gcongr with i
        rw [norm_smul, mul_pow]
        gcongr
        exact hxM i
    _ = (∑ i, ‖a i‖ ^ 2) * M ^ 2 := by rw [sum_mul]
    _ ≤ M ^ 2 := mul_le_of_le_one_left (sq_nonneg M) ha

end InnerProductSpace

end TauCeti
