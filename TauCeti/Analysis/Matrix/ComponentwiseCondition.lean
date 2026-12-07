/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Analysis.Matrix.SkeelCondition

/-!
# The componentwise condition number of a linear system

Let `A` be a real square matrix, `x` a vector and `E ≥ 0`, `f ≥ 0` tolerances. The
componentwise sensitivity of `x` at the level `ε` (`Matrix.componentwiseSensitivity`) is the
supremum, in `ℝ≥0∞`, of the relative change `‖Δx‖∞ / (ε ‖x‖∞)` over all perturbations of the
system `A x = b` with `(A + ΔA)(x + Δx) = b + Δb`, `|ΔA| ≤ ε E` and `|Δb| ≤ ε f` entrywise. The
componentwise condition number `cond_{E,f}(A, x)` (`Matrix.componentwiseCond`) is its limit
superior as `ε → 0⁺`.

For invertible `A` the sensitivity converges, and the condition number has the closed form
`cond_{E,f}(A, x) = ‖ |A⁻¹| E |x| + |A⁻¹| f ‖∞ / ‖x‖∞` (`Matrix.componentwiseCond_eq`). The upper
bound is the componentwise forward error bound `Matrix.norm_sub_le_of_componentwise`; the lower
bound is attained to first order by the perturbation `ΔA = -ε D₁ E D₂`, `Δb = ε D₁ f`, with the
sign matrices `D₁ = diag(sign (A⁻¹)ₖⱼ)` and `D₂ = diag(sign xⱼ)` at a row `k` where the closed
form is largest. Both bounds hold at every level `ε` with `ε ‖ |A⁻¹| E ‖∞ < 1`
(`Matrix.componentwiseSensitivity_le_ofReal`, `Matrix.ofReal_le_componentwiseSensitivity`).

For the tolerances `E = |A|` and `f = |b|` of a componentwise relative backward error, the
condition number lies between Skeel's condition number `cond(A, x)` and twice it
(`Matrix.skeelCond_le_componentwiseCond`, `Matrix.componentwiseCond_le_two_mul_skeelCond`).

Without invertibility the closed form fails: at `A = diag(1, 0)` and `x = (1, 0)` every
`Δx = (0, t)` is admissible, so the condition number is `⊤`.

## Main declarations

* `Matrix.componentwiseSensitivity`, `Matrix.componentwiseCond`: the sensitivity at a level `ε`
  and the componentwise condition number.
* `Matrix.tendsto_componentwiseSensitivity`, `Matrix.componentwiseCond_eq`: the closed form of the
  componentwise condition number of an invertible matrix.
* `Matrix.skeelCond_le_componentwiseCond`, `Matrix.componentwiseCond_le_two_mul_skeelCond`:
  `cond(A, x) ≤ cond_{|A|,|b|}(A, x) ≤ 2 cond(A, x)`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Theorem 7.4 and
  its proof, (7.9)–(7.10), p. 135, and p. 136.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal Matrix.Norms.Operator

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The **componentwise sensitivity** of the solution `x` of `A x = b` at the level `ε`, for the
tolerances `E` and `f`: the supremum, in `ℝ≥0∞`, of `‖Δx‖∞ / (ε ‖x‖∞)` over all perturbations
with `(A + ΔA)(x + Δx) = A x + Δb`, `|ΔA| ≤ ε E` and `|Δb| ≤ ε f` entrywise. It is `0` at
`x = 0`. -/
def componentwiseSensitivity (A : Matrix n n ℝ) (x : n → ℝ) (E : Matrix n n ℝ) (f : n → ℝ)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (ΔA : Matrix n n ℝ) (Δb : n → ℝ) (Δx : n → ℝ)
    (_ : (A + ΔA) *ᵥ (x + Δx) = A *ᵥ x + Δb) (_ : ∀ i j, |ΔA i j| ≤ ε * E i j)
    (_ : ∀ i, |Δb i| ≤ ε * f i), ENNReal.ofReal (‖Δx‖ / (ε * ‖x‖))

/-- The **componentwise condition number** `cond_{E,f}(A, x)`: the limit superior of the
componentwise sensitivity `Matrix.componentwiseSensitivity A x E f ε` as `ε → 0⁺`. -/
def componentwiseCond (A : Matrix n n ℝ) (x : n → ℝ) (E : Matrix n n ℝ) (f : n → ℝ) : ℝ≥0∞ :=
  limsup (componentwiseSensitivity A x E f) (𝓝[>] 0)

theorem componentwiseSensitivity_def (A : Matrix n n ℝ) (x : n → ℝ) (E : Matrix n n ℝ)
    (f : n → ℝ) (ε : ℝ) :
    componentwiseSensitivity A x E f ε =
      ⨆ (ΔA : Matrix n n ℝ) (Δb : n → ℝ) (Δx : n → ℝ)
        (_ : (A + ΔA) *ᵥ (x + Δx) = A *ᵥ x + Δb) (_ : ∀ i j, |ΔA i j| ≤ ε * E i j)
        (_ : ∀ i, |Δb i| ≤ ε * f i), ENNReal.ofReal (‖Δx‖ / (ε * ‖x‖)) := (rfl)

theorem componentwiseCond_def (A : Matrix n n ℝ) (x : n → ℝ) (E : Matrix n n ℝ) (f : n → ℝ) :
    componentwiseCond A x E f = limsup (componentwiseSensitivity A x E f) (𝓝[>] 0) := (rfl)

/-- Every admissible perturbation bounds the componentwise sensitivity from below. -/
theorem le_componentwiseSensitivity {A ΔA E : Matrix n n ℝ} {x Δb Δx f : n → ℝ} {ε : ℝ}
    (h : (A + ΔA) *ᵥ (x + Δx) = A *ᵥ x + Δb) (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j)
    (hΔb : ∀ i, |Δb i| ≤ ε * f i) :
    ENNReal.ofReal (‖Δx‖ / (ε * ‖x‖)) ≤ componentwiseSensitivity A x E f ε :=
  le_iSup_of_le ΔA <| le_iSup_of_le Δb <| le_iSup_of_le Δx <| le_iSup_of_le h <|
    le_iSup_of_le hΔA <| le_iSup_of_le hΔb le_rfl

/-- The componentwise sensitivity is at most `c` exactly when every admissible perturbation
changes `x` by a relative amount at most `c`. -/
theorem componentwiseSensitivity_le_iff {A E : Matrix n n ℝ} {x f : n → ℝ} {ε : ℝ}
    {c : ℝ≥0∞} :
    componentwiseSensitivity A x E f ε ≤ c ↔
      ∀ (ΔA : Matrix n n ℝ) (Δb Δx : n → ℝ), (A + ΔA) *ᵥ (x + Δx) = A *ᵥ x + Δb →
        (∀ i j, |ΔA i j| ≤ ε * E i j) → (∀ i, |Δb i| ≤ ε * f i) →
          ENNReal.ofReal (‖Δx‖ / (ε * ‖x‖)) ≤ c := by
  simp only [componentwiseSensitivity, iSup_le_iff]

/-- If `0 ≤ ε` and `|ΔA| ≤ ε E` entrywise, then `‖B ΔA z‖∞ ≤ ε ‖ |B| E ‖∞ ‖z‖∞`. -/
private theorem norm_mulVec_mulVec_le {B ΔA E : Matrix n n ℝ} {z : n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j) :
    ‖B *ᵥ (ΔA *ᵥ z)‖ ≤ ε * ‖B.map abs * E‖ * ‖z‖ := by
  have hle : |B *ᵥ (ΔA *ᵥ z)| ≤ ε • ((B.map abs * E) *ᵥ |z|) := fun i ↦ by
    calc |(B *ᵥ (ΔA *ᵥ z)) i| ≤ (B.map abs *ᵥ |ΔA *ᵥ z|) i := abs_mulVec_le _ _ i
      _ ≤ (B.map abs *ᵥ ((ε • E) *ᵥ |z|)) i := by
          refine dotProduct_le_dotProduct_of_nonneg_left (fun l ↦ ?_) fun l ↦ abs_nonneg _
          exact (abs_mulVec_le ΔA z l).trans <|
            dotProduct_le_dotProduct_of_nonneg_right (fun j ↦ by simpa using hΔA l j)
              (abs_nonneg z)
      _ = (ε • ((B.map abs * E) *ᵥ |z|)) i := by
          rw [smul_mulVec, mulVec_smul, ← mulVec_mulVec]
  calc ‖B *ᵥ (ΔA *ᵥ z)‖ ≤ ‖ε • ((B.map abs * E) *ᵥ |z|)‖ :=
        norm_le_norm_of_abs_le_abs (hle.trans (le_abs_self _))
    _ ≤ ε * (‖B.map abs * E‖ * ‖|z|‖) := by
        rw [norm_smul, Real.norm_of_nonneg hε]
        gcongr
        exact linfty_opNorm_mulVec _ _
    _ = ε * ‖B.map abs * E‖ * ‖z‖ := by rw [norm_abs_eq_norm, mul_assoc]

variable [DecidableEq n]

/-- **Upper bound for the componentwise sensitivity.** For invertible `A` and
`ε ‖ |A⁻¹| E ‖∞ < 1`, the sensitivity at the level `ε` is at most
`‖ |A⁻¹| E |x| + |A⁻¹| f ‖∞ / ((1 - ε ‖ |A⁻¹| E ‖∞) ‖x‖∞)`. -/
theorem componentwiseSensitivity_le_ofReal {A E : Matrix n n ℝ} {x f : n → ℝ} {ε : ℝ}
    (hA : IsUnit A) (hε : ε * ‖A⁻¹.map abs * E‖ < 1) :
    componentwiseSensitivity A x E f ε ≤
      ENNReal.ofReal (‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖ /
        ((1 - ε * ‖A⁻¹.map abs * E‖) * ‖x‖)) := by
  refine componentwiseSensitivity_le_iff.2 fun ΔA Δb Δx h hΔA hΔb ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  -- At a nonpositive level or at `x = 0` the relative change is `≤ 0`.
  rcases le_or_gt ε 0 with hε₀ | hε₀
  · exact (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg hε₀ (norm_nonneg _))).trans (by positivity)
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  have hbound := norm_sub_le_of_componentwise (y := x + Δx) hA hε₀.le rfl h hΔA hΔb hε
  rw [sub_add_cancel_left, norm_neg] at hbound
  have hpos : 0 < 1 - ε * ‖A⁻¹.map abs * E‖ := by linarith
  rw [div_le_div_iff₀ (mul_pos hε₀ hx) (mul_pos hpos hx)]
  calc ‖Δx‖ * ((1 - ε * ‖A⁻¹.map abs * E‖) * ‖x‖)
      ≤ ε / (1 - ε * ‖A⁻¹.map abs * E‖) * ‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖ *
          ((1 - ε * ‖A⁻¹.map abs * E‖) * ‖x‖) := by gcongr
    _ = ‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖ * (ε * ‖x‖) := by
        field_simp

/-- For `ΔA = -ε D₁ E D₂` and `Δb = ε D₁ f` with the sign matrices `D₁ = diag(sign (A⁻¹)ₖᵢ)` and
`D₂ = diag(sign xⱼ)`, the `k`-th entry of `A⁻¹ (Δb - ΔA x)` is `ε (|A⁻¹| E |x| + |A⁻¹| f)ₖ`. -/
private theorem inv_mulVec_signPerturbation_apply (A E : Matrix n n ℝ) (x f : n → ℝ) (ε : ℝ)
    (k : n) :
    (A⁻¹ *ᵥ ((fun i ↦ ε * SignType.sign (A⁻¹ k i) * f i) -
        (of fun i j ↦ -(ε * SignType.sign (A⁻¹ k i) * E i j * SignType.sign (x j))) *ᵥ x)) k =
      ε * ((A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f) k := by
  rw [Pi.add_apply, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, map_apply, Pi.sub_apply, of_apply, Pi.abs_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx : ∑ j, -(ε * SignType.sign (A⁻¹ k i) * E i j * SignType.sign (x j)) * x j =
      -(ε * SignType.sign (A⁻¹ k i) * ∑ j, E i j * |x j|) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sign_mul_self (x j)]
    ring
  rw [hx, ← self_mul_sign (A⁻¹ k i)]
  ring

/-- A perturbation with `|ΔA| ≤ ε E`, `0 ≤ ε` and `ε ‖ |A⁻¹| E ‖∞ < 1` keeps `A` invertible. -/
private theorem isUnit_add_of_abs_le {A ΔA E : Matrix n n ℝ} {ε : ℝ} (hA : IsUnit A)
    (hε₀ : 0 ≤ ε) (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j) (hε : ε * ‖A⁻¹.map abs * E‖ < 1) :
    IsUnit (A + ΔA) := by
  -- A vector `d` in the kernel satisfies `d = -A⁻¹ ΔA d`, so `‖d‖ ≤ ε ‖ |A⁻¹| E ‖ ‖d‖`.
  refine mulVec_injective_iff_isUnit.mp fun z w hzw ↦ ?_
  rw [← sub_eq_zero]
  have hd : z - w = -(A⁻¹ *ᵥ (ΔA *ᵥ (z - w))) := by
    have : A *ᵥ (z - w) = -(ΔA *ᵥ (z - w)) := by
      rw [add_mulVec, add_mulVec] at hzw
      rw [mulVec_sub, mulVec_sub]
      linear_combination hzw
    rw [← mulVec_neg, ← this, mulVec_mulVec, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA),
      one_mulVec]
  have hle := norm_mulVec_mulVec_le (B := A⁻¹) (z := z - w) hε₀ hΔA
  rw [← norm_neg, ← hd] at hle
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (z - w)]) (norm_nonneg _))

/-- For an admissible perturbation, the first-order change `A⁻¹ (Δb - ΔA x)` is at most
`(1 + ε ‖ |A⁻¹| E ‖∞) ‖Δx‖∞`, since it equals `Δx + A⁻¹ ΔA Δx`. -/
private theorem norm_inv_mulVec_sub_le {A ΔA E : Matrix n n ℝ} {x Δb Δx : n → ℝ} {ε : ℝ}
    (hA : IsUnit A) (hε₀ : 0 ≤ ε) (h : (A + ΔA) *ᵥ (x + Δx) = A *ᵥ x + Δb)
    (hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j) :
    ‖A⁻¹ *ᵥ (Δb - ΔA *ᵥ x)‖ ≤ (1 + ε * ‖A⁻¹.map abs * E‖) * ‖Δx‖ := by
  have hΔx : A⁻¹ *ᵥ (Δb - ΔA *ᵥ x) = Δx + A⁻¹ *ᵥ (ΔA *ᵥ Δx) := by
    have : Δb - ΔA *ᵥ x = A *ᵥ Δx + ΔA *ᵥ Δx := by
      rw [add_mulVec, mulVec_add, mulVec_add] at h
      linear_combination -h
    rw [this, mulVec_add, mulVec_mulVec, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA),
      one_mulVec]
  rw [hΔx, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_mulVec_mulVec_le hε₀ hΔA) _)

/-- **Lower bound for the componentwise sensitivity.** For invertible `A`, nonnegative
tolerances and `0 < ε` with `ε ‖ |A⁻¹| E ‖∞ < 1`, the sensitivity at the level `ε` is at least
`‖ |A⁻¹| E |x| + |A⁻¹| f ‖∞ / ((1 + ε ‖ |A⁻¹| E ‖∞) ‖x‖∞)`: the perturbation
`ΔA = -ε D₁ E D₂`, `Δb = ε D₁ f` with the sign matrices `D₁ = diag(sign (A⁻¹)ₖᵢ)` and
`D₂ = diag(sign xⱼ)`, at a row `k` where `|A⁻¹| E |x| + |A⁻¹| f` is largest, changes `x` by at
least this relative amount. -/
theorem ofReal_le_componentwiseSensitivity {A E : Matrix n n ℝ} {x f : n → ℝ} {ε : ℝ}
    (hA : IsUnit A) (hE : ∀ i j, 0 ≤ E i j) (hf : ∀ i, 0 ≤ f i) (hε₀ : 0 < ε)
    (hε : ε * ‖A⁻¹.map abs * E‖ < 1) :
    ENNReal.ofReal (‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖ /
        ((1 + ε * ‖A⁻¹.map abs * E‖) * ‖x‖)) ≤ componentwiseSensitivity A x E f ε := by
  set v := (A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim x 0] at hx
  -- A row `k` where the nonnegative vector `v` is largest, so that `‖v‖ ≤ v k`.
  obtain ⟨k, hk⟩ := Finite.exists_max fun i ↦ v i
  have hvnn (i : n) : 0 ≤ v i := add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun l _ ↦
      mul_nonneg (abs_nonneg _) (hE l j)) (abs_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hf j))
  have hv : ‖v‖ ≤ v k := (pi_norm_le_iff_of_nonneg (hvnn k)).2 fun i ↦ by
    rw [Real.norm_of_nonneg (hvnn i)]
    exact hk i
  -- The sign perturbation is admissible.
  set ΔA : Matrix n n ℝ :=
    of fun i j ↦ -(ε * SignType.sign (A⁻¹ k i) * E i j * SignType.sign (x j))
  set Δb : n → ℝ := fun i ↦ ε * SignType.sign (A⁻¹ k i) * f i
  have habs (a : ℝ) : |(SignType.sign a : ℝ)| ≤ 1 := by
    rcases lt_trichotomy a 0 with h | h | h <;> simp [h]
  have hΔA : ∀ i j, |ΔA i j| ≤ ε * E i j := fun i j ↦ by
    simp only [ΔA, of_apply, abs_neg, abs_mul, abs_of_pos hε₀, abs_of_nonneg (hE i j)]
    have := habs (A⁻¹ k i)
    have := habs (x j)
    have := hE i j
    calc _ ≤ ε * 1 * E i j * 1 := by gcongr
      _ = ε * E i j := by ring
  have hΔb : ∀ i, |Δb i| ≤ ε * f i := fun i ↦ by
    simp only [Δb, abs_mul, abs_of_pos hε₀, abs_of_nonneg (hf i)]
    have := habs (A⁻¹ k i)
    have := hf i
    calc _ ≤ ε * 1 * f i := by gcongr
      _ = ε * f i := by ring
  -- The perturbed system has a solution `y`, and `ε ‖v‖ ≤ (1 + ε ‖ |A⁻¹| E ‖) ‖y - x‖`.
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.mpr
    (isUnit_add_of_abs_le hA hε₀.le hΔA hε) (A *ᵥ x + Δb)
  have hsol : (A + ΔA) *ᵥ (x + (y - x)) = A *ᵥ x + Δb := by rw [add_sub_cancel, hy]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_componentwiseSensitivity hsol hΔA hΔb)
  have hlow : ε * ‖v‖ ≤ (1 + ε * ‖A⁻¹.map abs * E‖) * ‖y - x‖ :=
    calc ε * ‖v‖ ≤ ε * v k := by gcongr
      _ = (A⁻¹ *ᵥ (Δb - ΔA *ᵥ x)) k := (inv_mulVec_signPerturbation_apply A E x f ε k).symm
      _ ≤ ‖A⁻¹ *ᵥ (Δb - ΔA *ᵥ x)‖ := (le_abs_self _).trans (norm_le_pi_norm (A⁻¹ *ᵥ _) k)
      _ ≤ _ := norm_inv_mulVec_sub_le hA hε₀.le hsol hΔA
  rw [div_le_div_iff₀ (by positivity) (mul_pos hε₀ hx)]
  linarith [mul_le_mul_of_nonneg_right hlow hx.le]

/-- **The componentwise condition number** (Higham, (7.10)). For invertible `A` and nonnegative
tolerances `E`, `f`, the componentwise sensitivity converges as `ε → 0⁺` to
`‖ |A⁻¹| E |x| + |A⁻¹| f ‖∞ / ‖x‖∞`. -/
theorem tendsto_componentwiseSensitivity {A E : Matrix n n ℝ} {x f : n → ℝ} (hA : IsUnit A)
    (hE : ∀ i j, 0 ≤ E i j) (hf : ∀ i, 0 ≤ f i) :
    Tendsto (componentwiseSensitivity A x E f) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖ / ‖x‖))) := by
  set m := ‖A⁻¹.map abs * E‖
  set c := ‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖
  -- Both bounds are continuous in `ε` and equal to the closed form at `ε = 0`.
  have hlim (σ : ℝ) : Tendsto (fun ε ↦ ENNReal.ofReal (c / ((1 + σ * ε * m) * ‖x‖))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (c / ‖x‖))) := by
    refine ENNReal.tendsto_ofReal ?_
    rcases (norm_nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    have : ContinuousAt (fun ε : ℝ ↦ c / ((1 + σ * ε * m) * ‖x‖)) 0 :=
      continuousAt_const.div (by fun_prop) (by simp [hx.ne'])
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε * m < 1 := by
    have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * m < 1 := nhdsWithin_le_nhds <|
      (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
    exact h₁.and h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim 1) (hlim (-1)) ?_ ?_
  · filter_upwards [hev] with ε ⟨hε₀, hε⟩
    simpa using ofReal_le_componentwiseSensitivity hA hE hf hε₀ hε
  · filter_upwards [hev] with ε ⟨_, hε⟩
    simpa [sub_eq_add_neg] using componentwiseSensitivity_le_ofReal (f := f) (x := x) hA hε

/-- **The componentwise condition number** (Higham, (7.10)). For invertible `A` and nonnegative
tolerances `E`, `f`, `cond_{E,f}(A, x) = ‖ |A⁻¹| E |x| + |A⁻¹| f ‖∞ / ‖x‖∞`. -/
theorem componentwiseCond_eq {A E : Matrix n n ℝ} {x f : n → ℝ} (hA : IsUnit A)
    (hE : ∀ i j, 0 ≤ E i j) (hf : ∀ i, 0 ≤ f i) :
    componentwiseCond A x E f =
      ENNReal.ofReal (‖(A⁻¹.map abs * E) *ᵥ |x| + A⁻¹.map abs *ᵥ f‖ / ‖x‖) :=
  (tendsto_componentwiseSensitivity hA hE hf).limsup_eq

/-- **Skeel's condition number bounds the componentwise one from below**:
`cond(A, x) ≤ cond_{|A|,|b|}(A, x)` for `b = A x`. At a singular `A` the left side is `0`. -/
theorem skeelCond_le_componentwiseCond (A : Matrix n n ℝ) (x : n → ℝ) :
    ENNReal.ofReal (skeelCond A x) ≤ componentwiseCond A x (A.map abs) |A *ᵥ x| := by
  by_cases hA : IsUnit A
  · rw [componentwiseCond_eq (E := A.map abs) (f := |A *ᵥ x|) hA (fun i j ↦ abs_nonneg _)
      (fun i ↦ abs_nonneg _), skeelCond_def]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
    refine norm_le_norm_of_abs_le_abs fun i ↦ ?_
    have h₁ : 0 ≤ ((A⁻¹.map abs * A.map abs) *ᵥ |x|) i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun l _ ↦
        mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have h₂ : 0 ≤ (A⁻¹.map abs *ᵥ |A *ᵥ x|) i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    simp only [Pi.abs_apply, Pi.add_apply, abs_of_nonneg h₁, abs_of_nonneg (add_nonneg h₁ h₂)]
    linarith
  · simp [skeelCond_of_not_isUnit hA]

/-- **The componentwise condition number is at most twice Skeel's**:
`cond_{|A|,|b|}(A, x) ≤ 2 cond(A, x)` for invertible `A` and `b = A x`, since
`|A⁻¹| |b| ≤ |A⁻¹| |A| |x|`. -/
theorem componentwiseCond_le_two_mul_skeelCond {A : Matrix n n ℝ} (hA : IsUnit A)
    (x : n → ℝ) :
    componentwiseCond A x (A.map abs) |A *ᵥ x| ≤ 2 * ENNReal.ofReal (skeelCond A x) := by
  rw [componentwiseCond_eq (E := A.map abs) (f := |A *ᵥ x|) hA (fun i j ↦ abs_nonneg _)
      (fun i ↦ abs_nonneg _), skeelCond_def,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
  set w := (A⁻¹.map abs * A.map abs) *ᵥ |x| with hw_def
  have hw : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  calc ‖w + A⁻¹.map abs *ᵥ |A *ᵥ x|‖ ≤ ‖(2 : ℝ) • w‖ := by
        refine norm_le_norm_of_abs_le_abs fun i ↦ ?_
        have h₂ : 0 ≤ (A⁻¹.map abs *ᵥ |A *ᵥ x|) i :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
        -- `|A⁻¹| |A x| ≤ |A⁻¹| |A| |x|` entrywise.
        have h₃ : (A⁻¹.map abs *ᵥ |A *ᵥ x|) i ≤ w i := by
          rw [hw_def, ← mulVec_mulVec]
          exact dotProduct_le_dotProduct_of_nonneg_left (abs_mulVec_le A x)
            fun j ↦ abs_nonneg _
        simp only [Pi.abs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          abs_of_nonneg (add_nonneg (hw i) h₂), abs_of_nonneg (mul_nonneg zero_le_two (hw i))]
        linarith
    _ = 2 * ‖w‖ := by rw [norm_smul, Real.norm_two]

end Matrix
