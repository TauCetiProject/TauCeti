/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Defect
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RoundProjection
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.InvSqrt
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.ProjectionCorner

/-!
# The norm unitalization of a completely positive contraction

This file is the norm unitalization of a completely positive contraction
`φ : A → M_k` on a unital C⋆-algebra whose unit is almost sent to a projection,
`δ = ‖φ(1) - φ(1)²‖ < 1/4`. The rounding `Q = χ_{[1/2, ∞)}(φ(1))` (`TauCeti.roundProjection`)
is a projection with `‖(1 - Q)φ(1)‖ ≤ 2δ` (`TauCeti.norm_one_sub_roundProjection_mul_le`).

The Kadison–Schwarz inequality `φ(b)φ(b)⋆ ≤ φ(bb⋆) ≤ ‖b‖²φ(1)` gives
`‖(1 - Q)φ(b)‖² ≤ ‖b‖²‖(1 - Q)φ(1)(1 - Q)‖ ≤ 2δ‖b‖²`. So the compression `QφQ` keeps the norm
multiplicativity defects of `φ` up to `2δ‖a‖‖b‖`: closeness of `QφQ` to `φ` alone does not give
this, because compressing creates the cross term `Qφ(a)(1 - Q)·(1 - Q)φ(b)Q`.

Renormalizing the compression gives a completely positive map that is unital onto the corner
`Q M_k Q`. With `k = Qφ(1)Q + (1 - Q)`, which is within `2δ` of `1`, and `g = k^{-1/2}`
(`IsSelfAdjoint.exists_isSelfAdjoint_mul_mul_eq_one`, by the continuous functional calculus for
`t ↦ t^{-1/2}`, which moves points of `[3/4, 5/4]` by at most their distance to `1`), the map
`ψ(a) = gQφ(a)Qg` satisfies `ψ(1) = Q`, is within `5δ‖a‖` of `QφQ`, and keeps the norm defects of
`φ` up to `17δ‖a‖‖b‖` when `δ ≤ 1/8` (`CompletelyPositiveMap.exists_renormalized_compress`).
Since `‖φ(1) - Q‖ ≤ 2δ`, `Q` is nonzero as soon as `‖φ(1)‖ > 2δ`
(`TauCeti.roundProjection_ne_zero`).

Identifying the corner `Q M_k Q` with `M_r`, `r = rank Q`, the trace of `ψ` is recovered as soon
as `tr_k φ(1)` is close to `1`: then `tr_k Q` is close to `1`, so `1 - Q` is small in the normalized
2-norm, `tr_k(Qφ(a)Q)` is close to `tr_k φ(a)`, and `tr_k` restricts to `(tr_k Q) tr_r` on the
corner (`CStarMatrix.normalizedTrace_map_eq_mul`).

## Main declarations

* `CompletelyPositiveMap.norm_mul_map_sq_le`, `CompletelyPositiveMap.norm_map_mul_sq_le`:
  `‖Tφ(b)‖² ≤ ‖b‖²‖Tφ(1)T⋆‖` and `‖φ(b)T‖² ≤ ‖b‖²‖T⋆φ(1)T‖` for every `T`.
* `CompletelyPositiveMap.norm_compress_map_mul_sub_le`,
  `CompletelyPositiveMap.norm_roundProjection_compress_map_mul_sub_le`: the defect estimate for
  `QφQ`.
* `CompletelyPositiveMap.norm_compress_map_le`: `‖Qφ(a)Q‖ ≤ ‖a‖` for a contraction `Q`.
* `CompletelyPositiveMap.norm_map_mul_sub_le_of_norm_sub_compress_le`: a contraction close to
  `QφQ` keeps the norm defects of `φ`.
* `CompletelyPositiveMap.exists_renormalized_compress`: the norm unitalization, with `ψ(1) = Q`, the
  `5δ` closeness and the `17δ` product estimate.
* `CompletelyPositiveMap.exists_unital_compress`: the corresponding unital map to
  `M_{rank Q}(ℂ)` with the same estimates.
* `CompletelyPositiveMap.exists_unital_normalizedTrace_sub_le`: if moreover
  `|tr_k φ(1) - 1| ≤ η`, the unital map `ψ` into `M_r` recovers the normalized trace of `φ`,
  `|tr_r ψ(a) - tr_k φ(a)| ≤ (η + 7δ + (η + 2δ)^{1/2})‖a‖`.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*, Mem. Amer.
  Math. Soc. 184 (2006), no. 865; arXiv:math/0304009v2, Lemma 2.7. This file is the
  operator-norm version of its unitalization.
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap

open CStarMatrix TauCeti

variable {n : Type*} [Fintype n]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →CP CStarMatrix n n ℂ} (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
include hφ

/-- **Cutting a completely positive contraction.** For a completely positive contraction
`φ : A → M_k` on a unital C⋆-algebra and any `T ∈ M_k`, `‖Tφ(b)‖² ≤ ‖b‖²‖Tφ(1)T⋆‖`, from
`φ(b)φ(b)⋆ ≤ φ(bb⋆) ≤ ‖b‖²φ(1)`. -/
theorem norm_mul_map_sq_le (T : CStarMatrix n n ℂ) (b : A) :
    ‖T * φ b‖ ^ 2 ≤ ‖b‖ ^ 2 * ‖T * φ 1 * star T‖ := by
  have hks : φ b * star (φ b) ≤ φ (b * star b) := by
    simpa [φ.map_star] using star_map_mul_map_le_of_norm_map_le hφ (star b)
  have hb : φ (b * star b) ≤ ((‖b‖ ^ 2 : ℝ) : ℂ) • φ 1 := by
    have h := OrderHomClass.mono φ (CStarAlgebra.mul_star_le_algebraMap_norm_sq b)
    rwa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul] at h
  have hle : T * (φ b * star (φ b)) * star T ≤ ((‖b‖ ^ 2 : ℝ) : ℂ) • (T * φ 1 * star T) := by
    rw [← smul_mul_assoc, ← mul_smul_comm]
    exact star_right_conjugate_le_conjugate (hks.trans hb) T
  have h0 : 0 ≤ T * (φ b * star (φ b)) * star T :=
    star_right_conjugate_nonneg (mul_star_self_nonneg _) T
  calc ‖T * φ b‖ ^ 2 = ‖T * (φ b * star (φ b)) * star T‖ := by
        rw [sq, ← CStarRing.norm_self_mul_star, star_mul, mul_assoc, mul_assoc, mul_assoc]
    _ ≤ ‖((‖b‖ ^ 2 : ℝ) : ℂ) • (T * φ 1 * star T)‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0
    _ = ‖b‖ ^ 2 * ‖T * φ 1 * star T‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The mirror of `CompletelyPositiveMap.norm_mul_map_sq_le`: for a completely positive
contraction `φ : A → M_k` on a unital C⋆-algebra and any `T ∈ M_k`,
`‖φ(b)T‖² ≤ ‖b‖²‖T⋆φ(1)T‖`. -/
theorem norm_map_mul_sq_le (T : CStarMatrix n n ℂ) (b : A) :
    ‖φ b * T‖ ^ 2 ≤ ‖b‖ ^ 2 * ‖star T * φ 1 * T‖ := by
  have h := norm_mul_map_sq_le hφ (star T) (star b)
  rwa [φ.map_star, ← norm_star, star_mul, star_star, star_star, norm_star] at h

/-- Compressing a completely positive contraction `φ : A → M_k` by a contraction `Q` gives a
contraction: `‖Qφ(a)Q‖ ≤ ‖a‖`. -/
theorem norm_compress_map_le {Q : CStarMatrix n n ℂ} (hQ : ‖Q‖ ≤ 1) (a : A) :
    ‖Q * φ a * Q‖ ≤ ‖a‖ :=
  (norm_mul_mul_le_of_norm_le_one hQ hQ _).trans (hφ a)

/-- **Compressing a completely positive contraction by a projection.** Let `φ : A → M_k` be a
completely positive contraction on a unital C⋆-algebra and `Q` a projection with
`‖(1 - Q)φ(1)(1 - Q)‖ ≤ ε`. Then the compression `QφQ` keeps the norm defects of `φ` up to
`ε‖a‖‖b‖`: the cross term `Qφ(a)(1 - Q)·(1 - Q)φ(b)Q` of
`Qφ(ab)Q - Qφ(a)Q·Qφ(b)Q = Q(φ(ab) - φ(a)φ(b))Q + Qφ(a)(1 - Q)·(1 - Q)φ(b)Q` has norm at most
`ε‖a‖‖b‖` by `CompletelyPositiveMap.norm_mul_map_sq_le` and its mirror. -/
theorem norm_compress_map_mul_sub_le [DecidableEq n] {Q : CStarMatrix n n ℂ}
    (hQ : IsStarProjection Q) {ε : ℝ}
    (hε : ‖(1 - Q) * φ 1 * (1 - Q)‖ ≤ ε) (a b : A) :
    ‖Q * φ (a * b) * Q - Q * φ a * Q * (Q * φ b * Q)‖ ≤
      ‖φ (a * b) - φ a * φ b‖ + ε * ‖a‖ * ‖b‖ := by
  have hP : IsSelfAdjoint (1 - Q) := hQ.one_sub.isSelfAdjoint
  have hQn : ‖Q‖ ≤ 1 := hQ.norm_le
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hb := norm_mul_map_sq_le hφ (1 - Q) b
  have ha := norm_map_mul_sq_le hφ (1 - Q) a
  rw [hP.star_eq] at hb ha
  replace hb := hb.trans (mul_le_mul_of_nonneg_left hε (by positivity))
  replace ha := ha.trans (mul_le_mul_of_nonneg_left hε (by positivity))
  have hab : ‖φ a * (1 - Q)‖ * ‖(1 - Q) * φ b‖ ≤ ε * ‖a‖ * ‖b‖ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (‖φ a * (1 - Q)‖ * ‖(1 - Q) * φ b‖) ^ 2 =
          ‖φ a * (1 - Q)‖ ^ 2 * ‖(1 - Q) * φ b‖ ^ 2 := mul_pow _ _ _
      _ ≤ (‖a‖ ^ 2 * ε) * (‖b‖ ^ 2 * ε) := mul_le_mul ha hb (by positivity) (by positivity)
      _ = (ε * ‖a‖ * ‖b‖) ^ 2 := by ring
  rw [hQ.isIdempotentElem.compress_sub_compress_mul_compress]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul_mul_le_of_norm_le_one hQn hQn _) ?_)
  calc ‖Q * φ a * (1 - Q) * ((1 - Q) * φ b * Q)‖
      ≤ ‖Q * φ a * (1 - Q)‖ * ‖(1 - Q) * φ b * Q‖ := norm_mul_le _ _
    _ ≤ ‖φ a * (1 - Q)‖ * ‖(1 - Q) * φ b‖ := by
        rw [mul_assoc Q]
        gcongr
        · exact norm_mul_le_of_norm_le_one_left hQn _
        · exact norm_mul_le_of_norm_le_one_right hQn _
    _ ≤ ε * ‖a‖ * ‖b‖ := hab

/-- **Rounding `φ(1)` to a projection.** For a completely positive contraction `φ : A → M_k` on a
unital C⋆-algebra with `δ = ‖φ(1) - φ(1)²‖ < 1/4`, the rounding `Q = χ_{[1/2, ∞)}(φ(1))` is a
projection with `‖φ(1) - Q‖ ≤ 2δ` (`TauCeti.norm_sub_roundProjection_le`), and the compression
`QφQ` satisfies
`‖Qφ(ab)Q - Qφ(a)Q·Qφ(b)Q‖ ≤ ‖φ(ab) - φ(a)φ(b)‖ + 2δ‖a‖‖b‖`. -/
theorem norm_roundProjection_compress_map_mul_sub_le [DecidableEq n]
    (hδ : ‖φ 1 - φ 1 ^ 2‖ < 1 / 4) (a b : A) :
    ‖roundProjection (φ 1) * φ (a * b) * roundProjection (φ 1) -
        roundProjection (φ 1) * φ a * roundProjection (φ 1) *
          (roundProjection (φ 1) * φ b * roundProjection (φ 1))‖ ≤
      ‖φ (a * b) - φ a * φ b‖ + 2 * ‖φ 1 - φ 1 ^ 2‖ * ‖a‖ * ‖b‖ := by
  have h1 : IsSelfAdjoint (φ 1) := IsSelfAdjoint.of_nonneg (map_nonneg φ zero_le_one)
  have hQ := isStarProjection_roundProjection (φ 1)
  exact norm_compress_map_mul_sub_le hφ hQ
    (norm_one_sub_roundProjection_mul_mul_one_sub_le h1 le_rfl hδ) a b

/-- **A contraction close to the compression keeps the norm defects.** If `Q` is a projection
with `‖(1 - Q)φ(1)(1 - Q)‖ ≤ ε` and `ψ : A → M_k` is a contraction with `‖ψ(a) - Qφ(a)Q‖ ≤ c‖a‖`
for all `a`, then `‖ψ(ab) - ψ(a)ψ(b)‖ ≤ ‖φ(ab) - φ(a)φ(b)‖ + (ε + 3c)‖a‖‖b‖`. -/
theorem norm_map_mul_sub_le_of_norm_sub_compress_le [DecidableEq n] {Q : CStarMatrix n n ℂ}
    (hQ : IsStarProjection Q) {ε c : ℝ} (hε : ‖(1 - Q) * φ 1 * (1 - Q)‖ ≤ ε) (hc : 0 ≤ c)
    (ψ : A → CStarMatrix n n ℂ) (hψn : ∀ a, ‖ψ a‖ ≤ ‖a‖)
    (hclose : ∀ a, ‖ψ a - Q * φ a * Q‖ ≤ c * ‖a‖) (a b : A) :
    ‖ψ (a * b) - ψ a * ψ b‖ ≤ ‖φ (a * b) - φ a * φ b‖ + (ε + 3 * c) * ‖a‖ * ‖b‖ := by
  have hcomp := norm_compress_map_mul_sub_le hφ hQ hε a b
  have hXb := norm_compress_map_le hφ hQ.norm_le b
  have he : ψ (a * b) - ψ a * ψ b = (ψ (a * b) - Q * φ (a * b) * Q) +
      (Q * φ (a * b) * Q - Q * φ a * Q * (Q * φ b * Q)) +
      ((Q * φ a * Q - ψ a) * (Q * φ b * Q) + ψ a * (Q * φ b * Q - ψ b)) := by
    noncomm_ring
  have h2 := hclose a
  have h3 := hclose b
  rw [← norm_neg, neg_sub] at h2 h3
  rw [he]
  calc _ ≤ ‖ψ (a * b) - Q * φ (a * b) * Q‖ +
        ‖Q * φ (a * b) * Q - Q * φ a * Q * (Q * φ b * Q)‖ +
        (‖Q * φ a * Q - ψ a‖ * ‖Q * φ b * Q‖ + ‖ψ a‖ * ‖Q * φ b * Q - ψ b‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))))
    _ ≤ c * (‖a‖ * ‖b‖) + (‖φ (a * b) - φ a * φ b‖ + ε * ‖a‖ * ‖b‖) +
        (c * ‖a‖ * ‖b‖ + ‖a‖ * (c * ‖b‖)) := by
        refine add_le_add (add_le_add ((hclose _).trans ?_) hcomp) (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left (norm_mul_le a b) hc
        · exact mul_le_mul h2 hXb (norm_nonneg _) (by positivity)
        · exact mul_le_mul (hψn a) h3 (norm_nonneg _) (norm_nonneg _)
    _ = ‖φ (a * b) - φ a * φ b‖ + (ε + 3 * c) * ‖a‖ * ‖b‖ := by ring

/-- **The norm unitalization** (Brown, Lemma 2.7, operator-norm version). Let `φ : A → M_k` be a
completely positive contraction on a unital C⋆-algebra with `‖φ(1) - φ(1)²‖ ≤ δ ≤ 1/8`, and
`Q = χ_{[1/2, ∞)}(φ(1))`. Then there is a completely positive `ψ : A → M_k` with values in the
corner `Q M_k Q` and `ψ(1) = Q`, so unital onto the corner, with `‖ψ(a) - Qφ(a)Q‖ ≤ 5δ‖a‖` and
`‖ψ(ab) - ψ(a)ψ(b)‖ ≤ ‖φ(ab) - φ(a)φ(b)‖ + 17δ‖a‖‖b‖`. It is `ψ(a) = gQφ(a)Qg` for
`g = (Qφ(1)Q + (1 - Q))^{-1/2}`. -/
theorem exists_renormalized_compress [DecidableEq n] {δ : ℝ} (hδ : ‖φ 1 - φ 1 ^ 2‖ ≤ δ)
    (hδ8 : δ ≤ 1 / 8) :
    ∃ ψ : A →CP CStarMatrix n n ℂ, ψ 1 = roundProjection (φ 1) ∧
      (∀ a, roundProjection (φ 1) * ψ a = ψ a ∧ ψ a * roundProjection (φ 1) = ψ a) ∧
      (∀ a, ‖ψ a - roundProjection (φ 1) * φ a * roundProjection (φ 1)‖ ≤ 5 * δ * ‖a‖) ∧
      ∀ a b, ‖ψ (a * b) - ψ a * ψ b‖ ≤ ‖φ (a * b) - φ a * φ b‖ + 17 * δ * ‖a‖ * ‖b‖ := by
  set Q := roundProjection (φ 1)
  have hsa : IsSelfAdjoint (φ 1) := IsSelfAdjoint.of_nonneg (map_nonneg φ zero_le_one)
  have hQ : IsStarProjection Q := isStarProjection_roundProjection (φ 1)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hδ4 : δ < 1 / 4 := by linarith
  have hhQ := norm_sub_roundProjection_le hsa hδ hδ4
  obtain ⟨g, hgsa, hgQ, hgkg, hg1⟩ := hQ.exists_isSelfAdjoint_mul_compress_mul_eq hsa
    (commute_roundProjection (φ 1)) hhQ (by linarith)
  have hg : ‖g‖ ≤ 1 + 2 * δ := (norm_le_norm_add_norm_sub' g 1).trans
    (add_le_add (IsStarProjection.one (R := CStarMatrix n n ℂ)).norm_le hg1)
  let ψ : A →CP CStarMatrix n n ℂ := (conj (Q * g)).comp φ
  have hψ : ∀ a, ψ a = g * (Q * φ a * Q) * g := fun a ↦ by
    simp only [ψ, CompletelyPositiveMap.comp_apply, conj_apply, star_mul, hgsa.star_eq,
      hQ.isSelfAdjoint.star_eq, mul_assoc]
  have hclose : ∀ a, ‖ψ a - Q * φ a * Q‖ ≤ 5 * δ * ‖a‖ := fun a ↦ by
    have he : ψ a - Q * φ a * Q =
        (g - 1) * (Q * φ a * Q) * g + (Q * φ a * Q) * (g - 1) := by
      rw [hψ]; noncomm_ring
    have hX := norm_compress_map_le hφ hQ.norm_le a
    rw [he]
    calc _ ≤ ‖g - 1‖ * ‖Q * φ a * Q‖ * ‖g‖ + ‖Q * φ a * Q‖ * ‖g - 1‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _))
      _ ≤ 2 * δ * ‖a‖ * (1 + 2 * δ) + ‖a‖ * (2 * δ) := by gcongr
      _ ≤ 5 * δ * ‖a‖ := by
        nlinarith [mul_nonneg (mul_nonneg hδ0 (norm_nonneg a)) (by linarith : (0 : ℝ) ≤ 1 - 4 * δ)]
  have hψ1 : ψ 1 = Q := by rw [hψ, hgkg]
  have hQQx : ∀ x, Q * (Q * x) = Q * x := fun x ↦ by rw [← mul_assoc, hQ.isIdempotentElem.eq]
  have hQgx : ∀ x, Q * (g * x) = g * (Q * x) := fun x ↦ by rw [← mul_assoc, ← hgQ.eq, mul_assoc]
  have hψn : ∀ a, ‖ψ a‖ ≤ ‖a‖ := fun a ↦
    (CompletelyPositiveMapClass.norm_apply_le ψ a).trans
      (by rw [hψ1]; exact mul_le_of_le_one_left (norm_nonneg _) hQ.norm_le)
  have hε := norm_one_sub_roundProjection_mul_mul_one_sub_le hsa hδ hδ4
  refine ⟨ψ, hψ1, fun a ↦ ⟨?_, ?_⟩, hclose, fun a b ↦ ?_⟩
  · simp only [hψ, mul_assoc, hQgx, hQQx]
  · simp only [hψ, mul_assoc, hgQ.eq, hQQx]
  have := norm_map_mul_sub_le_of_norm_sub_compress_le hφ hQ hε (by positivity) ψ hψn hclose a b
  linarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- The norm unitalization gives a unital completely positive map to a full matrix algebra of
size `rank Q`, where `Q` is the projection obtained by rounding `φ(1)`. In the ambient matrix
algebra its corner embedding is within `5δ‖a‖` of the compression of `φ(a)`. Its operator-norm
multiplicativity defect increases by at most `17δ‖a‖‖b‖`. The target size is positive whenever
`‖φ(1)‖ > 2δ`. -/
theorem exists_unital_compress [DecidableEq n] {δ : ℝ} (hδ : ‖φ 1 - φ 1 ^ 2‖ ≤ δ)
    (hδ8 : δ ≤ 1 / 8) :
    let Q := roundProjection (φ 1)
    let r := (ofMatrix.symm Q).rank
    ∃ (ι : CStarMatrix (Fin r) (Fin r) ℂ →⋆ₙₐ[ℂ] CStarMatrix n n ℂ)
      (ψ : A →CP CStarMatrix (Fin r) (Fin r) ℂ),
      Function.Injective ι ∧ ι 1 = Q ∧ ψ 1 = 1 ∧ (2 * δ < ‖φ 1‖ → 0 < r) ∧
      (∀ a, ‖ι (ψ a) - Q * φ a * Q‖ ≤ 5 * δ * ‖a‖) ∧
      ∀ a b, ‖ψ (a * b) - ψ a * ψ b‖ ≤
        ‖φ (a * b) - φ a * φ b‖ + 17 * δ * ‖a‖ * ‖b‖ := by
  intro Q r
  obtain ⟨ϕ, hϕ1, hsupport, hclose, hdefect⟩ := exists_renormalized_compress hφ hδ hδ8
  obtain ⟨ι, κ, hι, hι1, hκQ, hcorner⟩ := exists_projectionCorner (isStarProjection_roundProjection
    (φ 1))
  let ψ := κ.comp ϕ
  have hψapply (a : A) : ψ a = κ (ϕ a) := by simp only [ψ, comp_apply]
  have hψ (a : A) : ι (ψ a) = ϕ a := by
    rw [hψapply, hcorner, (hsupport a).1, (hsupport a).2]
  have hψ1 : ψ 1 = 1 := by
    rw [hψapply, hϕ1, hκQ]
  have hpos (hlt : 2 * δ < ‖φ 1‖) : 0 < r := by
    by_contra! hr
    have hzero : (1 : CStarMatrix (Fin r) (Fin r) ℂ) = 0 :=
      CStarMatrix.ext fun i _ ↦ Fin.elim0 (Fin.cast (Nat.eq_zero_of_le_zero hr) i)
    have hQne := roundProjection_ne_zero (IsSelfAdjoint.of_nonneg (map_nonneg φ zero_le_one))
      hδ (by linarith) hlt
    exact hQne (by rw [← hι1, hzero, map_zero])
  refine ⟨ι, ψ, hι, hι1, hψ1, hpos, fun a ↦ ?_, fun a b ↦ ?_⟩
  · simpa only [hψ] using hclose a
  · rw [← NonUnitalStarAlgHom.norm_map ι hι (ψ (a * b) - ψ a * ψ b),
      map_sub ι, map_mul ι, hψ, hψ, hψ]
    exact hdefect a b

omit hφ in
/-- Comparison of normalized traces through a corner embedding `ι : M_r → M_k` with `ι(1) = Q`:
if `|1 - tr_k Q| ≤ κ` and `ι(x)` is within `c` of `QyQ`, then `tr_r x` is within
`κ|tr_r x| + c + κ^{1/2}‖y‖` of `tr_k y`. -/
private theorem norm_normalizedTrace_sub_le_of_corner {r : ℕ}
    {Q : CStarMatrix n n ℂ} (hQ : IsStarProjection Q)
    (ι : CStarMatrix (Fin r) (Fin r) ℂ →⋆ₙₐ[ℂ] CStarMatrix n n ℂ) (hι1 : ι 1 = Q) {κ c : ℝ}
    (hκ : ‖1 - normalizedTrace Q‖ ≤ κ) {x : CStarMatrix (Fin r) (Fin r) ℂ}
    {y : CStarMatrix n n ℂ} (hx : ‖ι x - Q * y * Q‖ ≤ c) :
    ‖normalizedTrace x - normalizedTrace y‖ ≤ κ * ‖normalizedTrace x‖ + c + √κ * ‖y‖ := by
  classical
  -- `‖1 - Q‖₂² = re tr_k(1 - Q) ≤ κ`, as `1 - Q` is a projection
  have h2 : normalizedTwoNorm (1 - Q) ≤ √κ := by
    refine Real.le_sqrt_of_sq_le ?_
    have hP := hQ.one_sub
    rw [normalizedTwoNorm_sq, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    rcases isEmpty_or_nonempty n with hn | hn
    · rw [normalizedTrace_of_isEmpty, Complex.zero_re]
      exact (norm_nonneg _).trans hκ
    · rw [map_sub, normalizedTrace_one]
      exact (Complex.re_le_norm _).trans hκ
  -- the corner embedding scales the trace by `tr_k Q`, and `tr_k(QyQ) = tr_k(Qy)`
  have hQyQ : normalizedTrace (Q * y * Q) = normalizedTrace (Q * y) := by
    rw [normalizedTrace_mul_comm, ← mul_assoc, hQ.isIdempotentElem.eq]
  have hcl_eq : normalizedTrace Q * normalizedTrace x - normalizedTrace (Q * y) =
      normalizedTrace (ι x - Q * y * Q) := by
    rw [map_sub, normalizedTrace_map_eq_mul ι x, hι1, hQyQ]
  have hcl : ‖normalizedTrace Q * normalizedTrace x - normalizedTrace (Q * y)‖ ≤ c := by
    rw [hcl_eq]
    exact (norm_normalizedTrace_le_norm _).trans hx
  have hrest_eq : normalizedTrace (Q * y) - normalizedTrace y =
      -normalizedTrace ((1 - Q) * y) := by
    simp [sub_mul]
  have hrest : ‖normalizedTrace (Q * y) - normalizedTrace y‖ ≤ √κ * ‖y‖ := by
    rw [hrest_eq, norm_neg]
    exact (norm_normalizedTrace_le_normalizedTwoNorm _).trans <|
      (normalizedTwoNorm_mul_le_normalizedTwoNorm_mul_norm _ _).trans <|
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have he : normalizedTrace x - normalizedTrace y = (1 - normalizedTrace Q) * normalizedTrace x +
      (normalizedTrace Q * normalizedTrace x - normalizedTrace (Q * y)) +
      (normalizedTrace (Q * y) - normalizedTrace y) := by ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hcl)) hrest)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))

/-- **Trace recovery of the norm unitalization.** Let `φ : A → M_k` be a completely positive
contraction on a unital C⋆-algebra with `‖φ(1) - φ(1)²‖ ≤ δ ≤ 1/8` and `|tr_k φ(1) - 1| ≤ η`. Then
there is a unital completely positive `ψ : A → M_r` with
`|tr_r ψ(a) - tr_k φ(a)| ≤ (η + 7δ + (η + 2δ)^{1/2})‖a‖` and
`‖ψ(ab) - ψ(a)ψ(b)‖ ≤ ‖φ(ab) - φ(a)φ(b)‖ + 17δ‖a‖‖b‖`. -/
theorem exists_unital_normalizedTrace_sub_le [DecidableEq n] {δ η : ℝ}
    (hδ : ‖φ 1 - φ 1 ^ 2‖ ≤ δ) (hδ8 : δ ≤ 1 / 8) (hη : ‖normalizedTrace (φ 1) - 1‖ ≤ η) :
    ∃ (r : ℕ) (ψ : A →CP CStarMatrix (Fin r) (Fin r) ℂ), ψ 1 = 1 ∧
      (∀ a, ‖normalizedTrace (ψ a) - normalizedTrace (φ a)‖ ≤ (η + 7 * δ + √(η + 2 * δ)) * ‖a‖) ∧
      ∀ a b, ‖ψ (a * b) - ψ a * ψ b‖ ≤ ‖φ (a * b) - φ a * φ b‖ + 17 * δ * ‖a‖ * ‖b‖ := by
  obtain ⟨ι, ψ, -, hι1, hψ1, -, hclose, hdefect⟩ := exists_unital_compress hφ hδ hδ8
  refine ⟨_, ψ, hψ1, fun a ↦ ?_, hdefect⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hψa : ‖normalizedTrace (ψ a)‖ ≤ ‖a‖ := by
    refine (norm_normalizedTrace_le_norm _).trans
      ((CompletelyPositiveMapClass.norm_map_one_le_one_iff ψ).1 ?_ a)
    rw [hψ1]
    exact CStarRing.norm_one_le
  have hφQ : ‖φ 1 - roundProjection (φ 1)‖ ≤ 2 * δ :=
    norm_sub_roundProjection_le (IsSelfAdjoint.of_nonneg (map_nonneg φ zero_le_one)) hδ
      (by linarith)
  -- `tr_k Q` is within `η + 2δ` of `1`
  have ht : ‖1 - normalizedTrace (roundProjection (φ 1))‖ ≤ η + 2 * δ := by
    have he : 1 - normalizedTrace (roundProjection (φ 1)) =
        -(normalizedTrace (φ 1) - 1) + normalizedTrace (φ 1 - roundProjection (φ 1)) := by
      rw [map_sub]; ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_normalizedTrace_le_norm _).trans hφQ))
    rwa [norm_neg]
  have h := norm_normalizedTrace_sub_le_of_corner (isStarProjection_roundProjection (φ 1)) ι hι1
    ht (hclose a)
  calc _ ≤ (η + 2 * δ) * ‖a‖ + 5 * δ * ‖a‖ + √(η + 2 * δ) * ‖a‖ :=
        h.trans (by gcongr; exacts [by linarith [(norm_nonneg _).trans hη], hφ a])
    _ = (η + 7 * δ + √(η + 2 * δ)) * ‖a‖ := by ring

end CompletelyPositiveMap
