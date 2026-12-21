/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.HalfSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace

/-!
# The Euclidean Poisson kernel on `ℝⁿ`

The **Euclidean Poisson kernel** on `ℝⁿ` at height `t` is
`P_t(x) = Γ((n + 1) / 2) / π ^ ((n + 1) / 2) · t / (t ^ 2 + ‖x‖ ^ 2) ^ ((n + 1) / 2)`.
In coordinates `(x, t) ∈ ℝⁿ × ℝ ≃ ℝⁿ⁺¹`, `P_t(x - y)` is the `(n + 1)`-dimensional half-space
Poisson kernel `TauCeti.halfSpacePoissonKernel (n + 1)` with inward normal `eₙ`. Transporting
`TauCeti.integrable_halfSpacePoissonKernel` and `TauCeti.integral_halfSpacePoissonKernel` along
the canonical linear isometry `ℝⁿ ≃ₗᵢ[ℝ] (ℝ ∙ eₙ)ᗮ` gives integrability for all `t` and unit mass
`∫ P_t = 1` for `t > 0`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter III.
* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*,
  Ann. of Math. (2) **76** (1962), 547–559.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real

open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The **Euclidean Poisson kernel** on `ℝⁿ` at height `t`,
`P_t(x) = Γ((n + 1) / 2) / π ^ ((n + 1) / 2) · t / (t ^ 2 + ‖x‖ ^ 2) ^ ((n + 1) / 2)`. -/
def euclideanPoissonKernel (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t /
    (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2)

/-- Unfolding lemma for `euclideanPoissonKernel`. -/
theorem euclideanPoissonKernel_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t x =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t /
        (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2) := by
  rw [euclideanPoissonKernel]

/-- At height `t = 0`, the Euclidean Poisson kernel vanishes identically. -/
@[simp]
theorem euclideanPoissonKernel_zero (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel 0 x = 0 := by
  simp [euclideanPoissonKernel_def]

/-- Negating the height negates the Euclidean Poisson kernel. -/
@[simp]
theorem euclideanPoissonKernel_neg_left (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel (-t) x = -euclideanPoissonKernel t x := by
  simp [euclideanPoissonKernel_def, neg_div]

/-- The Euclidean Poisson kernel is radial: it depends on `x` only through `‖x‖`. -/
theorem euclideanPoissonKernel_eq_of_norm_eq {t : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : ‖x‖ = ‖y‖) : euclideanPoissonKernel t x = euclideanPoissonKernel t y := by
  simp only [euclideanPoissonKernel_def, h]

/-- The Euclidean Poisson kernel is even in the spatial variable. -/
@[simp]
theorem euclideanPoissonKernel_neg (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t (-x) = euclideanPoissonKernel t x :=
  euclideanPoissonKernel_eq_of_norm_eq (norm_neg x)

/-- For `t ≥ 0`, the Euclidean Poisson kernel is nonnegative. -/
theorem euclideanPoissonKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclideanPoissonKernel t x := by
  rw [euclideanPoissonKernel_def]
  have _ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For `t > 0`, the Euclidean Poisson kernel is strictly positive everywhere. -/
theorem euclideanPoissonKernel_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 < euclideanPoissonKernel t x := by
  rw [euclideanPoissonKernel_def]
  have _ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Dilation scaling of the Euclidean Poisson kernel: for `t > 0`,
`P_t(x) = (t ^ n)⁻¹ * P_1(t⁻¹ • x)`. -/
theorem euclideanPoissonKernel_eq_dilate {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t x = (t ^ n)⁻¹ * euclideanPoissonKernel 1 (t⁻¹ • x) := by
  rw [euclideanPoissonKernel_def, euclideanPoissonKernel_def, one_pow, mul_one, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_pow, inv_pow]
  have hsq : t ^ 2 + ‖x‖ ^ 2 = t ^ 2 * (1 + (t ^ 2)⁻¹ * ‖x‖ ^ 2) := by field_simp
  rw [hsq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 2,
    ← Real.rpow_mul ht.le]
  have hpow : t ^ ((2 : ℕ) * (((n : ℝ) + 1) / 2)) = t * t ^ n := by
    rw [Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_add ht, Real.rpow_one,
      Real.rpow_natCast]
    ring
  rw [hpow]; field_simp

/-- For every `t`, the Euclidean Poisson kernel `P_t` is continuous on `ℝⁿ`. -/
theorem continuous_euclideanPoissonKernel (t : ℝ) :
    Continuous (euclideanPoissonKernel t : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [funext euclideanPoissonKernel_zero] using continuous_const
  · have hpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < t ^ 2 + ‖x‖ ^ 2 :=
      fun x ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)
    exact Continuous.div continuous_const
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦ Or.inl (hpos x).ne')
      fun x ↦ (Real.rpow_pos_of_pos (hpos x) _).ne'

/-- The Euclidean Poisson kernel on `ℝⁿ` agrees with `TauCeti.halfSpacePoissonKernel (n + 1)`
for the upper half-space with unit inward normal `eₙ`, evaluated at `(x, t)` and `(y, 0)`. -/
theorem euclideanPoissonKernel_eq_halfSpacePoissonKernel (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanPoissonKernel t (x - y) =
      halfSpacePoissonKernel (n + 1) ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
        (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp t))
        (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y.ofLp 0)) := by
  rw [halfSpacePoissonKernel_eq_Gamma, euclideanPoissonKernel_def]
  have hinner : ⟪EuclideanSpace.single (Fin.last n) (1 : ℝ),
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp t)⟫ = t := by
    rw [EuclideanSpace.inner_single_left]; simp
  have hnorm : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y.ofLp 0) -
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp t)‖ ^ 2 = t ^ 2 + ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [PiLp.sub_apply, Fin.snoc_castSucc, Fin.snoc_last,
      Real.norm_eq_abs, sq_abs, zero_sub, neg_sq]
    rw [add_comm]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrpow : (t ^ 2 + ‖x - y‖ ^ 2) ^ (((n : ℝ) + 1) / 2) =
      ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) y.ofLp 0) -
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp t)‖ ^ ((n : ℝ) + 1) := by
    rw [← hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  rw [hinner, Nat.cast_add, Nat.cast_one, hrpow, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]

/-- Canonical linear isometry equivalence identifying `ℝⁿ` with `(ℝ ∙ eₙ)ᗮ ⊂ ℝⁿ⁺¹`. -/
private def hyperplaneEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ (EuclideanSpace.single (Fin.last n) (1 : ℝ)))ᗮ where
  toFun x := ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 0), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]; simp⟩
  invFun z := WithLp.toLp 2 (Fin.init z.val.ofLp)
  left_inv x := by ext i; simp [Fin.init]
  right_inv z := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hz := z.property
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        EuclideanSpace.inner_single_left] at hz
      simpa using hz.symm
    · simp [Fin.init]
  map_add' x y := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' x := by
    -- Reduce the structure projection and subtype norm to `ℝⁿ⁺¹`, then compare squared norms.
    change ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 0)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- For every `t`, the Euclidean Poisson kernel `P_t` is integrable on `ℝⁿ`. -/
@[simp]
theorem integrable_euclideanPoissonKernel (t : ℝ) :
    Integrable (euclideanPoissonKernel t : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hpos : ∀ {s : ℝ}, 0 < s →
      Integrable (euclideanPoissonKernel s : EuclideanSpace ℝ (Fin n) → ℝ) := fun {s} hs ↦ by
    let e : {w : EuclideanSpace ℝ (Fin (n + 1)) // ‖w‖ = 1} :=
      ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
    have hx : 0 < ⟪(e : EuclideanSpace ℝ (Fin (n + 1))),
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) 0 s)⟫ := by
      simpa [e, EuclideanSpace.inner_single_left] using hs
    refine (((hyperplaneEquiv n).measurePreserving.integrable_comp_emb
      (hyperplaneEquiv n).toHomeomorph.toMeasurableEquiv.measurableEmbedding).2
      (integrable_halfSpacePoissonKernel e hx)).congr (.of_forall fun y ↦ ?_)
    simpa [hyperplaneEquiv, e] using (euclideanPoissonKernel_eq_halfSpacePoissonKernel s 0 y).symm
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa [funext (euclideanPoissonKernel_neg_left t)] using (hpos (neg_pos.2 ht)).neg
  · simp [funext euclideanPoissonKernel_zero]
  · exact hpos ht

/-- For every `t > 0`, the Euclidean Poisson kernel has total mass `1`. -/
@[simp]
theorem integral_euclideanPoissonKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), euclideanPoissonKernel t x = 1 := by
  let e : {w : EuclideanSpace ℝ (Fin (n + 1)) // ‖w‖ = 1} :=
    ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
  have hx : 0 < ⟪(e : EuclideanSpace ℝ (Fin (n + 1))),
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) 0 t)⟫ := by
    simpa [e, EuclideanSpace.inner_single_left] using ht
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ euclideanPoissonKernel t y) =
      fun y ↦ halfSpacePoissonKernel (n + 1) e (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) 0 t))
        (hyperplaneEquiv n y) := by
    ext y; simpa [hyperplaneEquiv, e] using euclideanPoissonKernel_eq_halfSpacePoissonKernel t 0 y
  rw [heq, (hyperplaneEquiv n).measurePreserving.integral_comp
    (hyperplaneEquiv n).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : (ℝ ∙ (e : EuclideanSpace ℝ (Fin (n + 1))))ᗮ ↦
      halfSpacePoissonKernel (n + 1) e (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) 0 t)) z),
    integral_halfSpacePoissonKernel e hx]

end TauCeti
