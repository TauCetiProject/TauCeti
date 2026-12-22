/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Matrix.Hermitian.PositiveBall
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.RCLike.Lemmas

/-!
# The period map of the ball

Let `H` be a square matrix over `𝕜 = ℝ` or `ℂ`, with the form `⟨x, y⟩ = star x ⬝ᵥ H *ᵥ y`, and
let `e : 𝕜ⁿ ≃ 𝕜 × 𝕜ᵐ` be linear coordinates. For `b : 𝕜ᵐ` write `x_b = e.symm (1, b)`,
`u_b = star x_b` and `a_b = ⟨u_b, u_b⟩ = x_b ⬝ᵥ H *ᵥ star x_b`, so that the positive ball
`Matrix.positiveBall H e` is the set of `b` with `0 < re a_b`. For Hermitian `H` and `a_b ≠ 0`,
the reflection of `H` at the line of `u_b` (`1` on the line, `-1` on its orthogonal complement) is
`J_b = -R`, for `R = Matrix.unitaryGroupOf.reflection` the reflection in `u_b`.

The **period map** `Matrix.ballPeriod` is the `ℝ`-linear map
`P_b z = e.symm (⟨u_b, z⟩, d - c • b)`, `(c, d) = e (star z)`. Its first coordinate is
`𝕜`-linear in `z`; its second, the coordinates of the projection `star z - c • x_b` to the
hyperplane `e⁻¹ (0 × 𝕜ᵐ)` along `x_b`, is conjugate `𝕜`-linear and vanishes on the line of
`u_b`. So `P_b (c • J_b z) = c • P_b z` for every scalar `c` with `star c = -c`, and `P_b` is
affine in `b`. The **fixed form** `Matrix.ballForm`,
`L (z, v) = c (e v).1 - e.symm (0, (e v).2) ⬝ᵥ H *ᵥ z` for `c = (e (star z)).1`, does not depend
on `b`, and `L (z, P_b z') = c ⟨u_b, z'⟩ + c' ⟨u_b, z⟩ - ⟨z', z⟩` for `c' = (e (star z')).1`.

These maps are made for the base embedding of an analytic family of theta tori over the positive
ball (`TauCeti.PolarizedPeriodMap.AnalyticFamily`), where `𝕜 = ℂ`. The statements about `i`
take instead a scalar `c` with `star c = -c` (and `0 < im c`), or with `star c ≠ c`; for `𝕜 = ℝ`
such a `c` is `0` or does not exist, so these statements have content only for `𝕜 = ℂ`. For
`𝕜 = ℂ`, let `H` be Hermitian with `re ⟨star w, star w⟩ < 0` for the nonzero `w` in the
hyperplane `e⁻¹ (0 × ℂᵐ)`, and let `b` be in the positive ball. Then `P_b` carries the complex
structure `i J_b` to `i`; the form `B (u, v) = L (P_b⁻¹ u, v)` has symmetric real part and
positive real part on the diagonal, and its Riemann form
`E (u, v) = im (B (v, u) - B (u, v)) / (2π)` (`ContinuousLinearMap.riemannForm`) has
`E (i u, u) > 0` for `u ≠ 0`; and `b ↦ P_b z` is analytic, with a derivative `D_z` such that for
every direction `v ≠ 0` the map `z ↦ D_z v` is not complex linear for the structure `i J_b`, while
each `D_z` is complex linear in `v`.

## Main definitions

* `Matrix.ballPeriod`, `Matrix.ballPeriodEquiv`: the period map `P_b`, `ℝ`-linear; for
  `a_b ≠ 0`, as an `ℝ`-linear automorphism of `𝕜ⁿ`.
* `Matrix.ballForm`: the fixed form `L`, `ℝ`-linear in `z` and `𝕜`-linear in `v`.
* `Matrix.ballPeriodDeriv`: the derivative `D_z` of `b ↦ P_b z`, a continuous `𝕜`-linear map.

## Main results

* `Matrix.ballPeriod_smul_neg_reflection_mulVec`: `P_b (c • J_b z) = c • P_b z` for `a_b ≠ 0`
  and `star c = -c`; `Matrix.ballPeriod_injective`: `P_b` is injective for `a_b ≠ 0`.
* `Matrix.ballForm_ballPeriod_sub_swap`: `L (z, P_b z') - L (z', P_b z) = ⟨z, z'⟩ - ⟨z', z⟩`;
  `Matrix.IsHermitian.re_ballForm_ballPeriod_comm`: its real part vanishes for Hermitian `H`.
* `Matrix.ballForm_smul_ballPeriod`: `L (c • z, P_b z') = L (z, P_b (star c • z'))`.
* `Matrix.IsHermitian.re_ballForm_ballPeriod_self_pos`,
  `Matrix.IsHermitian.im_ballForm_smul_ballPeriod_sub_pos`: for Hermitian `H` with
  `re ⟨star w, star w⟩ < 0` for the nonzero `w` in the hyperplane `e⁻¹ (0 × 𝕜ᵐ)`, and `b` in the
  positive ball, `L (z, P_b z)` has positive real part, and
  `im (L (z, c • P_b z) - L (c • J_b z, P_b z))` is positive, for `z ≠ 0` and every `c` with
  `star c = -c` and `0 < im c`. For `𝕜 = ℂ` and `c = i`, the latter is `2π E (i u, u)` at
  `u = P_b z`, for the Riemann form `E` of `B`.
* `Matrix.hasFDerivAt_ballPeriod`, `Matrix.analyticAt_ballPeriod`: `b ↦ P_b z` is affine, with
  derivative `D_z = Matrix.ballPeriodDeriv H e z`, hence analytic.
* `Matrix.eq_zero_of_ballPeriodDeriv_smul_eq_smul`: for `star c ≠ c`, if
  `D_{c • u_b} v = c • D_{u_b} v`, then `v = 0`. As `J_b u_b = u_b` for `a_b ≠ 0`, for `𝕜 = ℂ`
  and `v ≠ 0` the map `z ↦ D_z v` is therefore not complex linear for the structure `i J_b`.

## References

* Compare `New.Variety.ballPeriod` (`Lib/Shimura/Uniformisation/BallModel`, in the folder `grh`
  of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open RCLike

namespace Matrix

variable {n m 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (H : Matrix n n 𝕜)
  (e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜))

/-! ### The period map -/

/-- The **period map of the ball** at `b`, in coordinates `e : 𝕜ⁿ ≃ 𝕜 × 𝕜ᵐ`: the `ℝ`-linear
map `z ↦ e.symm (x_b ⬝ᵥ H *ᵥ z, d - c • b)`, where `x_b = e.symm (1, b)` and
`(c, d) = e (star z)`. It is assembled from the `𝕜`-linear first coordinate and the conjugate
`𝕜`-linear second coordinate, the latter as a `𝕜`-linear map after `star`. -/
noncomputable def ballPeriod (b : m → 𝕜) : (n → 𝕜) →ₗ[ℝ] n → 𝕜 :=
  e.symm.toLinearMap.restrictScalars ℝ ∘ₗ
    ((dotProductBilin 𝕜 𝕜 (e.symm (1, b)) ∘ₗ H.mulVecLin).restrictScalars ℝ).prod
      (((LinearMap.snd 𝕜 𝕜 (m → 𝕜) - (LinearMap.fst 𝕜 𝕜 (m → 𝕜)).smulRight b) ∘ₗ
        e.toLinearMap).restrictScalars ℝ ∘ₗ (starL' ℝ : (n → 𝕜) ≃L[ℝ] n → 𝕜).toLinearMap)

/-- The defining formula of the period map. -/
theorem ballPeriod_apply (b : m → 𝕜) (z : n → 𝕜) :
    H.ballPeriod e b z =
      e.symm (e.symm (1, b) ⬝ᵥ H *ᵥ z, (e (star z)).2 - (e (star z)).1 • b) :=
  (rfl)

/-- The coordinates of `P_b z` are `(x_b ⬝ᵥ H *ᵥ z, d - c • b)`, for `(c, d) = e (star z)`. -/
@[simp]
theorem apply_ballPeriod (b : m → 𝕜) (z : n → 𝕜) :
    e (H.ballPeriod e b z) = (e.symm (1, b) ⬝ᵥ H *ᵥ z, (e (star z)).2 - (e (star z)).1 • b) := by
  rw [ballPeriod_apply, e.apply_symm_apply]

/-- The second coordinate of `P_b z` is that of the projection `star z - c • x_b` of `star z` to
the hyperplane `e⁻¹ (0 × 𝕜ᵐ)` along `x_b`, where `c = (e (star z)).1`. -/
theorem symm_zero_snd_apply_ballPeriod (b : m → 𝕜) (z : n → 𝕜) :
    e.symm (0, (e (H.ballPeriod e b z)).2) = star z - (e (star z)).1 • e.symm (1, b) := by
  apply e.injective
  ext <;> simp

/-- **The period map carries `c J_b` to `c`** for `star c = -c`: for `a_b ≠ 0` and `J_b = -R`
the negative of the reflection `R` in `u_b = star x_b`, `P_b (c • J_b z) = c • P_b z`. For
`𝕜 = ℂ` and `c = i`, `P_b` carries the complex structure `i J_b` to `i`. -/
theorem ballPeriod_smul_neg_reflection_mulVec [DecidableEq n] (hH : H.IsHermitian) {b : m → 𝕜}
    (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) {c : 𝕜} (hc : star c = -c)
    (z : n → 𝕜) :
    H.ballPeriod e b
        (c • (-((unitaryGroupOf.reflection hH (star (e.symm (1, b))) : GL n 𝕜) :
          Matrix n n 𝕜)) *ᵥ z) =
      c • H.ballPeriod e b z := by
  apply e.injective
  rw [e.map_smul, apply_ballPeriod, apply_ballPeriod, neg_mulVec,
    unitaryGroupOf.reflection_mulVec, star_star]
  refine Prod.ext ?_ ?_
  · simp only [mulVec_smul, mulVec_neg, mulVec_sub, dotProduct_smul, dotProduct_neg,
      dotProduct_sub, smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [star_smul, star_neg, star_sub, star_star, hc, map_smul, map_neg, map_sub,
      e.apply_symm_apply, Prod.smul_snd, Prod.smul_fst, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
      Prod.snd_neg, Prod.smul_mk, smul_eq_mul, mul_one]
    module

/-- The period map at `b` is injective when `a_b = x_b ⬝ᵥ H *ᵥ star x_b` is nonzero. -/
theorem ballPeriod_injective {b : m → 𝕜} (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) :
    Function.Injective (H.ballPeriod e b) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have h := congrArg e hz
  rw [apply_ballPeriod, map_zero, Prod.mk_eq_zero, sub_eq_zero] at h
  -- `star z` lies on the line of `x_b`, and `⟨u_b, z⟩ = 0` forces it to vanish.
  have hz' : star z = (e (star z)).1 • e.symm (1, b) := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply, Prod.smul_mk, smul_eq_mul, mul_one, ← h.2]
  have hc : (e (star z)).1 = 0 := by
    have h₁ := h.1
    rw [← star_star z, hz'] at h₁
    simp only [star_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_eq_zero,
      star_eq_zero] at h₁
    exact h₁.resolve_right hb
  rw [← star_star z, hz', hc, zero_smul, star_zero]

/-- For `a_b ≠ 0`, the **period map** at `b` as an `ℝ`-linear automorphism of `𝕜ⁿ`. -/
noncomputable def ballPeriodEquiv {b : m → 𝕜}
    (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) : (n → 𝕜) ≃ₗ[ℝ] n → 𝕜 :=
  .ofInjectiveEndo (H.ballPeriod e b) (ballPeriod_injective H e hb)

/-- The automorphism `ballPeriodEquiv` is the period map. -/
@[simp]
theorem coe_ballPeriodEquiv {b : m → 𝕜} (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) :
    ⇑(H.ballPeriodEquiv e hb) = H.ballPeriod e b :=
  LinearEquiv.coe_ofInjectiveEndo ..

/-! ### The fixed form -/

/-- The **fixed form** `L (z, v) = c (e v).1 - e.symm (0, (e v).2) ⬝ᵥ H *ᵥ z` with
`c = (e (star z)).1`, `ℝ`-linear in `z` and `𝕜`-linear in `v`. It is assembled from
Mathlib's linear maps: the product of the first coordinates of `star z` and `v`, minus the dot
product of `e.symm (0, (e v).2)` with `H *ᵥ z`. -/
noncomputable def ballForm : (n → 𝕜) →ₗ[ℝ] (n → 𝕜) →ₗ[𝕜] 𝕜 :=
  (((LinearMap.fst 𝕜 𝕜 (m → 𝕜) ∘ₗ e.toLinearMap).smulRight
      (LinearMap.fst 𝕜 𝕜 (m → 𝕜) ∘ₗ e.toLinearMap)).restrictScalars ℝ ∘ₗ
    (starL' ℝ : (n → 𝕜) ≃L[ℝ] n → 𝕜).toLinearMap) -
  ((dotProductBilin 𝕜 𝕜).flip.compl₁₂ H.mulVecLin
    (e.symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 𝕜 (m → 𝕜) ∘ₗ LinearMap.snd 𝕜 𝕜 (m → 𝕜) ∘ₗ
      e.toLinearMap)).restrictScalars ℝ

/-- The defining formula of the fixed form. -/
theorem ballForm_apply (z v : n → 𝕜) :
    H.ballForm e z v = (e (star z)).1 * (e v).1 - e.symm (0, (e v).2) ⬝ᵥ H *ᵥ z :=
  (rfl)

/-- The fixed form on a period: `L (z, P_b z') = c ⟨u_b, z'⟩ + c' ⟨u_b, z⟩ - ⟨z', z⟩`, where
`c = (e (star z)).1`, `c' = (e (star z')).1` and `⟨u_b, z⟩ = x_b ⬝ᵥ H *ᵥ z`. -/
theorem ballForm_ballPeriod (b : m → 𝕜) (z z' : n → 𝕜) :
    H.ballForm e z (H.ballPeriod e b z') =
      (e (star z)).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ z') +
        (e (star z')).1 * (e.symm (1, b) ⬝ᵥ H *ᵥ z) - star z' ⬝ᵥ H *ᵥ z := by
  rw [ballForm_apply, symm_zero_snd_apply_ballPeriod, apply_ballPeriod, sub_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

/-- **The swap identity**: `L (z, P_b z') - L (z', P_b z) = ⟨z, z'⟩ - ⟨z', z⟩`, for every
matrix `H` and every `b`. -/
theorem ballForm_ballPeriod_sub_swap (b : m → 𝕜) (z z' : n → 𝕜) :
    H.ballForm e z (H.ballPeriod e b z') - H.ballForm e z' (H.ballPeriod e b z) =
      star z ⬝ᵥ H *ᵥ z' - star z' ⬝ᵥ H *ᵥ z := by
  rw [ballForm_ballPeriod, ballForm_ballPeriod]
  ring

/-- For Hermitian `H`, the real part of `L (z, P_b z')` is symmetric in `z` and `z'`. -/
theorem IsHermitian.re_ballForm_ballPeriod_comm {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)) (b : m → 𝕜) (z z' : n → 𝕜) :
    re (H.ballForm e z (H.ballPeriod e b z')) = re (H.ballForm e z' (H.ballPeriod e b z)) := by
  rw [← sub_eq_zero, ← map_sub, ballForm_ballPeriod_sub_swap,
    ← hH.star_dotProduct_mulVec_comm z z']
  simp only [map_sub, star_def, conj_re, sub_self]

/-- **Multiplication by `c` is adjoint to multiplication by `star c`** for the fixed form on
periods: `L (c • z, P_b z') = L (z, P_b (star c • z'))`. -/
theorem ballForm_smul_ballPeriod (b : m → 𝕜) (c : 𝕜) (z z' : n → 𝕜) :
    H.ballForm e (c • z) (H.ballPeriod e b z') =
      H.ballForm e z (H.ballPeriod e b (star c • z')) := by
  simp only [ballForm_ballPeriod, star_smul, star_star, map_smul, Prod.smul_fst, smul_eq_mul,
    mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

/-- **Positivity of the fixed form on the positive ball.** Let `H` be Hermitian with
`re ⟨star w, star w⟩ = re (w ⬝ᵥ H *ᵥ star w) < 0` for the nonzero `w` in the hyperplane
`e⁻¹ (0 × 𝕜ᵐ)`, and let `b` be in the positive ball. Then `0 < re L (z, P_b z)` for `z ≠ 0`:
writing `star z = c • x_b + w` with `w` in the hyperplane,
`re L (z, P_b z) = |c|² re a_b - re (w ⬝ᵥ H *ᵥ star w)`. -/
theorem IsHermitian.re_ballForm_ballPeriod_self_pos {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)) {b : m → 𝕜} (hb : b ∈ H.positiveBall e)
    (hneg : ∀ d : m → 𝕜, d ≠ 0 → re (e.symm (0, d) ⬝ᵥ H *ᵥ star (e.symm (0, d))) < 0)
    {z : n → 𝕜} (hz : z ≠ 0) : 0 < re (H.ballForm e z (H.ballPeriod e b z)) := by
  set x := e.symm (1, b)
  set c := (e (star z)).1 with hc
  set y := e.symm (0, (e (H.ballPeriod e b z)).2)
  have hsplit : star z = c • x + y := by
    simp only [x, y, c, symm_zero_snd_apply_ballPeriod, add_sub_cancel]
  have hz' : z = star c • star x + star y := by
    rw [← star_star z, hsplit, star_add, star_smul]
  have hy0 (hd : (e (H.ballPeriod e b z)).2 = 0) : y = 0 := by
    simp only [y, hd, Prod.mk_zero_zero, map_zero]
  have hq : re (y ⬝ᵥ H *ᵥ star y) ≤ 0 := by
    rcases eq_or_ne (e (H.ballPeriod e b z)).2 0 with hd | hd
    · simp [hy0 hd]
    · exact (hneg _ hd).le
  have hcross := hH.star_dotProduct_mulVec_comm (star x) (star y)
  rw [star_star, star_star] at hcross
  have hL : H.ballForm e z (H.ballPeriod e b z) =
      c * star c * (x ⬝ᵥ H *ᵥ star x) + (c * (x ⬝ᵥ H *ᵥ star y) -
        star (c * (x ⬝ᵥ H *ᵥ star y))) - y ⬝ᵥ H *ᵥ star y := by
    rw [ballForm_ballPeriod, ← hc, hsplit, hz', star_mul', hcross]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    ring
  -- the real part is `‖c‖ ^ 2 re a_b - re (y ⬝ᵥ H *ᵥ star y)`
  rw [hL]
  simp only [map_sub, map_add, star_def, mul_conj, conj_re, sub_self, add_zero, ← ofReal_pow,
    re_ofReal_mul]
  rcases eq_or_ne c 0 with hc0 | hc0
  · have hy : y ≠ 0 := fun hy ↦ hz (by rw [← star_star z, hsplit, hc0, hy]; simp)
    have hd : (e (H.ballPeriod e b z)).2 ≠ 0 := fun hd ↦ hy (hy0 hd)
    have hlt : re (y ⬝ᵥ H *ᵥ star y) < 0 := hneg _ hd
    rw [hc0, norm_zero, zero_pow two_ne_zero, zero_mul, zero_sub]
    linarith
  · have := mul_pos (pow_pos (norm_pos_iff.mpr hc0) 2) (mem_positiveBall.mp hb)
    linarith

/-- **Positivity of the Riemann form on the positive ball.** Under the hypotheses of
`Matrix.IsHermitian.re_ballForm_ballPeriod_self_pos`, for `c` with `star c = -c` and `0 < im c`,
and `z ≠ 0`: `0 < im (L (z, c • P_b z) - L (c • J_b z, P_b z))`. For `𝕜 = ℂ` and `c = i`, the
right side is `2π E (i u, u)` at `u = P_b z`, where `E (u, v) = im (B (v, u) - B (u, v)) / (2π)`
is the Riemann form (`ContinuousLinearMap.riemannForm`) of `B (u, v) = L (P_b⁻¹ u, v)`. -/
theorem IsHermitian.im_ballForm_smul_ballPeriod_sub_pos [DecidableEq n] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) (e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)) {b : m → 𝕜}
    (hb : b ∈ H.positiveBall e)
    (hneg : ∀ d : m → 𝕜, d ≠ 0 → re (e.symm (0, d) ⬝ᵥ H *ᵥ star (e.symm (0, d))) < 0)
    {c : 𝕜} (hc : star c = -c) (hc' : 0 < im c) {z : n → 𝕜} (hz : z ≠ 0) :
    0 < im (H.ballForm e z (c • H.ballPeriod e b z) -
      H.ballForm e (c • (-((unitaryGroupOf.reflection hH (star (e.symm (1, b))) : GL n 𝕜) :
        Matrix n n 𝕜)) *ᵥ z) (H.ballPeriod e b z)) := by
  set J := -((unitaryGroupOf.reflection hH (star (e.symm (1, b))) : GL n 𝕜) : Matrix n n 𝕜)
    with hJdef
  have hb' : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0 := fun h ↦
    (mem_positiveBall.mp hb).ne' (by rw [h, map_zero])
  have hJ : J *ᵥ (J *ᵥ z) = z := by
    simp only [hJdef, mulVec_mulVec, neg_mul_neg, ← Units.val_mul, ← Subgroup.coe_mul,
      unitaryGroupOf.reflection_mul_reflection, Subgroup.coe_one, Units.val_one, one_mulVec]
  have hJz : J *ᵥ z ≠ 0 := fun h ↦ hz (by rw [← hJ, h, mulVec_zero])
  -- `P_b (star c • z) = P_b (-c • J_b (J_b z)) = -c • P_b (J_b z)`
  have hP := ballPeriod_smul_neg_reflection_mulVec H e hH hb' (c := -c) (by rw [star_neg, hc])
    (J *ᵥ z)
  rw [← hJdef, hJ, ← hc] at hP
  have hre : re c = 0 := by
    have h := congrArg re hc
    rw [star_def, conj_re, map_neg] at h
    linarith
  -- so the difference is `c (L (z, P_b z) + L (J_b z, P_b (J_b z)))`
  have key : H.ballForm e z (c • H.ballPeriod e b z) - H.ballForm e (c • J *ᵥ z)
      (H.ballPeriod e b z) = c * (H.ballForm e z (H.ballPeriod e b z) +
        H.ballForm e (J *ᵥ z) (H.ballPeriod e b (J *ᵥ z))) := by
    rw [ballForm_smul_ballPeriod, hP, map_smul, map_smul, hc, smul_eq_mul, smul_eq_mul]
    ring
  rw [key, mul_im, hre, zero_mul, zero_add, map_add]
  exact mul_pos hc' (add_pos (hH.re_ballForm_ballPeriod_self_pos e hb hneg hz)
    (hH.re_ballForm_ballPeriod_self_pos e hb hneg hJz))

/-! ### Dependence on the point of the ball -/

/-- The **derivative of the period map** in `b` at the vector `z`: the continuous `𝕜`-linear map
`v ↦ e.symm (e.symm (0, v) ⬝ᵥ H *ᵥ z, -c • v)`, where `c = (e (star z)).1`. -/
noncomputable def ballPeriodDeriv (z : n → 𝕜) : (m → 𝕜) →L[𝕜] n → 𝕜 :=
  -- `𝕜ᵐ` is finite-dimensional, as a quotient of `𝕜ⁿ`.
  have : Module.Finite 𝕜 (𝕜 × (m → 𝕜)) := .equiv e
  have : Module.Finite 𝕜 (m → 𝕜) := .of_surjective (.snd 𝕜 𝕜 (m → 𝕜)) LinearMap.snd_surjective
  LinearMap.toContinuousLinearMap <| e.symm.toLinearMap ∘ₗ
    (((dotProductBilin 𝕜 𝕜).flip (H *ᵥ z) ∘ₗ e.symm.toLinearMap ∘ₗ
      LinearMap.inr 𝕜 𝕜 (m → 𝕜)).prod (-(e (star z)).1 • LinearMap.id))

/-- The defining formula of the derivative of the period map. -/
theorem ballPeriodDeriv_apply (z : n → 𝕜) (v : m → 𝕜) :
    H.ballPeriodDeriv e z v = e.symm (e.symm (0, v) ⬝ᵥ H *ᵥ z, -(e (star z)).1 • v) :=
  (rfl)

/-- The period map is affine in `b`: `P_b z = P_0 z + D_z b`, for
`D_z = H.ballPeriodDeriv e z`. -/
theorem ballPeriod_eq_add (b : m → 𝕜) (z : n → 𝕜) :
    H.ballPeriod e b z = H.ballPeriod e 0 z + H.ballPeriodDeriv e z b := by
  have hx : e.symm (1, b) = e.symm (1, 0) + e.symm (0, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  apply e.injective
  simp only [map_add, apply_ballPeriod, ballPeriodDeriv_apply, e.apply_symm_apply, hx,
    add_dotProduct, Prod.mk_add_mk, smul_zero, neg_zero, add_zero, neg_smul, sub_eq_add_neg]

/-- **For `v ≠ 0`, the derivative in the direction `v` is not `c`-linear in `z`.** Let
`D_z = H.ballPeriodDeriv e z` be the derivative of `b ↦ P_b z` and `u_b = star x_b`. For
`star c ≠ c`, if `D_{c • u_b} v = c • D_{u_b} v`, then `v = 0`. For `𝕜 = ℂ` and `c = i`, as
`J_b u_b = u_b` for `a_b ≠ 0`: for `v ≠ 0` the map `z ↦ D_z v` is not complex linear for the
structure `i J_b`, while each `D_z` is complex linear in `v`. -/
theorem eq_zero_of_ballPeriodDeriv_smul_eq_smul {b : m → 𝕜} {c : 𝕜} (hc : star c ≠ c)
    {v : m → 𝕜} (h : H.ballPeriodDeriv e (c • star (e.symm (1, b))) v =
      c • H.ballPeriodDeriv e (star (e.symm (1, b))) v) :
    v = 0 := by
  have h₂ := congrArg (fun w ↦ (e w).2) h
  simp only [ballPeriodDeriv_apply, map_smul, e.apply_symm_apply, Prod.smul_snd, star_smul,
    star_star, Prod.smul_fst, smul_eq_mul, mul_one, neg_smul, smul_neg, smul_smul] at h₂
  rw [neg_inj, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h₂
  exact h₂.resolve_left hc

/-- The period map `b ↦ P_b z` has derivative `H.ballPeriodDeriv e z` at every point. -/
theorem hasFDerivAt_ballPeriod (z : n → 𝕜) (b : m → 𝕜) :
    HasFDerivAt (fun b ↦ H.ballPeriod e b z) (H.ballPeriodDeriv e z) b := by
  rw [funext (ballPeriod_eq_add H e · z)]
  exact (H.ballPeriodDeriv e z).hasFDerivAt.const_add _

/-- The period map `b ↦ P_b z` is analytic. -/
theorem analyticAt_ballPeriod [Fintype m] (z : n → 𝕜) (b : m → 𝕜) :
    AnalyticAt 𝕜 (fun b ↦ H.ballPeriod e b z) b := by
  rw [funext (ballPeriod_eq_add H e · z)]
  exact analyticAt_const.add ((H.ballPeriodDeriv e z).analyticAt b)

end Matrix
