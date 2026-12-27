/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.LinearAlgebra.Dual.Line
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The positive ball of a Hermitian matrix

Let `H` be a square matrix over `𝕜 = ℝ` or `ℂ`, with its form `x ↦ x ⬝ᵥ H *ᵥ star x`, the
product of the row `x`, the matrix `H` and the conjugate of `x`. In linear coordinates
`e : 𝕜ⁿ ≃ 𝕜 × 𝕜ᵐ`, the vectors with first coordinate `1` are parametrised by `b : 𝕜ᵐ`, and the
**positive ball** `Matrix.positiveBall H e` is the set of `b` at which the real part of the form
is positive. These `b` parametrise the lines on which the form is positive and which do not lie in
the hyperplane `e⁻¹ (0 × 𝕜ᵐ)`; when the form is negative or zero on that hyperplane, these are all
the positive lines.

## Main results

* `Matrix.zero_mem_positiveBall_iff_of_apply_eq`: if `e x = (1, 0)`, then `0` is in the positive
  ball exactly when the real part of the form is positive at `x`.
* `Matrix.exists_mem_positiveBall_symm_eq_smul`: when the form is nonpositive on the hyperplane
  `e⁻¹ (0 × 𝕜ᵐ)`, every vector at which it is positive has a nonzero multiple `e.symm (1, b)` with
  `b` in the positive ball.
* `Matrix.isOpen_positiveBall`: the positive ball is open.
* `Matrix.convex_positiveBall`: if the real part of the form is nonpositive on the hyperplane
  `e⁻¹ (0 × 𝕜ᵐ)`, the positive ball is convex.
* `Matrix.IsHermitian.starConvex_positiveBall`: for a Hermitian matrix, if the form is positive at
  the base point `e.symm (1, 0)` and every vector `e.symm (0, b)` is orthogonal to the base point
  for the form of `H`, the positive ball is star-convex at `0`.
* `Matrix.IsHermitian.exists_linearEquiv_starConvex_positiveBall`: for a Hermitian matrix `H` and
  a vector `u` with `0 < ūᵀ H u`, and every `m` with `#n = #m + 1`, there are linear coordinates
  `e` with `e ū = (1, 0)`, whose hyperplane `e⁻¹ (0 × 𝕜ᵐ)` is orthogonal to `ū` for the form of
  `H`, in which the positive ball is star-convex at `0`.

## References

* Compare `New.Variety.positiveBall` and `New.Variety.exists_ball_chart`
  (`Lib/Shimura/Uniformisation/BallModel`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open RCLike

namespace Matrix

variable {n m 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The **positive ball** of a square matrix `H` in linear coordinates `e : 𝕜ⁿ ≃ 𝕜 × 𝕜ᵐ`: the set of
`b` such that the form `x ↦ x ⬝ᵥ H *ᵥ star x` has positive real part at the vector
`x = e.symm (1, b)` with first coordinate `1`. -/
def positiveBall (H : Matrix n n 𝕜) (e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)) : Set (m → 𝕜) :=
  {b | 0 < re (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)))}

/-- Membership in the positive ball is positivity of the real part of the form at
`e.symm (1, b)`. -/
@[simp]
theorem mem_positiveBall {H : Matrix n n 𝕜} {e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)} {b : m → 𝕜} :
    b ∈ H.positiveBall e ↔ 0 < re (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b))) :=
  Iff.rfl

/-- At a point `b` of the positive ball the form does not vanish at `e.symm (1, b)`. -/
theorem dotProduct_mulVec_ne_zero_of_mem_positiveBall {H : Matrix n n 𝕜}
    {e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)}
    {b : m → 𝕜} (hb : b ∈ H.positiveBall e) :
    e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0 :=
  fun h ↦ (mem_positiveBall.mp hb).ne' (by rw [h, map_zero])

/-- If the coordinates `e` send `x` to `(1, 0)`, then `0` is in the positive ball exactly when the
real part of the form is positive at `x`. -/
theorem zero_mem_positiveBall_iff_of_apply_eq {H : Matrix n n 𝕜}
    {e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)} {x : n → 𝕜} (he : e x = (1, 0)) :
    0 ∈ H.positiveBall e ↔ 0 < re (x ⬝ᵥ H *ᵥ star x) := by
  rw [mem_positiveBall, ← he, e.symm_apply_apply]

/-- **Positive lines in the chart.** Suppose that the real part of the form is nonpositive on the
hyperplane `e⁻¹ (0 × 𝕜ᵐ)`. Then every vector `x` at which it is positive has a multiple
`c • x = e.symm (1, b)`, `c ≠ 0`, with `b` in the positive ball. -/
theorem exists_mem_positiveBall_symm_eq_smul {H : Matrix n n 𝕜}
    {e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)}
    (hneg : ∀ d : m → 𝕜, re (e.symm (0, d) ⬝ᵥ H *ᵥ star (e.symm (0, d))) ≤ 0) {x : n → 𝕜}
    (hx : 0 < re (x ⬝ᵥ H *ᵥ star x)) :
    ∃ b ∈ H.positiveBall e, ∃ c : 𝕜, c ≠ 0 ∧ e.symm (1, b) = c • x := by
  -- `(e x).1 ≠ 0`: otherwise `x` is in the hyperplane, where the form is nonpositive
  have hc : (e x).1 ≠ 0 := fun h0 ↦ by
    have hx0 : e.symm (0, (e x).2) = x := by rw [← h0, Prod.mk.eta, e.symm_apply_apply]
    exact hx.not_ge (hx0 ▸ hneg (e x).2)
  have hb : e.symm (1, (e x).1⁻¹ • (e x).2) = (e x).1⁻¹ • x := by
    rw [e.symm_apply_eq, map_smul]
    ext <;> simp [hc]
  -- the form is multiplied by `c * star c = ‖c‖ ^ 2`
  have hscale (c : 𝕜) : re ((c • x) ⬝ᵥ H *ᵥ star (c • x)) = ‖c‖ ^ 2 * re (x ⬝ᵥ H *ᵥ star x) := by
    have := Hᵀ.comp_smul_dotProduct_mulVec_smul (starRingEnd 𝕜) c x
    simp only [TauCeti.starRingEnd_comp_eq_star, dotProduct_transpose_mulVec, RCLike.conj_mul,
      ← ofReal_pow] at this
    rw [this, re_ofReal_mul]
  refine ⟨_, ?_, _, inv_ne_zero hc, hb⟩
  rw [mem_positiveBall, hb, hscale]
  have := norm_pos_iff.2 (inv_ne_zero hc)
  positivity

/-- The positive ball is open. -/
theorem isOpen_positiveBall (H : Matrix n n 𝕜) (e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)) :
    IsOpen (H.positiveBall e) := by
  classical
  -- The index type `m` is finite, because `𝕜ᵐ` is a quotient of the finite-dimensional `𝕜ⁿ`.
  have : Module.Finite 𝕜 (𝕜 × (m → 𝕜)) := .equiv e
  have : Module.Finite 𝕜 (m → 𝕜) := .of_surjective (.snd 𝕜 𝕜 (m → 𝕜)) LinearMap.snd_surjective
  have : Finite m := (Pi.linearIndependent_single_one m 𝕜).finite
  have he : Continuous fun b : m → 𝕜 ↦ e.symm (1, b) :=
    (e.symm : 𝕜 × (m → 𝕜) →ₗ[𝕜] n → 𝕜).continuous_of_finiteDimensional.comp (by fun_prop)
  exact isOpen_lt continuous_const
    (continuous_re.comp (he.dotProduct ((continuous_const.matrix_mulVec (he.star)))))

/-- **The positive ball is convex** when the real part of the form is nonpositive on the
hyperplane `e⁻¹ (0 × 𝕜ᵐ)`, for any square matrix `H`. This complements
`Matrix.IsHermitian.starConvex_positiveBall`, which asks for a Hermitian `H`, positivity of the
form at the base point `e.symm (1, 0)` and orthogonality of the hyperplane to the base point, but
not for a sign condition on the hyperplane, and gives star-convexity at `0`. -/
theorem convex_positiveBall {H : Matrix n n 𝕜} {e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜)}
    (h : ∀ d : m → 𝕜, re (e.symm (0, d) ⬝ᵥ H *ᵥ star (e.symm (0, d))) ≤ 0) :
    Convex ℝ (H.positiveBall e) := by
  -- For `x = e.symm (1, b)`, `x' = e.symm (1, b')` and `t + s = 1`, the real part `Q` of the form
  -- satisfies `Q (t x + s x') + t s Q (x - x') = t Q x + s Q x'`, with `x - x'` the vector
  -- `e.symm (0, b - b')`, where `Q ≤ 0`: so `b ↦ Q (e.symm (1, b))` is concave, and the ball is a
  -- superlevel set of this map.
  have hf : ConcaveOn ℝ Set.univ
      fun b : m → 𝕜 ↦ re (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b))) := by
    refine ⟨convex_univ, fun b _ b' _ t s ht hs hts ↦ ?_⟩
    have hcombo : t • e.symm (1, b) + s • e.symm (1, b') = e.symm (1, t • b + s • b') := by
      rw [← LinearMapClass.map_smul_of_tower, ← LinearMapClass.map_smul_of_tower, ← map_add]
      simp only [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hts, one_smul]
    -- the form is `x ↦ a x x` for the sesquilinear form `a u v = star u ⬝ᵥ Hᵀ *ᵥ v` of `Hᵀ`
    have key := (toLinearMap₂'Aux (S₁ := 𝕜) (starRingEnd 𝕜) (RingHom.id 𝕜)
      Hᵀ).re_apply_combo_self_add_mul_sub hts (e.symm (1, b)) (e.symm (1, b'))
    rw [hcombo, ← map_sub, Prod.mk_sub_mk, sub_self] at key
    simp only [toLinearMap₂'Aux_star_apply, dotProduct_transpose_mulVec] at key
    simp only [smul_eq_mul]
    linarith [mul_nonneg (mul_nonneg ht hs) (neg_nonneg.mpr (h (b - b')))]
  convert hf.convex_gt 0 using 1
  ext b
  simp

/-- For a Hermitian matrix `H` and linear coordinates `e`, if the form is positive at the base
point `e.symm (1, 0)` and every vector `e.symm (0, b)` is orthogonal to the base point for the
form of `H`, the positive ball is star-convex at `0`. -/
theorem IsHermitian.starConvex_positiveBall {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜))
    (h₀ : 0 < re (e.symm (1, 0) ⬝ᵥ H *ᵥ star (e.symm (1, 0))))
    (h : ∀ b, e.symm (0, b) ⬝ᵥ H *ᵥ star (e.symm (1, 0)) = 0) :
    StarConvex ℝ 0 (H.positiveBall e) := by
  -- The form at `e.symm (1, c • b)` is its value at the base point plus `‖c‖ ^ 2` times its value
  -- at `e.symm (0, b)`: the cross terms vanish by orthogonality.
  have key (b : m → 𝕜) (c : 𝕜) : re (e.symm (1, c • b) ⬝ᵥ H *ᵥ star (e.symm (1, c • b))) =
      re (e.symm (1, 0) ⬝ᵥ H *ᵥ star (e.symm (1, 0))) +
        ‖c‖ ^ 2 * re (e.symm (0, b) ⬝ᵥ H *ᵥ star (e.symm (0, b))) := by
    have hsplit : e.symm (1, c • b) = e.symm (1, 0) + c • e.symm (0, b) := by
      rw [← map_smul, ← map_add]
      simp
    have h' : e.symm (1, 0) ⬝ᵥ H *ᵥ star (e.symm (0, b)) = 0 := by
      simpa [h b] using
        (hH.star_dotProduct_mulVec_comm (star (e.symm (0, b))) (star (e.symm (1, 0)))).symm
    have hexp : e.symm (1, c • b) ⬝ᵥ H *ᵥ star (e.symm (1, c • b)) =
        e.symm (1, 0) ⬝ᵥ H *ᵥ star (e.symm (1, 0)) +
          (‖c‖ : 𝕜) ^ 2 * (e.symm (0, b) ⬝ᵥ H *ᵥ star (e.symm (0, b))) := by
      simp only [hsplit, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, h b, h', smul_eq_mul, star_def,
        ← mul_conj]
      ring
    rw [hexp, map_add, ← ofReal_pow, re_ofReal_mul]
  intro b hb s t hs ht hst
  have ht1 : t ≤ 1 := by linarith
  have hb' : re (e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b))) =
      re (e.symm (1, 0) ⬝ᵥ H *ᵥ star (e.symm (1, 0))) +
        re (e.symm (0, b) ⬝ᵥ H *ᵥ star (e.symm (0, b))) := by
    simpa using key b 1
  rw [mem_positiveBall, hb'] at hb
  simp only [smul_zero, zero_add, mem_positiveBall, real_smul_eq_coe_smul (K := 𝕜), key,
    norm_ofReal, sq_abs]
  rcases le_or_gt 0 (re (e.symm (0, b) ⬝ᵥ H *ᵥ star (e.symm (0, b)))) with hQ | hQ
  · positivity
  · nlinarith [sq_nonneg t, pow_le_one₀ (n := 2) ht ht1]

/-- **The ball chart.** For a Hermitian matrix `H` and a vector `u` with `0 < ūᵀ H u`, there are
linear coordinates `e : 𝕜ⁿ ≃ 𝕜 × 𝕜ᵐ`, for every `m` with `#n = #m + 1`, such that `e ū = (1, 0)`,
the hyperplane `e⁻¹ (0 × 𝕜ᵐ)` is orthogonal to `ū` for the form of `H`, and the positive ball of
`H` in these coordinates is star-convex at `0`. The ball contains `0`, by
`Matrix.zero_mem_positiveBall_iff_of_apply_eq`. -/
theorem IsHermitian.exists_linearEquiv_starConvex_positiveBall [Fintype m] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) {u : n → 𝕜} (hu : 0 < re (star u ⬝ᵥ H *ᵥ u))
    (hcard : Fintype.card n = Fintype.card m + 1) :
    ∃ e : (n → 𝕜) ≃ₗ[𝕜] 𝕜 × (m → 𝕜), e (star u) = (1, 0) ∧
      (∀ b, e.symm (0, b) ⬝ᵥ H *ᵥ u = 0) ∧ StarConvex ℝ 0 (H.positiveBall e) := by
  -- Coordinates along `ū` and on the kernel of the functional `x ↦ xᵀ H u`, the complement of the
  -- base point for the form.
  let ℓ : Module.Dual 𝕜 (n → 𝕜) := (dotProductBilin 𝕜 𝕜).flip (H *ᵥ u)
  have hℓ (x : n → 𝕜) : ℓ x = x ⬝ᵥ H *ᵥ u := by simp [ℓ]
  have hℓu : ℓ (star u) ≠ 0 := fun h0 ↦ by simp [← hℓ, h0] at hu
  obtain ⟨e, heu, he⟩ := ℓ.exists_linearEquiv_prod_of_apply_ne_zero (W := m → 𝕜) hℓu
    (by simp [hcard])
  have he10 : e.symm (1, 0) = star u := by rw [← heu, e.symm_apply_apply]
  have horth (b : m → 𝕜) : e.symm (0, b) ⬝ᵥ H *ᵥ u = 0 := by
    rw [← hℓ, he, e.apply_symm_apply, zero_mul]
  refine ⟨e, heu, horth, hH.starConvex_positiveBall e ?_ fun b ↦ ?_⟩
  · rwa [he10, star_star]
  · rw [he10, star_star, horth]

end Matrix
