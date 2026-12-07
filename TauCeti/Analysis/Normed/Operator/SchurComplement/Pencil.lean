/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SchurComplement
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# Block operators with a slow block of size `h`

Let `M = ((A.coprod B).prod (C.coprod D)) : E₁ × E₂ → F₁ × F₂` be a `2 × 2` block operator whose
fast block `A : E₁ ≃L[𝕜] F₁` is invertible, with Schur complement `D - C A⁻¹ B`
(`ContinuousLinearEquiv.schurComplement`). This file treats the regime of a small parameter `h`
in which the slow block is of size `h` and the coupling blocks vanish to first order:

`‖B‖ ≤ β ‖h‖`,  `‖C‖ ≤ γ ‖h‖`,  `‖D - h S‖ ≤ δ ‖h‖²`

for a fixed operator `S : E₂ →L[𝕜] F₂`, the *normalized slow operator*. This is the shape of a
first-order perturbation `L₀ + h L₁ + O(h²)` of an operator `L₀` that is invertible from a
complement of its kernel `E₂` onto a complement of its cokernel `F₂`, written in these splittings:
`S` is the compression of `L₁` from the kernel to the cokernel. The Schur complement is then
of size `h`, and the full operator can only be inverted with a loss of `h⁻¹`, all of it carried by
the slow component. With `a = ‖A⁻¹‖`:

* **The normalized Schur complement.** `h⁻¹ (D - C A⁻¹ B)` differs from `S` by at most
  `(δ + a β γ) ‖h‖` (`ContinuousLinearEquiv.norm_inv_smul_schurComplement_sub_le_mul`), from the
  general bound `‖h⁻¹ (D - C A⁻¹ B) - S‖ ≤ ‖h‖⁻¹ (‖D - h S‖ + ‖C‖ a ‖B‖)`
  (`ContinuousLinearEquiv.norm_inv_smul_schurComplement_sub_le`).

The other results only use the distance `η = ‖h⁻¹ (D - C A⁻¹ B) - S‖`, and the bounds on `B` and
`C` where they enter the full operator.

* **A priori estimate.** If `‖z‖ ≤ s ‖S z‖` and `η s ≤ 1 / 2`, then
  `‖z‖ ≤ (2 s / ‖h‖) ‖(D - C A⁻¹ B) z‖`
  (`ContinuousLinearEquiv.antilipschitzWith_schurComplement_of_antilipschitzWith`).
* **Right inverses.** If `S` has a right inverse `Q`, `F₂` is complete and `η ‖Q‖ ≤ 1 / 2`, then
  the Schur complement has a right inverse `Q'` with `‖h‖ ‖Q'‖ ≤ 2 ‖Q‖`, obtained from `Q` by a
  Neumann series (`ContinuousLinearEquiv.exists_rightInverse_schurComplement_of_rightInverse`),
  and the block operator has a right inverse `R` with
  `‖h‖ ‖R‖ ≤ (a ‖h‖ + 2 ‖Q‖) (1 + a β ‖h‖) (1 + a γ ‖h‖)`
  (`ContinuousLinearEquiv.exists_rightInverse_coprod_prod_coprod_of_rightInverse`).
* **The leading term of the inverse.** If `S` has a left inverse `Q`, `η ≤ ε ‖h‖` and
  `ε ‖h‖ ‖Q‖ ≤ 1 / 2`, then every solution of `M x = y` has
  `‖x₁‖ ≤ a (1 + 2 β ‖Q‖ (1 + a γ ‖h‖)) ‖y‖` and
  `‖x₂ - h⁻¹ Q y₂‖ ≤ ‖Q‖ (a γ + 2 ‖Q‖ ε (1 + a γ ‖h‖)) ‖y‖`
  (`ContinuousLinearEquiv.norm_fst_le_and_norm_snd_sub_inv_smul_le_of_coprod_prod_coprod_apply_eq`):
  up to terms bounded uniformly in `h`, the solution is `(0, h⁻¹ Q y₂)`, the inverse of the slow
  block applied to the slow component of `y`.
* **Invertibility.** If `S` is invertible, with inverse `Q`, `E₂` and `F₂` are normed, `F₂` is
  complete and `η ‖Q‖ ≤ 1 / 2`, then the block operator is invertible
  (`ContinuousLinearEquiv.isInvertible_coprod_prod_coprod_of_leftInverse_of_rightInverse`).

All constants depend only on `a`, `β`, `γ`, `ε` and the bound on the inverse of `S`, so the
estimates are uniform along a family of block operators with uniformly invertible fast blocks and
uniformly bounded pencil coefficients. The case `B = C = 0`, `D = h S` is the block-diagonal
operator `A ⊕ h S`, whose inverse is exactly `A⁻¹ ⊕ h⁻¹ S⁻¹`.

In Taubes's construction of Seiberg–Witten solutions from pseudoholomorphic curves, the linearized
equations at scale `h = (2r)^(-1/2)` have this form: the fast block is the vortex operator off its
kernel, the slow block is `h` times the normalized slow operator on the bundle of vortex kernels
over the curve, and the couplings come from the motion of the vortices along the curve. Its
inverse grows like `h⁻¹`, through the normalized Schur complement `h⁻¹ (D - C A⁻¹ B)`.

## Main results

* `ContinuousLinearEquiv.norm_inv_smul_schurComplement_sub_le_mul`: the normalized Schur
  complement is `S + O(h)`.
* `ContinuousLinearEquiv.antilipschitzWith_schurComplement_of_antilipschitzWith`: the a priori
  estimate with loss `h⁻¹`.
* `ContinuousLinearEquiv.exists_rightInverse_coprod_prod_coprod_of_rightInverse`: a right inverse
  of norm `O(h⁻¹)` from a right inverse of `S`.
* `ContinuousLinearEquiv.norm_fst_le_and_norm_snd_sub_inv_smul_le_of_coprod_prod_coprod_apply_eq`:
  the leading term `(0, h⁻¹ Q y₂)` of the solutions.
* `ContinuousLinearEquiv.isInvertible_coprod_prod_coprod_of_leftInverse_of_rightInverse`: the
  block operator is invertible for small `h` when `S` is.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

open ContinuousLinearMap
open scoped NNReal

namespace ContinuousLinearEquiv

section Seminormed

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

variable (A : E₁ ≃L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂)
  (S : E₂ →L[𝕜] F₂) {h : 𝕜}

/-- **The normalized Schur complement.** For `h ≠ 0` and any `S`, the normalized Schur complement
`h⁻¹ (D - C A⁻¹ B)` differs from `S` by at most `‖h‖⁻¹ (‖D - h S‖ + ‖C‖ ‖A⁻¹‖ ‖B‖)`. -/
theorem norm_inv_smul_schurComplement_sub_le (hh : h ≠ 0) :
    ‖h⁻¹ • A.schurComplement B C D - S‖ ≤
      ‖h‖⁻¹ * (‖D - h • S‖ + ‖C‖ * ‖(A.symm : F₁ →L[𝕜] E₁)‖ * ‖B‖) := by
  have : h⁻¹ • A.schurComplement B C D - S =
      h⁻¹ • ((D - h • S) - C ∘L (A.symm : F₁ →L[𝕜] E₁) ∘L B) := by
    rw [schurComplement_def, smul_sub, smul_sub, smul_sub, inv_smul_smul₀ hh]
    abel
  rw [this, norm_smul, norm_inv]
  gcongr
  exact (norm_sub_le _ _).trans (by gcongr; exact opNorm_comp_comp_le _ _ _)

variable {B C D S} {β γ δ : ℝ}

/-- **The normalized Schur complement of a pencil is `S + O(h)`.** If `‖B‖ ≤ β ‖h‖`,
`‖C‖ ≤ γ ‖h‖` and `‖D - h S‖ ≤ δ ‖h‖²` with `h ≠ 0`, then
`‖h⁻¹ (D - C A⁻¹ B) - S‖ ≤ (δ + ‖A⁻¹‖ β γ) ‖h‖`. -/
theorem norm_inv_smul_schurComplement_sub_le_mul (hh : h ≠ 0) (hB : ‖B‖ ≤ β * ‖h‖)
    (hC : ‖C‖ ≤ γ * ‖h‖) (hD : ‖D - h • S‖ ≤ δ * ‖h‖ ^ 2) :
    ‖h⁻¹ • A.schurComplement B C D - S‖ ≤
      (δ + ‖(A.symm : F₁ →L[𝕜] E₁)‖ * β * γ) * ‖h‖ := by
  have hCAB : ‖C‖ * ‖(A.symm : F₁ →L[𝕜] E₁)‖ * ‖B‖ ≤
      γ * ‖h‖ * ‖(A.symm : F₁ →L[𝕜] E₁)‖ * (β * ‖h‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) hB (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hC) (norm_nonneg _))
  refine (norm_inv_smul_schurComplement_sub_le A B C D S hh).trans ?_
  calc ‖h‖⁻¹ * (‖D - h • S‖ + ‖C‖ * ‖(A.symm : F₁ →L[𝕜] E₁)‖ * ‖B‖)
      ≤ ‖h‖⁻¹ * (δ * ‖h‖ ^ 2 + γ * ‖h‖ * ‖(A.symm : F₁ →L[𝕜] E₁)‖ * (β * ‖h‖)) := by
        gcongr
    _ = (δ + ‖(A.symm : F₁ →L[𝕜] E₁)‖ * β * γ) * ‖h‖ := by
        field_simp

variable {A}

/-- **A priori estimate for a slow block of size `h`.** An estimate `‖z‖ ≤ s ‖S z‖`
for an operator `S` within `1 / (2 s)` of the normalized Schur complement `h⁻¹ (D - C A⁻¹ B)` gives
`‖z‖ ≤ (2 s / ‖h‖) ‖(D - C A⁻¹ B) z‖`. For a pencil, `norm_inv_smul_schurComplement_sub_le_mul`
bounds the distance by `(δ + ‖A⁻¹‖ β γ) ‖h‖`. Combined with `antilipschitzWith_coprod_prod_coprod`
this is an a priori estimate for the block operator with loss `h⁻¹`. -/
theorem antilipschitzWith_schurComplement_of_antilipschitzWith {s : ℝ≥0}
    (hS : AntilipschitzWith s S) (hsmall : ‖h⁻¹ • A.schurComplement B C D - S‖ * s ≤ 1 / 2) :
    AntilipschitzWith (2 * s / ‖h‖₊) (A.schurComplement B C D) := by
  set E := h⁻¹ • A.schurComplement B C D - S
  refine ContinuousLinearMap.antilipschitz_of_bound _ fun z ↦ ?_
  -- `S z = h⁻¹ (D - C A⁻¹ B) z - E z`.
  have hSz : ‖S z‖ ≤ ‖h‖⁻¹ * ‖A.schurComplement B C D z‖ + ‖E‖ * ‖z‖ := by
    have : S z = h⁻¹ • A.schurComplement B C D z - E z := by simp [E]
    rw [this]
    exact norm_sub_le_of_le (by rw [norm_smul, norm_inv]) (E.le_opNorm z)
  have hz := hS.le_mul_norm (by simp) z
  have hs : (0 : ℝ) ≤ s := s.coe_nonneg
  have h₁ : (s : ℝ) * (‖E‖ * ‖z‖) ≤ ‖z‖ / 2 := by
    have : (s : ℝ) * (‖E‖ * ‖z‖) = ‖E‖ * s * ‖z‖ := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)]
  push_cast
  have : 2 * (s : ℝ) / ‖h‖ * ‖A.schurComplement B C D z‖ =
      2 * (s * (‖h‖⁻¹ * ‖A.schurComplement B C D z‖)) := by
    rw [div_eq_mul_inv]
    ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hSz hs]

/-- The slow component of a solution of `M x = y` is `O(h⁻¹)`: `‖h‖ ‖x₂‖ ≤ 2 ‖Q‖ ‖y₂ - C A⁻¹ y₁‖`,
from the a priori estimate for the Schur complement. -/
private theorem norm_mul_norm_snd_le_of_coprod_prod_coprod_apply_eq (hh : h ≠ 0)
    (hC : ‖C‖ ≤ γ * ‖h‖) {ε : ℝ} (hE : ‖h⁻¹ • A.schurComplement B C D - S‖ ≤ ε * ‖h‖)
    {Q : F₂ →L[𝕜] E₂} (hQ : Q ∘L S = .id 𝕜 E₂) (hsmall : ε * ‖h‖ * ‖Q‖ ≤ 1 / 2)
    {x : E₁ × E₂} {y : F₁ × F₂} (hxy : ((A : E₁ →L[𝕜] F₁).coprod B).prod (C.coprod D) x = y) :
    ‖h‖ * ‖x.2‖ ≤ 2 * ‖Q‖ * ((1 + ‖(A.symm : F₁ →L[𝕜] E₁)‖ * γ * ‖h‖) * ‖y‖) := by
  set a := ‖(A.symm : F₁ →L[𝕜] E₁)‖
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh
  have ha : 0 ≤ a := norm_nonneg _
  have hγ : 0 ≤ γ := (mul_nonneg_iff_of_pos_right hpos).1 ((norm_nonneg _).trans hC)
  have h₂ := ((coprod_prod_coprod_apply_eq_iff A B C D).1 hxy).2
  have hz : ‖y.2 - C (A.symm y.1)‖ ≤ (1 + a * γ * ‖h‖) * ‖y‖ := by
    have hCA : ‖C (A.symm y.1)‖ ≤ γ * ‖h‖ * (a * ‖y‖) :=
      (C.le_opNorm _).trans (mul_le_mul hC (((A.symm : F₁ →L[𝕜] E₁).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le y) ha)) (norm_nonneg _) (by positivity))
    calc ‖y.2 - C (A.symm y.1)‖ ≤ ‖y‖ + γ * ‖h‖ * (a * ‖y‖) :=
          norm_sub_le_of_le (norm_snd_le y) hCA
      _ = (1 + a * γ * ‖h‖) * ‖y‖ := by ring
  have hS : AntilipschitzWith ‖Q‖₊ S := ContinuousLinearMap.antilipschitz_of_bound _ fun z ↦ by
    simpa [show Q (S z) = z from DFunLike.congr_fun hQ z] using Q.le_opNorm (S z)
  have hEQ : ‖h⁻¹ • A.schurComplement B C D - S‖ * ‖Q‖₊ ≤ 1 / 2 := by
    rw [coe_nnNorm]
    exact (mul_le_mul_of_nonneg_right hE (norm_nonneg _)).trans hsmall
  have hle := (antilipschitzWith_schurComplement_of_antilipschitzWith hS hEQ).le_mul_norm
    (by simp) x.2
  rw [h₂] at hle
  push_cast at hle
  have hx₂ : ‖x.2‖ ≤ 2 * ‖Q‖ / ‖h‖ * ((1 + a * γ * ‖h‖) * ‖y‖) := hle.trans (by gcongr)
  have := mul_le_mul_of_nonneg_left hx₂ hpos.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at this

/-- The slow component of a solution of `M x = y`, for a left inverse `Q` of `S`:
`x₂ - h⁻¹ Q y₂ = -h⁻¹ Q C A⁻¹ y₁ - Q E x₂`, with `E = h⁻¹ (D - C A⁻¹ B) - S`. -/
private theorem snd_sub_inv_smul_eq_of_coprod_prod_coprod_apply_eq {Q : F₂ →L[𝕜] E₂}
    (hQ : Q ∘L S = .id 𝕜 E₂) {x : E₁ × E₂} {y : F₁ × F₂}
    (hxy : ((A : E₁ →L[𝕜] F₁).coprod B).prod (C.coprod D) x = y) :
    x.2 - h⁻¹ • Q y.2 =
      -(h⁻¹ • Q (C (A.symm y.1))) - Q ((h⁻¹ • A.schurComplement B C D - S) x.2) := by
  have h₂ := ((coprod_prod_coprod_apply_eq_iff A B C D).1 hxy).2
  have hSx : S x.2 =
      h⁻¹ • (y.2 - C (A.symm y.1)) - (h⁻¹ • A.schurComplement B C D - S) x.2 := by
    have hEx : (h⁻¹ • A.schurComplement B C D - S) x.2 =
        h⁻¹ • A.schurComplement B C D x.2 - S x.2 := rfl
    rw [hEx, h₂]
    abel
  have hQS : Q (S x.2) = x.2 := DFunLike.congr_fun hQ x.2
  calc x.2 - h⁻¹ • Q y.2 = Q (S x.2) - h⁻¹ • Q y.2 := by rw [hQS]
    _ = Q (h⁻¹ • (y.2 - C (A.symm y.1)) - (h⁻¹ • A.schurComplement B C D - S) x.2) -
        h⁻¹ • Q y.2 := by rw [hSx]
    _ = _ := by
      rw [Q.map_sub, Q.map_smul, Q.map_sub, smul_sub]
      abel

/-- **The leading term of the inverse of a block operator with a slow block of size `h`.** Let
`h ≠ 0`, `‖B‖ ≤ β ‖h‖` and `‖C‖ ≤ γ ‖h‖`, and let `Q` be a left inverse of an operator `S` with
`‖h⁻¹ (D - C A⁻¹ B) - S‖ ≤ ε ‖h‖` and `ε ‖h‖ ‖Q‖ ≤ 1 / 2`; for a pencil,
`norm_inv_smul_schurComplement_sub_le_mul` gives `ε = δ + ‖A⁻¹‖ β γ`. Then every solution of
`M x = y` for the block operator `M = (A B; C D)` has a fast component bounded uniformly in `h`,

`‖x₁‖ ≤ a (1 + 2 β ‖Q‖ (1 + a γ ‖h‖)) ‖y‖`,

and a slow component equal to `h⁻¹ Q y₂` up to a term bounded uniformly in `h`,

`‖x₂ - h⁻¹ Q y₂‖ ≤ ‖Q‖ (a γ + 2 ‖Q‖ ε (1 + a γ ‖h‖)) ‖y‖`,

where `a = ‖A⁻¹‖`. -/
theorem norm_fst_le_and_norm_snd_sub_inv_smul_le_of_coprod_prod_coprod_apply_eq (hh : h ≠ 0)
    (hB : ‖B‖ ≤ β * ‖h‖) (hC : ‖C‖ ≤ γ * ‖h‖) {ε : ℝ}
    (hE : ‖h⁻¹ • A.schurComplement B C D - S‖ ≤ ε * ‖h‖) {Q : F₂ →L[𝕜] E₂}
    (hQ : Q ∘L S = .id 𝕜 E₂) (hsmall : ε * ‖h‖ * ‖Q‖ ≤ 1 / 2)
    {x : E₁ × E₂} {y : F₁ × F₂} (hxy : ((A : E₁ →L[𝕜] F₁).coprod B).prod (C.coprod D) x = y) :
    ‖x.1‖ ≤ ‖(A.symm : F₁ →L[𝕜] E₁)‖ *
        (1 + 2 * β * ‖Q‖ * (1 + ‖(A.symm : F₁ →L[𝕜] E₁)‖ * γ * ‖h‖)) * ‖y‖ ∧
      ‖x.2 - h⁻¹ • Q y.2‖ ≤ ‖Q‖ * (‖(A.symm : F₁ →L[𝕜] E₁)‖ * γ +
        2 * ‖Q‖ * ε * (1 + ‖(A.symm : F₁ →L[𝕜] E₁)‖ * γ * ‖h‖)) * ‖y‖ := by
  set a := ‖(A.symm : F₁ →L[𝕜] E₁)‖
  set q := ‖Q‖
  set E := h⁻¹ • A.schurComplement B C D - S
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh
  have ha : 0 ≤ a := norm_nonneg _
  have hβ : 0 ≤ β := (mul_nonneg_iff_of_pos_right hpos).1 ((norm_nonneg _).trans hB)
  have hγ : 0 ≤ γ := (mul_nonneg_iff_of_pos_right hpos).1 ((norm_nonneg _).trans hC)
  have hε : 0 ≤ ε := (mul_nonneg_iff_of_pos_right hpos).1 ((norm_nonneg _).trans hE)
  have hx₂ := norm_mul_norm_snd_le_of_coprod_prod_coprod_apply_eq hh hC hE hQ hsmall hxy
  constructor
  · -- The fast component `x₁ = A⁻¹ (y₁ - B x₂)`.
    rw [((coprod_prod_coprod_apply_eq_iff A B C D).1 hxy).1]
    have hBx : ‖B x.2‖ ≤ β * (2 * q * ((1 + a * γ * ‖h‖) * ‖y‖)) :=
      (B.le_opNorm _).trans (by
        calc ‖B‖ * ‖x.2‖ ≤ β * ‖h‖ * ‖x.2‖ := by gcongr
          _ = β * (‖h‖ * ‖x.2‖) := by ring
          _ ≤ _ := by gcongr)
    calc ‖A.symm (y.1 - B x.2)‖ ≤ a * ‖y.1 - B x.2‖ := (A.symm : F₁ →L[𝕜] E₁).le_opNorm _
      _ ≤ a * (‖y‖ + β * (2 * q * ((1 + a * γ * ‖h‖) * ‖y‖))) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_of_le (norm_fst_le y) hBx) ha
      _ = a * (1 + 2 * β * q * (1 + a * γ * ‖h‖)) * ‖y‖ := by ring
  · -- The slow component `x₂ - h⁻¹ Q y₂ = -h⁻¹ Q C A⁻¹ y₁ - Q E x₂`.
    have hT₁ : ‖h⁻¹ • Q (C (A.symm y.1))‖ ≤ q * (a * γ) * ‖y‖ := by
      rw [norm_smul, norm_inv]
      calc ‖h‖⁻¹ * ‖Q (C (A.symm y.1))‖ ≤ ‖h‖⁻¹ * (q * (γ * ‖h‖ * (a * ‖y‖))) := by
            gcongr
            refine (Q.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((C.le_opNorm _).trans ?_) (norm_nonneg Q))
            exact mul_le_mul hC (((A.symm : F₁ →L[𝕜] E₁).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_fst_le y) ha)) (norm_nonneg _) (by positivity)
        _ = q * (a * γ) * ‖y‖ := by
            field_simp
    have hT₂ : ‖Q (E x.2)‖ ≤ q * (2 * q * ε * (1 + a * γ * ‖h‖)) * ‖y‖ := by
      calc ‖Q (E x.2)‖ ≤ q * (ε * ‖h‖ * ‖x.2‖) :=
            (Q.le_opNorm _).trans (by gcongr; exact (E.le_opNorm _).trans (by gcongr))
        _ = q * ε * (‖h‖ * ‖x.2‖) := by ring
        _ ≤ q * ε * (2 * q * ((1 + a * γ * ‖h‖) * ‖y‖)) := by gcongr
        _ = q * (2 * q * ε * (1 + a * γ * ‖h‖)) * ‖y‖ := by ring
    rw [snd_sub_inv_smul_eq_of_coprod_prod_coprod_apply_eq hQ hxy]
    calc ‖-(h⁻¹ • Q (C (A.symm y.1))) - Q (E x.2)‖
        ≤ q * (a * γ) * ‖y‖ + q * (2 * q * ε * (1 + a * γ * ‖h‖)) * ‖y‖ :=
          norm_sub_le_of_le ((norm_neg _).le.trans hT₁) hT₂
      _ = q * (a * γ + 2 * q * ε * (1 + a * γ * ‖h‖)) * ‖y‖ := by ring

end Seminormed

section Complete

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [CompleteSpace F₂]
  {A : E₁ ≃L[𝕜] F₁} {B : E₂ →L[𝕜] F₁} {C : E₁ →L[𝕜] F₂} {D : E₂ →L[𝕜] F₂} {S : E₂ →L[𝕜] F₂}
  {h : 𝕜}

/-- **Right inverse of the Schur complement of a slow block of size `h`.** Let `F₂` be complete
and `Q` a right inverse of an operator `S` with
`‖h⁻¹ (D - C A⁻¹ B) - S‖ ‖Q‖ ≤ 1 / 2`. Then the Schur complement `D - C A⁻¹ B` has a right
inverse `Q'` with `‖h‖ ‖Q'‖ ≤ 2 ‖Q‖`: `h⁻¹` times a right inverse of the normalized Schur
complement obtained from `Q` by a Neumann series. -/
theorem exists_rightInverse_schurComplement_of_rightInverse {Q : F₂ →L[𝕜] E₂}
    (hQ : S ∘L Q = .id 𝕜 F₂)
    (hsmall : ‖h⁻¹ • A.schurComplement B C D - S‖ * ‖Q‖ ≤ 1 / 2) :
    ∃ Q' : F₂ →L[𝕜] E₂, A.schurComplement B C D ∘L Q' = .id 𝕜 F₂ ∧ ‖h‖ * ‖Q'‖ ≤ 2 * ‖Q‖ := by
  obtain ⟨Q₁, hQ₁, hn⟩ :=
    ContinuousLinearMap.exists_rightInverse_of_norm_sub_mul_le_half hQ _ hsmall
  refine ⟨h⁻¹ • Q₁, ?_, ?_⟩
  · rw [comp_smul, ← smul_comp]
    exact hQ₁
  · rw [norm_smul, norm_inv, ← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg Q₁) mul_inv_le_one).trans hn

/-- **Right inverse of a block operator with a slow block of size `h`.** Let `‖B‖ ≤ β ‖h‖`,
`‖C‖ ≤ γ ‖h‖`, `F₂` complete, and `Q` a right inverse of an operator `S` with
`‖h⁻¹ (D - C A⁻¹ B) - S‖ ‖Q‖ ≤ 1 / 2`. Then the block operator `(A B; C D)` has a right inverse
`R` with `‖h‖ ‖R‖ ≤ (a ‖h‖ + 2 ‖Q‖) (1 + a β ‖h‖) (1 + a γ ‖h‖)`, where `a = ‖A⁻¹‖`: its norm
grows at most like `h⁻¹`. -/
theorem exists_rightInverse_coprod_prod_coprod_of_rightInverse {β γ : ℝ}
    (hB : ‖B‖ ≤ β * ‖h‖) (hC : ‖C‖ ≤ γ * ‖h‖) {Q : F₂ →L[𝕜] E₂} (hQ : S ∘L Q = .id 𝕜 F₂)
    (hsmall : ‖h⁻¹ • A.schurComplement B C D - S‖ * ‖Q‖ ≤ 1 / 2) :
    ∃ R : F₁ × F₂ →L[𝕜] E₁ × E₂,
      ((A : E₁ →L[𝕜] F₁).coprod B).prod (C.coprod D) ∘L R = .id 𝕜 (F₁ × F₂) ∧
        ‖h‖ * ‖R‖ ≤ (‖(A.symm : F₁ →L[𝕜] E₁)‖ * ‖h‖ + 2 * ‖Q‖) *
          (1 + ‖(A.symm : F₁ →L[𝕜] E₁)‖ * β * ‖h‖) *
            (1 + ‖(A.symm : F₁ →L[𝕜] E₁)‖ * γ * ‖h‖) := by
  set a := ‖(A.symm : F₁ →L[𝕜] E₁)‖
  obtain ⟨Q', hQ', hnorm⟩ := exists_rightInverse_schurComplement_of_rightInverse hQ hsmall
  obtain ⟨R, hR, hRnorm⟩ := exists_rightInverse_coprod_prod_coprod A B C D hQ'
  refine ⟨R, hR, ?_⟩
  have hb : 1 + a * ‖B‖ ≤ 1 + a * β * ‖h‖ := by
    rw [mul_assoc]; gcongr
  have hc : 1 + a * ‖C‖ ≤ 1 + a * γ * ‖h‖ := by
    rw [mul_assoc]; gcongr
  have hb₀ : 0 ≤ 1 + a * ‖B‖ := by positivity
  have hc₀ : 0 ≤ 1 + a * ‖C‖ := by positivity
  have h₁ : a * ‖h‖ + ‖h‖ * ‖Q'‖ ≤ a * ‖h‖ + 2 * ‖Q‖ := by linarith
  calc ‖h‖ * ‖R‖ ≤ ‖h‖ * ((a + ‖Q'‖) * (1 + a * ‖B‖) * (1 + a * ‖C‖)) := by gcongr
    _ = (a * ‖h‖ + ‖h‖ * ‖Q'‖) * (1 + a * ‖B‖) * (1 + a * ‖C‖) := by ring
    _ ≤ (a * ‖h‖ + 2 * ‖Q‖) * (1 + a * β * ‖h‖) * (1 + a * γ * ‖h‖) :=
        mul_le_mul (mul_le_mul h₁ hb hb₀ (by positivity)) hc hc₀
          (mul_nonneg (by positivity) (hb₀.trans hb))

/-- **Invertibility of a block operator with a slow block of size `h`.** Let `F₂` be complete,
and let `S` be invertible with inverse `Q` and `‖h⁻¹ (D - C A⁻¹ B) - S‖ ‖Q‖ ≤ 1 / 2`.
Then the block operator `(A B; C D)` is invertible. When the coupling blocks are `O(h)`, its
inverse is described, up to terms bounded uniformly in `h`, by
`norm_fst_le_and_norm_snd_sub_inv_smul_le_of_coprod_prod_coprod_apply_eq`. -/
theorem isInvertible_coprod_prod_coprod_of_leftInverse_of_rightInverse {Q : F₂ →L[𝕜] E₂}
    (hQS : Q ∘L S = .id 𝕜 E₂) (hSQ : S ∘L Q = .id 𝕜 F₂)
    (hsmall : ‖h⁻¹ • A.schurComplement B C D - S‖ * ‖Q‖ ≤ 1 / 2) :
    (((A : E₁ →L[𝕜] F₁).coprod B).prod (C.coprod D)).IsInvertible := by
  rw [isInvertible_coprod_prod_coprod_iff]
  -- The Schur complement is injective by the a priori estimate, and has a right inverse.
  have hS : AntilipschitzWith ‖Q‖₊ S := ContinuousLinearMap.antilipschitz_of_bound _ fun z ↦ by
    simpa [show Q (S z) = z from DFunLike.congr_fun hQS z] using Q.le_opNorm (S z)
  have hinj := (antilipschitzWith_schurComplement_of_antilipschitzWith hS
    (by rwa [coe_nnNorm])).injective
  obtain ⟨Q', hQ', -⟩ := exists_rightInverse_schurComplement_of_rightInverse hSQ hsmall
  have hleft : Q' ∘L A.schurComplement B C D = .id 𝕜 E₂ :=
    ContinuousLinearMap.ext fun z ↦ hinj (DFunLike.congr_fun hQ' (A.schurComplement B C D z))
  exact ⟨ofContinuousLinearMap _ Q' hQ' hleft, rfl⟩

end Complete

end ContinuousLinearEquiv
