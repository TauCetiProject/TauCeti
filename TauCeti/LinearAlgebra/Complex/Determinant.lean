/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Real determinants of complex and real-linear maps

The real determinant of a real-linear endomorphism of the complex plane is the two-by-two
determinant of its values at `1` and `I` in the basis `(1,I)`.

The real determinant of a complex-linear endomorphism of a complex module is the squared modulus
of its complex determinant (`LinearMap.det_restrictScalars_eq_normSq`, and
`LinearMap.abs_det_restrictScalars_eq_normSq` for its absolute value). In particular it is
nonnegative, and positive for complex-linear automorphisms; this is why complex-linear maps
preserve real orientations. On a finite-dimensional complex vector space it is positive exactly
for the injective complex-linear endomorphisms
(`LinearMap.det_restrictScalars_pos_iff_injective`).

Two complex numbers `ω₁`, `ω₂` are linearly independent over `ℝ` exactly when their real
determinant, the oriented area `Im (conj ω₁ ω₂)` of the parallelogram they span, is nonzero
(`TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero`), equivalently when the complex matrix
`(ω₁, conj ω₁; ω₂, conj ω₂)` is invertible, its determinant being `-2 i Im (conj ω₁ ω₂)`
(`TauCeti.linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero`). Passing to the real
combinations `a ω₁ + b ω₂`, `c ω₁ + d ω₂` multiplies this oriented area by the determinant
`a d - b c` (`TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add`), so a change of basis with
nonzero determinant keeps the pair independent
(`TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add_ne_zero`). Oriented areas also give the
coordinates of any `x` in the frame `u, v` (`TauCeti.im_mul_conj_mul`).

For a real-linear map `L : E → ℂ` on a complex module, the oriented area
`Im (conj (L ξ) L (I • ξ))` is the real determinant of `w ↦ L (w • ξ)`, the restriction of `L` to
the complex line through `ξ`. If `L` is onto and its kernel is not a complex subspace, this area
is negative for some `ξ`. The same holds with any real endomorphism `A` of `E` in place of
multiplication by `I` (`TauCeti.exists_im_conj_mul_apply_neg`); if `A² = -1` and the kernel is
stable under `A`, the area `Im (conj (L v) L (A v))` is nonzero whenever `L v ≠ 0`
(`TauCeti.im_conj_mul_apply_ne_zero`). For a real-linear map `L` of `ℂ` itself, the oriented area
of the images of `c` and `I c` is `det L` times `|c|²`
(`LinearMap.im_conj_apply_mul_apply_I_mul`); for `c = 1` this computes `det L` from `L 1` and
`L I` (`LinearMap.det_eq_im_conj_apply_one_mul_apply_I`). Consequently, if `E` is split into two
copies of `ℂ` by `Du` and `W` intertwining `I` with some `J₀`, a real-linear `L : E → ℂ` vanishing
on the line `Du` whose oriented area at some vector is positive has positive determinant on the
normal line `W` (`TauCeti.det_comp_pos_of_im_conj_mul_pos`).

## Provenance

`TauCeti.im_mul_conj_mul` is adapted from `New.riemannForm_periods_mul_eq_sub` (file
`src/Lib/CM/Sigma/Basic.lean`) in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There it is stated for the Riemann form of a period
pair; here it is the underlying identity for arbitrary `u, v, x ∈ ℂ`.

`TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero` specialises Mathlib's basis-determinant
criterion `Module.Basis.is_basis_iff_det` to `Complex.basisOneI`, identifying that determinant with
Mathlib's oriented area `Complex.areaForm`.
-/

public section

namespace LinearMap

/-- The real determinant of a map on the complex plane, expressed in the basis `(1,I)`. -/
theorem det_complex (L : ℂ →ₗ[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- The real determinant of a complex-linear endomorphism is the squared modulus of its complex
determinant. -/
theorem det_restrictScalars_eq_normSq (f : E →ₗ[ℂ] E) :
    (f.restrictScalars ℝ).det = Complex.normSq f.det := by
  rw [det_restrictScalars, Algebra.norm_complex_apply]

/-- The absolute value of the real determinant of a complex-linear endomorphism is the squared
modulus of its complex determinant. -/
theorem abs_det_restrictScalars_eq_normSq (f : E →ₗ[ℂ] E) :
    |(f.restrictScalars ℝ).det| = Complex.normSq f.det := by
  rw [det_restrictScalars_eq_normSq, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- The real determinant of a complex-linear endomorphism is nonnegative. -/
theorem det_restrictScalars_nonneg (f : E →ₗ[ℂ] E) : 0 ≤ (f.restrictScalars ℝ).det := by
  rw [det_restrictScalars_eq_normSq]
  exact Complex.normSq_nonneg _

/-- A complex-linear endomorphism with nonzero complex determinant has positive real
determinant. -/
theorem det_restrictScalars_pos {f : E →ₗ[ℂ] E} (hf : f.det ≠ 0) :
    0 < (f.restrictScalars ℝ).det := by
  rw [det_restrictScalars_eq_normSq]
  exact Complex.normSq_pos.mpr hf

/-- A complex-linear endomorphism of a finite-dimensional complex vector space has positive real
determinant exactly when it is injective. -/
theorem det_restrictScalars_pos_iff_injective [Module.Finite ℂ E] {f : E →ₗ[ℂ] E} :
    0 < (f.restrictScalars ℝ).det ↔ Function.Injective f := by
  rw [det_restrictScalars_eq_normSq, Complex.normSq_pos, ne_eq, det_eq_zero_iff_ker_ne_bot,
    not_not, ker_eq_bot]

/-- Negating a real-linear endomorphism of a complex module does not change its real
determinant, because the real dimension is even. -/
theorem det_neg_of_complex (f : E →ₗ[ℝ] E) : (-f).det = f.det := by
  rw [← neg_one_smul ℝ f, det_smul, TauCeti.finrank_real_eq_two_mul_finrank_complex,
    (even_two_mul _).neg_one_pow, one_mul]

end LinearMap

namespace LinearEquiv

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- A complex-linear automorphism has positive real determinant. -/
theorem det_restrictScalars_pos (f : E ≃ₗ[ℂ] E) :
    0 < LinearMap.det (f.restrictScalars ℝ : E →ₗ[ℝ] E) :=
  LinearMap.det_restrictScalars_pos (f := (f : E →ₗ[ℂ] E)) f.isUnit_det'.ne_zero

end LinearEquiv

namespace TauCeti

open Complex ComplexConjugate

attribute [local instance] Complex.finrank_real_complex_fact

/-- Two complex numbers `ω₁`, `ω₂` are linearly independent over `ℝ` exactly when the oriented
area `Im (conj ω₁ ω₂)` of the parallelogram they span is nonzero. -/
theorem linearIndependent_pair_iff_im_conj_mul_ne_zero {ω₁ ω₂ : ℂ} :
    LinearIndependent ℝ ![ω₁, ω₂] ↔ (conj ω₁ * ω₂).im ≠ 0 := by
  -- The basis-determinant criterion `Module.Basis.is_basis_iff_det` for `Complex.basisOneI`,
  -- whose determinant is the oriented area by `Complex.areaForm`; spanning follows from
  -- independence by `LinearIndependent.span_eq_top_of_card_eq_finrank`.
  have hD : basisOneI.det ![ω₁, ω₂] = (conj ω₁ * ω₂).im := by
    rw [← Complex.areaForm, Complex.orientation.areaForm_to_volumeForm,
      Complex.orientation.volumeForm_robust orthonormalBasisOneI rfl, toBasis_orthonormalBasisOneI]
  rw [← hD, ← isUnit_iff_ne_zero, ← Module.Basis.is_basis_iff_det, and_iff_left_of_imp]
  exact fun h ↦ h.span_eq_top_of_card_eq_finrank (by simp)

/-- Two complex numbers `ω₁`, `ω₂` are linearly independent over `ℝ` exactly when the complex
matrix `(ω₁, conj ω₁; ω₂, conj ω₂)` is invertible: its determinant `ω₁ conj ω₂ - conj ω₁ ω₂` is
`-2 i Im (conj ω₁ ω₂)`. -/
theorem linearIndependent_pair_iff_mul_conj_sub_conj_mul_ne_zero {ω₁ ω₂ : ℂ} :
    LinearIndependent ℝ ![ω₁, ω₂] ↔ ω₁ * conj ω₂ - conj ω₁ * ω₂ ≠ 0 := by
  have h : ω₁ * conj ω₂ - conj ω₁ * ω₂ = -(2 * I * (conj ω₁ * ω₂).im) := by
    rw [two_mul_I_mul_im_conj_mul]
    ring
  rw [linearIndependent_pair_iff_im_conj_mul_ne_zero, h, neg_ne_zero, mul_ne_zero_iff,
    ofReal_ne_zero]
  simp [I_ne_zero]

/-- Swapping which factor is conjugated negates the imaginary part:
`Im (u conj v) = -Im (conj u v)`. -/
theorem im_mul_conj_eq_neg_im_conj_mul (u v : ℂ) : (u * conj v).im = -(conj u * v).im := by
  rw [← conj_im, map_mul, conj_conj]

/-- **Coordinates by oriented areas.** For `u, v, x ∈ ℂ`:
`Im (u conj v) x = Im (x conj v) u - Im (x conj u) v`. -/
theorem im_mul_conj_mul (u v x : ℂ) :
    ((u * conj v).im : ℂ) * x = (x * conj v).im * u - (x * conj u).im * v := by
  apply Complex.ext <;> simp <;> ring

/-- **The orientation of a change of basis.** For real numbers `a, b, c, d`,
`Im (conj (a ω₁ + b ω₂) (c ω₁ + d ω₂)) = (a d - b c) Im (conj ω₁ ω₂)`. -/
theorem im_conj_ofReal_mul_add_mul_ofReal_mul_add {ω₁ ω₂ : ℂ} (a b c d : ℝ) :
    (conj (a * ω₁ + b * ω₂) * (c * ω₁ + d * ω₂)).im = (a * d - b * c) * (conj ω₁ * ω₂).im := by
  simp only [← real_smul]
  rw [← Complex.areaForm, ← Complex.areaForm]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Orientation.areaForm_apply_self]
  rw [Complex.orientation.areaForm_swap ω₂ ω₁]
  ring

/-- **A change of basis keeps a basis linearly independent.** If `ω₁, ω₂` are linearly
independent over `ℝ` and the real numbers `a, b, c, d` satisfy `a d - b c ≠ 0`, then
`a ω₁ + b ω₂` and `c ω₁ + d ω₂` are linearly independent over `ℝ`. -/
theorem im_conj_ofReal_mul_add_mul_ofReal_mul_add_ne_zero {ω₁ ω₂ : ℂ}
    (hω : (conj ω₁ * ω₂).im ≠ 0) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (conj (a * ω₁ + b * ω₂) * (c * ω₁ + d * ω₂)).im ≠ 0 := by
  rw [im_conj_ofReal_mul_add_mul_ofReal_mul_add]
  exact mul_ne_zero hdet hω

section RealLinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : E →ₗ[ℝ] ℂ} {A : E →ₗ[ℝ] E}

/-- **A real-linear map onto `ℂ` whose kernel is not stable under `A` reverses some pair
`ξ, A ξ`.** Let `L : E → ℂ` be real-linear and onto, let `A` be an endomorphism of `E`, for instance
multiplication by `i` or an almost complex structure at a point, and let `k` be a vector of the
kernel of `L` with `L (A k) ≠ 0`. Then some `ξ` has negative oriented area
`Im (conj (L ξ) L (A ξ)) < 0`. When `A` is multiplication by `i`, this says that the restriction of
`L` to the complex line through `ξ`, the map `w ↦ L (w • ξ)`, reverses the orientation of `ℂ`. -/
theorem exists_im_conj_mul_apply_neg (hL : Function.Surjective L) {k : E}
    (hk : L k = 0) (hAk : L (A k) ≠ 0) : ∃ ξ, (conj (L ξ) * L (A ξ)).im < 0 := by
  -- Along `ξ = k + t η`, with `L η = I L (A k)`, the oriented area is
  -- `-t |L (A k)|² + O(t²)`, which is negative for small `t > 0`.
  set w := L (A k)
  obtain ⟨η, hη⟩ := hL (I * w)
  set s := L (A η)
  set n := w.re ^ 2 + w.im ^ 2
  set c := w.re * s.re + w.im * s.im
  have hn : 0 < n := by
    have : w.re ≠ 0 ∨ w.im ≠ 0 := by
      by_contra! h
      exact hAk (Complex.ext h.1 h.2)
    rcases this with h | h <;> positivity
  -- The step `t = n / (|c| + 1)` makes the quadratic term smaller than the linear one.
  set t := n / (|c| + 1)
  have ht : 0 < t := by positivity
  have htc : t * |c| < n := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  refine ⟨k + t • η, ?_⟩
  have h1 : L (k + t • η) = (t : ℂ) * (I * w) := by
    rw [map_add, L.map_smul t η, hk, hη, zero_add, Complex.real_smul]
  have h2 : L (A (k + t • η)) = w + (t : ℂ) * s := by
    rw [map_add, map_add, A.map_smul t η, L.map_smul t (A η), Complex.real_smul]
  rw [h1, h2]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [neg_abs_le c, mul_pos ht ht,
    mul_le_mul_of_nonneg_left (neg_abs_le c) (mul_pos ht ht).le]

/-- **A real-linear map to `ℂ` whose kernel is a complex subspace is nondegenerate on the complex
lines outside it.** Let `A² = -1` on `E` and let the kernel of the real-linear map `L : E → ℂ` be
stable under `A`. If `L v ≠ 0`, then `L v` and `L (A v)` span `ℂ`: their oriented area
`Im (conj (L v) L (A v))` is nonzero. -/
theorem im_conj_mul_apply_ne_zero (hA : ∀ v, A (A v) = -v) (hker : ∀ k, L k = 0 → L (A k) = 0)
    {v : E} (hv : L v ≠ 0) : (conj (L v) * L (A v)).im ≠ 0 := by
  intro h
  -- Otherwise `L (A v) = c L v` with `c` real, so `A v - c v`, and with it `(1 + c²) v`, is in the
  -- kernel.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, L (A v) = c • L v := by
    refine ⟨(conj (L v) * L (A v)).re / normSq (L v), ?_⟩
    have hn : (normSq (L v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (normSq_pos.2 hv).ne'
    have hre : (((conj (L v) * L (A v)).re : ℝ) : ℂ) = conj (L v) * L (A v) :=
      Complex.ext (by simp) (by rw [h, ofReal_im])
    rw [real_smul, ofReal_div, hre, div_mul_eq_mul_div, eq_div_iff hn, ← mul_conj]
    ring
  have hk := hker (A v - c • v) (by rw [map_sub, L.map_smul, hc, sub_self])
  rw [map_sub, hA, A.map_smul, map_sub, map_neg, L.map_smul, hc, smul_smul] at hk
  have h' : (-(1 + c * c)) • L v = 0 := by
    rw [← hk]
    module
  exact (smul_ne_zero (by nlinarith [mul_self_nonneg c]) hv) h'

end RealLinear

end TauCeti

namespace LinearMap

open Complex ComplexConjugate

/-- **The oriented area of the image of a complex line.** For a real-linear map `L` of the complex
plane and `c ∈ ℂ`, the oriented area `Im (conj (L c) L (I c))` of the images of `c` and `I c` is
`det L` times `|c|²`. -/
theorem im_conj_apply_mul_apply_I_mul (L : ℂ →ₗ[ℝ] ℂ) (c : ℂ) :
    (conj (L c) * L (I * c)).im = L.det * normSq c := by
  -- Write `c` and `I c` in the basis `(1, I)` and change the basis of the pair `(L 1, L I)`.
  have h₁ : L c = c.re * L 1 + c.im * L I := by
    simp only [← real_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h₂ : L (I * c) = ((-c.im : ℝ) : ℂ) * L 1 + c.re * L I := by
    simp only [← real_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h₁, h₂, TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add, det_complex, normSq_apply]
  simp only [mul_im, conj_re, conj_im]
  ring

/-- The real determinant of a map of the complex plane is the oriented area
`Im (conj (L 1) L I)` of the images of `1` and `I`. -/
theorem det_eq_im_conj_apply_one_mul_apply_I (L : ℂ →ₗ[ℝ] ℂ) : L.det = (conj (L 1) * L I).im := by
  simpa using (L.im_conj_apply_mul_apply_I_mul 1).symm

end LinearMap

namespace TauCeti

open Complex ComplexConjugate

/-- **The orientation of the normal part of a map vanishing on a line.** Let `Du, W : ℂ → E` be
real-linear with `(s, c) ↦ Du s + W c` onto and carrying multiplication by `I` to `J₀`. If a
real-linear `L : E → ℂ` vanishes on the line `Du` and carries `n` and `J₀ n` to a positive basis
of `ℂ`, `Im (conj (L n) L (J₀ n)) > 0`, for some `n` (necessarily off that line), then its normal
part `L ∘ W` preserves orientation. -/
theorem det_comp_pos_of_im_conj_mul_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Du W : ℂ →ₗ[ℝ] E} {J₀ : E →ₗ[ℝ] E} (hDuW : Function.Surjective (Du.coprod W))
    (hJ : ∀ p : ℂ × ℂ, Du.coprod W (I • p) = J₀ (Du.coprod W p)) {L : E →ₗ[ℝ] ℂ}
    (hL : L ∘ₗ Du = 0) {n : E} (hLn : 0 < (conj (L n) * L (J₀ n)).im) : 0 < (L ∘ₗ W).det := by
  obtain ⟨⟨s, c⟩, rfl⟩ := hDuW n
  have hLDu (t : ℂ) : L (Du t) = 0 := by simpa using LinearMap.congr_fun hL t
  rw [← hJ] at hLn
  simp only [LinearMap.coprod_apply, map_add, hLDu, zero_add, Prod.smul_snd, smul_eq_mul] at hLn
  have h := (L ∘ₗ W).im_conj_apply_mul_apply_I_mul c
  simp only [LinearMap.comp_apply] at h
  rw [h] at hLn
  exact pos_of_mul_pos_left hLn (Complex.normSq_nonneg c)

end TauCeti
