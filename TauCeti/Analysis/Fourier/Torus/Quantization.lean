/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Left quantization on the torus

The left quantization on the torus `𝕋ᵈ = ℝᵈ / ℤᵈ` (`UnitAddTorus d`) of a symbol `a(x, k)`,
continuous in `x ∈ 𝕋ᵈ` and indexed by the frequency `k ∈ ℤᵈ`, acts on trigonometric polynomials
`∑ₖ u(k) e_k`, with finitely supported coefficients `u` and the Fourier modes
`e_k = UnitAddTorus.mFourier k`, by `Op(a) e_k = a(·, k) e_k`. When `a` does not depend on `x`
this is the Fourier multiplier `TauCeti.UnitAddTorus.fourierMultiplier` restricted to
trigonometric polynomials; here the symbol may depend on `x` and need not be bounded in `k`.

For a symbol `b(k) e_ν(x)` with one spatial frequency `ν`, the formal adjoint of `Op(a)` for the
`L²` pairing is the quantization of `conj (b (k - ν)) e_{-ν}(x)`: the frequency at which `b` is
evaluated is shifted by `ν` (`TauCeti.UnitAddTorus.inner_quantize_smul_mFourier`).

## Main declarations

* `TauCeti.UnitAddTorus.quantize`: the left quantization of a symbol on trigonometric
  polynomials.
* `TauCeti.UnitAddTorus.quantize_single`: `Op(a) e_k = a(·, k) e_k`.
* `TauCeti.UnitAddTorus.inner_toLp_mFourier`: the Fourier modes are orthonormal in `L²(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.inner_quantize_smul_mFourier`: the formal adjoint of a symbol with one
  spatial frequency.

## References

* M. Ruzhansky and V. Turunen, *Pseudo-Differential Operators and Symmetries*, Birkhäuser, 2010,
  Chapter 4 (toroidal quantization of symbols on the torus).
-/

public section

noncomputable section

open MeasureTheory _root_.UnitAddTorus
open scoped InnerProductSpace

namespace TauCeti.UnitAddTorus

-- Mathlib states the orthonormality of the Fourier modes `UnitAddTorus.orthonormal_mFourier` for
-- the product of the Haar probability measures on the circle factors, given by this instance.
-- It is scoped, together with the next instance, so that users of the `L²` statements below get
-- the same measure with `open scoped TauCeti.UnitAddTorus`.
attribute [scoped instance 2000] instMeasureSpaceUnitAddCircle

-- Mathlib records that this measure is a probability measure only with a file-local instance.
scoped instance torusQuantizationIsProbabilityMeasureVolume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The inclusion `C(𝕋ᵈ, ℂ) → L²(𝕋ᵈ)`. -/
local notation "ι" => ContinuousMap.toLp (E := ℂ) 2 volume ℂ

variable {d : Type*} [Fintype d]

/-- The Fourier modes are orthonormal in `L²(𝕋ᵈ)`: `⟪e_j, e_k⟫ = δ_{jk}`. -/
@[simp]
theorem inner_toLp_mFourier (j k : d → ℤ) :
    ⟪ι (mFourier j), ι (mFourier k)⟫_ℂ = if j = k then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_mFourier j k

/-- The **left quantization on the torus** `𝕋ᵈ = ℝᵈ / ℤᵈ` of a symbol `a(x, k)`, continuous in
`x ∈ 𝕋ᵈ` and indexed by the frequency `k ∈ ℤᵈ`, acting on trigonometric polynomials: the
polynomial `∑ₖ u(k) e_k`, with finitely supported coefficients `u` and the Fourier modes
`e_k = UnitAddTorus.mFourier k`, is sent to `Op(a) u = ∑ₖ u(k) a(·, k) e_k`. So
`Op(a) e_k = a(·, k) e_k` (`quantize_single`), and `Op(1) u` is the polynomial itself. -/
def quantize (a : (d → ℤ) → C(UnitAddTorus d, ℂ)) :
    ((d → ℤ) →₀ ℂ) →ₗ[ℂ] C(UnitAddTorus d, ℂ) :=
  Finsupp.linearCombination ℂ fun k ↦ a k * mFourier k

/-- `Op(a)` sends the trigonometric polynomial `∑ₖ u(k) e_k` to `∑ₖ u(k) a(·, k) e_k`. -/
theorem quantize_apply (a : (d → ℤ) → C(UnitAddTorus d, ℂ)) (u : (d → ℤ) →₀ ℂ) :
    quantize a u = u.sum fun k c ↦ c • (a k * mFourier k) :=
  Finsupp.linearCombination_apply ..

/-- `Op(a)` sends the multiple `c e_k` of a Fourier mode to `c a(·, k) e_k`. -/
@[simp]
theorem quantize_single (a : (d → ℤ) → C(UnitAddTorus d, ℂ)) (k : d → ℤ) (c : ℂ) :
    quantize a (Finsupp.single k c) = c • (a k * mFourier k) :=
  Finsupp.linearCombination_single ..

/-- `Op(1)` sends finitely supported coefficients to their trigonometric polynomial. -/
theorem quantize_one_single (k : d → ℤ) (c : ℂ) :
    quantize 1 (Finsupp.single k c) = c • mFourier k := by
  rw [quantize_single, Pi.one_apply, one_mul]

/-- A symbol `b(k) e_ν(x)` with the single spatial frequency `ν` sends the mode `e_k` to the
mode `e_{ν + k}`. -/
theorem quantize_smul_mFourier_single (ν : d → ℤ) (b : (d → ℤ) → ℂ) (k : d → ℤ) (c : ℂ) :
    quantize (fun k ↦ b k • mFourier ν) (Finsupp.single k c) =
      (c * b k) • mFourier (ν + k) := by
  rw [quantize_single, smul_mul_assoc, smul_smul]
  congr 1
  ext x
  simp [mFourier_add]

/-- **The formal adjoint of a symbol with one spatial frequency.** For the `L²` pairing of
trigonometric polynomials, the formal adjoint of the left quantization of `b(k) e_ν(x)` is the
left quantization of `conj (b (k - ν)) e_{-ν}(x)`: the frequency at which `b` is evaluated is
shifted by `ν`. -/
theorem inner_quantize_smul_mFourier (ν : d → ℤ) (b : (d → ℤ) → ℂ)
    (u v : (d → ℤ) →₀ ℂ) :
    ⟪ι (quantize (fun k ↦ b k • mFourier ν) u), ι (quantize 1 v)⟫_ℂ =
      ⟪ι (quantize 1 u),
        ι (quantize (fun k ↦ starRingEnd ℂ (b (k - ν)) • mFourier (-ν)) v)⟫_ℂ := by
  -- Both sides are sesquilinear in `(u, v)`, so it suffices to compare them on pairs of modes.
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | single j c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | single k c' =>
      simp only [quantize_smul_mFourier_single, quantize_one_single, map_smul, inner_smul_left,
        inner_smul_right, inner_toLp_mFourier]
      by_cases h : ν + j = k
      · subst h
        simp only [add_sub_cancel_left, neg_add_cancel_left, ↓reduceIte, map_mul]
        ring
      · have h' : j ≠ -ν + k := fun h' ↦ h (by rw [h', add_neg_cancel_left])
        simp [h, h']

end TauCeti.UnitAddTorus
