/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.SpecialFunctions.Zonal.Disk.Polynomial
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Bidegree

/-!
# The `U(n)`-zonal harmonics

For a vector `η ∈ ℂⁿ`, put `w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ`, `v = ∑ⱼ ηⱼ ζⱼ` and
`|z|² = ∑ⱼ zⱼ ζⱼ`, polynomials in the variables `zⱼ` (`Sum.inl j`) and `ζⱼ` (`Sum.inr j`), where
`ζⱼ` stands for `conj zⱼ` and `v` for `conj w`. The `U(n)`-zonal harmonic of bidegree `(p, q)`
is `∑ᵢ cᵢ (|z|² - w v)ⁱ w^{p-i} v^{q-i}`, with the coefficients
`cᵢ = (-1)ⁱ C(p, i) C(q, i) i! / (n - 1)ᵢ` of the disk polynomial `R^{n-2}_{p,q}`
(`TauCeti.diskPolynomial`). For `n ≥ 2` and a unit vector `η` it is a harmonic polynomial of
bidegree `(p, q)`, and on the unit sphere it takes the values `R^{n-2}_{p,q}(⟪η, ξ⟫)`
(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §11.2.2
(11)–(13), p. 297 and §11.3.2 (4)–(6), p. 309).

## Main definitions

* `TauCeti.diskHarmonic n p q η`: the `U(n)`-zonal harmonic of bidegree `(p, q)` with axis `η`.

## Main results

* `TauCeti.diskHarmonic_mem_bidegreeHarmonic`: for `n ≥ 2` and `‖η‖ = 1` it lies in `H^{p,q}`.
* `TauCeti.diskHarmonic_def`: the defining sum, written out.
* `TauCeti.eval_diskHarmonic`: for `‖ξ‖ = 1` its value at `ξ` (with `ζⱼ ↦ conj ξⱼ`) is
  `R^{n-2}_{p,q}(⟪η, ξ⟫)`.
* `TauCeti.eval_diskHarmonic_self`: for `‖η‖ = 1` its value at the axis `η` is `1`.

## Implementation notes

Harmonicity is proved algebraically. With `s = |z|² - w v`, the complex Laplacian `L` satisfies
`L(fg) = L(f) g + f L(g) + Γ(f, g)` (`MvPolynomial.complexLaplacian_mul`), where
`Γ(f, g) = ∑ⱼ (∂f/∂zⱼ ∂g/∂ζⱼ + ∂f/∂ζⱼ ∂g/∂zⱼ)` (`MvPolynomial.complexGradientPairing`) is a
derivation in each argument. For a unit vector `η` one has `L s = n - 1`, `Γ(s, s) = 2s`,
`Γ(s, w) = Γ(s, v) = 0` and `Γ(w, v) = 1`, whence
`L(sᵃ wᵇ vᶜ) = a(a + n - 2) sᵃ⁻¹ wᵇ vᶜ + bc sᵃ wᵇ⁻¹ vᶜ⁻¹`; the coefficients `cᵢ` make the
resulting sum telescope to `0`.

The definition is adapted from lean-SFVK (B. Braams, `lean-SFVK`,
<https://github.com/bjbraams/lean-SFVK>), file `SFVK/Spheres/Basic/Disk.lean`, and the evaluation
from `SFVK/Spheres/Unitary.lean`, with the evaluation map written out with `MvPolynomial.eval`.
-/

public section

noncomputable section

open MvPolynomial Finset
open scoped Nat ComplexConjugate InnerProductSpace

namespace TauCeti

/-- The `U(n)`-zonal harmonic of bidegree `(p, q)` with axis `η`, a polynomial in the variables
`zⱼ = X (Sum.inl j)` and `ζⱼ = X (Sum.inr j)`, where `ζⱼ` stands for `conj zⱼ`. With
`w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ`, `v = ∑ⱼ ηⱼ ζⱼ` (standing for `conj w`) and `|z|² = ∑ⱼ zⱼ ζⱼ`, it is
`∑ᵢ cᵢ (|z|² - w v)ⁱ w^{p-i} v^{q-i}` over `i ≤ min p q`, with the coefficients
`cᵢ = (-1)ⁱ C(p, i) C(q, i) i! / (n - 1)ᵢ` of the disk polynomial `R^{n-2}_{p,q}`. -/
def diskHarmonic (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  let w : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    ∑ j, MvPolynomial.C (conj (η j)) * MvPolynomial.X (Sum.inl j)
  let wb : MvPolynomial (Fin n ⊕ Fin n) ℂ := ∑ j, MvPolynomial.C (η j) * MvPolynomial.X (Sum.inr j)
  let r2 : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    ∑ j, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)
  ∑ i ∈ Finset.range (min p q + 1),
    MvPolynomial.C ((((-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) /
      (ascPochhammer ℝ i).eval ((n : ℝ) - 1) : ℝ) : ℂ)) *
      (r2 - w * wb) ^ i * w ^ (p - i) * wb ^ (q - i)

/-- The `U(n)`-zonal harmonic written out, with `|z|²` as `MvPolynomial.complexNormSq`. -/
theorem diskHarmonic_def (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    diskHarmonic n p q η = ∑ i ∈ Finset.range (min p q + 1),
      MvPolynomial.C ((((-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) /
        (ascPochhammer ℝ i).eval ((n : ℝ) - 1) : ℝ) : ℂ)) *
        (complexNormSq (Fin n) ℂ - (∑ j, C (conj (η j)) * X (Sum.inl j)) *
          ∑ j, C (η j) * X (Sum.inr j)) ^ i *
        (∑ j, C (conj (η j)) * X (Sum.inl j)) ^ (p - i) *
        (∑ j, C (η j) * X (Sum.inr j)) ^ (q - i) := by
  rw [diskHarmonic, complexNormSq_def]

variable {n : ℕ}

/-- The linear form `w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ`. -/
private def wPoly (η : EuclideanSpace ℂ (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ j, C (conj (η j)) * X (Sum.inl j)

/-- The linear form `v = ∑ⱼ ηⱼ ζⱼ`. -/
private def wbPoly (η : EuclideanSpace ℂ (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ j, C (η j) * X (Sum.inr j)

/-- The polynomial `s = |z|² - w v`. -/
private def sPoly (η : EuclideanSpace ℂ (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  complexNormSq (Fin n) ℂ - wPoly η * wbPoly η

/-- The coefficient `cᵢ = (-1)ⁱ C(p, i) C(q, i) i! / (n - 1)ᵢ`. -/
private def diskCoeff (n p q i : ℕ) : ℝ :=
  (-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) / (ascPochhammer ℝ i).eval ((n : ℝ) - 1)

private theorem diskHarmonic_eq (p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    diskHarmonic n p q η = ∑ i ∈ range (min p q + 1),
      C ((diskCoeff n p q i : ℝ) : ℂ) * sPoly η ^ i * wPoly η ^ (p - i) * wbPoly η ^ (q - i) := by
  rw [diskHarmonic_def]
  rfl

/-- **The coefficient recurrence** `c_{i+1} (i + 1)(i + n - 1) + cᵢ (p - i)(q - i) = 0`, for
`n ≥ 2`. -/
private theorem diskCoeff_succ (hn : 2 ≤ n) (p q i : ℕ) :
    diskCoeff n p q (i + 1) * ((i + 1) * (i + n - 1)) +
      diskCoeff n p q i * (((p - i : ℕ) : ℝ) * ((q - i : ℕ) : ℝ)) = 0 := by
  have h1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hA : (ascPochhammer ℝ i).eval ((n : ℝ) - 1) ≠ 0 :=
    (ascPochhammer_pos i _ (by linarith)).ne'
  have hB : (n : ℝ) - 1 + i ≠ 0 := by positivity
  have hp : (p.choose (i + 1) : ℝ) = p.choose i * ((p - i : ℕ) : ℝ) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.choose_succ_right_eq p i
  have hq : (q.choose (i + 1) : ℝ) = q.choose i * ((q - i : ℕ) : ℝ) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.choose_succ_right_eq q i
  rw [diskCoeff, diskCoeff, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  rw [hp, hq]
  field_simp
  ring

@[simp]
private theorem pderiv_inl_wPoly (η : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    pderiv (Sum.inl j) (wPoly η) = C (conj (η j)) := by
  classical
  simp [wPoly, pderiv_X, Pi.single_apply]

@[simp]
private theorem pderiv_inr_wPoly (η : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    pderiv (Sum.inr j) (wPoly η) = 0 := by
  classical
  simp [wPoly, pderiv_X]

@[simp]
private theorem pderiv_inl_wbPoly (η : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    pderiv (Sum.inl j) (wbPoly η) = 0 := by
  classical
  simp [wbPoly, pderiv_X]

@[simp]
private theorem pderiv_inr_wbPoly (η : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    pderiv (Sum.inr j) (wbPoly η) = C (η j) := by
  classical
  simp [wbPoly, pderiv_X, Pi.single_apply]

@[simp]
private theorem pderiv_inl_sPoly (η : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    pderiv (Sum.inl j) (sPoly η) = X (Sum.inr j) - C (conj (η j)) * wbPoly η := by
  simp [sPoly, mul_comm]

@[simp]
private theorem pderiv_inr_sPoly (η : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    pderiv (Sum.inr j) (sPoly η) = X (Sum.inl j) - wPoly η * C (η j) := by
  simp [sPoly]

/-- `∑ⱼ conj ηⱼ ηⱼ = ‖η‖² = 1` for a unit vector `η`. -/
private theorem sum_conj_mul_self {η : EuclideanSpace ℂ (Fin n)} (hη : ‖η‖ = 1) :
    ∑ j, conj (η j) * η j = 1 := by
  have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) η
  simp only [hη, PiLp.inner_apply, RCLike.inner_apply'] at this
  exact this.trans (by norm_num)

section Unit

variable {η : EuclideanSpace ℂ (Fin n)} (hη : ‖η‖ = 1)
include hη

private theorem sum_C_conj_mul_C : ∑ j, C (conj (η j)) * C (η j) =
    (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by
  simp_rw [← C_mul, ← map_sum, sum_conj_mul_self hη, C_1]

/-- Multiplying `f` by `C (conj ηⱼ) C ηⱼ` and summing over `j` gives `f`, since `‖η‖ = 1`. -/
private theorem sum_mul_C_conj_mul_C (f : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∑ j, f * (C (conj (η j)) * C (η j)) = f := by
  rw [← Finset.mul_sum, sum_C_conj_mul_C hη, mul_one]

private theorem complexLaplacian_sPoly :
    complexLaplacian (sPoly η) = (n : MvPolynomial (Fin n ⊕ Fin n) ℂ) - 1 := by
  rw [sPoly, map_sub, complexLaplacian_mul, complexLaplacian_complexNormSq, Fintype.card_fin]
  simp [complexLaplacian_apply, complexGradientPairing_def, sum_C_conj_mul_C hη]

private theorem pairing_sPoly_self :
    complexGradientPairing (sPoly η) (sPoly η) = 2 * sPoly η := by
  have h1 : ∑ j, X (Sum.inr j) * X (Sum.inl j) = complexNormSq (Fin n) ℂ := by
    rw [complexNormSq_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ j, X (Sum.inr j) * (wPoly η * C (η j)) = wPoly η * wbPoly η := by
    rw [wbPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ j, C (conj (η j)) * wbPoly η * X (Sum.inl j) = wPoly η * wbPoly η := by
    rw [wPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : ∑ j, C (conj (η j)) * wbPoly η * (wPoly η * C (η j)) = wPoly η * wbPoly η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  calc complexGradientPairing (sPoly η) (sPoly η) = 2 * (∑ j, X (Sum.inr j) * X (Sum.inl j) -
        ∑ j, X (Sum.inr j) * (wPoly η * C (η j)) -
        ∑ j, C (conj (η j)) * wbPoly η * X (Sum.inl j) +
        ∑ j, C (conj (η j)) * wbPoly η * (wPoly η * C (η j))) := by
        simp only [complexGradientPairing_def, pderiv_inl_sPoly, pderiv_inr_sPoly,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 2 * sPoly η := by rw [h1, h2, h3, h4, sPoly]; ring

private theorem pairing_sPoly_wPoly : complexGradientPairing (sPoly η) (wPoly η) = 0 := by
  have hA : ∑ j, X (Sum.inl j) * C (conj (η j)) = wPoly η := by
    rw [wPoly]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB : ∑ j, wPoly η * C (η j) * C (conj (η j)) = wPoly η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  simp only [complexGradientPairing_def, pderiv_inl_sPoly, pderiv_inr_sPoly, pderiv_inl_wPoly,
    pderiv_inr_wPoly, mul_zero, zero_add, sub_mul, Finset.sum_sub_distrib, hA, hB, sub_self]

private theorem pairing_sPoly_wbPoly : complexGradientPairing (sPoly η) (wbPoly η) = 0 := by
  have hA : ∑ j, X (Sum.inr j) * C (η j) = wbPoly η := by
    rw [wbPoly]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB : ∑ j, C (conj (η j)) * wbPoly η * C (η j) = wbPoly η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  simp only [complexGradientPairing_def, pderiv_inl_sPoly, pderiv_inr_sPoly, pderiv_inl_wbPoly,
    pderiv_inr_wbPoly, mul_zero, add_zero, sub_mul, Finset.sum_sub_distrib, hA, hB, sub_self]

private theorem pairing_wPoly_pow_wbPoly_pow (b c : ℕ) :
    complexGradientPairing (wPoly η ^ b) (wbPoly η ^ c) =
      (b * c : MvPolynomial (Fin n ⊕ Fin n) ℂ) * wPoly η ^ (b - 1) * wbPoly η ^ (c - 1) := by
  simp only [complexGradientPairing_def, pderiv_pow, pderiv_inl_wPoly, pderiv_inr_wPoly,
    pderiv_inl_wbPoly, pderiv_inr_wbPoly, mul_zero, add_zero]
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)

private theorem complexLaplacian_sPoly_pow_succ (k : ℕ) :
    complexLaplacian (sPoly η ^ (k + 1)) =
      ((k + 1) * (k + n - 1) : MvPolynomial (Fin n ⊕ Fin n) ℂ) * sPoly η ^ k := by
  induction k with
  | zero => simp [complexLaplacian_sPoly hη]
  | succ k ih =>
    rw [pow_succ', complexLaplacian_mul, ih, complexLaplacian_sPoly hη,
      complexGradientPairing_pow_right, pairing_sPoly_self hη, Nat.add_sub_cancel]
    push_cast
    ring

/-- **The complex Laplacian of `sᵃ wᵇ vᶜ`** is `a(a + n - 2) sᵃ⁻¹ wᵇ vᶜ + bc sᵃ wᵇ⁻¹ vᶜ⁻¹`. -/
private theorem complexLaplacian_term (a b c : ℕ) :
    complexLaplacian (sPoly η ^ a * (wPoly η ^ b * wbPoly η ^ c)) =
      (a * (a + n - 2) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (sPoly η ^ (a - 1) * (wPoly η ^ b * wbPoly η ^ c)) +
        (b * c : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (sPoly η ^ a * (wPoly η ^ (b - 1) * wbPoly η ^ (c - 1))) := by
  have hw : complexLaplacian (wPoly η ^ b) = 0 := by simp [complexLaplacian_apply]
  have hwb : complexLaplacian (wbPoly η ^ c) = 0 := by simp [complexLaplacian_apply]
  have hs : complexLaplacian (sPoly η ^ a) =
      (a * (a + n - 2) : MvPolynomial (Fin n ⊕ Fin n) ℂ) * sPoly η ^ (a - 1) := by
    rcases a with _ | k
    · rw [pow_zero, ← C_1, complexLaplacian_C]
      simp
    · rw [complexLaplacian_sPoly_pow_succ hη, Nat.add_sub_cancel]
      push_cast
      ring
  -- `Γ(s, wᵇ vᶜ) = 0`, hence `Γ(sᵃ, wᵇ vᶜ) = 0`
  have hx : complexGradientPairing (sPoly η) (wPoly η ^ b * wbPoly η ^ c) = 0 := by
    rw [complexGradientPairing_mul_right, complexGradientPairing_pow_right,
      complexGradientPairing_pow_right, pairing_sPoly_wPoly hη, pairing_sPoly_wbPoly hη]
    ring
  have hc : complexGradientPairing (sPoly η ^ a) (wPoly η ^ b * wbPoly η ^ c) = 0 := by
    rw [complexGradientPairing_comm, complexGradientPairing_pow_right,
      complexGradientPairing_comm, hx, mul_zero]
  rw [complexLaplacian_mul, complexLaplacian_mul, hw, hwb, hs, hc,
    pairing_wPoly_pow_wbPoly_pow hη]
  ring

end Unit

private theorem isWeightedHomogeneous_wPoly (η : EuclideanSpace ℂ (Fin n)) :
    (wPoly η).IsWeightedHomogeneous (bidegreeWeight (Fin n)) (1, 0) := by
  rw [← mem_weightedHomogeneousSubmodule, wPoly]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [C_mul']
  exact Submodule.smul_mem _ _ (by
    simpa [bidegreeWeight_inl] using isWeightedHomogeneous_X ℂ (bidegreeWeight (Fin n)) (.inl j))

private theorem isWeightedHomogeneous_wbPoly (η : EuclideanSpace ℂ (Fin n)) :
    (wbPoly η).IsWeightedHomogeneous (bidegreeWeight (Fin n)) (0, 1) := by
  rw [← mem_weightedHomogeneousSubmodule, wbPoly]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [C_mul']
  exact Submodule.smul_mem _ _ (by
    simpa [bidegreeWeight_inr] using isWeightedHomogeneous_X ℂ (bidegreeWeight (Fin n)) (.inr j))

private theorem isWeightedHomogeneous_sPoly (η : EuclideanSpace ℂ (Fin n)) :
    (sPoly η).IsWeightedHomogeneous (bidegreeWeight (Fin n)) (1, 1) := by
  rw [← mem_weightedHomogeneousSubmodule, sPoly]
  refine Submodule.sub_mem _ (isWeightedHomogeneous_complexNormSq (Fin n) ℂ) ?_
  simpa using (isWeightedHomogeneous_wPoly η).mul (isWeightedHomogeneous_wbPoly η)

/-- The `U(n)`-zonal harmonic has bidegree `(p, q)`. -/
theorem isWeightedHomogeneous_diskHarmonic (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    (diskHarmonic n p q η).IsWeightedHomogeneous (bidegreeWeight (Fin n)) (p, q) := by
  rw [diskHarmonic_eq, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hi : i ≤ min p q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mem_weightedHomogeneousSubmodule]
  convert ((((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_sPoly η).pow i)).mul
    ((isWeightedHomogeneous_wPoly η).pow (p - i))).mul
      ((isWeightedHomogeneous_wbPoly η).pow (q - i))) using 1
  ext <;> simp <;> omega

/-- **The `U(n)`-zonal harmonic lies in `H^{p,q}`**, for `n ≥ 2` and a unit vector `η`
(Vilenkin–Klimyk, Vol. 2, §11.2.2 (11)–(13), p. 297). -/
theorem diskHarmonic_mem_bidegreeHarmonic {n : ℕ} (hn : 2 ≤ n) (p q : ℕ)
    {η : EuclideanSpace ℂ (Fin n)} (hη : ‖η‖ = 1) :
    diskHarmonic n p q η ∈ bidegreeHarmonic (Fin n) ℂ p q := by
  refine mem_bidegreeHarmonic_iff.2 ⟨isWeightedHomogeneous_diskHarmonic n p q η, ?_⟩
  -- the Laplacian of the `i`-th term, `cᵢ (fᵢ + gᵢ)`
  have hterm (i : ℕ) : complexLaplacian (C ((diskCoeff n p q i : ℝ) : ℂ) * sPoly η ^ i *
      wPoly η ^ (p - i) * wbPoly η ^ (q - i)) =
      C ((diskCoeff n p q i : ℝ) : ℂ) * ((i * (i + n - 2) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (sPoly η ^ (i - 1) * (wPoly η ^ (p - i) * wbPoly η ^ (q - i)))) +
        C ((diskCoeff n p q i : ℝ) : ℂ) * (((p - i : ℕ) * (q - i : ℕ) :
          MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (sPoly η ^ i * (wPoly η ^ (p - i - 1) * wbPoly η ^ (q - i - 1)))) := by
    rw [mul_assoc, mul_assoc, C_mul', map_smul, complexLaplacian_term hη, ← C_mul', mul_add]
  rw [diskHarmonic_eq, map_sum]
  simp only [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hm : ((p - min p q : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ) * ((q - min p q : ℕ) : _) =
      0 := by
    rw [← Nat.cast_mul, show (p - min p q) * (q - min p q) = 0 by
      rcases le_total p q with h | h <;> simp [h]]
    exact Nat.cast_zero
  simp only [hm, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have key := congrArg (fun r : ℝ ↦ (C (r : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ))
    (diskCoeff_succ hn p q i)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_zero, map_add, map_mul, map_sub, map_natCast, map_one,
    map_zero] at key
  rw [Nat.add_sub_cancel, Nat.sub_sub, Nat.sub_sub]
  push_cast
  linear_combination (sPoly η ^ i * (wPoly η ^ (p - (i + 1)) * wbPoly η ^ (q - (i + 1)))) * key

/-- **Values on the sphere.** For `‖ξ‖ = 1`, the value of the `U(n)`-zonal harmonic at `ξ` (with
`zⱼ ↦ ξⱼ` and `ζⱼ ↦ conj ξⱼ`) is `R^{n-2}_{p,q}(⟪η, ξ⟫)` (Vilenkin–Klimyk, Vol. 2, §11.3.2
(4)–(6), p. 309). -/
theorem eval_diskHarmonic (p q : ℕ) (η : EuclideanSpace ℂ (Fin n))
    {ξ : EuclideanSpace ℂ (Fin n)} (hξ : ‖ξ‖ = 1) :
    eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (diskHarmonic n p q η) =
      diskPolynomial ((n : ℝ) - 2) p q ⟪η, ξ⟫_ℂ := by
  have hw : eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (wPoly η) = ⟪η, ξ⟫_ℂ := by
    simp [wPoly, PiLp.inner_apply, mul_comm]
  have hwb : eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (wbPoly η) = conj ⟪η, ξ⟫_ℂ := by
    simp [wbPoly, PiLp.inner_apply, mul_comm]
  have hr : eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (complexNormSq (Fin n) ℂ) = 1 := by
    rw [eval_complexNormSq, ← sum_conj_mul_self hξ]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [diskHarmonic_eq, diskPolynomial_def]
  simp only [map_sum, map_mul, map_pow, eval_C, sPoly, map_sub, hw, hwb, hr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diskCoeff, show (n : ℝ) - 2 + 1 = n - 1 by ring, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- **Value at the axis.** For a unit vector `η`, the `U(n)`-zonal harmonic with axis `η` takes the
value `1` at `η` (with `zⱼ ↦ ηⱼ` and `ζⱼ ↦ conj ηⱼ`). -/
@[simp]
theorem eval_diskHarmonic_self (p q : ℕ) {η : EuclideanSpace ℂ (Fin n)} (hη : ‖η‖ = 1) :
    eval (Sum.elim (fun j ↦ η j) fun j ↦ conj (η j)) (diskHarmonic n p q η) = 1 := by
  rw [eval_diskHarmonic p q η hη, inner_self_eq_norm_sq_to_K, hη]
  simp [diskPolynomial_one]

end TauCeti
