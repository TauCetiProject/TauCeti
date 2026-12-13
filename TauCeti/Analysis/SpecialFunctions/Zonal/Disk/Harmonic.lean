/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.ComplexLinearForm
public import TauCeti.Analysis.SpecialFunctions.Zonal.Disk.Polynomial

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
* `TauCeti.diskHarmonic_def`: the defining sum `∑ᵢ cᵢ sⁱ w^{p-i} v^{q-i}`.
* `TauCeti.eval_diskHarmonic`: for `‖ξ‖ = 1` its value at `ξ` (with `ζⱼ ↦ conj ξⱼ`) is
  `R^{n-2}_{p,q}(⟪η, ξ⟫)`.
* `TauCeti.eval_diskHarmonic_self`: for `‖η‖ = 1` its value at the axis `η` is `1`.

## Implementation notes

The polynomials `w`, `v` and `s = |z|² - w v` are `TauCeti.complexLinearForm η`,
`TauCeti.conjLinearForm η` and `TauCeti.transverseNormSq η`. Harmonicity is proved
algebraically: the complex Laplacian `L` satisfies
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
`w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ` (`TauCeti.complexLinearForm`), `v = ∑ⱼ ηⱼ ζⱼ`
(`TauCeti.conjLinearForm`, standing for `conj w`), `|z|² = ∑ⱼ zⱼ ζⱼ` and `s = |z|² - w v`
(`TauCeti.transverseNormSq`), it is `∑ᵢ cᵢ sⁱ w^{p-i} v^{q-i}` over `i ≤ min p q`, with the
coefficients `cᵢ = (-1)ⁱ C(p, i) C(q, i) i! / (n - 1)ᵢ` of the disk polynomial `R^{n-2}_{p,q}`. -/
def diskHarmonic (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ i ∈ Finset.range (min p q + 1),
    MvPolynomial.C ((((-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) /
      (ascPochhammer ℝ i).eval ((n : ℝ) - 1) : ℝ) : ℂ)) *
      transverseNormSq η ^ i * complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i)

/-- The `U(n)`-zonal harmonic as the sum `∑ᵢ cᵢ sⁱ w^{p-i} v^{q-i}`, with `w`, `v` and `s` the
polynomials `TauCeti.complexLinearForm η`, `TauCeti.conjLinearForm η` and
`TauCeti.transverseNormSq η`. -/
theorem diskHarmonic_def (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    diskHarmonic n p q η = ∑ i ∈ Finset.range (min p q + 1),
      MvPolynomial.C ((((-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) /
        (ascPochhammer ℝ i).eval ((n : ℝ) - 1) : ℝ) : ℂ)) *
        transverseNormSq η ^ i * complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i) := by
  rw [diskHarmonic]

variable {n : ℕ}

/-- The coefficient `cᵢ = (-1)ⁱ C(p, i) C(q, i) i! / (n - 1)ᵢ`. -/
private def diskCoeff (n p q i : ℕ) : ℝ :=
  (-1) ^ i * (p.choose i * q.choose i * i ! : ℝ) / (ascPochhammer ℝ i).eval ((n : ℝ) - 1)

private theorem diskHarmonic_eq (p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    diskHarmonic n p q η = ∑ i ∈ range (min p q + 1),
      C ((diskCoeff n p q i : ℝ) : ℂ) * transverseNormSq η ^ i * complexLinearForm η ^ (p - i) *
        conjLinearForm η ^ (q - i) := by
  simp only [diskHarmonic_def, diskCoeff]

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

private theorem complexLaplacian_transverse :
    complexLaplacian (transverseNormSq η) = (n : MvPolynomial (Fin n ⊕ Fin n) ℂ) - 1 := by
  rw [transverseNormSq_def, map_sub, complexLaplacian_mul, complexLaplacian_complexNormSq,
    Fintype.card_fin]
  simp [complexLaplacian_apply, complexGradientPairing_def, sum_C_conj_mul_C hη]

private theorem pairing_transverse_self :
    complexGradientPairing (transverseNormSq η) (transverseNormSq η) = 2 * transverseNormSq η := by
  have h1 : ∑ j, X (Sum.inr j) * X (Sum.inl j) = complexNormSq (Fin n) ℂ := by
    rw [complexNormSq_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ j, X (Sum.inr j) * (complexLinearForm η * C (η j)) =
      complexLinearForm η * conjLinearForm η := by
    rw [conjLinearForm_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ j, C (conj (η j)) * conjLinearForm η * X (Sum.inl j) =
      complexLinearForm η * conjLinearForm η := by
    rw [complexLinearForm_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : ∑ j, C (conj (η j)) * conjLinearForm η * (complexLinearForm η * C (η j)) =
      complexLinearForm η * conjLinearForm η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  calc complexGradientPairing (transverseNormSq η) (transverseNormSq η) =
      2 * (∑ j, X (Sum.inr j) * X (Sum.inl j) -
        ∑ j, X (Sum.inr j) * (complexLinearForm η * C (η j)) -
        ∑ j, C (conj (η j)) * conjLinearForm η * X (Sum.inl j) +
        ∑ j, C (conj (η j)) * conjLinearForm η * (complexLinearForm η * C (η j))) := by
        simp only [complexGradientPairing_def, pderiv_inl_transverseNormSq,
          pderiv_inr_transverseNormSq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 2 * transverseNormSq η := by rw [h1, h2, h3, h4, transverseNormSq_def]; ring

private theorem pairing_transverse_linearForm :
    complexGradientPairing (transverseNormSq η) (complexLinearForm η) = 0 := by
  have hA : ∑ j, X (Sum.inl j) * C (conj (η j)) = complexLinearForm η := by
    rw [complexLinearForm_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB : ∑ j, complexLinearForm η * C (η j) * C (conj (η j)) = complexLinearForm η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  simp only [complexGradientPairing_def, pderiv_inl_transverseNormSq, pderiv_inr_transverseNormSq,
    pderiv_inl_complexLinearForm, pderiv_inr_complexLinearForm, mul_zero, zero_add, sub_mul,
    Finset.sum_sub_distrib, hA, hB, sub_self]

private theorem pairing_transverse_conjLinearForm :
    complexGradientPairing (transverseNormSq η) (conjLinearForm η) = 0 := by
  have hA : ∑ j, X (Sum.inr j) * C (η j) = conjLinearForm η := by
    rw [conjLinearForm_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB : ∑ j, C (conj (η j)) * conjLinearForm η * C (η j) = conjLinearForm η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  simp only [complexGradientPairing_def, pderiv_inl_transverseNormSq, pderiv_inr_transverseNormSq,
    pderiv_inl_conjLinearForm, pderiv_inr_conjLinearForm, mul_zero, add_zero, sub_mul,
    Finset.sum_sub_distrib, hA, hB, sub_self]

private theorem pairing_linearForm_pow_conj_pow (b c : ℕ) :
    complexGradientPairing (complexLinearForm η ^ b) (conjLinearForm η ^ c) =
      (b * c : MvPolynomial (Fin n ⊕ Fin n) ℂ) * complexLinearForm η ^ (b - 1) *
        conjLinearForm η ^ (c - 1) := by
  simp only [complexGradientPairing_def, pderiv_pow, pderiv_inl_complexLinearForm,
    pderiv_inr_complexLinearForm, pderiv_inl_conjLinearForm, pderiv_inr_conjLinearForm, mul_zero,
    add_zero]
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)

private theorem complexLaplacian_transverse_pow_succ (k : ℕ) :
    complexLaplacian (transverseNormSq η ^ (k + 1)) =
      ((k + 1) * (k + n - 1) : MvPolynomial (Fin n ⊕ Fin n) ℂ) * transverseNormSq η ^ k := by
  induction k with
  | zero => simp [complexLaplacian_transverse hη]
  | succ k ih =>
    rw [pow_succ', complexLaplacian_mul, ih, complexLaplacian_transverse hη,
      complexGradientPairing_pow_right, pairing_transverse_self hη, Nat.add_sub_cancel]
    push_cast
    ring

/-- **The complex Laplacian of `sᵃ wᵇ vᶜ`** is `a(a + n - 2) sᵃ⁻¹ wᵇ vᶜ + bc sᵃ wᵇ⁻¹ vᶜ⁻¹`. -/
private theorem complexLaplacian_term (a b c : ℕ) :
    complexLaplacian (transverseNormSq η ^ a * (complexLinearForm η ^ b * conjLinearForm η ^ c)) =
      (a * (a + n - 2) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (transverseNormSq η ^ (a - 1) * (complexLinearForm η ^ b * conjLinearForm η ^ c)) +
        (b * c : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (transverseNormSq η ^ a *
            (complexLinearForm η ^ (b - 1) * conjLinearForm η ^ (c - 1))) := by
  have hw : complexLaplacian (complexLinearForm η ^ b) = 0 := by simp [complexLaplacian_apply]
  have hwb : complexLaplacian (conjLinearForm η ^ c) = 0 := by simp [complexLaplacian_apply]
  have hs : complexLaplacian (transverseNormSq η ^ a) =
      (a * (a + n - 2) : MvPolynomial (Fin n ⊕ Fin n) ℂ) * transverseNormSq η ^ (a - 1) := by
    rcases a with _ | k
    · rw [pow_zero, ← C_1, complexLaplacian_C]
      simp
    · rw [complexLaplacian_transverse_pow_succ hη, Nat.add_sub_cancel]
      push_cast
      ring
  -- `Γ(s, wᵇ vᶜ) = 0`, hence `Γ(sᵃ, wᵇ vᶜ) = 0`
  have hx : complexGradientPairing (transverseNormSq η)
      (complexLinearForm η ^ b * conjLinearForm η ^ c) = 0 := by
    rw [complexGradientPairing_mul_right, complexGradientPairing_pow_right,
      complexGradientPairing_pow_right, pairing_transverse_linearForm hη,
      pairing_transverse_conjLinearForm hη]
    ring
  have hc : complexGradientPairing (transverseNormSq η ^ a)
      (complexLinearForm η ^ b * conjLinearForm η ^ c) = 0 := by
    rw [complexGradientPairing_comm, complexGradientPairing_pow_right,
      complexGradientPairing_comm, hx, mul_zero]
  rw [complexLaplacian_mul, complexLaplacian_mul, hw, hwb, hs, hc,
    pairing_linearForm_pow_conj_pow hη]
  ring

end Unit

/-- The `U(n)`-zonal harmonic has bidegree `(p, q)`. -/
theorem isWeightedHomogeneous_diskHarmonic (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    (diskHarmonic n p q η).IsWeightedHomogeneous (bidegreeWeight (Fin n)) (p, q) := by
  rw [diskHarmonic_eq, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hi : i ≤ min p q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mem_weightedHomogeneousSubmodule]
  convert ((((isWeightedHomogeneous_C _ _).mul
    ((isWeightedHomogeneous_transverseNormSq η).pow i)).mul
    ((isWeightedHomogeneous_complexLinearForm η).pow (p - i))).mul
      ((isWeightedHomogeneous_conjLinearForm η).pow (q - i))) using 1
  ext <;> simp <;> omega

/-- **The `U(n)`-zonal harmonic lies in `H^{p,q}`**, for `n ≥ 2` and a unit vector `η`
(Vilenkin–Klimyk, Vol. 2, §11.2.2 (11)–(13), p. 297). -/
theorem diskHarmonic_mem_bidegreeHarmonic {n : ℕ} (hn : 2 ≤ n) (p q : ℕ)
    {η : EuclideanSpace ℂ (Fin n)} (hη : ‖η‖ = 1) :
    diskHarmonic n p q η ∈ bidegreeHarmonic (Fin n) ℂ p q := by
  refine mem_bidegreeHarmonic_iff.2 ⟨isWeightedHomogeneous_diskHarmonic n p q η, ?_⟩
  -- the Laplacian of the `i`-th term, `cᵢ (fᵢ + gᵢ)`
  have hterm (i : ℕ) : complexLaplacian (C ((diskCoeff n p q i : ℝ) : ℂ) *
      transverseNormSq η ^ i *
      complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i)) =
      C ((diskCoeff n p q i : ℝ) : ℂ) * ((i * (i + n - 2) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (transverseNormSq η ^ (i - 1) *
            (complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i)))) +
        C ((diskCoeff n p q i : ℝ) : ℂ) * (((p - i : ℕ) * (q - i : ℕ) :
          MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (transverseNormSq η ^ i *
            (complexLinearForm η ^ (p - i - 1) * conjLinearForm η ^ (q - i - 1)))) := by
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
  linear_combination (transverseNormSq η ^ i *
    (complexLinearForm η ^ (p - (i + 1)) * conjLinearForm η ^ (q - (i + 1)))) * key

/-- **Values on the sphere.** For `‖ξ‖ = 1`, the value of the `U(n)`-zonal harmonic at `ξ` (with
`zⱼ ↦ ξⱼ` and `ζⱼ ↦ conj ξⱼ`) is `R^{n-2}_{p,q}(⟪η, ξ⟫)` (Vilenkin–Klimyk, Vol. 2, §11.3.2
(4)–(6), p. 309). -/
theorem eval_diskHarmonic (p q : ℕ) (η : EuclideanSpace ℂ (Fin n))
    {ξ : EuclideanSpace ℂ (Fin n)} (hξ : ‖ξ‖ = 1) :
    eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (diskHarmonic n p q η) =
      diskPolynomial ((n : ℝ) - 2) p q ⟪η, ξ⟫_ℂ := by
  rw [diskHarmonic_eq, diskPolynomial_def]
  simp only [map_sum, map_mul, map_pow, eval_C, eval_complexLinearForm, eval_conjLinearForm,
    eval_transverseNormSq, hξ, one_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diskCoeff, show (n : ℝ) - 2 + 1 = n - 1 by ring]

/-- **Value at the axis.** For a unit vector `η`, the `U(n)`-zonal harmonic with axis `η` takes the
value `1` at `η` (with `zⱼ ↦ ηⱼ` and `ζⱼ ↦ conj ηⱼ`). -/
@[simp]
theorem eval_diskHarmonic_self (p q : ℕ) {η : EuclideanSpace ℂ (Fin n)} (hη : ‖η‖ = 1) :
    eval (Sum.elim (fun j ↦ η j) fun j ↦ conj (η j)) (diskHarmonic n p q η) = 1 := by
  rw [eval_diskHarmonic p q η hη, inner_self_eq_norm_sq_to_K, hη]
  simp [diskPolynomial_one]

end TauCeti
