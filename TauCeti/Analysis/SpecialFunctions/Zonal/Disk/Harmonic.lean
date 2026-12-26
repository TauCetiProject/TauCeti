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
* `TauCeti.evalC_diskHarmonic`: for `‖ξ‖ = 1` its value at `ξ` (with `ζⱼ ↦ conj ξⱼ`) is
  `R^{n-2}_{p,q}(⟪η, ξ⟫)`.
* `TauCeti.evalC_diskHarmonic_self`: for `‖η‖ = 1` its value at the axis `η` is `1`.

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
from `SFVK/Spheres/Unitary.lean`, using `TauCeti.evalC`.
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
    C (diskPolynomialCoeff (n - 2) p q i : ℂ) *
      transverseNormSq η ^ i * complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i)

/-- The `U(n)`-zonal harmonic as the sum `∑ᵢ cᵢ sⁱ w^{p-i} v^{q-i}`, with `w`, `v` and `s` the
polynomials `TauCeti.complexLinearForm η`, `TauCeti.conjLinearForm η` and
`TauCeti.transverseNormSq η`. -/
theorem diskHarmonic_def (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    diskHarmonic n p q η = ∑ i ∈ Finset.range (min p q + 1),
      C (diskPolynomialCoeff (n - 2) p q i : ℂ) *
        transverseNormSq η ^ i * complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i) := by
  rw [diskHarmonic]

variable {n : ℕ}

/-- The harmonic of bidegree `(p, 0)` is the holomorphic power `w^p`. -/
@[simp]
theorem diskHarmonic_zero_right (p : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    diskHarmonic n p 0 η = complexLinearForm η ^ p := by
  simp [diskHarmonic_def]

/-- The harmonic of bidegree `(0, q)` is the antiholomorphic power `v^q`. -/
@[simp]
theorem diskHarmonic_zero_left (q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    diskHarmonic n 0 q η = conjLinearForm η ^ q := by
  simp [diskHarmonic_def]

/-- The `U(n)`-zonal harmonic has bidegree `(p, q)`. -/
theorem isWeightedHomogeneous_diskHarmonic (n p q : ℕ) (η : EuclideanSpace ℂ (Fin n)) :
    (diskHarmonic n p q η).IsWeightedHomogeneous (bidegreeWeight (Fin n)) (p, q) := by
  rw [diskHarmonic_def, ← mem_weightedHomogeneousSubmodule]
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
  have hterm (i : ℕ) : complexLaplacian (C (diskPolynomialCoeff (n - 2) p q i : ℂ) *
      transverseNormSq η ^ i *
      complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i)) =
      C (diskPolynomialCoeff (n - 2) p q i : ℂ) *
          ((i * (i + n - 2) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (transverseNormSq η ^ (i - 1) *
            (complexLinearForm η ^ (p - i) * conjLinearForm η ^ (q - i)))) +
        C (diskPolynomialCoeff (n - 2) p q i : ℂ) * (((p - i : ℕ) * (q - i : ℕ) :
          MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (transverseNormSq η ^ i *
            (complexLinearForm η ^ (p - i - 1) * conjLinearForm η ^ (q - i - 1)))) := by
    rw [mul_assoc, mul_assoc, C_mul', map_smul,
      complexLaplacian_transverseNormSq_pow_mul_complexLinearForm_pow_mul_conjLinearForm_pow hη,
      Fintype.card_fin, ← C_mul', mul_add]
  rw [diskHarmonic_def, map_sum]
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
    (diskPolynomialCoeff_succ (α := n - 2) (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith) p q i)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero, map_add, map_mul, map_sub,
    map_natCast, map_ofNat, map_one, map_zero] at key
  rw [Nat.add_sub_cancel, Nat.sub_sub, Nat.sub_sub]
  push_cast
  linear_combination (transverseNormSq η ^ i *
    (complexLinearForm η ^ (p - (i + 1)) * conjLinearForm η ^ (q - (i + 1)))) * key

/-- **Values on the sphere.** For `‖ξ‖ = 1`, the value of the `U(n)`-zonal harmonic at `ξ` (with
`zⱼ ↦ ξⱼ` and `ζⱼ ↦ conj ξⱼ`) is `R^{n-2}_{p,q}(⟪η, ξ⟫)` (Vilenkin–Klimyk, Vol. 2, §11.3.2
(4)–(6), p. 309). -/
theorem evalC_diskHarmonic (p q : ℕ) (η : EuclideanSpace ℂ (Fin n))
    {ξ : EuclideanSpace ℂ (Fin n)} (hξ : ‖ξ‖ = 1) :
    evalC ξ (diskHarmonic n p q η) =
      diskPolynomial ((n : ℝ) - 2) p q ⟪η, ξ⟫_ℂ := by
  rw [diskHarmonic_def, diskPolynomial_def]
  simp only [map_sum, map_mul, map_pow, evalC_C, evalC_complexLinearForm, evalC_conjLinearForm,
    evalC_transverseNormSq, hξ, one_pow]

/-- **Value at the axis.** For a unit vector `η`, the `U(n)`-zonal harmonic with axis `η` takes the
value `1` at `η` (with `zⱼ ↦ ηⱼ` and `ζⱼ ↦ conj ηⱼ`). -/
@[simp]
theorem evalC_diskHarmonic_self (p q : ℕ) {η : EuclideanSpace ℂ (Fin n)} (hη : ‖η‖ = 1) :
    evalC η (diskHarmonic n p q η) = 1 := by
  rw [evalC_diskHarmonic p q η hη, inner_self_eq_norm_sq_to_K, hη]
  simp [diskPolynomial_one]

end TauCeti
