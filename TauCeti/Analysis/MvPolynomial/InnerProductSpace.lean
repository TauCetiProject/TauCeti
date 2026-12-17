/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Polynomial functions on a real inner product space

`TauCeti.polynomialsOfDegreeLE E t` is the space of real polynomial functions of degree at most
`t` on a real inner product space `E`, defined without coordinates as the span of the powers
`x ↦ ⟪a, x⟫ ^ k` with `a ∈ E` and `k ≤ t`. This is the space whose averages define spherical
designs.

In the coordinates of an orthonormal basis it is the space `TauCeti.polynomialsDegLE` of
functions given by multivariate polynomials of total degree at most `t`
(`TauCeti.polynomialsOfDegreeLE_eq_map`): a power of a linear form expands into monomials of the
same degree, and conversely, by polarization
(`TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`), the powers of linear
forms span all homogeneous polynomials of their degree. Polarization in two variables also shows
that the product of functions of degrees at most `s` and `t` has degree at most `s + t`, in any
real inner product space (`TauCeti.mul_mem_polynomialsOfDegreeLE`).

## Main definitions

* `TauCeti.polynomialsOfDegreeLE E t`: the polynomial functions of degree at most `t` on `E`.

## Main results

* `TauCeti.polynomialsOfDegreeLE_eq_map`: in the coordinates of an orthonormal basis indexed by
  `ι`, `polynomialsOfDegreeLE E t` is the image of `polynomialsDegLE ι t`.
* `TauCeti.polynomialsOfDegreeLE_euclideanSpace`: on `EuclideanSpace ℝ ι` the two spaces agree.
* `TauCeti.mul_mem_polynomialsOfDegreeLE`: products add degrees.
* `TauCeti.continuous_of_mem_polynomialsOfDegreeLE`: polynomial functions are continuous.

## References

* P. Delsarte, J. M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), 363–388, §2 (polynomial functions on the sphere).
-/

public section

noncomputable section

open MvPolynomial
open scoped InnerProductSpace

namespace TauCeti

section Basic

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polynomial functions of degree `≤ t` on a real inner product space: the span of the powers
`⟪a, ·⟫ ^ k` with `k ≤ t`. -/
def polynomialsOfDegreeLE (t : ℕ) : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {f | ∃ (a : E) (k : ℕ), k ≤ t ∧ f = fun x ↦ ⟪a, x⟫_ℝ ^ k}

/-- `polynomialsOfDegreeLE E t` is spanned by the powers `⟪a, ·⟫ ^ k` with `k ≤ t`. -/
theorem polynomialsOfDegreeLE_def (t : ℕ) :
    polynomialsOfDegreeLE E t =
      Submodule.span ℝ {f | ∃ (a : E) (k : ℕ), k ≤ t ∧ f = fun x ↦ ⟪a, x⟫_ℝ ^ k} :=
  (rfl)

variable {E}

/-- The power `⟪a, ·⟫ ^ k` is a polynomial function of degree at most `t` when `k ≤ t`. -/
theorem inner_pow_mem_polynomialsOfDegreeLE {t k : ℕ} (hk : k ≤ t) (a : E) :
    (fun x ↦ ⟪a, x⟫_ℝ ^ k) ∈ polynomialsOfDegreeLE E t :=
  Submodule.subset_span ⟨a, k, hk, rfl⟩

/-- Increasing the degree bound enlarges the space of polynomial functions. -/
theorem polynomialsOfDegreeLE_mono : Monotone (polynomialsOfDegreeLE E) := fun _ _ h ↦
  Submodule.span_mono fun _ ⟨a, k, hk, hf⟩ ↦ ⟨a, k, hk.trans h, hf⟩

/-- Constant functions are polynomial functions of every degree bound. -/
@[simp]
theorem const_mem_polynomialsOfDegreeLE (t : ℕ) (c : ℝ) :
    (fun _ : E ↦ c) ∈ polynomialsOfDegreeLE E t := by
  convert Submodule.smul_mem _ c (inner_pow_mem_polynomialsOfDegreeLE (Nat.zero_le t) (0 : E))
    using 1
  ext
  simp

/-- Polynomial functions are continuous. -/
theorem continuous_of_mem_polynomialsOfDegreeLE {t : ℕ} {f : E → ℝ}
    (hf : f ∈ polynomialsOfDegreeLE E t) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, k, -, rfl⟩ := hf
    fun_prop
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-- A product `⟪a, ·⟫ ^ j * ⟪c, ·⟫ ^ k` is a combination of powers `⟪a', ·⟫ ^ (j + k)`: polarize
the monomial `X₀ ^ j * X₁ ^ k` in two variables and substitute `⟪a, ·⟫`, `⟪c, ·⟫`. -/
private theorem inner_pow_mul_inner_pow_mem_polynomialsOfDegreeLE (a c : E) (j k : ℕ) :
    (fun x ↦ ⟪a, x⟫_ℝ ^ j * ⟪c, x⟫_ℝ ^ k) ∈ polynomialsOfDegreeLE E (j + k) := by
  let φ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] (E → ℝ) :=
    LinearMap.pi fun x ↦ (aeval ![⟪a, x⟫_ℝ, ⟪c, x⟫_ℝ]).toLinearMap
  have hmem : (X 0 ^ j * X 1 ^ k : MvPolynomial (Fin 2) ℝ) ∈ Submodule.span ℝ
      ((fun y : Fin 2 → ℝ ↦ (∑ i, y i • X i : MvPolynomial (Fin 2) ℝ) ^ (j + k)) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule _
      (fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x trivial)]
    simpa using ((isHomogeneous_X ℝ (0 : Fin 2)).pow j).mul ((isHomogeneous_X ℝ (1 : Fin 2)).pow k)
  have h := Submodule.mem_map_of_mem (f := φ) hmem
  rw [Submodule.map_span] at h
  convert Submodule.span_le.2 ?_ h using 1
  · ext x
    simp [φ]
  · rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    convert inner_pow_mem_polynomialsOfDegreeLE le_rfl (y 0 • a + y 1 • c) using 1
    ext x
    simp [φ, Fin.sum_univ_two, inner_add_left, real_inner_smul_left]

/-- The product of polynomial functions of degrees at most `s` and `t` is a polynomial function of
degree at most `s + t`. -/
theorem mul_mem_polynomialsOfDegreeLE {s t : ℕ} {f g : E → ℝ}
    (hf : f ∈ polynomialsOfDegreeLE E s) (hg : g ∈ polynomialsOfDegreeLE E t) :
    f * g ∈ polynomialsOfDegreeLE E (s + t) := by
  have hle : polynomialsOfDegreeLE E s * polynomialsOfDegreeLE E t ≤
      polynomialsOfDegreeLE E (s + t) := by
    rw [polynomialsOfDegreeLE_def E s, polynomialsOfDegreeLE_def E t, Submodule.span_mul_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨a, j, hj, rfl⟩, _, ⟨c, k, hk, rfl⟩, rfl⟩
    exact polynomialsOfDegreeLE_mono (add_le_add hj hk)
      (inner_pow_mul_inner_pow_mem_polynomialsOfDegreeLE a c j k)
  exact hle (Submodule.mul_mem_mul hf hg)

end Basic

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- In the coordinates of an orthonormal basis `b`, the polynomial functions of degree at most `t`
are the functions `x ↦ p (b.repr x)` with `p` a polynomial of total degree at most `t`. -/
theorem polynomialsOfDegreeLE_eq_map (b : OrthonormalBasis ι ℝ E) (t : ℕ) :
    polynomialsOfDegreeLE E t = (polynomialsDegLE ι t).map (LinearMap.funLeft ℝ ℝ b.repr) := by
  apply le_antisymm
  · -- a power of a linear form is a polynomial in the coordinates
    rw [polynomialsOfDegreeLE_def, Submodule.span_le]
    rintro _ ⟨a, k, hk, rfl⟩
    refine ⟨fun y ↦ ⟪b.repr a, y⟫_ℝ ^ k, ?_, ?_⟩
    · simpa using prod_inner_mem_polynomialsDegLE (Finset.range k) (fun _ ↦ b.repr a)
        (by simpa using hk)
    · ext x
      simp [LinearMap.funLeft_apply, b.repr.inner_map_map]
  · -- polarize each homogeneous component of a polynomial of total degree at most `t`
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_polynomialsDegLE_iff ι).1 hg
    rw [← sum_homogeneousComponent p, map_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hdt : d ≤ t := by
      have := Finset.mem_range.1 hd
      omega
    have hmem : homogeneousComponent d p ∈ Submodule.span ℝ
        ((fun x : ι → ℝ ↦ (∑ i, x i • X i : MvPolynomial ι ℝ) ^ d) '' Set.univ) := by
      rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule _
        (fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x trivial)]
      exact homogeneousComponent_mem d p
    have h := Submodule.mem_map_of_mem
      (f := (LinearMap.funLeft ℝ ℝ b.repr).comp (polynomialEvalₗ ι)) hmem
    rw [Submodule.map_span] at h
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨_, ⟨c, -, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    convert inner_pow_mem_polynomialsOfDegreeLE hdt (b.repr.symm (WithLp.toLp 2 c)) using 1
    ext x
    simp [LinearMap.funLeft_apply, ← b.repr.inner_map_map, PiLp.inner_apply, mul_comm]

/-- On `EuclideanSpace ℝ ι`, the polynomial functions of degree at most `t` are those given by
polynomials of total degree at most `t` in the coordinates. -/
theorem polynomialsOfDegreeLE_euclideanSpace (t : ℕ) :
    polynomialsOfDegreeLE (EuclideanSpace ℝ ι) t = polynomialsDegLE ι t := by
  rw [polynomialsOfDegreeLE_eq_map (EuclideanSpace.basisFun ι ℝ)]
  convert Submodule.map_id _
  ext f x
  have hx : (EuclideanSpace.basisFun ι ℝ).repr x = x := by
    ext i
    simp
  simp [LinearMap.funLeft_apply, hx]

end Coordinates

end TauCeti
