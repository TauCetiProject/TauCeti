/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.NumberTheory.Dwork.SymmetryGroup
public import TauCeti.RingTheory.Derivation.Hessian
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.ZeroLocus
public import TauCeti.RingTheory.MvPolynomial.Ideal.Derivative
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# The equation of the Dwork pencil and the singular points of its fibres

Let `N ≥ 1`. The **Dwork pencil** is the family of degree-`N` hypersurfaces
`X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` in `ℙ^{N-1}`, parametrised by `t`. This file defines its equation
`TauCeti.Dwork.pencilPolynomial N t`, a homogeneous polynomial of degree `N` over any commutative
ring, and computes where the fibres are singular. The fibre at `t = 0` is the Fermat hypersurface.

Over a field `K` in which `N` is invertible, a point `x ≠ 0` of `Kᴺ` at which every partial
derivative of the equation vanishes satisfies `xᵢᴺ = t ∏ⱼ xⱼ` for every `i`; then no coordinate
vanishes, and multiplying the `N` equations together gives `tᴺ = 1`. By Euler's identity such a
point also lies on the hypersurface. Hence:

* if `tᴺ ≠ 1`, the gradient of the equation vanishes at no nonzero point: this is the
  nonsingularity hypothesis under which the Jacobian criterion makes the fibre smooth;
* if `t` is an `N`-th root of unity, the singular points are the points `[ξ₁ : ⋯ : ξ_N]` with
  `ξᵢ` in `μ_N` and `t ∏ ξᵢ = 1`. In terms of the symmetry group `H = μ_N^N / μ_N` of the pencil
  (`TauCeti.Dwork.SymmetryGroup`), the map `[ξ] ↦ [ξ₁ : ⋯ : ξ_N]` is injective and identifies the
  singular locus with the fibre of the product map `H → μ_N` over `t⁻¹`, a coset of the subgroup
  `H₀`. So there are `#H₀ = N^{N-2}` singular points, when `K` has enough `N`-th roots of unity,
  and at `t = 1` they are the `H₀`-translates of `(1 : ⋯ : 1)`.

At each singular point `x` the Hessian matrix `(∂ᵢ∂ⱼF(x))`, the evaluation at `x` of
`TauCeti.hessian pderiv F`, has kernel exactly the line `K x`, so it has rank `N - 1`: the
Hessian form is nondegenerate transversally to the point, which away from characteristic `2`
says that the singular points are ordinary double points. In
coordinates, with `c = xᵢᴺ` and `D = diag(x)`, the Hessian satisfies
`D (∂ᵢ∂ⱼF(x)) D = N c (N I - J)` for the all-ones matrix `J`, whose kernel is spanned by
`(1, …, 1)` when `N` is invertible.

## Main definitions

* `TauCeti.Dwork.pencilPolynomial N t`: the equation `∑ᵢ Xᵢᴺ - N t ∏ᵢ Xᵢ` of the fibre at `t`.
* `TauCeti.Dwork.singularLocus N t`: the points of the fibre in `ℙ^{N-1}` at which the gradient
  of the equation vanishes.
* `TauCeti.Dwork.SymmetryGroup.toProjectivization`: the point `[ξ₁ : ⋯ : ξ_N]` of `ℙ^{N-1}`
  attached to the class of `ξ ∈ μ_N^N`, the image of `(1 : ⋯ : 1)` under `[ξ]`.

## Main results

* `TauCeti.Dwork.pencilPolynomial_zero`: the fibre at `t = 0` is the Fermat hypersurface.
* `TauCeti.Dwork.map_pencilPolynomial`: the equation is compatible with base change.
* `TauCeti.Dwork.isHomogeneous_pencilPolynomial`: the equation is homogeneous of degree `N`.
* `TauCeti.Dwork.forall_eval_pderiv_pencilPolynomial_eq_zero_iff`: at `x ≠ 0` the gradient
  vanishes exactly when `xᵢᴺ = t ∏ⱼ xⱼ` for all `i`.
* `TauCeti.Dwork.eval_pencilPolynomial_eq_zero_of_forall_eval_pderiv_eq_zero`: a zero of the
  gradient lies on the hypersurface.
* `TauCeti.Dwork.pow_eq_one_of_forall_eval_pderiv_pencilPolynomial_eq_zero` and
  `TauCeti.Dwork.exists_aeval_pderiv_pencilPolynomial_ne_zero`: a fibre with a singular point has
  `tᴺ = 1`; for `tᴺ ≠ 1` the gradient vanishes at no nonzero point of any extension domain, and
  `TauCeti.Dwork.singularLocus_eq_empty`: the singular locus is then empty.
* `TauCeti.Dwork.forall_eval_pderiv_pencilPolynomial_eq_zero_iff_exists_rootsOfUnity`: the zeros
  of the gradient are the multiples of vectors `(ξ₁, …, ξ_N)` of roots of unity with
  `t ∏ ξᵢ = 1`.
* `TauCeti.Dwork.SymmetryGroup.toProjectivization_injective`: distinct classes give distinct
  points.
* `TauCeti.Dwork.singularLocus_eq_image` and `TauCeti.Dwork.singularLocus_one_eq_image`: the
  singular locus is the image of the classes with `t ∏ ξᵢ = 1`, and at `t = 1` the image of `H₀`.
* `TauCeti.Dwork.natCard_singularLocus` and `TauCeti.Dwork.natCard_singularLocus_eq_pow`: for
  `tᴺ = 1` there are `#H₀ = N^{N-2}` singular points.
* `TauCeti.Dwork.ker_mulVecLin_hessian_pencilPolynomial` and
  `TauCeti.Dwork.rank_hessian_pencilPolynomial`: at a singular point `x` the Hessian has kernel
  `K x` and rank `N - 1`.

## References

* L. Qian, *Potential automorphy for GL_n*, arXiv:2104.09761, §3.
* T. Barnet-Lamb, D. Geraghty, M. Harris and R. Taylor, *A family of Calabi–Yau varieties and
  potential automorphy II*, Publ. RIMS 47 (2011), §4.
* G. Boxer, F. Calegari, T. Gee, J. Newton and J. Thorne, *The Ramanujan and Sato–Tate
  conjectures for Bianchi modular forms*, §4.1.
-/

public section

open MvPolynomial Finset
open scoped Matrix LinearAlgebra.Projectivization

namespace TauCeti.Dwork

/-! ### The equation of the pencil -/

section CommRing

variable (N : ℕ) {R S : Type*} [CommRing R] [CommRing S]

/-- The **equation of the Dwork pencil** at the parameter `t`: the homogeneous polynomial
`X₁ᴺ + ⋯ + X_Nᴺ - N t X₁⋯X_N` of degree `N` in `N` variables, the power sum
`MvPolynomial.psum` minus a multiple of the product of the variables. Its zero locus in
`ℙ^{N-1}` is the fibre of the Dwork pencil at `t`. -/
noncomputable def pencilPolynomial (t : R) : MvPolynomial (Fin N) R :=
  psum (Fin N) R N - C ((N : R) * t) * ∏ i, X i

theorem pencilPolynomial_def (t : R) :
    pencilPolynomial N t = psum (Fin N) R N - C ((N : R) * t) * ∏ i, X i :=
  (rfl)

/-- The fibre at `t = 0` is the **Fermat hypersurface** `X₁ᴺ + ⋯ + X_Nᴺ = 0`, whose equation is
the power sum `MvPolynomial.psum`. -/
@[simp]
theorem pencilPolynomial_zero : pencilPolynomial N (0 : R) = psum (Fin N) R N := by
  simp [pencilPolynomial_def]

/-- The equation is compatible with base change along any ring homomorphism. -/
@[simp]
theorem map_pencilPolynomial (f : R →+* S) (t : R) :
    map f (pencilPolynomial N t) = pencilPolynomial N (f t) := by
  simp [pencilPolynomial_def, psum]

@[simp]
theorem eval_pencilPolynomial (x : Fin N → R) (t : R) :
    eval x (pencilPolynomial N t) = ∑ i, x i ^ N - N * t * ∏ i, x i := by
  simp [pencilPolynomial_def, psum]

@[simp]
theorem aeval_pencilPolynomial [Algebra R S] (x : Fin N → S) (t : R) :
    aeval x (pencilPolynomial N t) = ∑ i, x i ^ N - N * algebraMap R S t * ∏ i, x i := by
  rw [aeval_def, ← eval_map, map_pencilPolynomial, eval_pencilPolynomial]

/-- The equation of the pencil is homogeneous of degree `N`. -/
theorem isHomogeneous_pencilPolynomial (t : R) : (pencilPolynomial N t).IsHomogeneous N :=
  (isHomogeneous_psum R N).sub ((isHomogeneous_prod_fin_X fun i ↦ i).C_mul _)

/-- The partial derivatives of the equation: `∂ᵢF = N Xᵢ^{N-1} - N t ∏_{j ≠ i} Xⱼ`. -/
theorem pderiv_pencilPolynomial (i : Fin N) (t : R) :
    pderiv i (pencilPolynomial N t) =
      C (N : R) * X i ^ (N - 1) - C ((N : R) * t) * ∏ j ∈ univ.erase i, X j := by
  simp [pencilPolynomial_def, pderiv_psum, pderiv_prod_X]

@[simp]
theorem eval_pderiv_pencilPolynomial (x : Fin N → R) (i : Fin N) (t : R) :
    eval x (pderiv i (pencilPolynomial N t)) =
      N * x i ^ (N - 1) - N * t * ∏ j ∈ univ.erase i, x j := by
  simp [pderiv_pencilPolynomial]

@[simp]
theorem aeval_pderiv_pencilPolynomial [Algebra R S] (x : Fin N → S) (i : Fin N) (t : R) :
    aeval x (pderiv i (pencilPolynomial N t)) =
      N * x i ^ (N - 1) - N * algebraMap R S t * ∏ j ∈ univ.erase i, x j := by
  simp [pderiv_pencilPolynomial]

/-- The diagonal second partial derivatives: `∂ᵢ∂ᵢF = N (N - 1) Xᵢ^{N-2}`. -/
theorem pderiv_pderiv_pencilPolynomial_self (i : Fin N) (t : R) :
    pderiv i (pderiv i (pencilPolynomial N t)) =
      C ((N : R) * (N - 1 : ℕ)) * X i ^ (N - 2) := by
  simp [pderiv_pencilPolynomial, pderiv_prod_X, Nat.sub_sub, mul_assoc]

/-- The mixed second partial derivatives: `∂ⱼ∂ᵢF = -N t ∏_{k ≠ i, j} Xₖ` for `i ≠ j`. -/
theorem pderiv_pderiv_pencilPolynomial_of_ne {i j : Fin N} (hij : i ≠ j) (t : R) :
    pderiv j (pderiv i (pencilPolynomial N t)) =
      -(C ((N : R) * t) * ∏ k ∈ (univ.erase i).erase j, X k) := by
  simp [pderiv_pencilPolynomial, pderiv_prod_X, pderiv_X_of_ne hij, hij.symm]

@[simp]
theorem eval_pderiv_pderiv_pencilPolynomial_self (x : Fin N → R) (i : Fin N) (t : R) :
    eval x (pderiv i (pderiv i (pencilPolynomial N t))) = N * (N - 1 : ℕ) * x i ^ (N - 2) := by
  simp [pderiv_pderiv_pencilPolynomial_self]

@[simp]
theorem eval_pderiv_pderiv_pencilPolynomial_of_ne (x : Fin N → R) {i j : Fin N} (hij : i ≠ j)
    (t : R) :
    eval x (pderiv j (pderiv i (pencilPolynomial N t))) =
      -(N * t * ∏ k ∈ (univ.erase i).erase j, x k) := by
  simp [pderiv_pderiv_pencilPolynomial_of_ne N hij]

end CommRing

/-! ### Zeros of the gradient over a domain -/

section Domain

variable {N : ℕ} {K : Type*} [CommRing K] [IsDomain K] {t : K} {x : Fin N → K}

/-- Over a domain in which `N` is nonzero, the partial derivative `∂ᵢF` vanishes at `x` exactly
when `xᵢ^{N-1} = t ∏_{j ≠ i} xⱼ`. -/
theorem eval_pderiv_pencilPolynomial_eq_zero_iff (hN : (N : K) ≠ 0) (i : Fin N) :
    eval x (pderiv i (pencilPolynomial N t)) = 0 ↔
      x i ^ (N - 1) = t * ∏ j ∈ univ.erase i, x j := by
  rw [eval_pderiv_pencilPolynomial, mul_assoc, ← mul_sub, mul_eq_zero, or_iff_right hN,
    sub_eq_zero]

/-- If `∂ᵢF` vanishes at `x`, then `xᵢᴺ = t ∏ⱼ xⱼ`. -/
theorem pow_eq_mul_prod_of_eval_pderiv_pencilPolynomial_eq_zero (hN : (N : K) ≠ 0) {i : Fin N}
    (h : eval x (pderiv i (pencilPolynomial N t)) = 0) : x i ^ N = t * ∏ j, x j := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  rw [← Finset.mul_prod_erase univ x (mem_univ i), mul_left_comm,
    ← (eval_pderiv_pencilPolynomial_eq_zero_iff hN i).mp h, ← pow_succ',
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0)]

/-- If `xᵢᴺ = t ∏ⱼ xⱼ` for every `i` and `N ≠ 0`, then either `x = 0` or no coordinate of `x`
vanishes: a vanishing coordinate kills the product and hence every `xᵢᴺ`. -/
private theorem ne_zero_of_forall_pow_eq_mul_prod (hN : N ≠ 0)
    (h : ∀ i, x i ^ N = t * ∏ j, x j) (hx : x ≠ 0) (i : Fin N) : x i ≠ 0 := by
  intro hi
  refine hx (funext fun k ↦ ?_)
  rw [Pi.zero_apply, ← pow_eq_zero_iff hN, h k, Finset.prod_eq_zero (mem_univ i) hi, mul_zero]

/-- **Zeros of the gradient.** Over a domain in which `N` is nonzero, the gradient of the
equation vanishes at a nonzero point `x` exactly when `xᵢᴺ = t ∏ⱼ xⱼ` for every `i`. -/
theorem forall_eval_pderiv_pencilPolynomial_eq_zero_iff (hN : (N : K) ≠ 0) (hx : x ≠ 0) :
    (∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) ↔ ∀ i, x i ^ N = t * ∏ j, x j := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  refine ⟨fun h i ↦ pow_eq_mul_prod_of_eval_pderiv_pencilPolynomial_eq_zero hN (h i),
    fun h i ↦ ?_⟩
  rw [eval_pderiv_pencilPolynomial_eq_zero_iff hN]
  refine mul_left_cancel₀ (ne_zero_of_forall_pow_eq_mul_prod hN0 h hx i) ?_
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0), h i, mul_left_comm,
    Finset.mul_prod_erase univ x (mem_univ i)]

/-- At a nonzero zero of the gradient no coordinate vanishes. -/
theorem ne_zero_of_forall_eval_pderiv_pencilPolynomial_eq_zero (hN : (N : K) ≠ 0)
    (h : ∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) (hx : x ≠ 0) (i : Fin N) :
    x i ≠ 0 :=
  ne_zero_of_forall_pow_eq_mul_prod (by rintro rfl; simp at hN)
    ((forall_eval_pderiv_pencilPolynomial_eq_zero_iff hN hx).mp h) hx i

/-- **A zero of the gradient lies on the hypersurface**, by Euler's identity
`∑ᵢ xᵢ ∂ᵢF(x) = N F(x)` for the homogeneous equation of degree `N`. So the singular points of the
fibre are the nonzero zeros of the gradient. -/
theorem eval_pencilPolynomial_eq_zero_of_forall_eval_pderiv_eq_zero (hN : (N : K) ≠ 0)
    (h : ∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) :
    eval x (pencilPolynomial N t) = 0 := by
  have := congrArg (eval x) (isHomogeneous_pencilPolynomial N t).sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, h, mul_zero, sum_const_zero, nsmul_eq_mul, map_natCast]
    at this
  exact (mul_eq_zero.mp this.symm).resolve_left hN

/-- **Only the fibres over `μ_N` are singular.** If the gradient of the equation vanishes at a
nonzero point, then `tᴺ = 1`: multiplying the equations `xᵢᴺ = t ∏ⱼ xⱼ` gives
`(∏ⱼ xⱼ)ᴺ = tᴺ (∏ⱼ xⱼ)ᴺ`, and `∏ⱼ xⱼ ≠ 0`. -/
theorem pow_eq_one_of_forall_eval_pderiv_pencilPolynomial_eq_zero (hN : (N : K) ≠ 0)
    (h : ∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) (hx : x ≠ 0) : t ^ N = 1 := by
  have h' := (forall_eval_pderiv_pencilPolynomial_eq_zero_iff hN hx).mp h
  have hP : (∏ j, x j) ^ N ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ ↦
      ne_zero_of_forall_eval_pderiv_pencilPolynomial_eq_zero hN h hx i)
  refine (mul_eq_right₀ hP).mp ?_
  calc t ^ N * (∏ j, x j) ^ N = ∏ _j : Fin N, t * ∏ j, x j := by
        rw [← mul_pow, prod_const, card_univ, Fintype.card_fin]
    _ = (∏ j, x j) ^ N := by rw [← prod_pow]; exact prod_congr rfl fun j _ ↦ (h' j).symm

/-- **The fibres off `μ_N` are nonsingular.** If `tᴺ ≠ 1` and `N` is nonzero in the domain `K`,
the gradient of the equation vanishes at no nonzero point of `Kᴺ`. -/
theorem eq_zero_of_forall_eval_pderiv_pencilPolynomial_eq_zero (hN : (N : K) ≠ 0)
    (ht : t ^ N ≠ 1) (h : ∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) : x = 0 := by
  by_contra hx
  exact ht (pow_eq_one_of_forall_eval_pderiv_pencilPolynomial_eq_zero hN h hx)

/-- **The Jacobian criterion hypothesis for the fibres off `μ_N`.** For a parameter `t` in a
commutative ring `R` and an `R`-algebra `K` that is a domain, if `N` is nonzero in `K` and the
image of `t` is not an `N`-th root of unity, then at every nonzero point of `Kᴺ` some partial
derivative of the equation is nonzero. -/
theorem exists_aeval_pderiv_pencilPolynomial_ne_zero {R : Type*} [CommRing R] [Algebra R K]
    {t : R} (hN : (N : K) ≠ 0) (ht : algebraMap R K t ^ N ≠ 1) {b : Fin N → K} (hb : b ≠ 0) :
    ∃ j, aeval b (pderiv j (pencilPolynomial N t)) ≠ 0 := by
  by_contra! h
  refine hb (eq_zero_of_forall_eval_pderiv_pencilPolynomial_eq_zero hN ht fun j ↦ ?_)
  rw [← map_pencilPolynomial, pderiv_map, eval_map, ← aeval_def]
  exact h j

end Domain

/-! ### Singular points over a field -/

section Field

variable {N : ℕ} {K : Type*} [Field K] {t : K} {x : Fin N → K}

/-- **Singular points in coordinates.** Over a field in which `N` is nonzero, the gradient of the
equation vanishes at a nonzero point `x` exactly when `x` is a multiple of a vector
`(ξ₁, …, ξ_N)` of `N`-th roots of unity with `t ∏ ξᵢ = 1`. -/
theorem forall_eval_pderiv_pencilPolynomial_eq_zero_iff_exists_rootsOfUnity (hN : (N : K) ≠ 0)
    (hx : x ≠ 0) :
    (∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) ↔
      ∃ (c : K) (ξ : Fin N → rootsOfUnity N K),
        (∏ i, ((ξ i : Kˣ) : K)) * t = 1 ∧ x = c • fun i ↦ ((ξ i : Kˣ) : K) := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : NeZero N := ⟨hN0⟩
  rw [forall_eval_pderiv_pencilPolynomial_eq_zero_iff hN hx]
  constructor
  · intro h
    have hc : x 0 ≠ 0 := ne_zero_of_forall_pow_eq_mul_prod hN0 h hx 0
    have hcN : x 0 ^ N ≠ 0 := pow_ne_zero _ hc
    -- every coordinate is `x 0` times an `N`-th root of unity, since all `xᵢᴺ` agree
    have hξ (i : Fin N) : (x i / x 0) ^ N = 1 := by
      rw [div_pow, h i, ← h 0, div_self hcN]
    refine ⟨x 0, fun i ↦ rootsOfUnity.mkOfPowEq _ (hξ i), ?_, funext fun i ↦ ?_⟩
    · obtain ⟨ht, hP⟩ := mul_ne_zero_iff.mp (h 0 ▸ hcN)
      simp only [rootsOfUnity.coe_mkOfPowEq, prod_div_distrib, prod_const, card_univ,
        Fintype.card_fin, h 0]
      field_simp
    · simp [mul_div_cancel₀ _ hc]
  · rintro ⟨c, ξ, hξ, rfl⟩ i
    have hξN (j : Fin N) : ((ξ j : Kˣ) : K) ^ N = 1 := (mem_rootsOfUnity' N _).mp (ξ j).property
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hξN, mul_one, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    rw [mul_left_comm, mul_comm t, hξ, mul_one]

namespace SymmetryGroup

variable (N K) in
/-- The point `[ξ₁ : ⋯ : ξ_N]` of `ℙ^{N-1}` attached to the class `[ξ]` of `ξ ∈ μ_N^N` in the
symmetry group `H = μ_N^N / μ_N` of the Dwork pencil: the image of `(1 : ⋯ : 1)` under `[ξ]`,
which acts by scaling the coordinates. It is well defined because a diagonal root of unity
scales the vector `(ξ₁, …, ξ_N)`. -/
noncomputable def toProjectivization [NeZero N] : SymmetryGroup N K → ℙ K (Fin N → K) :=
  Quotient.lift (fun ξ ↦ Projectivization.mk K (fun i ↦ ((ξ i : Kˣ) : K))
      fun h ↦ (ξ 0 : Kˣ).ne_zero (congrFun h 0)) fun ξ η h ↦ by
    obtain ⟨ζ, hζ⟩ := mk_eq_mk_iff.mp (Quotient.sound h)
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨(ζ : Kˣ)⁻¹, funext fun i ↦ ?_⟩
    simp [hζ, Units.smul_def]

@[simp]
theorem toProjectivization_mk [NeZero N] (ξ : Fin N → rootsOfUnity N K) :
    toProjectivization N K (ξ : SymmetryGroup N K) =
      Projectivization.mk K (fun i ↦ ((ξ i : Kˣ) : K)) fun h ↦ (ξ 0 : Kˣ).ne_zero (congrFun h 0) :=
  (rfl)

/-- **The points `[ξ]` are distinct**: the map `[ξ] ↦ [ξ₁ : ⋯ : ξ_N]` is injective. A scalar
relating two such vectors is itself an `N`-th root of unity, so the two tuples differ by a
diagonal element. -/
theorem toProjectivization_injective [NeZero N] :
    Function.Injective (toProjectivization N K) := by
  intro a b hab
  induction a using QuotientGroup.induction_on with | H ξ => ?_
  induction b using QuotientGroup.induction_on with | H η => ?_
  rw [toProjectivization_mk, toProjectivization_mk, Projectivization.mk_eq_mk_iff] at hab
  obtain ⟨a, ha⟩ := hab
  have hai (i : Fin N) : (a : K) * ((η i : Kˣ) : K) = ((ξ i : Kˣ) : K) := congrFun ha i
  have haN : a ∈ rootsOfUnity N K := by
    rw [mem_rootsOfUnity']
    have h0 := congrArg (· ^ N) (hai 0)
    simp only [mul_pow, (mem_rootsOfUnity' N _).mp (η 0).property,
      (mem_rootsOfUnity' N _).mp (ξ 0).property, mul_one] at h0
    exact h0
  refine mk_eq_mk_iff.mpr ⟨⟨a, haN⟩⁻¹, fun i ↦ rootsOfUnity.coe_injective ?_⟩
  simp [← hai i]

end SymmetryGroup

open SymmetryGroup

/-- **Singular points and the symmetry group.** Over a field in which `N` is nonzero, the
gradient of the equation vanishes at a nonzero point `x` exactly when `[x]` is a point
`[ξ₁ : ⋯ : ξ_N]` attached to a class `[ξ]` of the symmetry group whose product `∏ ξᵢ` is `t⁻¹`.
-/
private theorem forall_eval_pderiv_pencilPolynomial_eq_zero_iff_exists_toProjectivization_eq
    [NeZero N] (hN : (N : K) ≠ 0) (hx : x ≠ 0) :
    (∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) ↔
      ∃ h : SymmetryGroup N K, ((prodHom N K h : Kˣ) : K) * t = 1 ∧
        toProjectivization N K h = Projectivization.mk K x hx := by
  rw [forall_eval_pderiv_pencilPolynomial_eq_zero_iff_exists_rootsOfUnity hN hx]
  constructor
  · rintro ⟨c, ξ, hξ, rfl⟩
    refine ⟨ξ, by simpa using hξ, ?_⟩
    rw [toProjectivization_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨c⁻¹, ?_⟩
    have hc : c ≠ 0 := by rintro rfl; exact hx (zero_smul K _)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨h, hh, hp⟩
    induction h using QuotientGroup.induction_on with | H ξ => ?_
    rw [toProjectivization_mk, Projectivization.mk_eq_mk_iff'] at hp
    obtain ⟨a, ha⟩ := hp
    refine ⟨a⁻¹, ξ, by simpa using hh, ?_⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact (ξ 0 : Kˣ).ne_zero (by simpa using (congrFun ha 0).symm)
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]

variable (N) in
/-- The **singular locus** of the fibre of the Dwork pencil at `t`: the points of the fibre in
`ℙ^{N-1}` at which every partial derivative of the equation vanishes, that is, the singular
points of the projective hypersurface. -/
noncomputable def singularLocus (t : K) : Set (ℙ K (Fin N → K)) :=
  projectiveZeroLocus ((Ideal.span {pencilPolynomial N t}).derivativeIdeal K)

/-- The singular locus is the projective zero set of the ideal generated by the equation and its
derivatives. -/
theorem singularLocus_def (t : K) :
    singularLocus N t =
      projectiveZeroLocus ((Ideal.span {pencilPolynomial N t}).derivativeIdeal K) :=
  (rfl)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The point of a nonzero vector `v` is singular exactly when the equation and its gradient
vanish at `v`; this does not depend on the representative, since the equation and its partial
derivatives are homogeneous. -/
@[simp]
theorem mk_mem_singularLocus_iff {v : Fin N → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ singularLocus N t ↔
      eval v (pencilPolynomial N t) = 0 ∧ ∀ i, eval v (pderiv i (pencilPolynomial N t)) = 0 := by
  have hF := isHomogeneous_pencilPolynomial N t
  rw [singularLocus_def, Ideal.derivativeIdeal_span_singleton, mk_mem_projectiveZeroLocus_iff]
  · simpa [mem_zeroLocus_iff, aeval_eq_eval] using
      Set.ext_iff.mp (zeroLocus_span (K := K)
        (insert (pencilPolynomial N t) (Set.range fun i ↦ pderiv i (pencilPolynomial N t)))) v
  · refine Ideal.homogeneous_span _ _ ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨_, hF⟩, ⟨_, hF.pderiv⟩]

/-- When `N` is nonzero in `K`, the point of a nonzero vector `v` is singular exactly when the
gradient vanishes at `v`: the equation then vanishes too, by Euler's identity. -/
theorem mk_mem_singularLocus_iff_of_natCast_ne_zero (hN : (N : K) ≠ 0) {v : Fin N → K}
    (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ singularLocus N t ↔
      ∀ i, eval v (pderiv i (pencilPolynomial N t)) = 0 := by
  rw [mk_mem_singularLocus_iff,
    and_iff_right_of_imp (eval_pencilPolynomial_eq_zero_of_forall_eval_pderiv_eq_zero hN)]

/-- **The fibres off `μ_N` are nonsingular**: if `tᴺ ≠ 1` and `N` is nonzero in `K`, the
singular locus of the fibre at `t` is empty. -/
theorem singularLocus_eq_empty (hN : (N : K) ≠ 0) (ht : t ^ N ≠ 1) : singularLocus N t = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr <| Projectivization.ind fun _ hv h ↦
    hv (eq_zero_of_forall_eval_pderiv_pencilPolynomial_eq_zero hN ht
      ((mk_mem_singularLocus_iff_of_natCast_ne_zero hN hv).mp h))

/-- **The singular locus of the fibre at `t`** is the image under `[ξ] ↦ [ξ₁ : ⋯ : ξ_N]` of the
classes `[ξ]` of the symmetry group with `t ∏ ξᵢ = 1`, a coset of `H₀` when `tᴺ = 1`. -/
theorem singularLocus_eq_image [NeZero N] (hN : (N : K) ≠ 0) :
    singularLocus N t =
      toProjectivization N K '' {h | ((prodHom N K h : Kˣ) : K) * t = 1} := by
  ext p
  induction p using Projectivization.ind with | h _ hv => ?_
  rw [mk_mem_singularLocus_iff_of_natCast_ne_zero hN,
    forall_eval_pderiv_pencilPolynomial_eq_zero_iff_exists_toProjectivization_eq hN hv,
    Set.mem_image]
  simp only [Set.mem_ofPred_eq]

/-- **The singular locus of the fibre at `t = 1`** consists of the `H₀`-translates of
`(1 : ⋯ : 1)`: it is the image of `H₀ = {∏ ξᵢ = 1} / μ_N` under `[ξ] ↦ [ξ₁ : ⋯ : ξ_N]`. -/
theorem singularLocus_one_eq_image [NeZero N] (hN : (N : K) ≠ 0) :
    singularLocus N (1 : K) = toProjectivization N K '' (fiberSubgroup N K : Set _) := by
  rw [singularLocus_eq_image hN]
  congr 1
  ext h
  simp only [Set.mem_ofPred_eq, mul_one, SetLike.mem_coe, mem_fiberSubgroup_iff,
    ← rootsOfUnity.coe_injective.eq_iff, OneMemClass.coe_one, Units.val_one]

/-- **Counting singular points.** If `tᴺ = 1` and `N` is nonzero in the field `K`, the singular
locus of the fibre at `t` is in bijection with the subgroup `H₀` of the symmetry group: it is the
injective image of the coset of `H₀` of classes with product `t⁻¹`. -/
theorem natCard_singularLocus [NeZero N] (hN : (N : K) ≠ 0) (ht : t ^ N = 1) :
    Nat.card (singularLocus N t) = Nat.card (fiberSubgroup N K) := by
  rw [singularLocus_eq_image hN, Nat.card_image_of_injective toProjectivization_injective]
  -- the condition cuts out the fibre of `prodHom` over `t⁻¹`, a translate of its kernel `H₀`
  obtain ⟨h₀, hh₀⟩ := prodHom_surjective N K (rootsOfUnity.mkOfPowEq t ht)⁻¹
  rw [fiberSubgroup_eq_ker, ← (prodHom N K).card_fiber_eq_card_ker hh₀]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun h ↦ ?_)
  rw [eq_inv_iff_mul_eq_one, ← rootsOfUnity.coe_injective.eq_iff]
  simp

/-- **Each singular fibre has `N^{N-2}` singular points**: for `tᴺ = 1`, when the field `K` has
enough `N`-th roots of unity. -/
theorem natCard_singularLocus_eq_pow [NeZero N] [HasEnoughRootsOfUnity K N] (ht : t ^ N = 1) :
    Nat.card (singularLocus N t) = N ^ (N - 2) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  have := hζ.neZero'
  rw [natCard_singularLocus (NeZero.ne _) ht, natCard_fiberSubgroup_eq_pow]

/-! ### The Hessian at a singular point -/

/-- At a zero of the gradient, the Hessian conjugated by `diag(x)` is `N c (N I - J)`, where
`c = t ∏ⱼ xⱼ = xᵢᴺ` and `J` is the all-ones matrix. -/
private theorem mul_eval_pderiv_pderiv_pencilPolynomial_mul (h : ∀ i, x i ^ N = t * ∏ j, x j)
    (i j : Fin N) :
    x i * eval x (pderiv j (pderiv i (pencilPolynomial N t))) * x j =
      N * (t * ∏ k, x k) * ((if i = j then (N : K) else 0) - 1) := by
  by_cases hij : i = j
  · subst hij
    rw [eval_pderiv_pderiv_pencilPolynomial_self, ite_eq_left rfl, ← h i]
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N
      · exact i.elim0
      · simp
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
      calc x i * (N * (N - 1) * x i ^ (N - 2)) * x i = N * (x i ^ (N - 2) * x i ^ 2) * (N - 1) := by
            ring
        _ = N * x i ^ N * (N - 1) := by rw [← pow_add, Nat.sub_add_cancel hN]
  · rw [eval_pderiv_pderiv_pencilPolynomial_of_ne _ _ hij, ite_eq_right hij,
      ← Finset.mul_prod_erase univ x (mem_univ i),
      ← Finset.mul_prod_erase (univ.erase i) x (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
    ring

/-- At a zero of the gradient with no vanishing coordinate, the `i`-th coordinate of the Hessian
applied to `v` is `xᵢ⁻¹ N c (N wᵢ - ∑ⱼ wⱼ)` with `wⱼ = vⱼ / xⱼ` and `c = t ∏ⱼ xⱼ`. -/
private theorem mul_hessian_mulVec_apply (h : ∀ i, x i ^ N = t * ∏ j, x j) (hx : ∀ i, x i ≠ 0)
    (v : Fin N → K) (i : Fin N) :
    x i * ((hessian pderiv (pencilPolynomial N t)).map (eval x) *ᵥ v) i =
      N * (t * ∏ k, x k) * (N * (v i / x i) - ∑ j, v j / x j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessian_apply, mul_sum]
  calc ∑ j, x i * (eval x (pderiv i (pderiv j (pencilPolynomial N t))) * v j)
      = ∑ j, x i * eval x (pderiv j (pderiv i (pencilPolynomial N t))) * x j * (v j / x j) :=
        sum_congr rfl fun j _ ↦ by
          rw [pderiv_comm, mul_assoc _ (x j), mul_div_cancel₀ _ (hx j), mul_assoc]
    _ = ∑ j, N * (t * ∏ k, x k) * ((if i = j then (N : K) else 0) - 1) * (v j / x j) := by
        simp_rw [mul_eval_pderiv_pderiv_pencilPolynomial_mul h]
    _ = N * (t * ∏ k, x k) * (N * (v i / x i) - ∑ j, v j / x j) := by
        simp only [sub_mul, ite_mul, zero_mul, one_mul, mul_sub, sum_sub_distrib, mul_assoc,
          ← mul_sum, sum_ite_eq, mem_univ, ite_true]

/-- **The Hessian at a singular point has kernel the line of the point.** Over a field in which
`N` is nonzero, at a nonzero zero `x` of the gradient the Hessian matrix `(∂ᵢ∂ⱼF(x))` has kernel
exactly `K x`; so the Hessian form induces a nondegenerate form on `Kᴺ / K x`, which away from
characteristic `2` says that `[x]` is an ordinary double point of the fibre. -/
theorem ker_mulVecLin_hessian_pencilPolynomial (hN : (N : K) ≠ 0) (hx : x ≠ 0)
    (h : ∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) :
    LinearMap.ker ((hessian pderiv (pencilPolynomial N t)).map (eval x)).mulVecLin = K ∙ x := by
  have h' := (forall_eval_pderiv_pencilPolynomial_eq_zero_iff hN hx).mp h
  have hx0 := ne_zero_of_forall_eval_pderiv_pencilPolynomial_eq_zero hN h hx
  obtain ⟨i₀⟩ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (by rintro rfl; simp at hN)⟩⟩
  have hc : (N : K) * (t * ∏ k, x k) ≠ 0 :=
    mul_ne_zero hN (by rw [← h' i₀]; exact pow_ne_zero _ (hx0 i₀))
  -- `v` is in the kernel exactly when `N wᵢ = ∑ⱼ wⱼ` for all `i`, with `wⱼ = vⱼ / xⱼ`
  have key (v : Fin N → K) (i : Fin N) :
      ((hessian pderiv (pencilPolynomial N t)).map (eval x) *ᵥ v) i = 0 ↔
        (N : K) * (v i / x i) = ∑ j, v j / x j := by
    rw [← mul_right_inj' (hx0 i), mul_zero, mul_hessian_mulVec_apply h' hx0, mul_eq_zero,
      or_iff_right hc, sub_eq_zero]
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton,
    funext_iff, Pi.zero_apply, key]
  constructor
  · intro hv
    refine ⟨(∑ j, v j / x j) / N, fun i ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, ← hv i, mul_div_cancel_left₀ _ hN, div_mul_cancel₀ _ (hx0 i)]
  · rintro ⟨a, ha⟩ i
    simp only [← ha, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hx0 _), sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The Hessian at a singular point has rank `N - 1`**: at every singular point of a fibre of
the Dwork pencil over a field in which `N` is nonzero, the Hessian matrix has rank `N - 1`. -/
theorem rank_hessian_pencilPolynomial (hN : (N : K) ≠ 0) (hx : x ≠ 0)
    (h : ∀ i, eval x (pderiv i (pencilPolynomial N t)) = 0) :
    ((hessian pderiv (pencilPolynomial N t)).map (eval x)).rank = N - 1 := by
  have := LinearMap.finrank_range_add_finrank_ker
    ((hessian pderiv (pencilPolynomial N t)).map (eval x)).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, ker_mulVecLin_hessian_pencilPolynomial hN hx h,
    finrank_span_singleton hx, Module.finrank_fin_fun] at this
  omega

end Field

end TauCeti.Dwork
