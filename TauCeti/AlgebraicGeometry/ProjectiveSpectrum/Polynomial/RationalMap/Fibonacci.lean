/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.AlgebraicGeometry.Birational.Iterate
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.RationalMap.Composition
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.Analysis.SpecificLimits.Fibonacci

/-!
# The Fibonacci map of the projective plane

The Fibonacci map is the rational map `f = [yz : xy : z²]` of the projective plane, written here in
the coordinates `x = x₀`, `y = x₁` and `z = x₂`. On the affine chart `z = 1` it is the map
`(x, y) ↦ (y, xy)`, which is birational with inverse `(u, v) ↦ (v / u, u)`. In projective
coordinates the inverse is `[x₁x₂ : x₀² : x₀x₂]`; so `f` is dominant and has topological degree
`1`.

The iterates of `f` are monomial maps whose exponents are Fibonacci numbers: for `n ≥ 1`,
`fⁿ = [x^{fib (n-1)} y^{fib n} z^{fib n} : x^{fib n} y^{fib (n+1)} : z^{fib (n+2)}]`. Substituting
`f` into these forms produces the common factor `z^{fib n}`, and dividing it out gives the forms of
`fⁿ⁺¹`. The forms of `fⁿ` have no common factor, so the degree of `fⁿ` is `fib (n + 2)`, also for
`n = 0`, where `f⁰` is the identity. Hence `(deg fⁿ)^{1/n}` tends to the golden ratio `φ`. This
limit is Silverman's definition of the first dynamical degree `λ₁(f)` on the projective plane; its
identification with `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree` is not proved here.
Since `deg f = 2`, the degrees of the iterates grow strictly more slowly than the powers of
`deg f`.

To avoid a natural subtraction, `AlgebraicGeometry.Proj.fibonacciIterateForm R n` are the forms of
`fⁿ⁺¹`, of degree `fib (n + 3)`.

## Main definitions

* `AlgebraicGeometry.Proj.fibonacciForm R`: the forms `(x₁x₂, x₀x₁, x₂²)` of the Fibonacci map.
* `AlgebraicGeometry.Proj.fibonacciInvForm R`: the forms `(x₁x₂, x₀², x₀x₂)` of its inverse.
* `AlgebraicGeometry.Proj.fibonacciIterateForm R n`: the forms of its `(n + 1)`-st iterate.

## Main results

* `AlgebraicGeometry.Proj.rationalMapOfForms_fibonacciForm_comp_fibonacciInvForm` and
  `AlgebraicGeometry.Proj.rationalMapOfForms_fibonacciInvForm_comp_fibonacciForm`: the two maps
  are inverse to each other.
* `AlgebraicGeometry.Proj.topologicalDegree_rationalMapOfForms_fibonacciForm`: the Fibonacci map
  has topological degree `1`.
* `AlgebraicGeometry.Proj.rationalMapOfForms_fibonacciIterateForm`: the forms of the iterates.
* `AlgebraicGeometry.Proj.isJointlyRelPrime_fibonacciIterateForm`: they have no common factor.
* `AlgebraicGeometry.Scheme.RationalMap.formsDegree_iterate_rationalMapOfForms_fibonacciForm`:
  `deg fⁿ = fib (n + 2)`.
* `Scheme.RationalMap.tendsto_formsDegree_iterate_rationalMapOfForms_fibonacciForm` (in the
  namespace `AlgebraicGeometry`): `(deg fⁿ)^{1/n} → φ`.

## References

* J. H. Silverman, *Dynamical degree, arithmetic entropy, and canonical heights for dominant
  rational self-maps of projective space*, Ergodic Theory Dynam. Systems 34 (2014), §1, Example 5.
-/

public section

open Filter MvPolynomial
open TauCeti (IsJointlyRelPrime)
open scoped Topology goldenRatio

noncomputable section

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R]

local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin 3) R

/-- The monomial `x₀^a x₁^b x₂^c` is a form of degree `a + b + c`. -/
private theorem monomial_mem (a b c : ℕ) :
    (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) R) ∈ ℬ (a + b + c) :=
  (mem_homogeneousSubmodule _ _).mpr
    (((isHomogeneous_X_pow 0 a).mul (isHomogeneous_X_pow 1 b)).mul (isHomogeneous_X_pow 2 c))

/-- The product `xᵢxⱼ` of two coordinates is a quadratic form. -/
private theorem X_mul_X_mem (i j : Fin 3) : (X i * X j : MvPolynomial (Fin 3) R) ∈ ℬ 2 :=
  (mem_homogeneousSubmodule _ _).mpr ((isHomogeneous_X R i).mul (isHomogeneous_X R j))

/-- The square `xᵢ²` of a coordinate is a quadratic form. -/
private theorem X_sq_mem (i : Fin 3) : (X i ^ 2 : MvPolynomial (Fin 3) R) ∈ ℬ 2 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow i 2)

/-- The forms `(x₁x₂, x₀x₁, x₂²)` of the Fibonacci map `[yz : xy : z²]` of the projective plane, in
the coordinates `x = x₀`, `y = x₁` and `z = x₂`. -/
def fibonacciForm : Fin 3 → ℬ 2 :=
  ![⟨X 1 * X 2, X_mul_X_mem R 1 2⟩, ⟨X 0 * X 1, X_mul_X_mem R 0 1⟩, ⟨X 2 ^ 2, X_sq_mem R 2⟩]

@[simp]
theorem coe_fibonacciForm (i : Fin 3) :
    (fibonacciForm R i : MvPolynomial (Fin 3) R) = ![X 1 * X 2, X 0 * X 1, X 2 ^ 2] i := by
  fin_cases i <;> rfl

/-- The forms `(x₁x₂, x₀², x₀x₂)` of the inverse `[vw : u² : uw]` of the Fibonacci map. -/
def fibonacciInvForm : Fin 3 → ℬ 2 :=
  ![⟨X 1 * X 2, X_mul_X_mem R 1 2⟩, ⟨X 0 ^ 2, X_sq_mem R 0⟩, ⟨X 0 * X 2, X_mul_X_mem R 0 2⟩]

@[simp]
theorem coe_fibonacciInvForm (i : Fin 3) :
    (fibonacciInvForm R i : MvPolynomial (Fin 3) R) = ![X 1 * X 2, X 0 ^ 2, X 0 * X 2] i := by
  fin_cases i <;> rfl

/-- The forms of degree `fib (n + 3)` which define the `(n + 1)`-st iterate of the Fibonacci map:
`(x₀^{fib n} x₁^{fib (n+1)} x₂^{fib (n+1)}, x₀^{fib (n+1)} x₁^{fib (n+2)}, x₂^{fib (n+3)})`. -/
def fibonacciIterateForm (n : ℕ) : Fin 3 → ℬ (Nat.fib (n + 3)) :=
  ![⟨X 0 ^ Nat.fib n * X 1 ^ Nat.fib (n + 1) * X 2 ^ Nat.fib (n + 1), by
      have h : Nat.fib n + Nat.fib (n + 1) + Nat.fib (n + 1) = Nat.fib (n + 3) := by
        rw [Nat.fib_add_two (n := n + 1), Nat.fib_add_two]; ring
      exact h ▸ monomial_mem R _ _ _⟩,
    ⟨X 0 ^ Nat.fib (n + 1) * X 1 ^ Nat.fib (n + 2), by
      have h := monomial_mem R (Nat.fib (n + 1)) (Nat.fib (n + 2)) 0
      rwa [pow_zero, mul_one, add_zero, ← Nat.fib_add_two (n := n + 1)] at h⟩,
    ⟨X 2 ^ Nat.fib (n + 3), (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow 2 _)⟩]

@[simp]
theorem coe_fibonacciIterateForm (n : ℕ) (i : Fin 3) :
    (fibonacciIterateForm R n i : MvPolynomial (Fin 3) R) =
      ![X 0 ^ Nat.fib n * X 1 ^ Nat.fib (n + 1) * X 2 ^ Nat.fib (n + 1),
        X 0 ^ Nat.fib (n + 1) * X 1 ^ Nat.fib (n + 2), X 2 ^ Nat.fib (n + 3)] i := by
  fin_cases i <;> rfl

/-- Substituting the Fibonacci map into its inverse gives the coordinates times `x₁x₂²`. -/
theorem coe_compForms_fibonacciForm_fibonacciInvForm (i : Fin 3) :
    (compForms (fibonacciForm R) (fibonacciInvForm R) i : MvPolynomial (Fin 3) R) =
      X 1 * X 2 ^ 2 * X i := by
  fin_cases i <;> simp <;> ring

/-- Substituting the inverse of the Fibonacci map into the Fibonacci map gives the coordinates
times `x₀²x₂`. -/
theorem coe_compForms_fibonacciInvForm_fibonacciForm (i : Fin 3) :
    (compForms (fibonacciInvForm R) (fibonacciForm R) i : MvPolynomial (Fin 3) R) =
      X 0 ^ 2 * X 2 * X i := by
  fin_cases i <;> simp <;> ring

/-- Substituting the Fibonacci map into the forms of its `(n + 1)`-st iterate gives the forms of
its `(n + 2)`-nd iterate times `x₂^{fib (n + 1)}`. -/
theorem coe_compForms_fibonacciForm_fibonacciIterateForm (n : ℕ) (i : Fin 3) :
    (compForms (fibonacciForm R) (fibonacciIterateForm R n) i : MvPolynomial (Fin 3) R) =
      X 2 ^ Nat.fib (n + 1) * (fibonacciIterateForm R (n + 1) i : MvPolynomial (Fin 3) R) := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h4 : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  fin_cases i <;> simp only [coe_compForms, coe_fibonacciIterateForm, coe_fibonacciForm] <;>
    simp [h4, h3, h2] <;> ring

variable [IsDomain R]

/-- Over a domain, the forms of the Fibonacci map do not vanish simultaneously everywhere, so they
define a rational map. -/
theorem dense_formsDomain_fibonacciForm :
    Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ)) :=
  dense_formsDomain _ fun h ↦ pow_ne_zero 2 (X_ne_zero (R := R) (2 : Fin 3))
    (by simpa using congrArg Subtype.val (congrFun h 2))

/-- Over a domain, the forms of the inverse of the Fibonacci map do not vanish simultaneously
everywhere, so they define a rational map. -/
theorem dense_formsDomain_fibonacciInvForm :
    Dense (formsDomain (fibonacciInvForm R) : Set (Proj ℬ)) :=
  dense_formsDomain _ fun h ↦ pow_ne_zero 2 (X_ne_zero (R := R) (0 : Fin 3))
    (by simpa using congrArg Subtype.val (congrFun h 1))

/-- Over a domain, the forms of the iterates of the Fibonacci map do not vanish simultaneously
everywhere. -/
theorem dense_formsDomain_fibonacciIterateForm (n : ℕ) :
    Dense (formsDomain (fibonacciIterateForm R n) : Set (Proj ℬ)) :=
  dense_formsDomain _ fun h ↦ pow_ne_zero (Nat.fib (n + 3)) (X_ne_zero (R := R) (2 : Fin 3))
    (by simpa using congrArg Subtype.val (congrFun h 2))

/-- The Fibonacci map is dominant: it has the inverse `[x₁x₂ : x₀² : x₀x₂]`. -/
instance isDominant_rationalMapOfForms_fibonacciForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ))) :
    (rationalMapOfForms (fibonacciForm R) h).IsDominant :=
  isDominant_rationalMapOfForms_of_aeval_eq_mul_X _ h (fun i ↦ fibonacciInvForm R i)
    (mul_ne_zero (pow_ne_zero 2 (X_ne_zero 0)) (X_ne_zero 2)) fun i ↦ by
      rw [← coe_compForms, coe_compForms_fibonacciInvForm_fibonacciForm]

/-- The inverse of the Fibonacci map is dominant. -/
instance isDominant_rationalMapOfForms_fibonacciInvForm
    (h : Dense (formsDomain (fibonacciInvForm R) : Set (Proj ℬ))) :
    (rationalMapOfForms (fibonacciInvForm R) h).IsDominant :=
  isDominant_rationalMapOfForms_of_aeval_eq_mul_X _ h (fun i ↦ fibonacciForm R i)
    (mul_ne_zero (X_ne_zero 1) (pow_ne_zero 2 (X_ne_zero 2))) fun i ↦ by
      rw [← coe_compForms, coe_compForms_fibonacciForm_fibonacciInvForm]

/-- The Fibonacci map followed by `[x₁x₂ : x₀² : x₀x₂]` is the identity. -/
@[simp]
theorem rationalMapOfForms_fibonacciForm_comp_fibonacciInvForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ)))
    (h' : Dense (formsDomain (fibonacciInvForm R) : Set (Proj ℬ))) :
    (rationalMapOfForms (fibonacciForm R) h).comp (rationalMapOfForms (fibonacciInvForm R) h') =
      Scheme.RationalMap.id _ :=
  rationalMapOfForms_comp_eq_id_of_compForms_eq_mul_X _ h h'
    (coe_compForms_fibonacciForm_fibonacciInvForm R)

/-- `[x₁x₂ : x₀² : x₀x₂]` followed by the Fibonacci map is the identity. -/
@[simp]
theorem rationalMapOfForms_fibonacciInvForm_comp_fibonacciForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ)))
    (h' : Dense (formsDomain (fibonacciInvForm R) : Set (Proj ℬ))) :
    (rationalMapOfForms (fibonacciInvForm R) h').comp (rationalMapOfForms (fibonacciForm R) h) =
      Scheme.RationalMap.id _ :=
  rationalMapOfForms_comp_eq_id_of_compForms_eq_mul_X _ h' h
    (coe_compForms_fibonacciInvForm_fibonacciForm R)

/-- **The Fibonacci map is birational**: its topological degree is `1`. -/
@[simp]
theorem topologicalDegree_rationalMapOfForms_fibonacciForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ))) :
    (rationalMapOfForms (fibonacciForm R) h).topologicalDegree = 1 :=
  (Scheme.RationalMap.topologicalDegree_eq_one_of_comp_eq_id _ _
    (rationalMapOfForms_fibonacciForm_comp_fibonacciInvForm R h
      (dense_formsDomain_fibonacciInvForm R))).1

/-- **The iterates of the Fibonacci map**: for `n ≥ 1`, the `n`-th iterate of `[yz : xy : z²]` is
`[x^{fib (n-1)} y^{fib n} z^{fib n} : x^{fib n} y^{fib (n+1)} : z^{fib (n+2)}]`, stated here for
`n + 1`. -/
theorem rationalMapOfForms_fibonacciIterateForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ))) (n : ℕ)
    (hn : Dense (formsDomain (fibonacciIterateForm R n) : Set (Proj ℬ))) :
    rationalMapOfForms (fibonacciIterateForm R n) hn =
      (rationalMapOfForms (fibonacciForm R) h).iterate (n + 1) := by
  induction n with
  | zero =>
    rw [Scheme.RationalMap.iterate_one]
    refine rationalMapOfForms_eq_of_mul_eq_mul _ _ _ _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> ring
  | succ n ih =>
    rw [Scheme.RationalMap.iterate_succ, ← ih (dense_formsDomain_fibonacciIterateForm R n),
      rationalMapOfForms_comp _ _ h (dense_formsDomain_fibonacciIterateForm R n)
        (dense_formsDomain_compForms _ _ h (dense_formsDomain_fibonacciIterateForm R n))]
    refine rationalMapOfForms_eq_of_mul_eq_mul _ _ _ _ fun i j ↦ ?_
    rw [coe_compForms_fibonacciForm_fibonacciIterateForm,
      coe_compForms_fibonacciForm_fibonacciIterateForm]
    ring

/-- The forms of the iterates of the Fibonacci map have no common factor. -/
theorem isJointlyRelPrime_fibonacciIterateForm [UniqueFactorizationMonoid R] (n : ℕ) :
    IsJointlyRelPrime fun i ↦ (fibonacciIterateForm R n i : MvPolynomial (Fin 3) R) := by
  refine TauCeti.isJointlyRelPrime_of_isRelPrime (i := 1) (j := 2) ?_
  -- The prime `x₂` divides neither `x₀` nor `x₁`.
  have h2 : Prime (X 2 : MvPolynomial (Fin 3) R) := prime_X
  have hX (k : Fin 3) (hk : k ≠ 2) : IsRelPrime (X k : MvPolynomial (Fin 3) R) (X 2) :=
    (h2.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hk (X_dvd_X.mp hdvd).symm).symm
  simpa using ((hX 0 (by decide)).pow_left.mul_left (hX 1 (by decide)).pow_left).pow_right

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry.Scheme.RationalMap

open Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin 3) R

/-- **The degrees of the iterates of the Fibonacci map are Fibonacci numbers**: the `n`-th iterate
of `[yz : xy : z²]` has degree `fib (n + 2)`. For `n = 0` this is the degree `1` of the identity. -/
@[simp]
theorem formsDegree_iterate_rationalMapOfForms_fibonacciForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ))) (n : ℕ) :
    ((rationalMapOfForms (fibonacciForm R) h).iterate n).formsDegree = Nat.fib (n + 2) := by
  cases n with
  | zero => rw [iterate_zero, formsDegree_id]; rfl
  | succ n =>
    have hn := isJointlyRelPrime_fibonacciIterateForm R n
    rw [← rationalMapOfForms_fibonacciIterateForm R h n (dense_formsDomain_of_isJointlyRelPrime hn),
      formsDegree_rationalMapOfForms hn]

/-- The Fibonacci map has degree `2`. -/
@[simp]
theorem formsDegree_rationalMapOfForms_fibonacciForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ))) :
    (rationalMapOfForms (fibonacciForm R) h).formsDegree = 2 := by
  rw [← iterate_one (rationalMapOfForms (fibonacciForm R) h),
    formsDegree_iterate_rationalMapOfForms_fibonacciForm]
  rfl

/-- **The `n`-th roots of the degrees of the iterates of the Fibonacci map tend to the golden
ratio** `φ`. This limit is Silverman's definition of the first dynamical degree `λ₁` of a rational
self-map of the projective plane; its identification with
`AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree` is not proved here. -/
theorem tendsto_formsDegree_iterate_rationalMapOfForms_fibonacciForm
    (h : Dense (formsDomain (fibonacciForm R) : Set (Proj ℬ))) :
    Tendsto (fun n : ℕ ↦
      (((rationalMapOfForms (fibonacciForm R) h).iterate n).formsDegree : ℝ) ^ (1 / n : ℝ))
      atTop (𝓝 φ) := by
  simpa using Real.tendsto_fib_add_rpow_one_div_natCast_atTop 2

end AlgebraicGeometry.Scheme.RationalMap
