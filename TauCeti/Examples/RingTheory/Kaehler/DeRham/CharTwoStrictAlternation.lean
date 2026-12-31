/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# Strict alternation vs. square-zero differentials in characteristic `2`

Over `B = 𝔽₂[x]`, the polynomial ring `B[t] = 𝔽₂[x, t]` with `|t| = 1` and differential
`d(f) = (∂_x f) · t` (`d(x) = t`, `d(t) = 0`) is commutative (hence graded commutative in
characteristic `2`) and satisfies `d² = 0`, yet `t² ≠ 0`. Thus no ring homomorphism from the
exterior algebra `Ω•_{B/𝔽₂}` can send `dx` to `t`, showing that strict alternation `ω ∧ ω = 0`
for odd forms is an independent axiom in characteristic `2`.

## Main results

* `diff_diff`: `d (d f) = 0` for every `f : 𝔽₂[x, t]`.
* `isDGAlgebra`: the weighted grading and `diff` give a differential graded algebra.
* `exists_odd_square_ne_zero`: a degree-one element has nonzero square.
* `not_exists_DGAlgHom`: no DGA morphism from the de Rham algebra sends `x` to `x`.
-/

public section
open scoped KaehlerDifferential
namespace TauCeti.Examples.CharTwoStrictAlternation
open MvPolynomial

/-- The polynomial algebra `𝔽₂[x, t]`. -/
abbrev PolyRing := MvPolynomial (Fin 2) (ZMod 2)
/-- The variable `x` in `𝔽₂[x, t]`. -/
noncomputable abbrev varX : PolyRing := X (0 : Fin 2)
/-- The degree-`1` variable `t` in `𝔽₂[x, t]`. -/
noncomputable abbrev varT : PolyRing := X (1 : Fin 2)

/-- Weight zero for `x` and weight one for `t`. -/
abbrev weights : Fin 2 → ℤ := ![0, 1]

/-- The grading by the degree of `t`. -/
abbrev grading : ℤ → Submodule (ZMod 2) PolyRing :=
  weightedHomogeneousSubmodule (ZMod 2) weights

noncomputable instance : GradedAlgebra grading :=
  weightedGradedAlgebra (ZMod 2) weights

/-- The variable `x` is homogeneous of degree zero. -/
theorem varX_mem : varX ∈ grading 0 := by
  simpa [grading, varX, weights] using
    (isWeightedHomogeneous_X (R := ZMod 2) weights (0 : Fin 2))

/-- The variable `t` is homogeneous of degree one. -/
theorem varT_mem : varT ∈ grading 1 := by
  simpa [grading, varT, weights] using
    (isWeightedHomogeneous_X (R := ZMod 2) weights (1 : Fin 2))

/-- In characteristic two, the graded sign acts trivially. -/
theorem sign_smul (n : ℤ) (a : PolyRing) : n.negOnePow • a = a := by
  rcases Int.even_or_odd n with h | h
  · simp [Int.negOnePow_even n h]
  · simp [Int.negOnePow_odd n h, ZModModule.neg_eq_self]

/-- The weighted grading is graded commutative. -/
theorem graded_comm (p q : ℤ) (a b : PolyRing) :
    a * b = (p * q).negOnePow • (b * a) := by
  simp [sign_smul, mul_comm]

/-- The `𝔽₂`-linear differential `d(f) = (∂_x f) · t` on `𝔽₂[x, t]`, sending `x ↦ t` and
`t ↦ 0`. -/
noncomputable def diff : PolyRing →ₗ[ZMod 2] PolyRing :=
  LinearMap.mulRight (ZMod 2) varT ∘ₗ (pderiv (R := ZMod 2) (0 : Fin 2)).toLinearMap

/-- `d(x) = t`. -/
theorem diff_varX : diff varX = varT := by simp [diff, varX, varT]

/-- `d(t) = 0`. -/
theorem diff_varT : diff varT = 0 := by simp [diff, varT]

/-- In characteristic `2`, the second partial derivative `∂_x²` vanishes identically on `𝔽₂[x, t]`.
-/
theorem pderiv_pderiv (f : PolyRing) :
    pderiv (R := ZMod 2) (0 : Fin 2) (pderiv (R := ZMod 2) (0 : Fin 2) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = 0
    · subst hi
      simp only [Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, map_add,
        hp, mul_zero, zero_add]
      have h2 : (2 : PolyRing) = 0 := by
        rw [← map_ofNat (C (σ := Fin 2) (R := ZMod 2)) 2, (by decide : (2 : ZMod 2) = 0), map_zero]
      rw [← two_mul, h2, zero_mul]
    · simp [Derivation.leibniz, pderiv_X_of_ne hi, hp]

/-- The differential `d(f) = (∂_x f) · t` satisfies `d² = 0`. -/
theorem diff_diff (f : PolyRing) : diff (diff f) = 0 := by
  simp only [diff, LinearMap.comp_apply, LinearMap.mulRight_apply, Derivation.coeFn_coe,
    Derivation.leibniz, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero,
    zero_add, pderiv_pderiv, zero_mul]

/-- The differential gives the weighted polynomial algebra a DGA structure. -/
theorem isDGAlgebra : IsDGAlgebra grading diff where
  map_mem {p} {a} ha := by
    have hp : (pderiv (R := ZMod 2) (0 : Fin 2) a).IsWeightedHomogeneous weights p :=
      ha.pderiv (by simp [weights])
    have ht := isWeightedHomogeneous_X (R := ZMod 2) weights (1 : Fin 2)
    simpa [diff, LinearMap.comp_apply, LinearMap.mulRight_apply, varT, weights, grading] using
      hp.mul ht
  sq_zero := diff_diff
  leibniz {p} {a} ha b := by
    simp [diff, Derivation.leibniz, sign_smul, mul_add, mul_comm, mul_left_comm, add_comm]

/-- The square `t²` is nonzero in `𝔽₂[x, t]`. -/
theorem varT_sq_ne_zero : varT ^ 2 ≠ 0 := pow_ne_zero 2 (X_ne_zero (1 : Fin 2))

/-- Strict alternation fails for a homogeneous element of degree one. -/
theorem exists_odd_square_ne_zero : ∃ t ∈ grading 1, t ^ 2 ≠ 0 :=
  ⟨varT, varT_mem, varT_sq_ne_zero⟩

/-- No ring homomorphism from `Ω•_{𝔽₂[x]/𝔽₂}` to `𝔽₂[x, t]` sends `dx` to `t`, because `(dx)² = 0`
in `ExteriorAlgebra` while `t² ≠ 0`. -/
theorem not_exists_ringHom :
    ¬∃ φ : ExteriorAlgebra (Polynomial (ZMod 2)) Ω[Polynomial (ZMod 2)⁄ZMod 2] →+* PolyRing,
      φ (ExteriorAlgebra.ι (Polynomial (ZMod 2))
        (KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) Polynomial.X)) = varT := by
  rintro ⟨φ, hφ⟩
  have h0 : φ (ExteriorAlgebra.ι (Polynomial (ZMod 2))
      (KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) Polynomial.X) ^ 2) = 0 := by
    rw [sq, ExteriorAlgebra.ι_sq_zero, map_zero]
  rw [map_pow, hφ] at h0
  exact varT_sq_ne_zero h0

/-- No DGA morphism extending the identity on `x` exists. -/
theorem not_exists_DGAlgHom :
    ¬ ∃ φ : DGAlgHom (KaehlerDeRham.isDGAlgebra (ZMod 2) (Polynomial (ZMod 2)))
        isDGAlgebra,
      φ (algebraMap (Polynomial (ZMod 2))
        (ExteriorAlgebra (Polynomial (ZMod 2)) Ω[Polynomial (ZMod 2)⁄ZMod 2])
          Polynomial.X) = varX := by
  rintro ⟨φ, hφ⟩
  apply not_exists_ringHom
  refine ⟨φ.toGradedAlgHom.toAlgHom.toRingHom, ?_⟩
  have h := φ.map_d (algebraMap (Polynomial (ZMod 2))
    (ExteriorAlgebra (Polynomial (ZMod 2)) Ω[Polynomial (ZMod 2)⁄ZMod 2]) Polynomial.X)
  rw [hφ, diff_varX, KaehlerDeRham.extDeriv_algebraMap] at h
  exact h.symm

end TauCeti.Examples.CharTwoStrictAlternation
