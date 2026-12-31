/-
Copyright (c) 2026 Fei Ren. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fei Ren
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.RingTheory.Derivation.PPow
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation

/-!
# A graded commutative algebra in which an odd element has nonzero square

Let `k` be a ring of characteristic `2`, and let `B = k[x]`. Give `B[t] = k[x, t]` the grading by
the degree in `t`, and let `d` be the `k`-derivation with `d x = t` and `d t = 0`. In characteristic
`2` signs do not matter, so `B[t]` is graded commutative, `d` satisfies the graded Leibniz rule, and
`d ∘ d = 0` (`TauCeti.Examples.OddSquare.isDGAlgebra`). But `t` has degree one and `t ^ 2 ≠ 0`, so
`B[t]` is not strictly graded commutative.

The de Rham complex of `B` over `k` is an exterior algebra, so its elements of degree one have
square zero. Hence there is no ring homomorphism from it to `B[t]` that is the inclusion on `B` and
commutes with the differentials: it would send `dx` to `t`. So the universal property of the de Rham
complex fails if strict graded commutativity is replaced by graded commutativity.

We write `k[x, t]` as `MvPolynomial (Fin 2) k`, with `x = X 0` and `t = X 1`.

## Main results

* `TauCeti.Examples.OddSquare.X_zero_mem_weightedHomogeneousSubmodule`,
  `TauCeti.Examples.OddSquare.X_one_mem_weightedHomogeneousSubmodule`: `x` has degree `0` and `t`
  has degree `1` in the grading by `t`-degree.
* `TauCeti.Examples.OddSquare.X_one_sq_ne_zero`: the degree-one variable has nonzero square
  over every nontrivial commutative semiring.
* `TauCeti.Examples.OddSquare.d_d`: the differential `d` has square zero.
* `TauCeti.Examples.OddSquare.isDGAlgebra`: in characteristic `2`, `k[x, t]` with `d` is a
  differential graded algebra for the grading by `t`-degree.
* `TauCeti.Examples.OddSquare.not_exists_ringHom_deRham`: there is no ring homomorphism from the
  de Rham complex of `k[x]` to `k[x, t]` that is the inclusion on `k[x]` and commutes with the
  differentials.
-/

public section

open TauCeti.KaehlerDeRham

namespace TauCeti.Examples.OddSquare

section

variable (k : Type*) [CommSemiring k]

/-- The derivation `d` of `k[x, t]` over `k` with `d x = t` and `d t = 0`. -/
noncomputable def d : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  MvPolynomial.mkDerivation k ![MvPolynomial.X 1, 0]

/-- `d x = t`. -/
@[simp]
theorem d_X_zero : d k (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [d]

/-- `d t = 0`. -/
@[simp]
theorem d_X_one : d k (MvPolynomial.X 1) = 0 := by
  simp [d]

/-- The generator `x = X 0` has degree `0` in the grading by `t`-degree. -/
theorem X_zero_mem_weightedHomogeneousSubmodule :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈
      MvPolynomial.weightedHomogeneousSubmodule k ![(0 : ℤ), 1] 0 :=
  MvPolynomial.isWeightedHomogeneous_X k ![(0 : ℤ), 1] 0

/-- The generator `t = X 1` has degree `1` in the grading by `t`-degree. -/
theorem X_one_mem_weightedHomogeneousSubmodule :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈
      MvPolynomial.weightedHomogeneousSubmodule k ![(0 : ℤ), 1] 1 :=
  MvPolynomial.isWeightedHomogeneous_X k ![(0 : ℤ), 1] 1

/-- The degree-one variable has nonzero square over every nontrivial commutative semiring. -/
theorem X_one_sq_ne_zero [Nontrivial k] :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 ≠ 0 := by
  simp [MvPolynomial.X_pow_eq_monomial]

/-- In characteristic `2` the differential `d` has square zero. -/
@[simp]
theorem d_d [CharP k 2] (f : MvPolynomial (Fin 2) k) : d k (d k f) = 0 := by
  have : ExpChar (MvPolynomial (Fin 2) k) 2 := .prime Nat.prime_two
  have h : (d k).pPow 2 = 0 := by
    ext i
    fin_cases i <;> simp [Derivation.pPow_apply]
  simpa [Derivation.pPow_apply] using DFunLike.congr_fun h f

end

variable (k : Type*) [CommRing k]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- In characteristic `2`, `k[x, t]` graded by `t`-degree with differential `d` is a differential
graded `k`-algebra. -/
theorem isDGAlgebra [CharP k 2] :
    TauCeti.IsDGAlgebra (MvPolynomial.weightedHomogeneousSubmodule k ![(0 : ℤ), 1])
      (d k).toLinearMap where
  map_mem {p a} ha := by
    apply MvPolynomial.IsWeightedHomogeneous.derivation 1 (d k) _ ha
    intro i
    fin_cases i
    · simpa using MvPolynomial.isWeightedHomogeneous_X k ![(0 : ℤ), 1] 1
    · simpa using MvPolynomial.isWeightedHomogeneous_zero k ![(0 : ℤ), 1] 2
  sq_zero := d_d k
  leibniz {p a} _ b := by
    rw [Derivation.coeFn_coe, Derivation.leibniz,
      TauCeti.negOnePow_smul_eq_self_of_neg_one_eq_one (R := k) (CharTwo.neg_eq 1),
      smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]

/-- **The de Rham complex does not map to `k[x, t]`.** There is no ring homomorphism from the
de Rham complex of `k[x]` over `k` to `k[x, t]` that is the inclusion on `k[x]` and commutes with
the differentials, since it would send `dx`, whose square is zero, to `t`. This holds for every
nonzero ring `k`. In characteristic `2` the target is a graded commutative differential graded
algebra (`isDGAlgebra`). -/
theorem not_exists_ringHom_deRham [Nontrivial k] :
    ¬ ∃ φ : ExteriorAlgebra (Polynomial k) Ω[Polynomial k⁄k] →+* MvPolynomial (Fin 2) k,
      (∀ f : Polynomial k, φ (algebraMap _ _ f) = Polynomial.aeval (MvPolynomial.X 0) f) ∧
        ∀ ω, φ (extDeriv k (Polynomial k) ω) = d k (φ ω) := by
  rintro ⟨φ, hB, hd⟩
  have hX : φ (ExteriorAlgebra.ι _ (KaehlerDifferential.D k _ Polynomial.X)) =
      MvPolynomial.X 1 := by
    rw [← extDeriv_algebraMap, hd, hB, Polynomial.aeval_X, d_X_zero]
  have h : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 = 0 := by
    rw [← hX, ← map_pow, pow_two, ExteriorAlgebra.ι_sq_zero, map_zero]
  exact X_one_sq_ne_zero k h

end TauCeti.Examples.OddSquare
