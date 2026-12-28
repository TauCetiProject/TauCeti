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
import TauCeti.RingTheory.Derivation.PPow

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
  over every nontrivial coefficient ring.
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

variable (k : Type*) [CommRing k]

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

/-- The degree-one variable has nonzero square over every nontrivial coefficient ring. -/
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

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- In characteristic `2`, `k[x, t]` graded by `t`-degree with differential `d` is a differential
graded `k`-algebra. -/
theorem isDGAlgebra [CharP k 2] :
    TauCeti.IsDGAlgebra (MvPolynomial.weightedHomogeneousSubmodule k ![(0 : ℤ), 1])
      (d k).toLinearMap where
  map_mem {p a} ha := by
    rw [a.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hdeg := ha (MvPolynomial.mem_support_iff.mp hs)
    have hmon : MvPolynomial.monomial s (a.coeff s) =
        MvPolynomial.C (a.coeff s) * (MvPolynomial.X 0) ^ (s 0) * (MvPolynomial.X 1) ^ (s 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, mul_assoc]
    have hX1 : d k ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (s 1)) = 0 := by
      simp [Derivation.leibniz_pow]
    simp only [Derivation.coeFn_coe, hmon, Derivation.leibniz, hX1, smul_zero, zero_add, add_zero,
      MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap, Derivation.leibniz_pow, d_X_zero]
    have h0 : MvPolynomial.IsWeightedHomogeneous ![(0 : ℤ), 1]
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (s 0 - 1)) 0 := by
      simpa using (MvPolynomial.isWeightedHomogeneous_X k ![(0 : ℤ), 1] 0).pow (s 0 - 1)
    have h1 : MvPolynomial.IsWeightedHomogeneous ![(0 : ℤ), 1]
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (s 1)) p := by
      have hp : (s 1 : ℤ) = p := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hdeg
      simpa [hp] using (MvPolynomial.isWeightedHomogeneous_X k ![(0 : ℤ), 1] 1).pow (s 1)
    have hm : MvPolynomial.X 1 ^ (s 1) * (MvPolynomial.C (a.coeff s) *
        (MvPolynomial.X 0 ^ (s 0 - 1) * MvPolynomial.X 1)) ∈
        MvPolynomial.weightedHomogeneousSubmodule k ![(0 : ℤ), 1] (p + 1) := by
      simpa [add_comm, add_left_comm] using h1.mul
        ((MvPolynomial.isWeightedHomogeneous_C ![(0 : ℤ), 1] (a.coeff s)).mul
          (h0.mul (MvPolynomial.isWeightedHomogeneous_X k ![(0 : ℤ), 1] 1)))
    convert nsmul_mem hm (s 0) using 1
    simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.C_eq_algebraMap]
    ring
  sq_zero := d_d k
  leibniz {p a} _ b := by
    have hneg : ∀ x : MvPolynomial (Fin 2) k, p.negOnePow • x = x := fun x ↦ by
      rcases Int.even_or_odd p with hp | hp
      · rw [Int.negOnePow_even p hp, one_smul]
      · rw [Int.negOnePow_odd p hp, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
          CharTwo.neg_eq]
    rw [Derivation.coeFn_coe, Derivation.leibniz, hneg, smul_eq_mul, smul_eq_mul,
      add_comm, mul_comm b]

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
