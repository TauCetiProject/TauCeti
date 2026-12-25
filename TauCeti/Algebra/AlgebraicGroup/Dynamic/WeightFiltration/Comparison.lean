/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange

/-!
# Cocharacters with the same weight filtrations

Let `μ` and `ν` be cocharacters of an affine group `G = Spec H`. Each defines a decreasing
filtration of every representation, by the sums of the weight spaces of weights at least `a`. If
each step for `μ` lies in the corresponding step for `ν` on a representation whose matrix
coefficients generate `H`, such as the regular one, then `ν` is the conjugate of `μ` by a unique
rational point of the dynamic unipotent subgroup `U(μ)`. When `H` is projective over the base, as
it is over a field, it is enough that this holds on all finite representations. Conversely,
conjugating `μ` by a rational point of the dynamic parabolic `P(μ)` changes none of its
filtrations, on finite or infinite representations.

The comparison uses the ratio `ν(T) μ(T)⁻¹` of the two generic points. On a vector `v` of weight
`i` for `μ`, its coefficient of `Tⁿ` acts by projecting `v` to weight `i + n` for `ν`. Containment
of the filtrations on a representation therefore means that the coefficients of negative degree act
on that representation by zero (`BialgHom.forall_weightFiltration_le_iff`). This makes them vanish
on its matrix coefficients, and so on the algebra they generate. When `H` is projective, every
function on `G` is a matrix coefficient of a finite representation. Either test thus shows that the
ratio has no negative coefficients, so that it extends over `T = 0`. Its value there is the
conjugating point (`BialgHom.mem_unipotent_and_conjCocharacter_eq_iff`).

The base may be any commutative semiring and `G` need not be of finite type.

## Main results

* `BialgHom.weightFiltration_conjCocharacter_of_mem_parabolic`: conjugating by a rational point of
  `P(μ)` preserves the filtration of every representation.
* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff_weightFiltration_le`: a unique point
  of `U(μ)` conjugates `μ` to `ν` exactly when each step of the filtration of `μ` lies in the
  corresponding step for `ν` on one representation whose matrix coefficients generate `H`.
* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff_regular_weightFiltration_le`: the
  same on the regular representation.
* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_of_weightFiltration_le`: for `H`
  projective, the unique conjugating point, from the filtrations of finite representations.
* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_of_weightFiltration_baseChange_le`: for
  `H` projective over `R`, the same for cocharacters over an `R`-algebra `K`, testing only the
  scalar extensions of finite representations over `R`.
* `BialgHom.forall_weightFiltration_eq_iff_exists_mem_parabolic_conjCocharacter_eq`: for `H`
  projective, two cocharacters define the same filtrations of finite representations exactly when
  they are conjugate by a rational point of `P(μ)`.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, §5.8.2, for the criterion by conjugacy in the parabolic. They attribute it to
  N. Saavedra Rivano, *Catégories Tannakiennes*, IV §2.2.4.
* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(c).
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981v4,
  Theorem 4.14, for the torsor of splittings.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

universe u v w

section

variable {R H : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]

/-- Conjugating a cocharacter by a rational point of its dynamic parabolic does not change its
weight filtration on any representation. -/
@[simp]
theorem weightFiltration_conjCocharacter_of_mem_parabolic (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V] (a : ℤ) :
    (l.conjCocharacter p).weightFiltration V a = l.weightFiltration V a := by
  have hle {l : H →ₐc[R] LaurentPolynomial R} {p : WithConv (H →ₐ[R] R)}
      (hp : p ∈ parabolic R l) :
      l.weightFiltration V a ≤ (l.conjCocharacter p).weightFiltration V a :=
    l.weightFiltration_le_of_ofPolyPoint_eq (l' := l.conjCocharacter p) (by
      rw [genericPoint_oppositeCocharacter]
      exact l.ofPolyPoint_constPolyPoint_mul_extend_inv ⟨p, hp⟩) V a
  refine le_antisymm ?_ (hle hp)
  have h := hle (l := l.conjCocharacter p) (p := p⁻¹)
    (by rw [l.parabolic_conjCocharacter_of_mem_parabolic hp]; exact inv_mem hp)
  rwa [conjCocharacter_conjCocharacter, inv_mul_cancel, conjCocharacter_one] at h

/-- **Comparison on one representation.** Let `V` be a representation whose matrix coefficients
generate `H` as an algebra. A unique point of `U(μ)` conjugates `μ` to `ν` exactly when each step of
the filtration of `μ` on `V` lies in the corresponding step for `ν`. Here `H` is any commutative
Hopf algebra over a commutative semiring, not assumed projective, and `V` need not be finite. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_iff_weightFiltration_le
    (μ ν : H →ₐc[R] LaurentPolynomial R)
    {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) = ⊤) :
    (∃! u, u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν) ↔
      ∀ a, μ.weightFiltration V a ≤ ν.weightFiltration V a := by
  refine ⟨?_, fun h ↦ (μ.existsUnique_mem_unipotent_conjCocharacter_eq_iff ν).mpr ?_⟩
  · rintro ⟨u, ⟨hu, rfl⟩, -⟩ a
    exact (μ.weightFiltration_conjCocharacter_of_mem_parabolic (unipotent_le_parabolic hu) V a).ge
  · -- The functions on which the ratio has no negative coefficients form a subalgebra.
    have hle : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) ≤
        (genericPoint R ν * (genericPoint R μ)⁻¹).ofConv.polynomialSubalgebra := by
      rw [Comodule.matrixCoefficientSubalgebra_le_iff, ← genericPoint_oppositeCocharacter]
      exact fun φ v ↦ AlgHom.mem_polynomialSubalgebra.mpr fun _ hn ↦
        μ.coeff_genericPoint_mul_oppositeCocharacter_matrixCoefficient_eq_zero h φ v hn
    exact fun x ↦ AlgHom.mem_polynomialSubalgebra.mp (hle (hV ▸ Algebra.mem_top))

/-- **Comparison on the regular representation.** A unique point of `U(μ)` conjugates `μ` to `ν`
exactly when, on the regular representation, each step of the filtration of `μ` lies in the
corresponding step for `ν`. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_iff_regular_weightFiltration_le
    (μ ν : H →ₐc[R] LaurentPolynomial R) :
    (∃! u, u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν) ↔
      ∀ a, μ.weightFiltration H a ≤ ν.weightFiltration H a :=
  μ.existsUnique_mem_unipotent_conjCocharacter_eq_iff_weightFiltration_le ν
    Comodule.regular_matrixCoefficientSubalgebra_eq_top

end

section Finite

variable {R : Type u} {H : Type v} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [Module.Projective R H]

/-- **Cocharacters with comparable filtrations are conjugate.** Let `H` be projective over `R`. If
on every finite representation each step of the filtration of `μ` lies in the corresponding step for
`ν`, then a unique rational point of `U(μ)` conjugates `μ` to `ν`. In particular the filtrations
then agree on every representation, by
`BialgHom.weightFiltration_conjCocharacter_of_mem_parabolic`. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_of_weightFiltration_le
    (μ : H →ₐc[R] LaurentPolynomial R) {ν : H →ₐc[R] LaurentPolynomial R}
    (h : ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      μ.weightFiltration M a ≤ ν.weightFiltration M a) :
    ∃! u, u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν := by
  refine (μ.existsUnique_mem_unipotent_conjCocharacter_eq_iff ν).mpr fun x n hn ↦ ?_
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := R) x
  rw [← genericPoint_oppositeCocharacter]
  exact μ.coeff_genericPoint_mul_oppositeCocharacter_matrixCoefficient_eq_zero (h M) φ m hn

/-- **Comparison after extension of scalars.** Let `H` be projective over `R`, and let `μ` and `ν`
be cocharacters over an `R`-algebra `K`. If on the scalar extension to `K` of every finite
representation over `R` each step of the filtration of `μ` lies in the corresponding step for `ν`,
then a unique `K`-point of `U(μ)` conjugates `μ` to `ν`. This tests fewer representations than
`BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_of_weightFiltration_le` over `K`, because a
finite representation over `K` need not descend to `R`. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_of_weightFiltration_baseChange_le
    {K : Type w} [CommSemiring K] [Algebra R K]
    (μ : K ⊗[R] H →ₐc[K] LaurentPolynomial K) {ν : K ⊗[R] H →ₐc[K] LaurentPolynomial K}
    (h : ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      letI := Comodule.baseChange (R := R) (H := H) (M := M) K
      μ.weightFiltration (K ⊗[R] M) a ≤ ν.weightFiltration (K ⊗[R] M) a) :
    ∃! u, u ∈ unipotent K μ ∧ μ.conjCocharacter u = ν := by
  refine (μ.existsUnique_mem_unipotent_conjCocharacter_eq_iff ν).mpr fun x n hn ↦ ?_
  -- The coefficient is linear over `K`, so it is enough to test the functions `1 ⊗ y`.
  have hzero : LaurentPolynomial.lcoeff K n ∘ₗ
      (genericPoint K ν * (genericPoint K μ)⁻¹).ofConv.toLinearMap = 0 := by
    refine LinearMap.ext_one_tmul fun y ↦ ?_
    obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := R) y
    let := Comodule.baseChange (R := R) (H := H) (M := M) K
    have hc := μ.coeff_genericPoint_mul_oppositeCocharacter_matrixCoefficient_eq_zero (h M)
      (Module.Dual.baseChangeEvaluation (1 ⊗ₜ[R] φ)) (1 ⊗ₜ[R] m) hn
    rw [Comodule.matrixCoefficient_baseChange_tmul, one_mul, genericPoint_oppositeCocharacter] at hc
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LaurentPolynomial.lcoeff_apply,
      LinearMap.zero_apply] using hc
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LaurentPolynomial.lcoeff_apply,
    LinearMap.zero_apply] using DFunLike.congr_fun hzero x

/-- **Cocharacters defining the same filtrations.** Let `H` be projective over `R`. Two cocharacters
define the same filtration on every finite representation exactly when a rational point of the
dynamic parabolic `P(μ)` conjugates `μ` to `ν`. In that case `P(ν) = P(μ)`, by
`BialgHom.parabolic_conjCocharacter_of_mem_parabolic`. -/
theorem forall_weightFiltration_eq_iff_exists_mem_parabolic_conjCocharacter_eq
    (μ ν : H →ₐc[R] LaurentPolynomial R) :
    (∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      μ.weightFiltration M a = ν.weightFiltration M a) ↔
      ∃ p ∈ parabolic R μ, μ.conjCocharacter p = ν := by
  constructor
  · intro h
    obtain ⟨u, ⟨hu, hconj⟩, -⟩ :=
      μ.existsUnique_mem_unipotent_conjCocharacter_eq_of_weightFiltration_le fun M a ↦ (h M a).le
    exact ⟨u, unipotent_le_parabolic hu, hconj⟩
  · rintro ⟨p, hp, rfl⟩ M a
    exact (μ.weightFiltration_conjCocharacter_of_mem_parabolic hp M a).symm

end Finite

end BialgHom
