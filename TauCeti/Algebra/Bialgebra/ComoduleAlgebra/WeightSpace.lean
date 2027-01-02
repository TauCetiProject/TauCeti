/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Corestrict

/-!
# Weight submodules of comodule algebras over monoid algebras

Let `M` be a monoid and let `A` be an `R`-algebra with a comodule algebra structure over the monoid
algebra `R[M]`. The coaction decomposes `A` into weight submodules. This file proves that this
decomposition is multiplicative, and draws the consequence for ideals: call an ideal *homogeneous*
if the weight projections preserve it; then products and powers of homogeneous ideals are
homogeneous.

When `M` and `A` are commutative this is an action of the diagonalizable monoid scheme `D(M)` on
`Spec A`, and a homogeneous ideal defines a closed subscheme that the action preserves.

## Main results

* `TauCeti.ComoduleAlgebra.mul_mem_weightSpace`: weights multiply in a comodule algebra.
* `TauCeti.ComoduleAlgebra.mem_coinvariants_iff_mem_weightSpace_one`: the coinvariants are the
  functions of weight `1`.
* `TauCeti.ComoduleAlgebra.weightProj_mul_of_mem`: multiplication by a function of weight `m` shifts
  the weight projections by `m`.
* `TauCeti.ComoduleAlgebra.weightDecompositionOver`: the weight decomposition is linear over the
  coinvariants.
* `TauCeti.ComoduleAlgebra.weightProj_mem_mul`: the weight projections preserve a product of ideals
  that they preserve.
* `TauCeti.ComoduleAlgebra.weightProj_mem_pow`: the weight projections preserve the powers of an
  ideal that they preserve.
* `TauCeti.ComoduleAlgebra.weightProj_corestrict_mem`: the weight projections for the action through
  a homomorphism `D(M) → Spec H` preserve the ideals that are stable for `Spec H`.
* `AlgHom.pointAct_apply_of_mem_weightSpace`: the action of `D(M)` on the value of a function of a
  given weight.
* `AlgHom.coeff_orbitAlgHom`: the coefficients of the orbit map of a point.
-/

public section

namespace TauCeti.ComoduleAlgebra

open Comodule
open scoped TensorProduct

variable {R M A : Type*} [CommSemiring R] [Monoid M] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R M) A]

/-- **Weights multiply in a comodule algebra over `R[M]`**: the product of a function of weight
`m` and a function of weight `n` has weight `m * n`. -/
theorem mul_mem_weightSpace {m n : M} {a b : A} (ha : a ∈ weightSpace R M A m)
    (hb : b ∈ weightSpace R M A n) : a * b ∈ weightSpace R M A (m * n) := by
  rw [mem_weightSpace, ← coactAlgHom_apply] at ha hb ⊢
  rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
    one_mul]

/-- The coinvariants of a comodule algebra over `R[M]` are the functions of weight `1`. -/
theorem mem_coinvariants_iff_mem_weightSpace_one {a : A} :
    a ∈ coinvariants R (MonoidAlgebra R M) A ↔ a ∈ weightSpace R M A 1 := by
  rw [mem_coinvariants, mem_weightSpace, MonoidAlgebra.one_def]

/-- Multiplication by a function of weight `m` shifts the weight projections by `m`, if
multiplication by `m` is injective on the weights. -/
theorem weightProj_mul_of_mem_of_isLeftRegular {m : M} (hm : IsLeftRegular m) {a : A}
    (ha : a ∈ weightSpace R M A m) (n : M) (b : A) :
    weightProj R M A (m * n) (a * b) = a * weightProj R M A n b := by
  classical
  conv_lhs => rw [← weightDecomposition_sum (R := R) (G := M) b, Finsupp.sum, Finset.mul_sum,
    map_sum]
  have h (k : M) : weightProj R M A (m * n) (a * weightProj R M A k b) =
      if k = n then a * weightProj R M A n b else 0 := by
    have hk := mul_mem_weightSpace ha (weightProj_mem_weightSpace (R := R) k b)
    split_ifs with hkn
    · subst hkn
      exact weightProj_of_mem hk
    · exact weightProj_of_mem_of_ne (fun hn ↦ hkn (hm hn).symm) hk
  simp only [weightDecomposition_apply, h, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [← weightDecomposition_apply, Finsupp.notMem_support_iff.mp hmem, mul_zero]

/-- Multiplication by a function of weight `m` shifts the weight projections by `m`. -/
theorem weightProj_mul_of_mem {M : Type*} [Group M]
    [ComoduleAlgebra R (MonoidAlgebra R M) A] {m : M} {a : A}
    (ha : a ∈ weightSpace R M A m) (n : M) (b : A) :
    weightProj R M A n (a * b) = a * weightProj R M A (m⁻¹ * n) b := by
  simpa using weightProj_mul_of_mem_of_isLeftRegular (.all m) ha (m⁻¹ * n) b

/-- The product of a function of weight `m` and a function of weight `m⁻¹` is coinvariant. -/
theorem mul_mem_coinvariants_of_mem_weightSpace_inv {M : Type*} [Group M]
    [ComoduleAlgebra R (MonoidAlgebra R M) A] {m : M} {a b : A}
    (ha : a ∈ weightSpace R M A m) (hb : b ∈ weightSpace R M A m⁻¹) :
    a * b ∈ coinvariants R (MonoidAlgebra R M) A := by
  rw [mem_coinvariants_iff_mem_weightSpace_one, ← mul_inv_cancel m]
  exact mul_mem_weightSpace ha hb

variable (R M A) in
/-- **The weight decomposition is linear over the coinvariants.** This is
`TauCeti.Comodule.weightDecomposition` for a comodule algebra `A` over `R[M]`, as a map of modules
over the coinvariants of `A`. -/
noncomputable def weightDecompositionOver :
    A →ₗ[coinvariants R (MonoidAlgebra R M) A] (M →₀ A) where
  toFun := weightDecomposition R M A
  map_add' := map_add _
  map_smul' b a := by
    ext m
    simpa [Subalgebra.smul_def] using weightProj_mul_of_mem_of_isLeftRegular isRegular_one.left
      (mem_coinvariants_iff_mem_weightSpace_one.mp b.property) m a

@[simp]
theorem weightDecompositionOver_apply (a : A) (m : M) :
    weightDecompositionOver R M A a m = weightProj R M A m a :=
  weightDecomposition_apply a m

/-- The weight projections preserve a product of ideals that they preserve. -/
theorem weightProj_mem_mul {I J : Ideal A} (hI : ∀ m, ∀ a ∈ I, weightProj R M A m a ∈ I)
    (hJ : ∀ m, ∀ a ∈ J, weightProj R M A m a ∈ J) (m : M) {a : A} (ha : a ∈ I * J) :
    weightProj R M A m a ∈ I * J := by
  classical
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem b hb c hc =>
    -- The weight components of `b * c` are sums of products of weight components.
    rw [← weightDecomposition_sum (R := R) (G := M) b,
      ← weightDecomposition_sum (R := R) (G := M) c, Finsupp.sum, Finsupp.sum,
      Finset.sum_mul_sum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_sum]
    refine sum_mem fun j _ ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have hij := mul_mem_weightSpace (weightProj_mem_weightSpace (R := R) i b)
      (weightProj_mem_weightSpace (R := R) j c)
    rcases eq_or_ne m (i * j) with rfl | hm
    · rw [weightProj_of_mem hij]
      exact Ideal.mul_mem_mul (hI i b hb) (hJ j c hc)
    · rw [weightProj_of_mem_of_ne hm hij]
      exact zero_mem _
  | add b _ c _ hb hc => rw [map_add]; exact add_mem hb hc

/-- The weight projections preserve the powers of an ideal that they preserve. -/
theorem weightProj_mem_pow {I : Ideal A} (hI : ∀ m, ∀ a ∈ I, weightProj R M A m a ∈ I)
    (n : ℕ) (m : M) {a : A} (ha : a ∈ I ^ n) : weightProj R M A m a ∈ I ^ n := by
  induction n generalizing m a with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ] at ha ⊢
    exact weightProj_mem_mul (fun m _ hb ↦ ih m hb) hI m ha

/-- Let `D(M)` act through a homomorphism `D(M) → Spec H`, presented by `π`. The weight projections
map an ideal that is stable under the action of `Spec H` into itself. -/
theorem weightProj_corestrict_mem {R H M A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Monoid M] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
    {π : H →ₐc[R] MonoidAlgebra R M} {J : Ideal A} (hJ : ∀ a ∈ J, coact (R := R) (C := H) a ∈
      J.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H))
    (m : M) {a : A} (ha : a ∈ J) :
    letI := Corestrict (A := A) π
    weightProj R M A m a ∈ J := by
  let := Comodule.Corestrict (M := A) π.toCoalgHom
  have h := weightProj_mem_subcomodule ((J.toSubcomodule hJ).corestrict π.toCoalgHom) m
    ((Subcomodule.mem_corestrict _ _ a).mpr (Ideal.mem_toSubcomodule.mpr ha))
  rw [Subcomodule.mem_corestrict, Ideal.mem_toSubcomodule] at h
  rwa [toComodule_corestrict]

/-! ### Weights and points -/

/-- A point `g` of `D(M)` multiplies the value of a function of weight `m` by the value of the
character `m` at `g`. -/
theorem _root_.AlgHom.pointAct_apply_of_mem_weightSpace {S : Type*} [CommSemiring S] [Algebra R S]
    {m : M} {a : A} (ha : a ∈ weightSpace R M A m) (p : A →ₐ[R] S)
    (g : WithConv (MonoidAlgebra R M →ₐ[R] S)) :
    p.pointAct g a = p a * g.ofConv (MonoidAlgebra.single m 1) := by
  rw [AlgHom.pointAct_apply, mem_weightSpace.mp ha]
  simp

/-- The coefficients of the orbit map of a point `q` for an action of `D(M)` are the values at `q`
of the weight components. -/
@[simp]
theorem _root_.AlgHom.coeff_orbitAlgHom {M : Type*} [CommMonoid M]
    [ComoduleAlgebra R (MonoidAlgebra R M) A] (q : A →ₐ[R] R) (a : A) (m : M) :
    (orbitAlgHom (MonoidAlgebra R M) q a).coeff m = q (weightProj R M A m a) := by
  rw [orbitAlgHom_apply, ← monoidCoeff_apply, LinearMap.apply_matrixCoefficient,
    coactComponent_apply, ← weightProj_apply, AlgHom.toLinearMap_apply]

end TauCeti.ComoduleAlgebra
