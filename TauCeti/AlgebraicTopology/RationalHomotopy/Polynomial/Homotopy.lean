/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.TensorProduct
public import TauCeti.Algebra.Homology.DG.Algebra.Prod
public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Interval

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.Homology.DG.Algebra.KoszulTwist

/-!
# Polynomial homotopies of differential graded algebra maps

Two morphisms `f₀ f₁ : M → A` of differential graded algebras over a field `K` are homotopic when
there is a morphism `H : M → A ⊗ Λ(t, dt)` into the tensor product with the polynomial interval
whose two ends `t = 0` and `t = 1` are `f₀` and `f₁`. This is the notion of homotopy of rational
homotopy theory, used to compare maps out of Sullivan algebras. Reflexivity, symmetry and
compatibility with composition hold for arbitrary differential graded algebras and are proved
here; transitivity is special to maps out of Sullivan algebras, where it follows from the lifting
lemma.

The ends of `H` are obtained with the evaluation `id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A`,
`x ⊗ y ↦ y (a) x`. Integration along the fibre,

`∫ₐᵇ : A ⊗ Λ(t, dt) → A`, `x ⊗ q dt ↦ (-1) ^ |x| (∫ₐᵇ q) x`, `x ⊗ p ↦ 0`,

lowers degrees by one and, in characteristic zero, satisfies the homotopy formula
`d ∫ₐᵇ + ∫ₐᵇ d = (id ⊗ ε_b) - (id ⊗ ε_a)`. Applied to `H`, it is a chain homotopy between the two
ends, so homotopic maps induce the same map on cohomology.

## Main definitions

* `TauCeti.PolynomialInterval.tensorEval`: the evaluation `id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A`, a
  morphism of differential graded algebras.
* `TauCeti.PolynomialInterval.tensorEvalPair`: joint evaluation into the coordinatewise DG
  product, surjective at distinct points in arbitrary characteristic.
* `TauCeti.PolynomialInterval.tensorIntegral`: integration along the fibre
  `∫ₐᵇ : A ⊗ Λ(t, dt) → A`.
* `TauCeti.DGAlgHom.Homotopic`: two morphisms `M → A` are homotopic when they are the two ends of
  a morphism `M → A ⊗ Λ(t, dt)`.
* `TauCeti.DGAlgHom.HomotopyClass`: the homotopy classes `[M, A]` of morphisms `M → A`, with the
  maps `TauCeti.DGAlgHom.HomotopyClass.postcomp : [M, A] → [M, B]` induced by a morphism `A → B`
  and `TauCeti.DGAlgHom.HomotopyClass.precomp : [M, A] → [N, A]` induced by a morphism `N → M`.

## Main results

* `TauCeti.PolynomialInterval.map_tensorIntegral_add_tensorIntegral_dgTensorDifferential`: the
  homotopy formula `d ∫ₐᵇ + ∫ₐᵇ d = (id ⊗ ε_b) - (id ⊗ ε_a)`.
* `TauCeti.PolynomialInterval.cohomologyMap_tensorEval_comp`: in characteristic zero the
  evaluations of a morphism `M → A ⊗ Λ(t, dt)` at any two points agree on cohomology.
* `TauCeti.DGAlgHom.Homotopic.refl`, `TauCeti.DGAlgHom.Homotopic.symm`,
  `TauCeti.DGAlgHom.Homotopic.comp_left` and `TauCeti.DGAlgHom.Homotopic.comp_right`: homotopy is
  reflexive and symmetric, and compatible with composition on either side.
* `TauCeti.DGAlgHom.Homotopic.cohomologyMap_eq`: in characteristic zero homotopic morphisms induce
  the same map on cohomology.
* `TauCeti.PolynomialInterval.homotopic_eval`: any two evaluations `ε_a, ε_b : Λ(t, dt) → K` are
  homotopic.

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Publ. Math. IHÉS 48
  (1978), §5, before Proposition 5.5, and Proposition 5.5.
* K. Hess, *Rational homotopy theory: a brief introduction*, Proposition 1.14.
* D. Sullivan, *Infinitesimal computations in topology*, Publ. Math. IHÉS 47 (1977), §3.
-/

public section

open Polynomial TrivSqZeroExt
open scoped TensorProduct

namespace TauCeti

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A}
  [GradedAlgebra 𝒜] {dA : A →ₗ[K] A}

namespace PolynomialInterval

/-- The evaluation `id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A` at a point `a : K`, followed by the
identification `A ⊗ K = A`: the morphism of differential graded algebras sending `x ⊗ y` to
`y (a) x`. The composites of a homotopy `H : M → A ⊗ Λ(t, dt)` with `tensorEval hA 0` and
`tensorEval hA 1` are its two ends. -/
noncomputable def tensorEval (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) hA :=
  dgTensorLift (DGAlgHom.id hA) (hA.unitHom.comp (eval a)) fun i j x y ↦ by
    by_cases hj : j = 0
    · subst hj
      simp [Algebra.commutes]
    · simp [fst_eq_zero_of_mem_trivSqZeroExtGrading y.property hj]

/-- The evaluation `id_A ⊗ ε_a` sends `x ⊗ y` to `y (a) x`. -/
@[simp]
theorem tensorEval_tmul (hA : IsDGAlgebra 𝒜 dA) (a : K) (x : A) (y : PolynomialInterval K) :
    tensorEval hA a (x ᵍ⊗ₜ[K] y) = eval a y • x := by
  simp [tensorEval, Algebra.smul_def, Algebra.commutes]

/-- The evaluation of the constant family `x ⊗ 1` is `x`. -/
@[simp]
theorem tensorEval_comp_dgTensorIncludeLeft (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorEval hA a).comp (dgTensorIncludeLeft hA (isDGAlgebra K)) = DGAlgHom.id hA :=
  DGAlgHom.ext fun _ ↦ by simp

/-- Every evaluation `id_A ⊗ ε_a : A ⊗ Λ(t, dt) → A` is surjective: it sends `x ⊗ 1` to `x`. -/
theorem tensorEval_surjective (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    Function.Surjective (tensorEval hA a) :=
  fun x ↦ ⟨dgTensorIncludeLeft hA (isDGAlgebra K) x, by simp⟩

/-- Simultaneous evaluation from `A ⊗ Λ(t, dt)` to `A × A` at two points. -/
noncomputable def tensorEvalPair (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)) (hA.prod hA) :=
  (tensorEval hA a).prod (tensorEval hA b)

/-- Simultaneous evaluation is the product of the two evaluations. -/
theorem tensorEvalPair_def (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    tensorEvalPair hA a b = (tensorEval hA a).prod (tensorEval hA b) :=
  (rfl)

/-- The first projection of simultaneous evaluation is evaluation at the first point. -/
@[simp]
theorem fst_comp_tensorEvalPair (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    (DGAlgHom.fst hA hA).comp (tensorEvalPair hA a b) = tensorEval hA a := by
  rw [tensorEvalPair_def, DGAlgHom.fst_comp_prod]

/-- The second projection of simultaneous evaluation is evaluation at the second point. -/
@[simp]
theorem snd_comp_tensorEvalPair (hA : IsDGAlgebra 𝒜 dA) (a b : K) :
    (DGAlgHom.snd hA hA).comp (tensorEvalPair hA a b) = tensorEval hA b := by
  rw [tensorEvalPair_def, DGAlgHom.snd_comp_prod]

/-- Simultaneous evaluation is the pair of the two evaluations. -/
@[simp]
theorem tensorEvalPair_apply (hA : IsDGAlgebra 𝒜 dA) (a b : K) (x) :
    tensorEvalPair hA a b x = (tensorEval hA a x, tensorEval hA b x) := by
  simp only [tensorEvalPair, DGAlgHom.prod_apply]

/-- Simultaneous evaluation is surjective at distinct points, in arbitrary characteristic. -/
theorem tensorEvalPair_surjective (hA : IsDGAlgebra 𝒜 dA) {a b : K} (hab : a ≠ b) :
    Function.Surjective (tensorEvalPair hA a b) := by
  rintro ⟨x, y⟩
  refine ⟨x ᵍ⊗ₜ[K] TrivSqZeroExt.inl (Lagrange.basisDivisor a b) +
    y ᵍ⊗ₜ[K] TrivSqZeroExt.inl (Lagrange.basisDivisor b a), ?_⟩
  apply Prod.ext
  · simp only [map_add, tensorEvalPair_apply, Prod.fst_add, tensorEval_tmul,
      eval_apply,
      TrivSqZeroExt.fst_inl, Lagrange.eval_basisDivisor_right,
      Lagrange.eval_basisDivisor_left_of_ne hab,
      one_smul, zero_smul, add_zero]
  · simp only [map_add, tensorEvalPair_apply, Prod.snd_add, tensorEval_tmul,
      eval_apply,
      TrivSqZeroExt.fst_inl, Lagrange.eval_basisDivisor_right,
      Lagrange.eval_basisDivisor_left_of_ne hab.symm, one_smul, zero_smul, zero_add]

/-- The evaluation of `1 ⊗ y` is the scalar `y (a)`. -/
@[simp]
theorem tensorEval_comp_dgTensorIncludeRight (hA : IsDGAlgebra 𝒜 dA) (a : K) :
    (tensorEval hA a).comp (dgTensorIncludeRight hA (isDGAlgebra K)) = hA.unitHom.comp (eval a) :=
  DGAlgHom.ext fun _ ↦ by simp [Algebra.smul_def]

/-- Evaluating at `a` after applying `ψ ⊗ s*` is applying `ψ` after evaluating at `s (a)`, where
`s*` is the pullback of forms along the polynomial map `s`. -/
@[simp]
theorem tensorEval_comp_dgTensorMap {B : Type*} [Ring B] [Algebra K B] {ℬ : ℤ → Submodule K B}
    [GradedAlgebra ℬ] {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (ψ : DGAlgHom hA hB) (s : K[X]) (a : K) :
    (tensorEval hB a).comp (dgTensorMap ψ (pullback s)) = ψ.comp (tensorEval hA (s.eval a)) :=
  dgTensorAlgHom_ext (hA := hA) (hB := isDGAlgebra K) (DGAlgHom.ext fun _ ↦ by simp)
    (DGAlgHom.ext fun _ ↦ by simp [Algebra.smul_def, AlgHomClass.commutes])

/-- Evaluating at `a` after applying `ψ ⊗ id` is applying `ψ` after evaluating at `a`. -/
@[simp]
theorem tensorEval_comp_dgTensorMap_id {B : Type*} [Ring B] [Algebra K B]
    {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ] {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA}
    {hB : IsDGAlgebra ℬ dB} (ψ : DGAlgHom hA hB) (a : K) :
    (tensorEval hB a).comp (dgTensorMap ψ (DGAlgHom.id (isDGAlgebra K))) =
      ψ.comp (tensorEval hA a) := by
  simpa using tensorEval_comp_dgTensorMap ψ X a

/-- Evaluating at `a` and `b` after applying `ψ ⊗ id` is applying `ψ × ψ` after evaluating at `a`
and `b`. -/
@[simp]
theorem tensorEvalPair_comp_dgTensorMap_id {B : Type*} [Ring B] [Algebra K B]
    {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ] {dB : B →ₗ[K] B} {hA : IsDGAlgebra 𝒜 dA}
    {hB : IsDGAlgebra ℬ dB} (ψ : DGAlgHom hA hB) (a b : K) :
    (tensorEvalPair hB a b).comp (dgTensorMap ψ (DGAlgHom.id (isDGAlgebra K))) =
      (ψ.prodMap ψ).comp (tensorEvalPair hA a b) :=
  DGAlgHom.ext fun γ ↦ Prod.ext
    (by simpa only [DGAlgHom.comp_apply, tensorEvalPair_apply, DGAlgHom.prodMap_apply] using
      DFunLike.congr_fun (tensorEval_comp_dgTensorMap_id ψ a) γ)
    (by simpa only [DGAlgHom.comp_apply, tensorEvalPair_apply, DGAlgHom.prodMap_apply] using
      DFunLike.congr_fun (tensorEval_comp_dgTensorMap_id ψ b) γ)

variable (𝒜) in
/-- Integration along the fibre `∫ₐᵇ : A ⊗ Λ(t, dt) → A` from `a` to `b`: it sends `x ⊗ y` to
`(-1) ^ |x| (∫ₐᵇ y) x` for homogeneous `x`, so that `x ⊗ p` integrates to `0` and `x ⊗ q dt` to
`(-1) ^ |x| (∫ₐᵇ q(t) dt) x`. The sign is the Koszul sign of moving the integral, of degree `-1`,
past `x`. -/
noncomputable def tensorIntegral (a b : K) :
    (𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) →ₗ[K] A :=
  TensorProduct.lift (LinearMap.smulRightₗ (integral a b) ∘ₗ
      (InternalGrading.ofDecomposition 𝒜).koszulTwist 1) ∘ₗ
    (GradedTensorProduct.of K 𝒜 (trivSqZeroExtGrading K K[X] K[X])).symm.toLinearMap

/-- Integration along the fibre sends `x ⊗ y` to `(∫ₐᵇ y) σ x`, where `σ x = (-1) ^ |x| x` is the
Koszul twist. -/
@[simp]
theorem tensorIntegral_tmul (a b : K) (x : A) (y : PolynomialInterval K) :
    tensorIntegral 𝒜 a b (x ᵍ⊗ₜ[K] y) =
      integral a b y • (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 x := by
  simp [tensorIntegral, GradedTensorProduct.tmul]

/-- Integration along the fibre of `x ⊗ y`, for `x` homogeneous of degree `p`, is
`(-1) ^ p (∫ₐᵇ y) x`. -/
theorem tensorIntegral_tmul_of_mem (a b : K) {p : ℤ} {x : A} (hx : x ∈ 𝒜 p)
    (y : PolynomialInterval K) :
    tensorIntegral 𝒜 a b (x ᵍ⊗ₜ[K] y) = p.negOnePow • integral a b y • x := by
  rw [tensorIntegral_tmul, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 hx, one_mul,
    smul_comm, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- Integration along the fibre lowers degrees by one. -/
theorem tensorIntegral_mem (a b : K) {n : ℤ}
    {z : 𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]}
    (hz : z ∈ gradedTensorGrading 𝒜 (trivSqZeroExtGrading K K[X] K[X]) n) :
    tensorIntegral 𝒜 a b z ∈ 𝒜 (n - 1) := by
  refine gradedTensorGrading_le 𝒜 _ (C := (𝒜 (n - 1)).comap (tensorIntegral 𝒜 a b))
    (fun p x hx y hy ↦ ?_) hz
  rw [Submodule.mem_comap, tensorIntegral_tmul_of_mem a b hx]
  by_cases hp : n - p = 1
  · exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ (by
      rwa [show n - 1 = p by omega]))
  · simp [snd_eq_zero_of_mem_trivSqZeroExtGrading hy hp, integral_apply]

/-- **The homotopy formula** for integration along the fibre: in characteristic zero,
`d ∫ₐᵇ z + ∫ₐᵇ d z = (id ⊗ ε_b) z - (id ⊗ ε_a) z` for every `z ∈ A ⊗ Λ(t, dt)`. -/
theorem map_tensorIntegral_add_tensorIntegral_dgTensorDifferential [CharZero K]
    (hA : IsDGAlgebra 𝒜 dA) (a b : K) (z : 𝒜 ᵍ⊗[K] trivSqZeroExtGrading K K[X] K[X]) :
    dA (tensorIntegral 𝒜 a b z) + tensorIntegral 𝒜 a b
        (dgTensorDifferential 𝒜 _ dA (derivative' (R := K)).trivSqZeroExtDifferential z) =
      tensorEval hA b z - tensorEval hA a z := by
  have key : dA ∘ₗ tensorIntegral 𝒜 a b + tensorIntegral 𝒜 a b ∘ₗ
      dgTensorDifferential 𝒜 _ dA (derivative' (R := K)).trivSqZeroExtDifferential =
      (tensorEval hA b).toGradedAlgHom.toAlgHom.toLinearMap -
        (tensorEval hA a).toGradedAlgHom.toAlgHom.toLinearMap :=
    gradedTensor_linearMap_ext _ _ fun _ _ x _ y _ ↦ by
      simp [hA.toIsNonUnitalDGAlgebra.koszulTwist_map, integral_inr_derivative, sub_smul]
  simpa using LinearMap.congr_fun key z

variable {M : Type*} [Ring M] [Algebra K M] {ℳ : ℤ → Submodule K M} [GradedAlgebra ℳ]
  {dM : M →ₗ[K] M} {hM : IsDGAlgebra ℳ dM}

/-- In characteristic zero the evaluations at any two points `a` and `b` of a morphism
`H : M → A ⊗ Λ(t, dt)` induce the same map on cohomology. -/
theorem cohomologyMap_tensorEval_comp [CharZero K] {hA : IsDGAlgebra 𝒜 dA}
    (H : DGAlgHom hM (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K))) (a b : K) :
    ((tensorEval hA a).comp H).cohomologyMap = ((tensorEval hA b).comp H).cohomologyMap := by
  refine (DGAlgHom.cohomologyMap_eq_of_homotopy _ _
    (tensorIntegral 𝒜 a b ∘ₗ H.toGradedAlgHom.toAlgHom.toLinearMap) fun m ↦ ?_).symm
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
    DGAlgHom.coe_toGradedAlgHom, DGAlgHom.comp_apply, ← H.map_d]
  exact (map_tensorIntegral_add_tensorIntegral_dgTensorDifferential hA a b (H m)).symm

end PolynomialInterval

namespace DGAlgHom

open PolynomialInterval

variable {M : Type*} [Ring M] [Algebra K M] {ℳ : ℤ → Submodule K M} [GradedAlgebra ℳ]
  {dM : M →ₗ[K] M} {hM : IsDGAlgebra ℳ dM} {hA : IsDGAlgebra 𝒜 dA}

/-- Two morphisms `f₀ f₁ : M → A` of differential graded algebras are **homotopic** when they are
the two ends of a polynomial homotopy: a morphism `H : M → A ⊗ Λ(t, dt)` whose evaluations at
`t = 0` and `t = 1` are `f₀` and `f₁`. -/
def Homotopic (f₀ f₁ : DGAlgHom hM hA) : Prop :=
  ∃ H : DGAlgHom hM (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)),
    (tensorEval hA 0).comp H = f₀ ∧ (tensorEval hA 1).comp H = f₁

/-- Two morphisms `f₀ f₁ : M → A` are homotopic if and only if there is a morphism
`H : M → A ⊗ Λ(t, dt)` whose evaluations at `t = 0` and `t = 1` are `f₀` and `f₁`. -/
theorem homotopic_iff {f₀ f₁ : DGAlgHom hM hA} :
    f₀.Homotopic f₁ ↔ ∃ H : DGAlgHom hM (isDGAlgebra_gradedTensorGrading hA (isDGAlgebra K)),
      (tensorEval hA 0).comp H = f₀ ∧ (tensorEval hA 1).comp H = f₁ :=
  Iff.rfl

namespace Homotopic

/-- Every morphism is homotopic to itself, through the constant homotopy `m ↦ f m ⊗ 1`. -/
@[refl]
theorem refl (f : DGAlgHom hM hA) : f.Homotopic f :=
  ⟨(dgTensorIncludeLeft hA (isDGAlgebra K)).comp f, by simp [← comp_assoc],
    by simp [← comp_assoc]⟩

/-- Homotopy is symmetric: reversing a homotopy along the reflection `t ↦ 1 - t` of the interval
exchanges its two ends. -/
@[symm]
theorem symm {f₀ f₁ : DGAlgHom hM hA} (h : f₀.Homotopic f₁) : f₁.Homotopic f₀ := by
  obtain ⟨H, h₀, h₁⟩ := h
  refine ⟨(dgTensorMap (DGAlgHom.id hA) (pullback (1 - X))).comp H, ?_, ?_⟩ <;>
    simp [← comp_assoc, h₀, h₁]

/-- Homotopy is compatible with composition on the left: if `f₀` and `f₁` are homotopic, so are
`ψ ∘ f₀` and `ψ ∘ f₁`. -/
theorem comp_left {B : Type*} [Ring B] [Algebra K B] {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ]
    {dB : B →ₗ[K] B} {hB : IsDGAlgebra ℬ dB} {f₀ f₁ : DGAlgHom hM hA} (h : f₀.Homotopic f₁)
    (ψ : DGAlgHom hA hB) : (ψ.comp f₀).Homotopic (ψ.comp f₁) := by
  obtain ⟨H, h₀, h₁⟩ := h
  exact ⟨(dgTensorMap ψ (DGAlgHom.id (isDGAlgebra K))).comp H,
    by rw [← comp_assoc, tensorEval_comp_dgTensorMap_id, comp_assoc, h₀],
    by rw [← comp_assoc, tensorEval_comp_dgTensorMap_id, comp_assoc, h₁]⟩

/-- Homotopy is compatible with composition on the right: if `f₀` and `f₁` are homotopic, so are
`f₀ ∘ φ` and `f₁ ∘ φ`. -/
theorem comp_right {N : Type*} [Ring N] [Algebra K N] {𝒩 : ℤ → Submodule K N} [GradedAlgebra 𝒩]
    {dN : N →ₗ[K] N} {hN : IsDGAlgebra 𝒩 dN} {f₀ f₁ : DGAlgHom hM hA} (h : f₀.Homotopic f₁)
    (φ : DGAlgHom hN hM) : (f₀.comp φ).Homotopic (f₁.comp φ) := by
  obtain ⟨H, h₀, h₁⟩ := h
  exact ⟨H.comp φ, by rw [← comp_assoc, h₀], by rw [← comp_assoc, h₁]⟩

/-- In characteristic zero homotopic morphisms induce the same map on cohomology. -/
theorem cohomologyMap_eq [CharZero K] {f₀ f₁ : DGAlgHom hM hA} (h : f₀.Homotopic f₁) :
    f₀.cohomologyMap = f₁.cohomologyMap := by
  obtain ⟨H, rfl, rfl⟩ := h
  exact cohomologyMap_tensorEval_comp H 0 1

end Homotopic

variable (hM hA) in
/-- The **homotopy classes** `[M, A]` of morphisms `M → A` of differential graded algebras: the
quotient by the equivalence relation generated by polynomial homotopy. When `M` is a Sullivan
algebra and `A` is graded-commutative, over a field of characteristic zero, homotopy is itself an
equivalence relation (`TauCeti.IsSullivanAlgebra.equivalence_homotopic`), and two morphisms have
the same class exactly when they are homotopic
(`TauCeti.IsFreeGradedCommutative.homotopyClass_mk_eq_mk_iff`). -/
def HomotopyClass : Type _ :=
  Quot fun f₀ f₁ : DGAlgHom hM hA ↦ f₀.Homotopic f₁

namespace HomotopyClass

/-- The homotopy class of a morphism. -/
def mk (f : DGAlgHom hM hA) : HomotopyClass hM hA :=
  Quot.mk _ f

/-- Every homotopy class is the class of a morphism. -/
theorem mk_surjective : Function.Surjective (mk : DGAlgHom hM hA → HomotopyClass hM hA) :=
  Quot.mk_surjective

/-- To prove a property of every homotopy class it suffices to prove it for the class of every
morphism. -/
@[elab_as_elim]
theorem ind {motive : HomotopyClass hM hA → Prop} (h : ∀ f, motive (mk f))
    (c : HomotopyClass hM hA) : motive c :=
  Quot.ind h c

/-- A function of morphisms which takes the same value on homotopic morphisms descends to
homotopy classes. -/
def lift {α : Sort*} (F : DGAlgHom hM hA → α)
    (hF : ∀ f₀ f₁ : DGAlgHom hM hA, f₀.Homotopic f₁ → F f₀ = F f₁) : HomotopyClass hM hA → α :=
  Quot.lift F hF

/-- The descended function takes the value `F f` on the class of `f`. -/
@[simp]
theorem lift_mk {α : Sort*} (F : DGAlgHom hM hA → α)
    (hF : ∀ f₀ f₁ : DGAlgHom hM hA, f₀.Homotopic f₁ → F f₀ = F f₁) (f : DGAlgHom hM hA) :
    lift F hF (mk f) = F f :=
  (rfl)

/-- Two morphisms have the same homotopy class exactly when they are related by the equivalence
relation generated by homotopy. -/
theorem mk_eq_mk_iff_eqvGen {f₀ f₁ : DGAlgHom hM hA} :
    mk f₀ = mk f₁ ↔ Relation.EqvGen (fun g₀ g₁ : DGAlgHom hM hA ↦ g₀.Homotopic g₁) f₀ f₁ :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- Homotopic morphisms have the same homotopy class. -/
theorem mk_eq_mk_of_homotopic {f₀ f₁ : DGAlgHom hM hA} (h : f₀.Homotopic f₁) :
    mk f₀ = mk f₁ :=
  Quot.sound h

variable {B : Type*} [Ring B] [Algebra K B] {ℬ : ℤ → Submodule K B} [GradedAlgebra ℬ]
  {dB : B →ₗ[K] B} {hB : IsDGAlgebra ℬ dB}

/-- The map `ψ ∘ - : [M, A] → [M, B]` on homotopy classes induced by a morphism `ψ : A → B`. -/
def postcomp (ψ : DGAlgHom hA hB) : HomotopyClass hM hA → HomotopyClass hM hB :=
  Quot.map ψ.comp fun _ _ h ↦ h.comp_left ψ

/-- The class of `f` is sent to the class of `ψ ∘ f`. -/
@[simp]
theorem postcomp_mk (ψ : DGAlgHom hA hB) (f : DGAlgHom hM hA) :
    postcomp ψ (mk f) = mk (ψ.comp f) :=
  (rfl)

@[simp]
theorem postcomp_id : postcomp (hM := hM) (DGAlgHom.id hA) = id :=
  funext fun c ↦ by
    obtain ⟨f, rfl⟩ := mk_surjective c
    rw [postcomp_mk, DGAlgHom.id_comp, id]

theorem postcomp_comp {C : Type*} [Ring C] [Algebra K C] {𝒞 : ℤ → Submodule K C}
    [GradedAlgebra 𝒞] {dC : C →ₗ[K] C} {hC : IsDGAlgebra 𝒞 dC} (ψ' : DGAlgHom hB hC)
    (ψ : DGAlgHom hA hB) :
    postcomp (hM := hM) (ψ'.comp ψ) = postcomp ψ' ∘ postcomp ψ :=
  funext fun c ↦ by
    obtain ⟨f, rfl⟩ := mk_surjective c
    rw [Function.comp_apply, postcomp_mk, postcomp_mk, postcomp_mk, DGAlgHom.comp_assoc]

variable {N : Type*} [Ring N] [Algebra K N] {𝒩 : ℤ → Submodule K N} [GradedAlgebra 𝒩]
  {dN : N →ₗ[K] N} {hN : IsDGAlgebra 𝒩 dN}

/-- The map `- ∘ φ : [M, A] → [N, A]` on homotopy classes induced by a morphism `φ : N → M`. -/
def precomp (φ : DGAlgHom hN hM) : HomotopyClass hM hA → HomotopyClass hN hA :=
  Quot.map (fun f ↦ f.comp φ) fun _ _ h ↦ h.comp_right φ

/-- The class of `f` is sent to the class of `f ∘ φ`. -/
@[simp]
theorem precomp_mk (φ : DGAlgHom hN hM) (f : DGAlgHom hM hA) :
    precomp φ (mk f) = mk (f.comp φ) :=
  (rfl)

@[simp]
theorem precomp_id : precomp (hA := hA) (DGAlgHom.id hM) = id :=
  funext fun c ↦ by
    obtain ⟨f, rfl⟩ := mk_surjective c
    rw [precomp_mk, DGAlgHom.comp_id, id]

theorem precomp_comp {L : Type*} [Ring L] [Algebra K L] {ℒ : ℤ → Submodule K L}
    [GradedAlgebra ℒ] {dL : L →ₗ[K] L} {hL : IsDGAlgebra ℒ dL} (φ : DGAlgHom hN hM)
    (φ' : DGAlgHom hL hN) :
    precomp (hA := hA) (φ.comp φ') = precomp φ' ∘ precomp φ :=
  funext fun c ↦ by
    obtain ⟨f, rfl⟩ := mk_surjective c
    rw [Function.comp_apply, precomp_mk, precomp_mk, precomp_mk, DGAlgHom.comp_assoc]

/-- Composition on the left commutes with composition on the right: `ψ ∘ (c ∘ φ) = (ψ ∘ c) ∘ φ`
for every homotopy class `c`. -/
theorem postcomp_precomp (ψ : DGAlgHom hA hB) (φ : DGAlgHom hN hM) (c : HomotopyClass hM hA) :
    postcomp ψ (precomp φ c) = precomp φ (postcomp ψ c) := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  rw [precomp_mk, postcomp_mk, postcomp_mk, precomp_mk, DGAlgHom.comp_assoc]

end HomotopyClass

end DGAlgHom

namespace PolynomialInterval

/-- Any two evaluations `ε_a, ε_b : Λ(t, dt) → K` of the polynomial interval are homotopic. In
positive characteristic `p` they can differ on cohomology: `ε_0` and `ε_1` send the cycle `t ^ p`
to `0` and `1`, so `TauCeti.DGAlgHom.Homotopic.cohomologyMap_eq` needs characteristic zero. -/
theorem homotopic_eval (a b : K) : (eval a).Homotopic (eval b) := by
  refine ⟨(dgTensorIncludeRight (isDGAlgebra_trivialGrading K) (isDGAlgebra K)).comp
    (pullback (C a + C (b - a) * X)), ?_, ?_⟩ <;>
    exact DGAlgHom.ext fun _ ↦ by simp

end PolynomialInterval

end TauCeti
