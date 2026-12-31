/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Image
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.RingTheory.TensorProduct.PartitionQuotient

/-!
# Reducing one factor of a tensor product modulo an ideal

For an ideal `I` of a commutative ring `R` and `R`-modules `M` and `N`, reducing the factor `N`
modulo `I` reduces the whole tensor product: `M ⊗[R] (N ⧸ I • N) ≃ (M ⊗[R] N) ⧸ I • (M ⊗[R] N)`
(`TensorProduct.tensorQuotSMulTopEquiv`), because the image of `M ⊗[R] I • N` in `M ⊗[R] N` is
`I • (M ⊗[R] N)` (`LinearMap.range_lTensor_subtype_smul_top`). For a principal ideal this is
Mathlib's `QuotSMulTop.tensorQuotSMulTopEquivQuotSMulTop`, and for `N = R` it is
`TensorProduct.tensorQuotEquivQuotSMul`. The isomorphism is compatible with the projections
`N ⧸ I • N → N ⧸ J • N` for `I ≤ J`, so it identifies the `I`-adic towers of reductions.

For a module `P` over an `R`-algebra `O` and `u : O`, the image of the `R`-linear map
`Algebra.lsmul R R P u` is `(u) • P`, and `(O ⧸ (u)) ⊗[O] P` is the quotient of `P` by it, as an
`R`-module (`TensorProduct.quotSpanTensorEquivQuotRangeLsmul`). If `P` is flat over `O` and the
annihilator of `u` in `O` is contained in `(v)`, then the elements of `P` annihilated by `u` lie in
`(v) • P` (`LinearMap.ker_lsmul_le_range_lsmul`).

If `O → R` is a retraction of `R → O` whose kernel is `(v)`, then `A ⊗[O] P` is the quotient of
`A ⊗[R] P` by the image of multiplication by `v` on `P`, for every `R`-algebra `A`
(`TensorProduct.ker_mapOfCompatibleSMul_eq_range_baseChange_lsmul`).
-/

public section

open Submodule

open scoped TensorProduct

namespace TensorProduct

variable {R : Type*} [CommRing R] (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (I : Ideal R)

/-- Reducing the second factor of a tensor product modulo `I` reduces the tensor product:
`M ⊗[R] (N ⧸ I • N) ≃ (M ⊗[R] N) ⧸ I • (M ⊗[R] N)`, sending `m ⊗ [n]` to `[m ⊗ n]`. -/
noncomputable def tensorQuotSMulTopEquiv :
    M ⊗[R] (N ⧸ (I • ⊤ : Submodule R N)) ≃ₗ[R] (M ⊗[R] N) ⧸ (I • ⊤ : Submodule R (M ⊗[R] N)) :=
  tensorQuotientEquiv M (I • ⊤) ≪≫ₗ
    quotEquivOfEq _ _ (by rw [← LinearMap.lTensor_def, LinearMap.range_lTensor_subtype_smul_top])

variable {M N}

@[simp]
theorem tensorQuotSMulTopEquiv_tmul_mk (m : M) (n : N) :
    tensorQuotSMulTopEquiv M N I (m ⊗ₜ Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (m ⊗ₜ n) := by
  rw [tensorQuotSMulTopEquiv, LinearEquiv.trans_apply, tensorQuotientEquiv_apply_mk_tmul,
    quotEquivOfEq_mk]

@[simp]
theorem tensorQuotSMulTopEquiv_symm_mk_tmul (m : M) (n : N) :
    (tensorQuotSMulTopEquiv M N I).symm (Submodule.Quotient.mk (m ⊗ₜ n)) =
      m ⊗ₜ Submodule.Quotient.mk n := by
  rw [LinearEquiv.symm_apply_eq, tensorQuotSMulTopEquiv_tmul_mk]

variable {I}

/-- `tensorQuotSMulTopEquiv` is compatible with the projections `N ⧸ I • N → N ⧸ J • N`. -/
theorem factor_tensorQuotSMulTopEquiv {J : Ideal R} (h : I ≤ J)
    (t : M ⊗[R] (N ⧸ (I • ⊤ : Submodule R N))) :
    factor (smul_mono_left h) (tensorQuotSMulTopEquiv M N I t) =
      tensorQuotSMulTopEquiv M N J ((factor (smul_mono_left h)).lTensor M t) := by
  induction t with
  | tmul m n =>
    obtain ⟨n, rfl⟩ := mkQ_surjective _ n
    simp only [LinearMap.lTensor_tmul, mkQ_apply, tensorQuotSMulTopEquiv_tmul_mk, factor,
      mapQ_apply, LinearMap.id_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

end TensorProduct

/-- Multiplication by `u : O` commutes with `O`-linear maps, as an identity of `R`-linear maps. -/
theorem LinearMap.restrictScalars_comp_lsmul (R : Type*) {O P Q : Type*} [CommSemiring R]
    [Semiring O] [Algebra R O] [AddCommMonoid P] [Module R P] [Module O P] [IsScalarTower R O P]
    [AddCommMonoid Q] [Module R Q] [Module O Q] [IsScalarTower R O Q] (f : P →ₗ[O] Q) (u : O) :
    f.restrictScalars R ∘ₗ Algebra.lsmul R R P u =
      Algebra.lsmul R R Q u ∘ₗ f.restrictScalars R := by
  ext x
  simp

section RangeLsmul

variable (R : Type*) {O P : Type*} [CommRing R] [CommRing O] [Algebra R O]
  [AddCommGroup P] [Module R P] [Module O P] [IsScalarTower R O P]

/-- For a module `P` over an `R`-algebra `O`, the image of multiplication by `u : O` on `P`, as an
`R`-linear map, is the submodule `(u) • P`. -/
theorem LinearMap.range_lsmul_eq_restrictScalars_span_smul_top (u : O) :
    range (Algebra.lsmul R R P u) =
      (Ideal.span {u} • (⊤ : Submodule O P)).restrictScalars R := by
  ext x
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

/-- If every element of `O` annihilated by `u` is a multiple of `v`, then in a flat `O`-module `P`
every element annihilated by `u` is a multiple of `v`. -/
theorem LinearMap.ker_lsmul_le_range_lsmul [Module.Flat O P] {u v : O}
    (huv : ∀ x, u * x = 0 → x ∈ Ideal.span {v}) :
    ker (Algebra.lsmul R R P u) ≤ range (Algebra.lsmul R R P v) := by
  intro x hx
  have hx' : x ∈ torsionBy O P u := by simpa using hx
  rw [Module.Flat.torsionBy_eq_annihilator_smul_top] at hx'
  rw [range_lsmul_eq_restrictScalars_span_smul_top, restrictScalars_mem]
  refine smul_mono_left (fun a ha ↦ huv a ?_) hx'
  rwa [mem_annihilator_span_singleton, smul_eq_mul, mul_comm] at ha

variable (P) in
/-- For a module `P` over an `R`-algebra `O` and `u : O`, the extension of scalars of `P` to
`O ⧸ (u)` is the quotient of `P` by the image of multiplication by `u`, as an `R`-module. -/
noncomputable def TensorProduct.quotSpanTensorEquivQuotRangeLsmul (u : O) :
    ((O ⧸ Ideal.span {u}) ⊗[O] P) ≃ₗ[R] P ⧸ LinearMap.range (Algebra.lsmul R R P u) :=
  ((quotTensorEquivQuotSMul P (Ideal.span {u})).restrictScalars R).trans <|
    (Submodule.Quotient.restrictScalarsEquiv R _).symm.trans <|
      Submodule.quotEquivOfEq _ _
        (LinearMap.range_lsmul_eq_restrictScalars_span_smul_top R u).symm

/-- `TensorProduct.quotSpanTensorEquivQuotRangeLsmul` sends the class of `a` tensored with `x` to
the class of `a • x`. -/
@[simp]
theorem TensorProduct.quotSpanTensorEquivQuotRangeLsmul_mk_tmul (u a : O) (x : P) :
    quotSpanTensorEquivQuotRangeLsmul R P u (Ideal.Quotient.mk _ a ⊗ₜ x) =
      Submodule.Quotient.mk (a • x) := by
  simp [quotSpanTensorEquivQuotRangeLsmul, -Submodule.Quotient.mk_smul]

/-- The inverse of `TensorProduct.quotSpanTensorEquivQuotRangeLsmul` sends the class of `x` to
`1 ⊗ x`. -/
@[simp]
theorem TensorProduct.quotSpanTensorEquivQuotRangeLsmul_symm_mk (u : O) (x : P) :
    (quotSpanTensorEquivQuotRangeLsmul R P u).symm (Submodule.Quotient.mk x) = 1 ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, ← map_one (Ideal.Quotient.mk _),
    quotSpanTensorEquivQuotRangeLsmul_mk_tmul, one_smul]

variable {R} (P) in
/-- If `R → O → R` is the identity, the kernel of `O → R` is generated by `v`, and `O` acts on `A`
through `R`, then the kernel of the projection `A ⊗[R] P → A ⊗[O] P` is the image of multiplication
by `v` on `P`. -/
theorem TensorProduct.ker_mapOfCompatibleSMul_eq_range_baseChange_lsmul [Algebra O R]
    [IsScalarTower R O R] {v : O} (hv : RingHom.ker (algebraMap O R) = Ideal.span {v})
    (A : Type*) [CommRing A] [Algebra R A] [Algebra O A] [IsScalarTower R O A]
    [IsScalarTower O R A] :
    LinearMap.ker (mapOfCompatibleSMul O R A A P) =
      LinearMap.range ((Algebra.lsmul R R P v).baseChange A) := by
  refine le_antisymm ?_ ?_
  · rw [← TauCeti.embeddingKernel_eq_ker, TauCeti.embeddingKernel_le_iff]
    intro o p
    -- `o` and its image in `R` differ by a multiple of `v`
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 <| hv.le <|
      show algebraMap R O (algebraMap O R o) - o ∈ RingHom.ker (algebraMap O R) by
        rw [RingHom.mem_ker, map_sub, ← IsScalarTower.algebraMap_apply R O R,
          Algebra.algebraMap_self_apply, sub_self]
    refine ⟨1 ⊗ₜ (c • p), ?_⟩
    simp [smul_smul, mul_comm v, hc, sub_smul, tmul_sub, Algebra.algebraMap_eq_smul_one,
      smul_tmul']
  · rintro _ ⟨x, rfl⟩
    induction x with
    | tmul a p =>
      have hv₀ : algebraMap O R v = 0 :=
        RingHom.mem_ker.1 (hv.ge (Ideal.mem_span_singleton_self v))
      have hva : v • a = 0 := by rw [← algebraMap_smul R, hv₀, zero_smul]
      simp [smul_tmul', hva]
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

end RangeLsmul
