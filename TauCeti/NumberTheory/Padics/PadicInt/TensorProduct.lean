/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.RingTheory.TensorProduct.IsDomain
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Tensor products with the p-adic integers over `ℤ`

## A kernel in the algebraic tensor square

For a p-adic integer `a` whose image in `ℚ_[p]` is irrational, the tensor
`a ⊗ 1 - 1 ⊗ a` is nonzero in `ℤ_[p] ⊗[ℤ] ℤ_[p]`. Its image in
`ℚ_[p] ⊗[ℚ] ℚ_[p]` is nonzero by separation by a rational linear functional.
Multiplication kills this tensor, so multiplication is not an isomorphism onto
`ℤ_[p]`. This is the obstruction in the principal-unit factor when comparing
algebraic tensor products with multiplicative p-adic completions.

We use `TauCeti.tmul_one_add_smul_one_tmul_ne_zero` for the separation argument.

## Reduction of `ℤ_[p] ⊗[ℤ] M` modulo powers of `p`

For an abelian group `M`, the image of `M` is dense in `ℤ_[p] ⊗[ℤ] M`: every tensor is
`1 ⊗ₜ w` modulo `p ^ m` (`PadicInt.exists_eq_one_tmul_add_pow_smul`, a case of
`TensorProduct.exists_sub_one_tmul_mem_smul_top`). Divisibility by `p` of `1 ⊗ₜ x` in the tensor
product forces divisibility of `x` by `p` in `M` (`PadicInt.exists_eq_smul_of_one_tmul_eq_smul`),
since both reductions modulo `p` are `M ⧸ p M`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5, (10.8), for the local multiplicative completion.
-/

public section

open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]

/-- Extension of scalars to the p-adic integers preserves subgroup inclusions. -/
theorem Subgroup.injective_baseChange_subtype_padicInt {G : Type*} [CommGroup G]
    (H : Subgroup G) :
    Function.Injective (H.subtype.toAdditive.toIntLinearMap.baseChange ℤ_[p]) := by
  rw [LinearMap.baseChange_eq_lTensor]
  apply Module.Flat.lTensor_preserves_injective_linearMap
  exact Additive.ofMul.injective.comp (H.subtype_injective.comp Additive.toMul.injective)

namespace PadicInt

/-- An irrational p-adic integer gives a nonzero antisymmetric tensor over `ℤ`. -/
theorem tmul_one_sub_one_tmul_ne_zero (a : ℤ_[p])
    (ha : (a : ℚ_[p]) ∉ Set.range (algebraMap ℚ ℚ_[p])) :
    a ⊗ₜ[ℤ] (1 : ℤ_[p]) - (1 : ℤ_[p]) ⊗ₜ[ℤ] a ≠ 0 := by
  let f := (Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toIntAlgHom
  let g := (Algebra.TensorProduct.mapOfCompatibleSMul ℚ ℤ ℤ ℚ_[p] ℚ_[p]).comp
    (Algebra.TensorProduct.map f f)
  have h := TauCeti.tmul_one_add_smul_one_tmul_ne_zero ha (-1 : ℚ)
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  intro hz
  exact h (by simpa [g, f] using congrArg g hz)

/-- Multiplication on the algebraic tensor square of `ℤ_[p]` over `ℤ` is not injective. -/
theorem lmul'_not_injective (p : ℕ) [Fact p.Prime] :
    ¬ Function.Injective (Algebra.TensorProduct.lmul' (S := ℤ_[p]) ℤ) := by
  obtain ⟨a, ha⟩ := exists_coe_notMem_range_algebraMap p
  intro h
  exact tmul_one_sub_one_tmul_ne_zero a ha (h (by simp))

section Reduction

variable {M : Type*} [AddCommGroup M]

open TensorProduct

/-- **Density of `M` in `ℤ_[p] ⊗[ℤ] M`.** Every tensor of `ℤ_[p] ⊗[ℤ] M` is congruent to an
element `1 ⊗ₜ w` of `M` modulo `p ^ m`. This is the analogue, for `ℤ_[p] ⊗[ℤ] M`, of the density
argument `Submodule.exists_eq_one_tmul_add_pow_smul` for lattice localizations. -/
theorem exists_eq_one_tmul_add_pow_smul (x : ℤ_[p] ⊗[ℤ] M) (m : ℕ) :
    ∃ (w : M) (t : ℤ_[p] ⊗[ℤ] M), x = 1 ⊗ₜ w + (p : ℤ_[p]) ^ m • t := by
  obtain ⟨w, hw⟩ := TensorProduct.exists_sub_one_tmul_mem_smul_top (R := ℤ)
    (J := Ideal.span {(p : ℤ_[p]) ^ m}) (Ideal.Quotient.mk_surjective.forall.2 fun b ↦
      ⟨(b.appr m : ℤ), Ideal.Quotient.eq.2 (sub_mem_comm_iff.1 (by simpa using appr_spec m b))⟩) x
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_top_iff_exists] at hw
  obtain ⟨t, ht⟩ := hw
  exact ⟨w, t, by rw [ht, add_sub_cancel]⟩

/-- If `1 ⊗ₜ x` is divisible by `p` in `ℤ_[p] ⊗[ℤ] M`, then `x` is divisible by `p` in `M`. -/
theorem exists_eq_smul_of_one_tmul_eq_smul {x : M} {z : ℤ_[p] ⊗[ℤ] M}
    (h : (1 : ℤ_[p]) ⊗ₜ[ℤ] x = (p : ℤ_[p]) • z) : ∃ y, x = (p : ℤ) • y := by
  -- reduce modulo `p` along `ℤ_[p] → ℤ ⧸ (p)` and read `(ℤ ⧸ (p)) ⊗[ℤ] M` as `M ⧸ p M`
  let I := Ideal.span {(p : ℤ)}
  let f : ℤ_[p] →ₗ[ℤ] ℤ ⧸ I :=
    ((Int.quotientSpanNatEquivZMod p).symm.toRingHom.comp toZMod).toIntAlgHom.toLinearMap
  have hpI (q : M ⧸ (I • ⊤ : Submodule ℤ M)) : (p : ℤ) • q = 0 :=
    Module.isTorsionBySet_quotient_ideal_smul M I (a := ⟨_, Ideal.mem_span_singleton_self _⟩)
  have hf : f 1 = 1 := by simp [f]
  have hx := congr(quotTensorEquivQuotSMul M I (f.rTensor M $h))
  rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul, hpI,
    LinearMap.rTensor_tmul, hf, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_top_iff_exists] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy.symm⟩

end Reduction

end PadicInt
