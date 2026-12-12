/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Families of linear maps with zero common kernel

Let `T i` be sets of linear maps out of a module `M` whose kernels have zero intersection, that is,
`⨅ i, ⨅ f ∈ T i, ker f = ⊥`. Then an element of `M`, a linear map into `M` or a scalar acting on
`M` that is killed by every map in every `T i` is zero. In the work of Emerton and Paškūnas such a
family of tests is said to *capture* `M`, and the scalar statement is their Lemma 2.7.

## Main results

* `TauCeti.eq_zero_of_iInf_ker_eq_bot`, `TauCeti.eq_zero_of_comp_eq_zero_of_iInf_ker_eq_bot`,
  `TauCeti.smul_eq_zero_of_iInf_ker_eq_bot`, `TauCeti.mem_annihilator_of_iInf_ker_eq_bot`: an
  element, a linear map into `M` or a scalar killed by a family of maps with zero common kernel
  is zero.

## References

* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras* (2020), Lemma 2.7.
-/

public section

namespace TauCeti

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
  {ι : Type*} {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module A (W i)]
  {T : ∀ i, Set (M →ₗ[A] W i)}

/-- If the tests `T` have zero common kernel, an element killed by every test is zero. -/
theorem eq_zero_of_iInf_ker_eq_bot (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) {m : M}
    (hm : ∀ i, ∀ f ∈ T i, f m = 0) : m = 0 := by
  rw [← Submodule.mem_bot A, ← hT]
  simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hm

/-- If the tests `T` have zero common kernel, a linear map into `M` whose composite with every
test vanishes is zero. -/
theorem eq_zero_of_comp_eq_zero_of_iInf_ker_eq_bot (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥)
    {N : Type*} [AddCommMonoid N] [Module A N] {φ : N →ₗ[A] M}
    (hφ : ∀ i, ∀ f ∈ T i, f ∘ₗ φ = 0) : φ = 0 :=
  LinearMap.ext fun n ↦ eq_zero_of_iInf_ker_eq_bot hT fun i f hf ↦ by
    simpa using congr($(hφ i f hf) n)

/-- If the tests `T` have zero common kernel, a scalar `s` such that every test kills `s • m` for
all `m` acts on `M` as zero. -/
theorem smul_eq_zero_of_iInf_ker_eq_bot {S : Type*} [SMul S M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) {s : S}
    (hs : ∀ i, ∀ f ∈ T i, ∀ m, f (s • m) = 0) (m : M) : s • m = 0 :=
  eq_zero_of_iInf_ker_eq_bot hT fun i f hf ↦ hs i f hf m

/-- If the tests `T` have zero common kernel, a scalar `s` such that every test kills `s • m` for
all `m` annihilates `M`. -/
theorem mem_annihilator_of_iInf_ker_eq_bot {S : Type*} [CommSemiring S] [Module S M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) {s : S}
    (hs : ∀ i, ∀ f ∈ T i, ∀ m, f (s • m) = 0) : s ∈ Module.annihilator S M :=
  Module.mem_annihilator.mpr (smul_eq_zero_of_iInf_ker_eq_bot hT hs)

end TauCeti
