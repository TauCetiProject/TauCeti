/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Prime

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vanishing of elements of projective modules

An element `s` of a projective `A`-module vanishes if for every nonzero `a : A` there is a prime
`p` avoiding `a` such that `s` vanishes in the localization at `p`
(`Module.Projective.eq_zero_of_forall_ne_zero`). Indeed, a projective module is a direct summand
of a free module, and each coordinate `a` of `s` in that free module is killed by an element
outside every such prime; if `a` were nonzero, choosing the prime to avoid `a` would contradict
primality.

Similarly, base change along a family of `A`-algebras `L i` that jointly detect the vanishing of
elements of `A` jointly detects the vanishing of elements of a projective `A`-module
(`Module.Projective.eq_zero_of_forall_one_tmul_eq_zero`): a nonzero element is nonzero under some
linear form, and the value of that form is the image of the element in `L i ⊗[A] A = L i`. For
instance, specializations at a family of points detect sections of a finite locally free module
as soon as they detect functions.

In the same way, for a family of ideals `S : Set (Ideal R)` with `sInf S = ⊥`, an element of a
projective `R`-module vanishes if it lies in `I • ⊤` for every `I ∈ S`
(`Module.Projective.eq_zero_of_forall_mem_smul_top`), and over a commutative ring a linear map into
a projective `R`-module vanishes if its reduction modulo `I • ⊤` vanishes for every `I ∈ S`
(`Module.Projective.linearMap_eq_zero_of_forall_mkQ_comp_eq_zero`). Katz uses this kind of argument,
for a set of maximal ideals with zero intersection, in the proof of Theorem 5.1 to deduce that a map
vanishes from its vanishing modulo each ideal.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), proof of Theorem 5.1, (5.1.2.1).
-/

public section

/-- An element `s` of a projective `A`-module vanishes if for every nonzero `a : A` there is a
prime `p` with `a ∉ p` such that `s` is killed by some element outside `p`, that is, `s` vanishes
in the localization at `p`. -/
theorem Module.Projective.eq_zero_of_forall_ne_zero {A P : Type*} [CommRing A] [AddCommGroup P]
    [Module A P] [Module.Projective A P] {s : P}
    (h : ∀ a : A, a ≠ 0 → ∃ p : Ideal A, p.IsPrime ∧ a ∉ p ∧ ∃ u ∉ p, u • s = 0) : s = 0 := by
  obtain ⟨f, hf⟩ := Module.projective_def'.mp ‹_›
  suffices hs : f s = 0 by simpa [hs] using (LinearMap.congr_fun hf s).symm
  ext i
  by_contra hi
  obtain ⟨p, hp, hap, u, hu, hus⟩ := h _ hi
  have hui : u * f s i = 0 := by simpa using congr(f $hus i)
  exact (hp.mem_or_mem (hui ▸ p.zero_mem)).elim hu hap

/-- Let `L i` be a family of `A`-algebras whose structure maps jointly detect the vanishing of
elements of `A`. Then an element `s` of a projective `A`-module vanishes as soon as its image
`1 ⊗ s` in every base change `L i ⊗[A] P` vanishes. -/
theorem Module.Projective.eq_zero_of_forall_one_tmul_eq_zero {A P ι : Type*} [CommSemiring A]
    [AddCommMonoid P] [Module A P] [Module.Projective A P] {L : ι → Type*}
    [∀ i, Semiring (L i)] [alg : ∀ i, Algebra A (L i)]
    (hL : ∀ a : A, (∀ i, algebraMap A (L i) a = 0) → a = 0) {s : P}
    (hs : ∀ i, (1 : L i) ⊗ₜ[A] s = 0) : s = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero A hne
  refine hφ (hL _ fun i ↦ ?_)
  -- Apply `φ` to the second factor and identify `L i ⊗[A] A` with `L i`.
  simpa [Algebra.algebraMap_eq_smul_one] using
    congr(TensorProduct.rid A (L i) (φ.lTensor (L i) $(hs i)))

/-- **Vanishing modulo ideals with zero intersection, for elements of a projective module.** If
`S : Set (Ideal R)` satisfies `sInf S = ⊥` and `x ∈ I • ⊤` for all `I ∈ S`, then `x = 0`. -/
theorem Module.Projective.eq_zero_of_forall_mem_smul_top {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Module.Projective R M] {S : Set (Ideal R)} (hS : sInf S = ⊥)
    {x : M} (hx : ∀ I ∈ S, x ∈ I • (⊤ : Submodule R M)) : x = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R hne
  have hmem : φ x ∈ sInf S := Submodule.mem_sInf.mpr fun I hI ↦ by
    have h := Submodule.smul_top_le_comap_smul_top I φ (hx I hI)
    rwa [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at h
  rw [hS, Submodule.mem_bot] at hmem
  exact hφ hmem

/-- Quotient formulation: if `sInf S = ⊥` and `(I • ⊤).mkQ x = 0` for all `I ∈ S`, then `x = 0`. -/
theorem Module.Projective.eq_zero_of_forall_mkQ_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] {S : Set (Ideal R)} (hS : sInf S = ⊥) {x : M}
    (hx : ∀ I ∈ S, (I • (⊤ : Submodule R M)).mkQ x = 0) : x = 0 :=
  eq_zero_of_forall_mem_smul_top hS fun I hI ↦ (Submodule.Quotient.mk_eq_zero _).mp (hx I hI)

/-- **Vanishing modulo ideals with zero intersection, for linear maps into a projective module.** If
`sInf S = ⊥` and a linear map `f : N →ₗ[R] M` into a projective `R`-module vanishes modulo `I • ⊤`
for all `I ∈ S`, then `f = 0`. -/
theorem Module.Projective.linearMap_eq_zero_of_forall_mkQ_comp_eq_zero {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Projective R M] [AddCommMonoid N] [Module R N]
    {S : Set (Ideal R)} (hS : sInf S = ⊥) {f : N →ₗ[R] M}
    (hf : ∀ I ∈ S, (I • (⊤ : Submodule R M)).mkQ.comp f = 0) : f = 0 :=
  LinearMap.ext fun y ↦
    eq_zero_of_forall_mkQ_eq_zero hS fun I hI ↦ LinearMap.congr_fun (hf I hI) y
