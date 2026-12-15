/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Associator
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
