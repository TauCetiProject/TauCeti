/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Ideals of finite codimension and products of kernels of characters

Let `A` be a commutative algebra over an algebraically closed field `k` and `I` an ideal with
`A ⧸ I` finite-dimensional. The quotient is Artinian, its maximal ideals are the kernels of its
`k`-algebra homomorphisms to `k`, and a finite product of them is zero. So `I` contains a finite
product of kernels of characters `A →ₐ[k] k`, with repetitions. No finiteness of `A` is assumed.

## Main statements

* `Ideal.exists_multiset_prod_ker_le_of_finiteDimensional`: an ideal of finite codimension contains
  a finite product of kernels of characters.
-/

public section

/-- Over an algebraically closed field, an ideal of finite codimension in a commutative algebra
contains a finite product of kernels of characters. -/
theorem Ideal.exists_multiset_prod_ker_le_of_finiteDimensional {k A : Type*} [Field k]
    [IsAlgClosed k] [CommRing A] [Algebra k A] (I : Ideal A) [FiniteDimensional k (A ⧸ I)] :
    ∃ s : Multiset (A →ₐ[k] k),
      (s.map fun χ : A →ₐ[k] k ↦ RingHom.ker (χ : A →+* k)).prod ≤ I := by
  have : IsNoetherianRing (A ⧸ I) := isNoetherian_of_tower k inferInstance
  -- Every prime ideal `p` of `A / I` is the kernel of a character, `A / I / p` being a
  -- finite-dimensional domain over `k`.
  have key (p : PrimeSpectrum (A ⧸ I)) : ∃ χ : (A ⧸ I) →ₐ[k] k,
      RingHom.ker (χ : (A ⧸ I) →+* k) = p.asIdeal := by
    have : FiniteDimensional k ((A ⧸ I) ⧸ p.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k p.asIdeal).toLinearMap
        (Ideal.Quotient.mkₐ_surjective k p.asIdeal)
    let e := AlgEquiv.ofBijective (Algebra.ofId k ((A ⧸ I) ⧸ p.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨(e.symm : _ →ₐ[k] k).comp (Ideal.Quotient.mkₐ k p.asIdeal), ?_⟩
    ext a
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  choose χ hχ using key
  obtain ⟨s, hs⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le (A ⧸ I) ⊥
  let ψ (p : PrimeSpectrum (A ⧸ I)) : A →ₐ[k] k := (χ p).comp (Ideal.Quotient.mkₐ k I)
  have hψ (p) : (RingHom.ker (ψ p : A →+* k)).map (Ideal.Quotient.mk I) = p.asIdeal := by
    have : RingHom.ker (ψ p : A →+* k) = p.asIdeal.comap (Ideal.Quotient.mk I) := by
      ext a
      rw [Ideal.mem_comap, ← hχ p]
      simp [ψ, RingHom.mem_ker]
    rw [this, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨s.map ψ, ?_⟩
  have hle : ((s.map ψ).map fun χ : A →ₐ[k] k ↦ RingHom.ker (χ : A →+* k)).prod.map
      (Ideal.Quotient.mk I) ≤ ⊥ := by
    rw [← Ideal.mapHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simpa only [Function.comp_def, Ideal.mapHom_apply, hψ] using hs
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hle (Ideal.mem_map_of_mem _ ha))
