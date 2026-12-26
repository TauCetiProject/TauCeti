/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Localization.Module

/-!
# Inverses of localized isomorphisms up to a denominator

Let `f : M → N` be a linear map between finitely presented modules that becomes an isomorphism
after localization at a submonoid `S` of the base ring. Then `f` has an inverse up to a
denominator: a linear map `g : N → M` such that both composites are multiplication by one element
`s ∈ S`. Such an equation survives every tensor product, so `s` kills the kernel and the cokernel
of `P ⊗ f` for all modules `P` at once. For `S` the powers of `π`, this bounds the torsion of the
kernel and the cokernel uniformly under base change.

## Main results

* `IsLocalizedModule.exists_comp_eq_smul_id_of_map_bijective`: if `M` is finite, `N` is finitely
  presented and the localization of `f : M → N` is bijective, then `f` has an inverse up to an
  element of `S`.
* `IsLocalizedModule.exists_smul_eq_zero_and_smul_mem_range_lTensor_of_map_bijective`: under the
  same hypotheses, one element of `S` kills the kernel and the cokernel of `P ⊗ f` for all `P`.
* `IsLocalizedModule.exists_pow_smul_eq_zero_and_smul_mem_range_lTensor_of_map_bijective`: the case
  of the powers of `π`, with one exponent for all `P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VI.7.
* The proof of Mathlib's `exists_bijective_map_powers`
  (`Mathlib.Algebra.Module.FinitePresentation`) contains a similar construction: a lift of the
  inverse of the localized map whose composites with the original map agree with multiplication by
  an element of `S` after multiplying by further elements of `S`. Here those further factors are
  absorbed into `g` and `s`.
-/

public section

open TensorProduct

namespace IsLocalizedModule

variable {R M N M' N' : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
  [AddCommGroup N'] [Module R M] [Module R N] [Module R M'] [Module R N']
  [Module.Finite R M] [Module.FinitePresentation R N]

/-- **Inverse up to a denominator.** If the localization at `S` of a linear map `f` from a finite
module to a finitely presented module is bijective, then there are `s ∈ S` and a linear map `g` in
the other direction such that both composites of `f` and `g` are multiplication by `s`. -/
theorem exists_comp_eq_smul_id_of_map_bijective (S : Submonoid R) (i : M →ₗ[R] M')
    (j : N →ₗ[R] N') [IsLocalizedModule S i] [IsLocalizedModule S j] {f : M →ₗ[R] N}
    (hf : Function.Bijective (map S i j f)) :
    ∃ s ∈ S, ∃ g : N →ₗ[R] M, f ∘ₗ g = s • .id ∧ g ∘ₗ f = s • .id := by
  -- The inverse of the localized map gives `g : N → M` with `g ∘ f = s`.
  let e := LinearEquiv.ofBijective _
    ((map_bijective_iff_localizedModuleMap_bijective (S := S) (g₁ := i) (g₂ := j)).mp hf)
  obtain ⟨s, hs, g, hg⟩ := f.exists_comp_eq_lsmul_of_comp_localizedModule_map_eq_id
    (ρ := e.symm.toLinearMap) (LinearMap.ext e.symm_apply_apply)
  -- An element of `S` carries `y` into the range of `f`, so `f ∘ g` and `s` agree after localizing.
  obtain ⟨t, ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S j
    (f ∘ₗ g) (s • .id) <| by
      ext y
      obtain ⟨c, x, hx⟩ := exists_smul_mem_range_of_map_surjective S i j hf.2 y
      apply smul_injective j c
      have hgx : g (f x) = s • x := by simpa using congr($hg x)
      have key : c • f (g y) = c • s • y := calc
        c • f (g y) = f (g (c • y)) := by simp only [LinearMap.map_smul_of_tower]
        _ = f (s • x) := by rw [← hx, hgx]
        _ = c • s • y := by rw [map_smul, hx, smul_comm]
      simpa only [LinearMap.map_smul_of_tower, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply] using congr(j $key)
  refine ⟨t * s, mul_mem t.property hs, (t : R) • g, ?_, ?_⟩
  · simpa only [LinearMap.comp_smul, mul_smul, Submonoid.smul_def] using ht
  · ext x
    simpa [mul_smul] using congr((t : R) • $hg x)

/-- **Uniform torsion bound.** Let `f` be a linear map from a finite module to a finitely presented
module whose localization at `S` is bijective. Then one element of `S` kills the kernel and the
cokernel of `P ⊗ f` for all modules `P`. -/
theorem exists_smul_eq_zero_and_smul_mem_range_lTensor_of_map_bijective (S : Submonoid R)
    (i : M →ₗ[R] M') (j : N →ₗ[R] N') [IsLocalizedModule S i] [IsLocalizedModule S j]
    {f : M →ₗ[R] N} (hf : Function.Bijective (map S i j f)) :
    ∃ s ∈ S, ∀ (P : Type*) [AddCommGroup P] [Module R P],
      (∀ x : P ⊗[R] M, f.lTensor P x = 0 → s • x = 0) ∧
        ∀ y : P ⊗[R] N, s • y ∈ LinearMap.range (f.lTensor P) := by
  obtain ⟨s, hs, g, hfg, hgf⟩ := exists_comp_eq_smul_id_of_map_bijective S i j hf
  exact ⟨s, hs, fun P _ _ ↦ ⟨fun _ ↦ LinearMap.smul_eq_zero_of_lTensor_eq_zero P hgf,
    LinearMap.smul_mem_range_lTensor P hfg⟩⟩

/-- The uniform torsion bound for the powers of `π`: if `f` is bijective after inverting `π`, then
one power of `π` kills the kernel and the cokernel of `P ⊗ f` for all modules `P`. -/
theorem exists_pow_smul_eq_zero_and_smul_mem_range_lTensor_of_map_bijective (π : R)
    (i : M →ₗ[R] M') (j : N →ₗ[R] N') [IsLocalizedModule (.powers π) i]
    [IsLocalizedModule (.powers π) j] {f : M →ₗ[R] N}
    (hf : Function.Bijective (map (.powers π) i j f)) :
    ∃ a : ℕ, ∀ (P : Type*) [AddCommGroup P] [Module R P],
      (∀ x : P ⊗[R] M, f.lTensor P x = 0 → π ^ a • x = 0) ∧
        ∀ y : P ⊗[R] N, π ^ a • y ∈ LinearMap.range (f.lTensor P) := by
  obtain ⟨_, ⟨a, rfl⟩, h⟩ :=
    exists_smul_eq_zero_and_smul_mem_range_lTensor_of_map_bijective (.powers π) i j hf
  exact ⟨a, h⟩

end IsLocalizedModule
