/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation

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
* `LinearMap.smul_eq_zero_of_lTensor_eq_zero` and `LinearMap.smul_mem_range_lTensor`: if `g ∘ f`,
  respectively `f ∘ g`, is multiplication by `s`, then `s` kills the kernel, respectively the
  cokernel, of `P ⊗ f`.
* `IsLocalizedModule.exists_pow_smul_lTensor_of_map_bijective`: under the hypotheses of the first
  result with `S` the powers of `π`, one power of `π` kills the kernel and the cokernel of `P ⊗ f`
  for all `P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VI.7.
-/

public section

open TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N] {f : M →ₗ[R] N} {g : N →ₗ[R] M} {s : R}
  (P : Type*) [AddCommMonoid P] [Module R P]

/-- If `g ∘ f` is multiplication by `s`, then `s` kills the kernel of `P ⊗ f`. -/
theorem smul_eq_zero_of_lTensor_eq_zero (h : g ∘ₗ f = s • .id) {x : P ⊗[R] M}
    (hx : f.lTensor P x = 0) : s • x = 0 := by
  have := congr($(congrArg (lTensor P) h) x)
  simpa [lTensor_comp, hx] using this.symm

/-- If `f ∘ g` is multiplication by `s`, then `s` kills the cokernel of `P ⊗ f`. -/
theorem smul_mem_range_lTensor (h : f ∘ₗ g = s • .id) (y : P ⊗[R] N) :
    s • y ∈ range (f.lTensor P) := by
  have := congr($(congrArg (lTensor P) h) y)
  exact ⟨g.lTensor P y, by simpa [lTensor_comp] using this⟩

end LinearMap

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
  let e := LinearEquiv.ofBijective _ hf
  have he (x : M) : e.symm (j (f x)) = i x := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, map_apply]
  have he' (y : N') : map S i j f (e.symm y) = y := e.apply_symm_apply y
  -- Lift the inverse of the localized map to `N → M`, up to a first denominator `s`.
  obtain ⟨g, s, hg⟩ :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule S i (e.symm.toLinearMap ∘ₗ j)
  have hg' (y : N) : i (g y) = s • e.symm (j y) := by simpa using congr($hg y)
  -- Both composites are multiplication by `s` after localization, hence up to denominators.
  obtain ⟨t, ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S j
    (f ∘ₗ g) ((s : R) • .id) <| by
      ext y
      have := map_apply S i j f (g y)
      rw [hg', LinearMap.map_smul_of_tower, he'] at this
      simpa [Submonoid.smul_def] using this.symm
  obtain ⟨u, hu⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S i
    (g ∘ₗ f) ((s : R) • .id) <| by
      ext x
      simp [hg', he, Submonoid.smul_def]
  refine ⟨u * t * s, mul_mem (mul_mem u.property t.property) s.property, ((u : R) * t) • g, ?_, ?_⟩
  · rw [LinearMap.comp_smul, mul_smul, mul_smul, mul_smul]
    exact congr((u : R) • $ht)
  · rw [LinearMap.smul_comp, mul_comm (u : R), mul_smul, mul_smul, mul_smul]
    exact congr((t : R) • $hu)

/-- **Uniform torsion bound.** Let `f` be a linear map from a finite module to a finitely presented
module that is bijective after inverting `π`. Then one power of `π` kills the kernel and the
cokernel of `P ⊗ f` for all modules `P`. -/
theorem exists_pow_smul_lTensor_of_map_bijective (π : R) (i : M →ₗ[R] M') (j : N →ₗ[R] N')
    [IsLocalizedModule (.powers π) i] [IsLocalizedModule (.powers π) j] {f : M →ₗ[R] N}
    (hf : Function.Bijective (map (.powers π) i j f)) :
    ∃ a : ℕ, ∀ (P : Type*) [AddCommGroup P] [Module R P],
      (∀ x : P ⊗[R] M, f.lTensor P x = 0 → π ^ a • x = 0) ∧
        ∀ y : P ⊗[R] N, π ^ a • y ∈ LinearMap.range (f.lTensor P) := by
  obtain ⟨_, ⟨a, rfl⟩, g, hfg, hgf⟩ := exists_comp_eq_smul_id_of_map_bijective (.powers π) i j hf
  exact ⟨a, fun P _ _ ↦ ⟨fun _ ↦ LinearMap.smul_eq_zero_of_lTensor_eq_zero P hgf,
    LinearMap.smul_mem_range_lTensor P hfg⟩⟩

end IsLocalizedModule
