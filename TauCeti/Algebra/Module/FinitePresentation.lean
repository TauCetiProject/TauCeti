/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Constructions preserving finitely presented modules

Over any ring `R`, factoring a linear map `f : M →ₗ[R] N` from a finitely generated module `M`
through `LinearMap.range f` shows that `LinearMap.ker f` is finitely generated whenever
`LinearMap.range f` is finitely presented (`Module.FinitePresentation.fg_ker_of_range`). Likewise,
`LinearMap.ker l` is finitely generated as soon as `l ∘ f` is surjective with finitely generated
kernel for some `f : P →ₗ[R] M` (`Submodule.fg_ker_of_fg_ker_comp`). Presenting `M ⧸ N` by
`Submodule.mkQ` shows that the quotient of a finitely presented module by a finitely generated
submodule is finitely presented (`Module.FinitePresentation.quotient`).
Finite presentation is stable under extensions (`Module.FinitePresentation.of_exact`) and, over a
commutative ring, under tensor products (`Module.FinitePresentation.tensorProduct`): tensoring a
presentation of `N` with `M` presents `M ⊗ N`, by right exactness of the tensor product.

If an `S`-module `P` is finitely presented as an `R`-module along a ring extension where `S` is
finite as a left `R`-module, then `P` is also finitely presented over `S`: `P` is finite over `S`,
and the kernel of any `S`-linear surjection `(Fin n → S) →ₗ[S] P` is finitely generated over `R`
and hence over `S`. Combining this ascent with `Module.FinitePresentation.trans` shows that over a
commutative `R`-algebra `S` that is finitely presented as an `R`-module, an `S`-module is finitely
presented over `S` if and only if it is finitely presented over `R`.

## Main results

* `Module.FinitePresentation.fg_ker_of_range`: if `M` is finitely generated and `LinearMap.range f`
  is finitely presented, then `LinearMap.ker f` is finitely generated.
* `Submodule.fg_ker_of_fg_ker_comp`: if `M` is finitely generated and `l ∘ f` is surjective with
  finitely generated kernel, then `LinearMap.ker l` is finitely generated.
* `Module.FinitePresentation.quotient`: the quotient `M ⧸ N` of a finitely presented module by a
  finitely generated submodule `N` is finitely presented.
* `Module.FinitePresentation.of_exact`: if `0 → M → N → P → 0` is exact with `M` and `P` finitely
  presented, then `N` is finitely presented.
* `Module.FinitePresentation.tensorProduct`: the tensor product of two finitely presented modules
  over a commutative ring is finitely presented.
* `Module.FinitePresentation.restrictScalars_of_ringEquiv`: restricting scalars along a ring
  equivalence preserves finite presentation.
* `Module.FinitePresentation.of_restrictScalars_finitePresentation`: if `S` is finite as a left
  `R`-module and `P` is finitely presented over `R`, then `P` is finitely presented over `S`.
* `Module.finitePresentation_iff_of_finitePresentation`: over a commutative `R`-algebra `S` that is
  finitely presented as an `R`-module, an `S`-module `P` is finitely presented over `S` if and only
  if it is finitely presented over `R`.

## References

* [The Stacks Project, Lemma 10.6.4, Tag 0519](https://stacks.math.columbia.edu/tag/0519).
-/

public section

open scoped TensorProduct

/-- If the range of a linear map from a finitely generated module is finitely presented, then its
kernel is finitely generated. -/
theorem Module.FinitePresentation.fg_ker_of_range {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]
    (f : M →ₗ[R] N) [Module.FinitePresentation R (LinearMap.range f)] :
    (LinearMap.ker f).FG := by
  rw [← LinearMap.ker_rangeRestrict f]
  exact Module.FinitePresentation.fg_ker f.rangeRestrict f.surjective_rangeRestrict

/-- **Finitely generated kernels through a factorization.** Let `M` be finitely generated and
`l : M →ₗ[R] N`. If `l ∘ f` is surjective with finitely generated kernel for some
`f : P →ₗ[R] M`, then `LinearMap.ker l` is finitely generated: `M` is the sum of
`LinearMap.range f` and `LinearMap.ker l`, and their intersection is the image of
`LinearMap.ker (l ∘ f)`. This is the argument of `Module.FinitePresentation.fg_ker`, with any
module in place of the free module there. -/
theorem Submodule.fg_ker_of_fg_ker_comp {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommMonoid P] [Module R P] [Module.Finite R M]
    (l : M →ₗ[R] N) (f : P →ₗ[R] M) (hsurj : Function.Surjective (l ∘ₗ f))
    (hker : (LinearMap.ker (l ∘ₗ f)).FG) : (LinearMap.ker l).FG := by
  have htop : (LinearMap.ker l).map (LinearMap.range f).mkQ = ⊤ := by
    rw [← top_le_iff]
    rintro x -
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨y, hy⟩ := hsurj (l x)
    rw [LinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub] at hy
    exact ⟨_, hy, by simp⟩
  apply Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.range f).mkQ
  · rw [htop]
    exact Module.Finite.fg_top
  · rw [Submodule.ker_mkQ, inf_comm, ← Submodule.map_comap_eq, ← LinearMap.ker_comp]
    exact hker.map f

/-- The quotient of a finitely presented module by a finitely generated submodule is finitely
presented. -/
theorem Module.FinitePresentation.quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] {N : Submodule R M} (hN : N.FG) :
    Module.FinitePresentation R (M ⧸ N) :=
  Module.finitePresentation_of_surjective N.mkQ N.mkQ_surjective (by rwa [Submodule.ker_mkQ])

/-- **Extensions of finitely presented modules are finitely presented.** If `0 → M → N → P → 0` is
exact with `M` and `P` finitely presented, then `N` is finitely presented. -/
@[stacks 0519 "(2)"]
theorem Module.FinitePresentation.of_exact {R M N P : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [Module.FinitePresentation R M] [Module.FinitePresentation R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : Module.FinitePresentation R N := by
  have : Module.FinitePresentation R (LinearMap.ker g) :=
    .of_equiv ((LinearEquiv.ofInjective f hf).trans
      (LinearEquiv.ofEq _ _ hfg.linearMap_ker_eq.symm))
  exact Module.finitePresentation_of_ker g hg

/-- The tensor product of two finitely presented modules over a commutative ring is finitely
presented. -/
instance Module.FinitePresentation.tensorProduct {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Module.FinitePresentation R M]
    [Module.FinitePresentation R N] : Module.FinitePresentation R (M ⊗[R] N) := by
  -- Tensor a presentation `0 → K → R^n → N → 0` of `N`, with `K` finitely generated, with `M`.
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R N
  have : Module.Finite R K := .of_fg hK
  have : Module.FinitePresentation R (M ⊗[R] (Fin n → R)) :=
    .of_equiv (TensorProduct.piScalarRight R R M (Fin n)).symm
  let π : (Fin n → R) →ₗ[R] N := e.symm.toLinearMap ∘ₗ K.mkQ
  have hπ : Function.Surjective π := e.symm.surjective.comp K.mkQ_surjective
  have hKπ : Function.Exact K.subtype π :=
    LinearEquiv.postcomp_exact_iff_exact.mpr (LinearMap.exact_subtype_mkQ K)
  refine Module.finitePresentation_of_surjective (π.lTensor M) (π.lTensor_surjective M hπ) ?_
  rw [(lTensor_exact M hKπ hπ).linearMap_ker_eq]
  exact Submodule.fg_range _

/-- Restricting scalars along a ring equivalence preserves finite presentation. -/
theorem Module.FinitePresentation.restrictScalars_of_ringEquiv
    {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module S M]
    (e : R ≃+* S) [Module.FinitePresentation S M] :
    letI := Module.compHom M e.toRingHom
    Module.FinitePresentation R M := by
  let := Module.compHom M e.toRingHom
  let := Module.compHom S e.toRingHom
  have : IsScalarTower R S M := SMul.comp.isScalarTower (e : R → S)
  have : IsScalarTower R S S := SMul.comp.isScalarTower (e : R → S)
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' S M
  let E (k : ℕ) : (Fin k → R) ≃ₗ[R] (Fin k → S) :=
    LinearEquiv.piCongrRight fun _ ↦ Module.compHom.toLinearEquiv e
  let f' := (f.restrictScalars R).comp (E n).toLinearMap
  let g' := (E n).symm.toLinearMap.comp ((g.restrictScalars R).comp (E m).toLinearMap)
  have hexact : Function.Exact g' f' := by
    intro x
    simp only [f', g', LinearMap.coe_comp, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, Function.comp_apply]
    rw [hfg (E n x), Set.range_comp, (E m).surjective.range_comp,
      (E n).image_symm_eq_preimage, Set.mem_preimage]
  exact Module.finitePresentation_of_free_of_surjective f' (hf.comp (E n).surjective)
    ((LinearMap.exact_iff.mp hexact).symm ▸ Submodule.fg_range g')

/-- If `S` is finite as a left `R`-module and `P` is finitely presented as an `R`-module, then `P`
is finitely presented as an `S`-module (Stacks, Lemma 10.6.4, Tag 0519). -/
@[stacks 0519]
theorem Module.FinitePresentation.of_restrictScalars_finitePresentation
    (R S P : Type*) [Ring R] [Ring S] [AddCommGroup P] [Module R S] [IsScalarTower R S S]
    [Module R P] [Module S P] [IsScalarTower R S P]
    [Module.Finite R S] [Module.FinitePresentation R P] :
    Module.FinitePresentation S P := by
  have : Module.Finite S P := .of_restrictScalars_finite R S P
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S P
  refine Module.finitePresentation_of_surjective f hf ?_
  exact Submodule.FG.of_restrictScalars R
    (Module.FinitePresentation.fg_ker (f.restrictScalars R) hf)

/-- Over an `R`-algebra `S` that is finitely presented as an `R`-module, an `S`-module `P` is
finitely presented over `S` if and only if it is finitely presented over `R`
(Stacks, Lemma 10.6.4, Tag 0519). -/
@[stacks 0519]
theorem Module.finitePresentation_iff_of_finitePresentation
    {R S P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    [Module.FinitePresentation R S] :
    Module.FinitePresentation S P ↔ Module.FinitePresentation R P :=
  ⟨fun _ ↦ .trans R P S, fun _ ↦ .of_restrictScalars_finitePresentation R S P⟩
