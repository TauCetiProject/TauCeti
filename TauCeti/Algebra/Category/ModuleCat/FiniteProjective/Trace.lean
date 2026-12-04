/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Rigid
public import TauCeti.CategoryTheory.Linear.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.LinearAlgebra.Trace.Projective

/-!
# The categorical trace of a finite projective module

In a symmetric monoidal category, an endomorphism `f` of an object `M` with a right dual `Y` has
a categorical trace: the scalar endomorphism of the unit obtained by closing `f` into a loop,
`η_ M Y ≫ f ▷ Y ≫ β_{M,Y} ≫ ε_ M Y`. This file identifies it, for modules over a commutative
ring `R`, with the trace `LinearMap.projectiveTrace R M f` of an endomorphism of a finite
projective module, the contraction of `(dualTensorHomEquiv R M M).symm f`, where the endomorphism
`r ↦ r • c` of the unit `R` is identified with the scalar `c` by evaluation at `1`.

The comparison holds for every right dual `Y` of `M` in `ModuleCat R`, not only the algebraic dual:
writing the coevaluation as `1 ↦ ∑ mᵢ ⊗ yᵢ`, the zigzag identity says that the functionals
`m ↦ ε(yᵢ ⊗ m)` and the vectors `mᵢ` form a finite dual basis of `M`
(`ModuleCat.dualTensorHom_comm_lTensor_coevaluation`), and both traces of `f` are
`∑ ε(yᵢ ⊗ f mᵢ)`.

Applied to the rigid symmetric category of finite projective modules with its canonical
spherical structure, this computes the categorical trace `TauCeti.trace` and the quantum
dimension `TauCeti.quantumDim` in terms of `LinearMap.projectiveTrace`. The quantum dimension of
`M` is `tr_M(id)`, whose image in each localisation `R_𝔭` is the rank of `M` at `𝔭`
(`LinearMap.algebraMap_projectiveTrace_id`); it is not constant when `Spec R` is disconnected.

## Main statements

* `LinearMap.projectiveTrace_eq_categoricalTrace`: for an exact pairing `(M, Y)` in
  `ModuleCat R` with `M` finite projective, the categorical trace of `f`, evaluated at `1`, is
  `LinearMap.projectiveTrace R M f`.
* `TauCeti.FiniteProjectiveModules.trace_eq_smul`: in the category of finite projective modules
  with its canonical spherical structure, `trace f` is multiplication by the projective trace of
  `f`.
* `TauCeti.FiniteProjectiveModules.quantumDim_eq_smul`: the quantum dimension of a finite
  projective module is multiplication by the projective trace of its identity.

## References

* The Stacks Project, Exercise 111.22.6 (Tag 02DU), for the trace of an endomorphism of a finite
  locally free module.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7, for
  categorical traces in rigid monoidal categories.
-/

public section

open CategoryTheory MonoidalCategory Module

universe u

namespace LinearMap

variable {R : Type u} [CommRing R]

/-- The categorical trace of an endomorphism `f` of a finite projective module `M` in the
symmetric monoidal category `ModuleCat R`, computed with any right dual `Y` of `M` and evaluated
at `1`, is the projective trace of `f`. -/
theorem projectiveTrace_eq_categoricalTrace {M Y : ModuleCat.{u} R} [ExactPairing M Y]
    [Module.Finite R M] [Module.Projective R M] (f : M ⟶ M) :
    (η_ M Y ≫ f ▷ Y ≫ (β_ M Y).hom ≫ ε_ M Y).hom 1 = projectiveTrace R M f.hom := by
  -- `θ y` is the functional `m ↦ ε(y ⊗ m)`; with it the coevaluation is a finite dual basis.
  let θ : Y →ₗ[R] Dual R M := (TensorProduct.mk R Y M).compr₂ (ε_ M Y).hom
  have key (c : (M ⊗ Y : ModuleCat.{u} R)) :
      (ε_ M Y).hom ((β_ M Y).hom.hom ((f ▷ Y).hom c)) = projectiveTrace R M
        (f.hom ∘ₗ dualTensorHom R M M (TensorProduct.comm R M (Dual R M) (θ.lTensor M c))) := by
    induction c using TensorProduct.inductionOn with
    | tmul m y =>
      have : f.hom ∘ₗ dualTensorHom R M M (θ y ⊗ₜ m) = dualTensorHom R M M (θ y ⊗ₜ f.hom m) := by
        ext; simp
      simp [this, θ]
    | add c c' hc hc' => simp_all [comp_add]
  rw [← comp_id f.hom, ← ModuleCat.dualTensorHom_comm_lTensor_coevaluation M (Y := Y)]
  exact key _

end LinearMap

namespace TauCeti.FiniteProjectiveModules

variable {R : Type u} [CommRing R]

/-- Evaluating the categorical trace of an endomorphism `f` of a finite projective module at
`1 : R` gives its projective trace. Here the category of finite projective modules over `R`
carries its canonical spherical structure as a symmetric rigid category. -/
theorem trace_hom_hom_one {M : (finiteProjectiveModules R).FullSubcategory} (f : M ⟶ M) :
    (trace f).hom.hom 1 = LinearMap.projectiveTrace R M.obj f.hom.hom := by
  have hβ : (β_ M Mᘁ).hom.hom = (β_ M.obj Mᘁ.obj).hom := by
    simpa using Functor.map_braiding (finiteProjectiveModules R).ι M Mᘁ
  rw [trace_eq_braiding]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.whiskerRight_def,
    ObjectProperty.homMk_hom, evaluation_hom, coevaluation_hom, hβ]
  -- This is the comparison for the algebraic dual in `ModuleCat R`: the object `Mᘁ.obj` is
  -- `ModuleCat.of R (Module.Dual R M.obj)` by definition (`rightDual_eq`, `dual_obj`).
  exact LinearMap.projectiveTrace_eq_categoricalTrace f.hom

/-- In the category of finite projective modules over `R`, with its canonical spherical structure
as a symmetric rigid category, the categorical trace of `f` is multiplication by the projective
trace of `f` on the unit `R`. -/
@[simp]
theorem trace_eq_smul {M : (finiteProjectiveModules R).FullSubcategory} (f : M ⟶ M) :
    trace f = LinearMap.projectiveTrace R M.obj f.hom.hom •
      𝟙 (𝟙_ (finiteProjectiveModules R).FullSubcategory) := by
  ext : 2
  refine LinearMap.ext_ring ?_
  rw [trace_hom_hom_one]
  simp [ObjectProperty.smul_hom]

/-- The quantum dimension of a finite projective module is multiplication by the projective trace
of its identity, whose image at each prime `𝔭` is the rank of `M` at `𝔭`. -/
@[simp]
theorem quantumDim_eq_smul (M : (finiteProjectiveModules R).FullSubcategory) :
    quantumDim M = LinearMap.projectiveTrace R M.obj LinearMap.id •
      𝟙 (𝟙_ (finiteProjectiveModules R).FullSubcategory) := by
  rw [← trace_id, trace_eq_smul, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id]

end TauCeti.FiniteProjectiveModules
