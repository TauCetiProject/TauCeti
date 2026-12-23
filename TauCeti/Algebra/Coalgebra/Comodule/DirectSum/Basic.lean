/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Coalgebra.Comodule.Hom

/-!
# Direct sums of comodules

Let `(Mᵢ)` be a family of right comodules over a coalgebra `C`, indexed by an arbitrary type.
The direct sum `⨁ᵢ Mᵢ` is a comodule, with the coaction which on the summand `Mᵢ` is the coaction
of `Mᵢ` followed by the inclusion of `Mᵢ ⊗ C` in `(⨁ᵢ Mᵢ) ⊗ C`. The inclusions of the summands
are comodule morphisms, and a family of comodule morphisms `Mᵢ → N` assembles to a comodule
morphism `⨁ᵢ Mᵢ → N`: the direct sum is the coproduct of the family of comodules. For the
coordinate coalgebra of an affine monoid, this is the direct sum of a family of representations.

For a finite family the direct sum is also the product `TauCeti.Comodule.pi`.

## Main declarations

* `TauCeti.Comodule.directSumCoact`: the coaction of the direct sum.
* `TauCeti.Comodule.directSum`: the direct sum comodule structure on `⨁ᵢ Mᵢ`.
* `TauCeti.Comodule.directSumLof`: the inclusion of a summand, as a comodule morphism.
* `TauCeti.Comodule.directSumDesc`: the comodule morphism out of the direct sum induced by a
  family of comodule morphisms.
* `TauCeti.Comodule.directSum_hom_ext`: a comodule morphism out of the direct sum is determined
  by its values on the summands.
* `TauCeti.Comodule.directSumComponent`: the projection onto a summand, as a comodule morphism.
* `TauCeti.Comodule.sum_directSumLof_directSumComponent`: an element of the direct sum is the sum
  of its components.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti.Comodule

universe u v

noncomputable section

variable {R : Type u} [CommSemiring R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {ι : Type*} [DecidableEq ι]
variable (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
variable [∀ i, Comodule R C (M i)]

/-- The coaction on a direct sum of comodules: on the summand `Mᵢ` it is the coaction of `Mᵢ`
followed by the inclusion of `Mᵢ ⊗ C` in `(⨁ᵢ Mᵢ) ⊗ C`. -/
def directSumCoact : (⨁ i, M i) →ₗ[R] (⨁ i, M i) ⊗[R] C :=
  DirectSum.toModule R ι _ fun i ↦
    (DirectSum.lof R ι M i).rTensor C ∘ₗ coact (R := R) (C := C) (M := M i)

/-- The direct sum coaction on the summand `Mᵢ` is the coaction of `Mᵢ`. -/
@[simp]
theorem directSumCoact_lof (i : ι) (m : M i) :
    directSumCoact (R := R) (C := C) M (DirectSum.lof R ι M i m) =
      (DirectSum.lof R ι M i).rTensor C (coact (R := R) (C := C) m) := by
  rw [directSumCoact, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- The direct sum coaction restricted to the summand `Mᵢ` is the coaction of `Mᵢ`. -/
theorem directSumCoact_comp_lof (i : ι) :
    directSumCoact (R := R) (C := C) M ∘ₗ DirectSum.lof R ι M i =
      (DirectSum.lof R ι M i).rTensor C ∘ₗ coact (R := R) (C := C) (M := M i) :=
  LinearMap.ext fun m ↦ directSumCoact_lof M i m

/-- The direct sum coaction is coassociative. -/
theorem directSumCoact_coassoc :
    TensorProduct.assoc R (⨁ i, M i) C C ∘ₗ (directSumCoact (R := R) (C := C) M).rTensor C ∘ₗ
        directSumCoact (R := R) (C := C) M =
      Coalgebra.comul.lTensor (⨁ i, M i) ∘ₗ directSumCoact (R := R) (C := C) M := by
  ext i m
  -- The associator and the comultiplication commute with the inclusion of the summand.
  have h₁ (t : (M i ⊗[R] C) ⊗[R] C) :
      TensorProduct.assoc R (⨁ i, M i) C C (((DirectSum.lof R ι M i).rTensor C).rTensor C t) =
        (DirectSum.lof R ι M i).rTensor (C ⊗[R] C) (TensorProduct.assoc R (M i) C C t) := by
    rw [LinearMap.rTensor_tensor, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h₂ (t : M i ⊗[R] C) :
      Coalgebra.comul.lTensor (⨁ i, M i) ((DirectSum.lof R ι M i).rTensor C t) =
        (DirectSum.lof R ι M i).rTensor (C ⊗[R] C) (Coalgebra.comul.lTensor (M i) t) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, directSumCoact_lof]
  rw [← LinearMap.comp_apply (LinearMap.rTensor C _) (LinearMap.rTensor C _),
    ← LinearMap.rTensor_comp, directSumCoact_comp_lof, LinearMap.rTensor_comp,
    LinearMap.comp_apply, h₁, h₂, coassoc_apply]

/-- The counit law of the direct sum coaction. -/
theorem lTensor_counit_comp_directSumCoact :
    Coalgebra.counit.lTensor (⨁ i, M i) ∘ₗ directSumCoact (R := R) (C := C) M =
      (TensorProduct.mk R (⨁ i, M i) R).flip 1 := by
  ext i m
  simp only [LinearMap.comp_apply, directSumCoact_lof, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, lTensor_counit_coact, LinearMap.rTensor_tmul]

/-- The direct sum of a family of comodules, with the coaction `directSumCoact`.

Like `Comodule.pi`, this is deliberately not a global instance: the summands may carry several
comodule structures. -/
@[instance_reducible]
def directSum : Comodule R C (⨁ i, M i) where
  coact := directSumCoact M
  coassoc := directSumCoact_coassoc M
  lTensor_counit_comp_coact := lTensor_counit_comp_directSumCoact M

/-- The coaction of the direct sum comodule is `directSumCoact`. -/
@[simp]
theorem directSum_coact :
    letI := directSum (R := R) (C := C) M
    coact (R := R) (C := C) (M := ⨁ i, M i) = directSumCoact M :=
  (rfl)

/-- The inclusion of the summand `Mᵢ` in the direct sum comodule, as a comodule morphism. -/
def directSumLof (i : ι) :
    letI := directSum (R := R) (C := C) M
    Hom R C (M i) (⨁ j, M j) :=
  letI := directSum (R := R) (C := C) M
  { toLinearMap := DirectSum.lof R ι M i
    map_coact := (directSumCoact_comp_lof M i).symm }

/-- The underlying linear map of `directSumLof` is `DirectSum.lof`. -/
@[simp]
theorem directSumLof_toLinearMap (i : ι) :
    letI := directSum (R := R) (C := C) M
    (directSumLof (R := R) (C := C) M i).toLinearMap = DirectSum.lof R ι M i :=
  (rfl)

/-- Evaluating `directSumLof` is `DirectSum.lof`. -/
@[simp]
theorem directSumLof_apply (i : ι) (m : M i) :
    letI := directSum (R := R) (C := C) M
    directSumLof (R := R) (C := C) M i m = DirectSum.lof R ι M i m :=
  (rfl)

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- The comodule morphism out of a direct sum of comodules induced by a family of comodule
morphisms: the direct sum is the coproduct of the family. -/
def directSumDesc (f : ∀ i, Hom R C (M i) N) :
    letI := directSum (R := R) (C := C) M
    Hom R C (⨁ i, M i) N :=
  letI := directSum (R := R) (C := C) M
  { toLinearMap := DirectSum.toModule R ι N fun i ↦ (f i).toLinearMap
    map_coact := by
      ext i m
      have h (t : M i ⊗[R] C) :
          TensorProduct.map (DirectSum.toModule R ι N fun i ↦ (f i).toLinearMap) LinearMap.id
              ((DirectSum.lof R ι M i).rTensor C t) =
            TensorProduct.map (f i).toLinearMap LinearMap.id t := by
        induction t using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x c => simp
      simp only [LinearMap.comp_apply, directSum_coact, directSumCoact_lof,
        DirectSum.toModule_lof]
      rw [h]
      exact (f i).map_coact_apply m }

/-- The underlying linear map of `directSumDesc` is `DirectSum.toModule`. -/
@[simp]
theorem directSumDesc_toLinearMap (f : ∀ i, Hom R C (M i) N) :
    letI := directSum (R := R) (C := C) M
    (directSumDesc M f).toLinearMap = DirectSum.toModule R ι N fun i ↦ (f i).toLinearMap :=
  (rfl)

/-- On the summand `Mᵢ`, `directSumDesc` is the `i`-th morphism of the family. -/
@[simp]
theorem directSumDesc_lof (f : ∀ i, Hom R C (M i) N) (i : ι) (m : M i) :
    letI := directSum (R := R) (C := C) M
    directSumDesc M f (DirectSum.lof R ι M i m) = f i m :=
  DirectSum.toModule_lof R i m

/-- A comodule morphism out of a direct sum of comodules is determined by its values on the
summands. -/
theorem directSum_hom_ext {f g : letI := directSum (R := R) (C := C) M; Hom R C (⨁ i, M i) N}
    (h : ∀ (i : ι) (m : M i), f (DirectSum.lof R ι M i m) = g (DirectSum.lof R ι M i m)) :
    f = g :=
  letI := directSum (R := R) (C := C) M
  Hom.toLinearMap_injective <| DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ h i m

/-- The projection of a direct sum of comodules onto one summand. -/
def directSumComponent (i : ι) :
    letI := directSum (R := R) (C := C) M
    Hom R C (⨁ j, M j) (M i) :=
  directSumDesc M fun j ↦ if h : j = i then h ▸ Hom.id R C (M j) else 0

theorem directSumComponent_lof_self (i : ι) (m : M i) :
    letI := directSum (R := R) (C := C) M
    directSumComponent (R := R) (C := C) M i (DirectSum.lof R ι M i m) = m := by
  let := directSum (R := R) (C := C) M
  rw [directSumComponent, directSumDesc_lof, dite_eq_left rfl, Hom.id_apply]

theorem directSumComponent_lof_of_ne {i j : ι} (h : j ≠ i) (m : M j) :
    letI := directSum (R := R) (C := C) M
    directSumComponent (R := R) (C := C) M i (DirectSum.lof R ι M j m) = 0 := by
  let := directSum (R := R) (C := C) M
  rw [directSumComponent, directSumDesc_lof, dite_eq_right h, Hom.zero_apply]

@[simp]
theorem directSumComponent_toLinearMap (i : ι) :
    letI := directSum (R := R) (C := C) M
    (directSumComponent (R := R) (C := C) M i).toLinearMap = DirectSum.component R ι M i := by
  let := directSum (R := R) (C := C) M
  refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.coe_toLinearMap]
  rw [DirectSum.component.of]
  by_cases h : j = i
  · subst j
    rw [directSumComponent_lof_self, dite_eq_left rfl]
  · rw [directSumComponent_lof_of_ne M h, dite_eq_right h]

@[simp]
theorem directSumComponent_apply (i : ι) (m : ⨁ j, M j) :
    letI := directSum (R := R) (C := C) M
    directSumComponent (R := R) (C := C) M i m = m i := by
  let := directSum (R := R) (C := C) M
  rw [DirectSum.apply_eq_component R m i, ← directSumComponent_toLinearMap (C := C),
    Hom.coe_toLinearMap]

/-- An element of a direct sum of comodules is the sum of its components over each finite set of
indices that contains its support. -/
theorem sum_directSumLof_directSumComponent [∀ i (x : M i), Decidable (x ≠ 0)] {t : Finset ι}
    (m : ⨁ i, M i) (h : m.support ⊆ t) :
    letI := directSum (R := R) (C := C) M
    ∑ i ∈ t, directSumLof (R := R) (C := C) M i
      (directSumComponent (R := R) (C := C) M i m) = m := by
  let := directSum (R := R) (C := C) M
  simp only [directSumComponent_apply, directSumLof_apply, DirectSum.lof_eq_of]
  refine Eq.trans (Finset.sum_subset h ?_).symm (DirectSum.sum_support_of m)
  intro i _ hi
  rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

end

end TauCeti.Comodule
