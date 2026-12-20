/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Direct sums of injective comodules

Let `C` be a coalgebra over a field `k`. The coaction `V → V ⊗ C` embeds a `C`-comodule `V` into
the cofree comodule on `V`, and the cofree comodule is injective. So `V` is injective if and only
if this embedding has a retraction. The retractions of a family of injective comodules `Vᵢ` fit
together to a retraction for `⨁ Vᵢ`, because the tensor product commutes with direct sums. Thus
every direct sum of injective comodules is injective, also for an infinite index set. For modules
over a ring this is true only over a Noetherian ring.

## Main definitions

* `TauCeti.Comodule.directSumCofreeDesc`: the morphism `(⨁ Mᵢ) ⊗ C → ⨁ Mᵢ` of a family of
  morphisms `Mᵢ ⊗ C → Mᵢ`.

## Main results

* `TauCeti.ComoduleCat.injective_directSum`: a direct sum of injective comodules is injective.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.9 and I.3.10.
-/

public section

open CategoryTheory Limits
open scoped DirectSum TensorProduct

universe u v w

namespace TauCeti

attribute [local instance] Comodule.cofree

namespace Comodule

variable {R C ι : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [DecidableEq ι]
variable (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Comodule R C (M i)]

attribute [local instance] directSum

/-- A family of morphisms `Mᵢ ⊗ C → Mᵢ` out of the cofree comodules gives a morphism
`(⨁ Mᵢ) ⊗ C → ⨁ Mᵢ`. -/
noncomputable def directSumCofreeDesc (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) :
    Hom R C ((⨁ i, M i) ⊗[R] C) (⨁ i, M i) where
  toLinearMap := DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
    (TensorProduct.directSumLeft R R M C).toLinearMap
  map_coact := by
    let ρ := DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
      (TensorProduct.directSumLeft R R M C).toLinearMap
    have key (i : ι) (t : M i ⊗[R] C) : ρ ((DirectSum.lof R ι M i).rTensor C t) =
        DirectSum.lof R ι M i (r i t) := by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul m c =>
        simp only [ρ, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, TensorProduct.directSumLeft_tmul_lof, DirectSum.lmap_lof,
          Hom.coe_toLinearMap]
    have h (i : ι) (t : M i ⊗[R] C) :
        ρ.rTensor C (coact (R := R) (C := C) ((DirectSum.lof R ι M i).rTensor C t)) =
          coact (R := R) (C := C) (ρ ((DirectSum.lof R ι M i).rTensor C t)) := by
      have h₁ := LinearMap.congr_fun (cofreeCoact_comp_rTensor (R := R) (C := C)
        (DirectSum.lof R ι M i)) t
      have h₂ : (r i).toLinearMap.rTensor C (coact (R := R) (C := C) t) =
          coact (R := R) (C := C) (r i t) := LinearMap.congr_fun (r i).map_coact t
      rw [key, directSum_coact, directSumCoact_lof, ← h₂]
      simp only [cofree_coact]
      rw [← cofreeCoact_def]
      refine (congrArg (ρ.rTensor C) h₁).trans ?_
      rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
      have hρ : ρ ∘ₗ (DirectSum.lof R ι M i).rTensor C =
          DirectSum.lof R ι M i ∘ₗ (r i).toLinearMap := LinearMap.ext (key i)
      rw [hρ, cofreeCoact_def]
    refine TensorProduct.ext' fun x c ↦ ?_
    induction x using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | of i m => exact h i (m ⊗ₜ c)

/-- The underlying linear map of the cofree direct-sum descendent. -/
@[simp]
theorem directSumCofreeDesc_toLinearMap (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) :
    (directSumCofreeDesc M r).toLinearMap = DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
      (TensorProduct.directSumLeft R R M C).toLinearMap := (rfl)

/-- The cofree direct-sum morphism on a pure tensor in one summand. -/
@[simp]
theorem directSumCofreeDesc_lof_tmul (r : ∀ i, Hom R C (M i ⊗[R] C) (M i))
    (i : ι) (m : M i) (c : C) :
    directSumCofreeDesc M r (DirectSum.lof R ι M i m ⊗ₜ[R] c) =
      DirectSum.lof R ι M i (r i (m ⊗ₜ[R] c)) := by
  rw [← Hom.coe_toLinearMap, directSumCofreeDesc_toLinearMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.directSumLeft_tmul_lof, DirectSum.lmap_lof,
          Hom.coe_toLinearMap]

/-- The morphism `directSumCofreeDesc` on the summand `Mᵢ ⊗ C`. -/
theorem directSumCofreeDesc_rTensor_lof (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) (i : ι)
    (t : M i ⊗[R] C) : directSumCofreeDesc M r ((DirectSum.lof R ι M i).rTensor C t) =
      DirectSum.lof R ι M i (r i t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m c => simpa only [LinearMap.rTensor_tmul] using directSumCofreeDesc_lof_tmul M r i m c

end Comodule

namespace ComoduleCat

attribute [local instance] Comodule.directSum

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- **A direct sum of injective comodules over a field is injective.** No finiteness condition on
the index set is necessary. -/
theorem injective_directSum {ι : Type w} [DecidableEq ι] (V : ι → ComoduleCat.{u, v, max v w} k C)
    [∀ i, Injective (V i)] : Injective (of k C (⨁ i, V i)) := by
  choose r hr using fun i ↦ (injective_iff_exists_retraction.{u, v, w} (V i)).mp inferInstance
  refine (injective_iff_exists_retraction.{u, v, w} (of k C (⨁ i, V i))).mpr
    ⟨Comodule.directSumCofreeDesc (R := k) (C := C) (fun i ↦ V i) r, fun x ↦ ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i m =>
    rw [← DirectSum.lof_eq_of k, Comodule.directSum_coact, Comodule.directSumCoact_lof,
      Comodule.directSumCofreeDesc_rTensor_lof, hr]

end ComoduleCat

end TauCeti
