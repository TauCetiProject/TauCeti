/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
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

* `TauCeti.ComoduleCat.injective_cofree`: the cofree comodule on a vector space is injective.
* `TauCeti.ComoduleCat.injective_iff_exists_retraction`: a comodule is injective if and only if
  its coaction has a retraction.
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

/-- The linear map `(⨁ Mᵢ) ⊗ C → ⨁ Mᵢ` given by a family of linear maps `Mᵢ ⊗ C → Mᵢ`. -/
private noncomputable def directSumCofreeDescAux (r : ∀ i, M i ⊗[R] C →ₗ[R] M i) :
    (⨁ i, M i) ⊗[R] C →ₗ[R] ⨁ i, M i :=
  TensorProduct.lift (DirectSum.toModule R ι _ fun i ↦
    TensorProduct.curry (DirectSum.lof R ι M i ∘ₗ r i))

omit [Coalgebra R C] [∀ i, Comodule R C (M i)] in
private theorem directSumCofreeDescAux_comp (r : ∀ i, M i ⊗[R] C →ₗ[R] M i) (i : ι) :
    directSumCofreeDescAux M r ∘ₗ (DirectSum.lof R ι M i).rTensor C =
      DirectSum.lof R ι M i ∘ₗ r i :=
  TensorProduct.ext' fun m c ↦ by simp [directSumCofreeDescAux]

/-- A family of morphisms `Mᵢ ⊗ C → Mᵢ` out of the cofree comodules gives a morphism
`(⨁ Mᵢ) ⊗ C → ⨁ Mᵢ`. -/
noncomputable def directSumCofreeDesc (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) :
    Hom R C ((⨁ i, M i) ⊗[R] C) (⨁ i, M i) where
  toLinearMap := directSumCofreeDescAux M fun i ↦ (r i).toLinearMap
  map_coact := by
    set ρ := directSumCofreeDescAux M fun i ↦ (r i).toLinearMap with hρ
    have key (i : ι) (t : M i ⊗[R] C) : ρ ((DirectSum.lof R ι M i).rTensor C t) =
        DirectSum.lof R ι M i (r i t) :=
      LinearMap.congr_fun (directSumCofreeDescAux_comp M (fun i ↦ (r i).toLinearMap) i) t
    have h (i : ι) (t : M i ⊗[R] C) :
        ρ.rTensor C (coact (R := R) (C := C) ((DirectSum.lof R ι M i).rTensor C t)) =
          coact (R := R) (C := C) (ρ ((DirectSum.lof R ι M i).rTensor C t)) := by
      have h₁ := LinearMap.congr_fun (cofreeCoact_comp_rTensor (R := R) (C := C)
        (DirectSum.lof R ι M i)) t
      have h₂ : (r i).toLinearMap.rTensor C (coact (R := R) (C := C) t) =
          coact (R := R) (C := C) (r i t) := LinearMap.congr_fun (r i).map_coact t
      rw [key, directSum_coact, directSumCoact_lof, ← h₂]
      refine (congrArg (ρ.rTensor C) h₁).trans ?_
      rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, hρ,
        directSumCofreeDescAux_comp]
      rfl
    refine TensorProduct.ext' fun x c ↦ ?_
    induction x using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | of i m => exact h i (m ⊗ₜ c)

/-- The morphism `directSumCofreeDesc` on the summand `Mᵢ ⊗ C`. -/
@[simp]
theorem directSumCofreeDesc_rTensor_lof (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) (i : ι)
    (t : M i ⊗[R] C) : directSumCofreeDesc M r ((DirectSum.lof R ι M i).rTensor C t) =
      DirectSum.lof R ι M i (r i t) :=
  LinearMap.congr_fun (directSumCofreeDescAux_comp M (fun i ↦ (r i).toLinearMap) i) t

end Comodule

namespace ComoduleCat

attribute [local instance] Comodule.directSum

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The cofree comodule on a vector space is injective. -/
theorem injective_cofree (V : ModuleCat.{max v w} k) : Injective (cofree k C V) := by
  have : Module.Injective k V := Module.injective_of_isSemisimpleRing k V
  have : Injective V := Module.injective_object_of_injective_module k V
  exact Injective.injective_of_adjoint (cofreeAdjunction.{u, v, w} k C) V

/-- **A comodule over a field is injective if and only if its coaction has a retraction.** Here the
coaction `V → V ⊗ C` is a morphism of comodules into the cofree comodule on `V`. -/
theorem injective_iff_exists_retraction (V : ComoduleCat.{u, v, max v w} k C) :
    Injective V ↔ ∃ r : Comodule.Hom k C (V ⊗[k] C) V,
      ∀ x : V, r (Comodule.coact (R := k) (C := C) x) = x := by
  let η : V ⟶ cofree k C (ModuleCat.of k V) :=
    ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) V)
  refine ⟨fun _ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have : Mono η := (forget₂ _ (ModuleCat.{max v w} k)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).2
        (by exact Comodule.coact_injective (R := k) (C := C) (M := V)))
    exact ⟨Injective.factorThru (𝟙 V) η, fun x ↦
      congrArg (fun g : V ⟶ V ↦ g x) (Injective.comp_factorThru (𝟙 V) η)⟩
  · have hV : Injective (cofree k C (ModuleCat.of k V)) :=
      injective_cofree.{u, v, w} (ModuleCat.of k V)
    exact Retract.injective (i := hV)
      { i := η
        r := ofHom (R := k) (C := C) r
        retract := Comodule.Hom.ext hr }

/-- **A direct sum of injective comodules over a field is injective.** No finiteness condition on
the index set is necessary. -/
theorem injective_directSum {ι : Type w} [DecidableEq ι] (V : ι → ComoduleCat.{u, v, max v w} k C)
    [∀ i, Injective (V i)] : Injective (of k C (⨁ i, V i)) := by
  choose r hr using fun i ↦ (injective_iff_exists_retraction.{u, v, w} (V i)).mp inferInstance
  refine (injective_iff_exists_retraction.{u, v, w} _).mpr
    ⟨Comodule.directSumCofreeDesc (fun i ↦ V i) r, fun x ↦ ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of i m =>
    refine (congrArg (Comodule.directSumCofreeDesc (fun i ↦ V i) r)
      ((LinearMap.congr_fun (Comodule.directSum_coact (R := k) (C := C) (fun i ↦ V i)) _).trans
        (Comodule.directSumCoact_lof (R := k) (C := C) (fun i ↦ V i) i m))).trans ?_
    rw [Comodule.directSumCofreeDesc_rTensor_lof, hr]
    rfl

end ComoduleCat

end TauCeti
