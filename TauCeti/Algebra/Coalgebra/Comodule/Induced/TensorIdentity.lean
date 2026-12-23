/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
import TauCeti.Algebra.Bialgebra.Hom.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Shear
public import TauCeti.Algebra.Coalgebra.Comodule.Cat
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The tensor identity for induced comodules

Let `f : C → D` be a morphism from a Hopf algebra `C` to a bialgebra `D` over a commutative ring
`R`, with `C` flat over `R`. For affine group schemes it is a homomorphism `H → G`, with
`C = O(G)` and `D = O(H)`. Let `M` be a `C`-comodule and `V` a `D`-comodule. This file compares the
tensor product `M ⊗ Ind_f V` with the comodule induced from `M ⊗ V`, where `M` is corestricted
along `f`. The comparison is an isomorphism if `M` is flat over `R`. This is the tensor identity,
also called the projection formula for induction.

The proof uses the bijection `m ⊗ (v ⊗ c) ↦ ∑ (m₀ ⊗ v) ⊗ m₁ c` of `M ⊗ (V ⊗ C)` with
`(M ⊗ V) ⊗ C`, whose inverse uses the antipode of `C`. It carries the two maps that define
`Ind_f V`, tensored with `M`, to the two maps that define `Ind_f (M ⊗ V)`, up to a second bijection
of the same form. Flatness of `M` is used only to keep the equalizer exact after the tensor product.

## Main definitions

* `TauCeti.Comodule.tensorInducedHom`: the morphism of `C`-comodules
  `M ⊗ Ind_f V → Ind_f (M ⊗ V)`.
* `TauCeti.Comodule.tensorInducedEquiv`: the tensor identity as a linear equivalence.
* `TauCeti.Comodule.tensorInducedIso`: the tensor identity as an isomorphism in
  `ComoduleCat R C` when `C` is a Hopf algebra and `M` is flat.

## Main results

* `TauCeti.Comodule.coe_tensorInducedHom_tmul`: the formula for the morphism on pure tensors.
* `TauCeti.Comodule.tensorInducedHom_bijective`: the morphism is bijective if `C` is a Hopf
  algebra and both `C` and `M` are flat over `R`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.6.
-/

public section

open scoped TensorProduct
open CategoryTheory
open LinearMap (lTensor rTensor)

namespace TauCeti.Comodule

universe u v w x y z

noncomputable section

section Induced

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable (M : Type x) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable (V : Type y) [AddCommMonoid V] [Module R V] [Comodule R D V]

/-- The algebra morphism `(f ⊗ id) ∘ Δ : C → D ⊗ C`. -/
private def comulLeft : C →ₐ[R] D ⊗[R] C :=
  (Algebra.TensorProduct.map (f : C →ₐ[R] D) (AlgHom.id R C)).comp (Bialgebra.comulAlgHom R C)

omit [Module.Flat R C] in
/-- The linear map underlying the left comultiplication. -/
private theorem comulLeft_toLinearMap : (comulLeft f).toLinearMap =
    (f.toCoalgHom : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul := by
  simp only [comulLeft, AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    AlgHom.toLinearMap_id, LinearMap.rTensor_def, Bialgebra.toLinearMap_comulAlgHom,
    AlgHom.toLinearMap_eq_coe f.toAlgHom, BialgHom.toAlgHom_toLinearMap,
    BialgHom.toCoalgHom_toLinearMap, TensorProduct.AlgebraTensorModule.map_eq]

/-- The first map of the equalizer that defines the induced comodule. -/
private def coactLeft (V : Type y) [AddCommMonoid V] [Module R V] [Comodule R D V] :
    V ⊗[R] C →ₗ[R] V ⊗[R] (D ⊗[R] C) :=
  (TensorProduct.assoc R V D C).toLinearMap ∘ₗ (coact (R := R) (C := D) (M := V)).rTensor C

private theorem mem_induced_iff_coactLeft {t : V ⊗[R] C} :
    t ∈ induced f.toCoalgHom V ↔ coactLeft V t = (comulLeft f).toLinearMap.lTensor V t := by
  rw [mem_induced_iff, LinearEquiv.eq_symm_apply]
  rw [comulLeft_toLinearMap]
  -- The remaining coaction map is the definition of `coactLeft`.
  rfl

variable {M V}

omit [Module.Flat R C] [Comodule R D V] in
private theorem lTensor_comulLeft_shear (x : M ⊗[R] (V ⊗[R] C)) :
    (comulLeft f).toLinearMap.lTensor (M ⊗[R] V) (shear M V (AlgHom.id R C) x) =
      shear M V (comulLeft f) (((comulLeft f).toLinearMap.lTensor V).lTensor M x) := by
  simpa only [AlgHom.comp_id, AlgHom.toLinearMap_id, LinearMap.lTensor_id] using
    lTensor_shear (comulLeft f) (AlgHom.id R C) x

omit [Module.Flat R C] [Comodule R D V] in
private theorem sum_assoc_tensorCombine {m : M} {S : Finset (M × C)}
    (hS : coact (R := R) (C := C) m = ∑ p ∈ S, p.1 ⊗ₜ[R] p.2) (c : C) (y : V ⊗[R] D) :
    ∑ p ∈ S, TensorProduct.assoc R (M ⊗[R] V) D C
      (tensorCombine (TensorProduct.map LinearMap.id (f.toCoalgHom : C →ₗ[R] D)
        (coact (R := R) (C := C) p.1) ⊗ₜ[R] y) ⊗ₜ[R] (p.2 * c)) =
      shear M V (comulLeft f) (m ⊗ₜ[R] TensorProduct.assoc R V D C (y ⊗ₜ[R] c)) := by
  induction y with
  | add y y' h h' =>
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
      Finset.sum_add_distrib, h, h']
  | tmul v d =>
    have h := lTensor_map_comp_comul_rTensor_coact (C := C)
      ((TensorProduct.mk R M V).flip v) (LinearMap.mulRight R d ∘ₗ (f.toCoalgHom : C →ₗ[R] D))
      (LinearMap.mulRight R c) m
    rw [hS] at h
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, LinearMap.mulRight_apply] at h
    rw [TensorProduct.assoc_tmul, shear_tmul, hS, map_sum]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
      (h.symm.trans (Finset.sum_congr rfl fun p _ ↦ ?_))
    · exact congrArg (fun z ↦ TensorProduct.assoc R (M ⊗[R] V) D C (z ⊗ₜ[R] (p.2 * c)))
        (by
          simpa only [AlgHom.toLinearMap_eq_coe f.toAlgHom, BialgHom.toAlgHom_toLinearMap,
            BialgHom.toCoalgHom_toLinearMap] using
            ((shear_tmul_eq_tensorCombine (f : C →ₐ[R] D) p.1 (v ⊗ₜ[R] d)).symm.trans
              (shear_tmul (f : C →ₐ[R] D) p.1 v d)))
    · rw [TensorProduct.map_tmul, LinearMap.comp_apply, comulLeft_toLinearMap,
        LinearMap.rTensor_def, LinearMap.mulRight_tmul]
      have he := LinearMap.congr_fun
        (TensorProduct.map_comp (LinearMap.mulRight R d) (LinearMap.mulRight R c)
          (f.toCoalgHom : C →ₗ[R] D) (LinearMap.id : C →ₗ[R] C)) (Coalgebra.comul p.2)
      rw [LinearMap.comp_id] at he
      exact congrArg (fun z ↦ (TensorProduct.mk R M V).flip v p.1 ⊗ₜ[R] z) he

omit [Module.Flat R C] in
private theorem coactLeft_shear (x : M ⊗[R] (V ⊗[R] C)) :
    letI : Comodule R D M := Corestrict f.toCoalgHom
    letI : Comodule R D (M ⊗[R] V) := tensor R D M V
    coactLeft (M ⊗[R] V) (shear M V (AlgHom.id R C) x) =
      shear M V (comulLeft f) ((coactLeft V).lTensor M x) := by
  let : Comodule R D M := Corestrict f.toCoalgHom
  let : Comodule R D (M ⊗[R] V) := tensor R D M V
  induction x with
  | add x x' h h' => simp only [map_add, h, h']
  | tmul m y =>
    induction y with
    | add y y' h h' => simp only [map_add, TensorProduct.tmul_add, h, h']
    | tmul v c =>
      obtain ⟨S, hS⟩ := TensorProduct.exists_finset (coact (R := R) (C := C) m)
      rw [LinearMap.lTensor_tmul]
      refine Eq.trans ?_ (sum_assoc_tensorCombine f hS c (coact (R := R) (C := D) v))
      rw [shear_tmul, hS]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [TensorProduct.map_tmul, coactLeft, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap,
        LinearMap.rTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply,
        LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply]
      have hmap : f.toCoalgHom.toLinearMap = (f.toCoalgHom : C →ₗ[R] D) := by
        ext c
        simp
      rw [tensor_coact, tensorCoact_tmul, corestrict_coact_apply, hmap]

attribute [local instance] cofree

private theorem cofreeLift_eq_shear (x : M ⊗[R] induced f.toCoalgHom V) :
    letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
    Hom.cofreeLift (C := C)
        ((cofreeCounit R C V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V)).lTensor M) x =
      shear M V (AlgHom.id R C) ((SMulMemClass.subtype (induced f.toCoalgHom V)).lTensor M x) := by
  let : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  induction x with
  | add x x' h h' => simp only [map_add, h, h']
  | tmul m t =>
    rw [Hom.cofreeLift_apply, tensor_coact, tensorCoact_tmul, LinearMap.lTensor_tmul,
      shear_tmul_eq_tensorCombine]
    simp only [AlgHom.toLinearMap_id, TensorProduct.map_id, LinearMap.id_apply]
    have h := LinearMap.congr_fun (tensorCombine_natural (C := C) (LinearMap.id : M →ₗ[R] M)
      (cofreeCounit R C V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V)))
        (coact (R := R) (C := C) m ⊗ₜ[R] coact (R := R) (C := C) t)
    refine h.trans ?_
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_id, LinearMap.id_apply]
    let := Corestrict (M := induced f.toCoalgHom V) f.toCoalgHom
    have ht := rTensor_inducedEval_coact f.toCoalgHom t
    rw [inducedEval_toLinearMap] at ht
    exact congrArg (fun y ↦ tensorCombine (coact (R := R) (C := C) m ⊗ₜ[R] y)) ht

variable (M V)

/-- **The comparison map of the tensor identity.** For a morphism `f : C → D` of bialgebras,
a `C`-comodule `M` and a `D`-comodule `V`, it is the morphism of `C`-comodules
`M ⊗ Ind_f V → Ind_f (M ⊗ V)` that corresponds to `id_M ⊗ inducedEval` under Frobenius
reciprocity (`inducedEquiv`), as shown by `inducedEval_tensorInducedHom`. The factor `M` on the
right is the corestriction along `f`. -/
def tensorInducedHom :
    letI : Comodule R D M := Corestrict f.toCoalgHom
    letI : Comodule R D (M ⊗[R] V) := tensor R D M V
    letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
    Hom R C (M ⊗[R] induced f.toCoalgHom V) (induced f.toCoalgHom (M ⊗[R] V)) :=
  letI : Comodule R D M := Corestrict f.toCoalgHom
  letI : Comodule R D (M ⊗[R] V) := tensor R D M V
  letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  (Hom.cofreeLift (C := C)
    ((cofreeCounit R C V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V)).lTensor M)).codRestrict
      (induced f.toCoalgHom (M ⊗[R] V)) (by
        intro x
        rw [cofreeLift_eq_shear, mem_induced_iff_coactLeft, coactLeft_shear,
          lTensor_comulLeft_shear]
        have he : coactLeft V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V) =
            (comulLeft f).toLinearMap.lTensor V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V) :=
          LinearMap.ext fun t ↦ (mem_induced_iff_coactLeft f V).mp t.property
        apply congrArg
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, he, LinearMap.lTensor_comp,
          LinearMap.comp_apply])

variable {M V}

/-- After inclusion into the cofree comodule, the tensor identity is the shear. -/
theorem coe_tensorInducedHom (x : M ⊗[R] induced f.toCoalgHom V) :
    (tensorInducedHom f M V x : (M ⊗[R] V) ⊗[R] C) =
      shear M V (AlgHom.id R C) ((SMulMemClass.subtype (induced f.toCoalgHom V)).lTensor M x) :=
  letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  (Hom.codRestrict_apply _ _ _ x).trans (cofreeLift_eq_shear f x)

/-- The comparison map sends `m ⊗ ∑ vᵢ ⊗ cᵢ` to `∑ (m₀ ⊗ vᵢ) ⊗ m₁ cᵢ`. -/
@[simp]
theorem coe_tensorInducedHom_tmul (m : M) (t : induced f.toCoalgHom V) :
    (tensorInducedHom f M V (m ⊗ₜ[R] t) : (M ⊗[R] V) ⊗[R] C) =
      tensorCombine (coact (R := R) (C := C) m ⊗ₜ[R] (t : V ⊗[R] C)) := by
  rw [coe_tensorInducedHom, LinearMap.lTensor_tmul, shear_tmul_eq_tensorCombine,
    SMulMemClass.subtype_apply]
  simp only [AlgHom.toLinearMap_id, TensorProduct.map_id, LinearMap.id_apply]

/-- Evaluation at the identity of the comparison is evaluation on the induced factor. -/
theorem inducedEval_tensorInducedHom (x : M ⊗[R] induced f.toCoalgHom V) :
    letI : Comodule R D M := Corestrict f.toCoalgHom
    letI : Comodule R D (M ⊗[R] V) := tensor R D M V
    letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
    letI : Comodule R D (induced f.toCoalgHom V) := Corestrict f.toCoalgHom
    letI : Comodule R D (induced f.toCoalgHom (M ⊗[R] V)) := Corestrict f.toCoalgHom
    inducedEval (M := M ⊗[R] V) f.toCoalgHom (tensorInducedHom f M V x) =
      ((inducedEval (M := V) f.toCoalgHom).toLinearMap.lTensor M) x := by
  let : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  let : Comodule R D (induced f.toCoalgHom V) := Corestrict f.toCoalgHom
  simp only [inducedEval_apply, inducedEval_toLinearMap, tensorInducedHom, Hom.codRestrict_apply]
  exact LinearMap.congr_fun (Hom.cofreeCounit_comp_cofreeLift (C := C)
    ((cofreeCounit R C V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V)).lTensor M)) x

end Induced

section Induced

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [HopfAlgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable (M : Type x) [AddCommMonoid M] [Module R M] [Comodule R C M]
variable (V : Type y) [AddCommMonoid V] [Module R V] [Comodule R D V]

variable {M V}

attribute [local instance] cofree

/-- **The tensor identity.** If `C` is a Hopf algebra and both `C` and `M` are flat over `R`,
the comparison map `M ⊗ Ind_f V → Ind_f (M ⊗ V)` is bijective. -/
theorem tensorInducedHom_bijective [Module.Flat R M] :
    Function.Bijective (tensorInducedHom f M V) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
  let : AddCommGroup (induced f.toCoalgHom V) := Module.addCommMonoidToAddCommGroup R
  have hex : Function.Exact (SMulMemClass.subtype (induced f.toCoalgHom V))
      (coactLeft V - (comulLeft f).toLinearMap.lTensor V : V ⊗[R] C →ₗ[R] V ⊗[R] (D ⊗[R] C)) := by
    intro t
    rw [LinearMap.sub_apply, sub_eq_zero, ← mem_induced_iff_coactLeft f V]
    exact ⟨fun h ↦ ⟨⟨t, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  refine ⟨fun x y h ↦ ?_, fun t ↦ ?_⟩
  · have h' := congrArg (Subtype.val) h
    rw [coe_tensorInducedHom, coe_tensorInducedHom] at h'
    exact Module.Flat.lTensor_preserves_injective_linearMap _
      (SMulMemClass.subtype_injective (induced f.toCoalgHom V))
      ((shear_bijective _).injective h')
  · obtain ⟨x, hx⟩ := (shear_bijective (M := M) (V := V) (AlgHom.id R C)).surjective t.val
    let : Comodule R D M := Corestrict f.toCoalgHom
    let : Comodule R D (M ⊗[R] V) := tensor R D M V
    have h := (mem_induced_iff_coactLeft f (M ⊗[R] V)).mp t.property
    rw [← hx, coactLeft_shear, lTensor_comulLeft_shear,
      (shear_bijective (comulLeft f)).injective.eq_iff] at h
    have hexM := Module.Flat.lTensor_exact M (f := SMulMemClass.subtype (induced f.toCoalgHom V))
      (g := coactLeft V - (comulLeft f).toLinearMap.lTensor V) hex
    obtain ⟨y, rfl⟩ := (hexM x).mp (by
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]; exact h)
    exact ⟨y, Subtype.ext ((coe_tensorInducedHom f y).trans hx)⟩

variable (M V)

/-- The tensor identity as a linear equivalence `M ⊗ Ind_f V ≃ Ind_f (M ⊗ V)`. -/
def tensorInducedEquiv [Module.Flat R M] :
    letI : Comodule R D M := Corestrict f.toCoalgHom
    letI : Comodule R D (M ⊗[R] V) := tensor R D M V
    M ⊗[R] induced f.toCoalgHom V ≃ₗ[R] induced f.toCoalgHom (M ⊗[R] V) :=
  letI : Comodule R D M := Corestrict f.toCoalgHom
  letI : Comodule R D (M ⊗[R] V) := tensor R D M V
  letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  LinearEquiv.ofBijective (tensorInducedHom f M V).toLinearMap (by
    exact tensorInducedHom_bijective f)

variable {M V}

/-- The tensor identity is given by the comparison map. -/
@[simp]
theorem tensorInducedEquiv_apply [Module.Flat R M] (x : M ⊗[R] induced f.toCoalgHom V) :
    tensorInducedEquiv f M V x = tensorInducedHom f M V x :=
  (rfl)

/-- The inverse tensor identity is the inverse shear after inclusion in the ambient tensor. -/
theorem lTensor_subtype_tensorInducedEquiv_symm_apply [Module.Flat R M]
    (x : letI : Comodule R D M := Corestrict f.toCoalgHom
         letI : Comodule R D (M ⊗[R] V) := tensor R D M V
         induced f.toCoalgHom (M ⊗[R] V)) :
    (SMulMemClass.subtype (induced f.toCoalgHom V)).lTensor M
        ((tensorInducedEquiv f M V).symm x) =
      (shearEquiv (M := M) (V := V) (AlgHom.id R C)).symm (x : (M ⊗[R] V) ⊗[R] C) := by
  rw [LinearEquiv.eq_symm_apply, shearEquiv_apply, ← coe_tensorInducedHom,
    ← tensorInducedEquiv_apply, LinearEquiv.apply_symm_apply]

variable (M V) in
/-- The tensor identity as an isomorphism of comodules. -/
noncomputable def tensorInducedIso [Module.Flat R M] :
    letI : Comodule R D M := Corestrict f.toCoalgHom
    letI : Comodule R D (M ⊗[R] V) := tensor R D M V
    letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
    ComoduleCat.of R C (M ⊗[R] induced f.toCoalgHom V) ≅
      ComoduleCat.of R C (induced f.toCoalgHom (M ⊗[R] V)) :=
  letI : Comodule R D M := Corestrict f.toCoalgHom
  letI : Comodule R D (M ⊗[R] V) := tensor R D M V
  letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  ComoduleCat.isoOfLinearEquiv (R := R) (C := C) (tensorInducedEquiv f M V)
    (tensorInducedHom f M V).map_coact

/-- The forward map of the tensor identity is the comparison morphism. -/
@[simp]
theorem tensorInducedIso_hom_apply [Module.Flat R M] (x : M ⊗[R] induced f.toCoalgHom V) :
    dsimp% (tensorInducedIso f M V).hom x = tensorInducedHom f M V x := by
  let : Comodule R D M := Corestrict f.toCoalgHom
  let : Comodule R D (M ⊗[R] V) := tensor R D M V
  let : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  exact (ComoduleCat.isoOfLinearEquiv_hom_apply (R := R) (C := C)
    (M := ComoduleCat.of R C (M ⊗[R] induced f.toCoalgHom V))
    (N := ComoduleCat.of R C (induced f.toCoalgHom (M ⊗[R] V))) _ _ x).trans
      (tensorInducedEquiv_apply f x)

/-- The inverse of the tensor identity is the inverse linear equivalence. -/
@[simp]
theorem tensorInducedIso_inv_apply [Module.Flat R M]
    (x : letI : Comodule R D M := Corestrict f.toCoalgHom
         letI : Comodule R D (M ⊗[R] V) := tensor R D M V
         induced f.toCoalgHom (M ⊗[R] V)) :
    dsimp% (tensorInducedIso f M V).inv x = (tensorInducedEquiv f M V).symm x := by
  let : Comodule R D M := Corestrict f.toCoalgHom
  let : Comodule R D (M ⊗[R] V) := tensor R D M V
  let : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  exact ComoduleCat.isoOfLinearEquiv_inv_apply (R := R) (C := C)
    (M := ComoduleCat.of R C (M ⊗[R] induced f.toCoalgHom V))
    (N := ComoduleCat.of R C (induced f.toCoalgHom (M ⊗[R] V))) _ _ x

end Induced

end

end TauCeti.Comodule
