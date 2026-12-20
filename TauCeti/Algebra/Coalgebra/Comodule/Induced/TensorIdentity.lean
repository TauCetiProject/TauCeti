/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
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

## Main results

* `TauCeti.Comodule.coe_tensorInducedHom_tmul`: the formula for the morphism on pure tensors.
* `TauCeti.Comodule.bijective_tensorInducedHom`: the morphism is bijective if `M` is flat.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.6.
-/

public section

open scoped TensorProduct
open LinearMap (lTensor rTensor)

namespace TauCeti.Comodule

universe u v w x y z

noncomputable section

section Twist

variable {R : Type u} [CommRing R] {C : Type v} [Ring C] [HopfAlgebra R C]
variable {M : Type x} [AddCommGroup M] [Module R M] [Comodule R C M]
variable {X : Type y} [AddCommGroup X] [Module R X]

/-- The map `(m ⊗ c) ⊗ x ↦ m ⊗ h c x`. -/
private def actRight (M : Type x) [AddCommGroup M] [Module R M] (h : C →ₗ[R] Module.End R X) :
    (M ⊗[R] C) ⊗[R] X →ₗ[R] M ⊗[R] X :=
  (TensorProduct.lift h).lTensor M ∘ₗ (TensorProduct.assoc R M C X).toLinearMap

/-- The map `m ⊗ x ↦ ∑ m₀ ⊗ h(m₁) x`. -/
private def twist (M : Type x) [AddCommGroup M] [Module R M] [Comodule R C M]
    (h : C →ₗ[R] Module.End R X) : M ⊗[R] X →ₗ[R] M ⊗[R] X :=
  actRight M h ∘ₗ (coact (R := R) (C := C) (M := M)).rTensor X

omit [Comodule R C M] in
private theorem actRight_tmul (h : C →ₗ[R] Module.End R X) (m : M) (c : C) (x : X) :
    actRight M h ((m ⊗ₜ c) ⊗ₜ x) = m ⊗ₜ[R] h c x := by
  simp [actRight]

private theorem twist_tmul (h : C →ₗ[R] Module.End R X) (m : M) (x : X) :
    twist M h (m ⊗ₜ x) = actRight M h (coact (R := R) (C := C) m ⊗ₜ[R] x) := by
  simp [twist]

/-- Two twists compose to the twist by the convolution product. -/
private theorem twist_twist (h k : C →ₗ[R] Module.End R X) (t : M ⊗[R] X) :
    twist M h (twist M k t) =
      twist M (LinearMap.mul' R (Module.End R X) ∘ₗ TensorProduct.map h k ∘ₗ
        Coalgebra.comul) t := by
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m x =>
    rw [twist_tmul, twist_tmul]
    let Q : C ⊗[R] C →ₗ[R] X :=
      LinearMap.applyₗ x ∘ₗ LinearMap.mul' R (Module.End R X) ∘ₗ TensorProduct.map h k
    have h₁ (s : M ⊗[R] C) : twist M h (actRight M k (s ⊗ₜ[R] x)) =
        Q.lTensor M (TensorProduct.assoc R M C C ((coact (R := R) (C := C)).rTensor C s)) := by
      induction s with
      | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
      | tmul m c =>
        rw [actRight_tmul, twist_tmul, LinearMap.rTensor_tmul]
        induction coact (R := R) (C := C) m with
        | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
        | tmul m c => simp [actRight_tmul, Q]
    have h₂ (s : M ⊗[R] C) : actRight M
        (LinearMap.mul' R (Module.End R X) ∘ₗ TensorProduct.map h k ∘ₗ Coalgebra.comul)
          (s ⊗ₜ[R] x) = Q.lTensor M (Coalgebra.comul.lTensor M s) := by
      induction s with
      | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
      | tmul m c => simp [actRight_tmul, Q]
    rw [h₁, h₂, coassoc_apply]

/-- The twist by an algebra morphism is bijective, with inverse the twist by its composition with
the antipode. -/
private theorem bijective_twist (g : C →ₐ[R] Module.End R X) :
    Function.Bijective (twist M g.toLinearMap) := by
  have h1 (t : M ⊗[R] X) : twist M (Algebra.linearMap R (Module.End R X) ∘ₗ Coalgebra.counit
      (R := R) (A := C)) t = t := by
    induction t with
    | add t t' ht ht' => rw [map_add, ht, ht']
    | tmul m x =>
      have h (s : M ⊗[R] C) : actRight M (Algebra.linearMap R (Module.End R X) ∘ₗ
          Coalgebra.counit (R := R) (A := C)) (s ⊗ₜ[R] x) =
            TensorProduct.rid R M (Coalgebra.counit.lTensor M s) ⊗ₜ[R] x := by
        induction s with
        | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
        | tmul m c => simp [actRight_tmul, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      rw [twist_tmul, h, rid_lTensor_counit_coact]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨twist M (g.toLinearMap ∘ₗ HopfAlgebra.antipode R), fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [twist_twist]
    refine (congrArg (twist M · t) (LinearMap.ext fun c ↦ ?_)).trans (h1 t)
    have h := congrArg g.convPostcomp (LinearMap.antipode_mul_id (R := R) (C := C))
    rw [map_mul, map_one, LinearMap.convMul_def, LinearMap.convOne_def] at h
    exact DFunLike.congr_fun (congrArg WithConv.ofConv h) c
  · rw [twist_twist]
    refine (congrArg (twist M · t) (LinearMap.ext fun c ↦ ?_)).trans (h1 t)
    have h := congrArg g.convPostcomp (LinearMap.id_mul_antipode (R := R) (C := C))
    rw [map_mul, map_one, LinearMap.convMul_def, LinearMap.convOne_def] at h
    exact DFunLike.congr_fun (congrArg WithConv.ofConv h) c

end Twist

section Shear

variable {R : Type u} [CommRing R] {C : Type v} [Ring C] [HopfAlgebra R C]
variable {M : Type x} [AddCommGroup M] [Module R M] [Comodule R C M]
variable {V : Type y} [AddCommGroup V] [Module R V]
variable {E : Type z} [Ring E] [Algebra R E]

/-- The bijection `m ⊗ (v ⊗ e) ↦ ∑ (m₀ ⊗ v) ⊗ φ(m₁) e`, for an algebra morphism `φ`. -/
private def shear (M : Type x) [AddCommGroup M] [Module R M] [Comodule R C M] (V : Type y)
    [AddCommGroup V] [Module R V] (φ : C →ₐ[R] E) : M ⊗[R] (V ⊗[R] E) →ₗ[R] (M ⊗[R] V) ⊗[R] E :=
  (TensorProduct.assoc R M V E).symm.toLinearMap ∘ₗ
    twist M (((Module.End.lTensorAlgHom R E V).comp (Algebra.lmul R E)).comp φ).toLinearMap

private theorem bijective_shear (φ : C →ₐ[R] E) : Function.Bijective (shear M V φ) :=
  (TensorProduct.assoc R M V E).symm.bijective.comp (bijective_twist _)

private theorem shear_tmul (φ : C →ₐ[R] E) (m : M) (v : V) (e : E) :
    shear M V φ (m ⊗ₜ (v ⊗ₜ e)) = TensorProduct.map ((TensorProduct.mk R M V).flip v)
      (LinearMap.mulRight R e ∘ₗ φ.toLinearMap) (coact (R := R) (C := C) m) := by
  rw [shear, LinearMap.comp_apply, twist_tmul]
  induction coact (R := R) (C := C) m with
  | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
  | tmul m c =>
    rw [actRight_tmul]
    rfl

private theorem shear_tmul_combine (φ : C →ₐ[R] E) (m : M) (y : V ⊗[R] E) :
    shear M V φ (m ⊗ₜ[R] y) = tensorCombine
      (TensorProduct.map LinearMap.id φ.toLinearMap (coact (R := R) (C := C) m) ⊗ₜ[R] y) := by
  induction y with
  | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | tmul v e =>
    rw [shear_tmul]
    induction coact (R := R) (C := C) m with
    | add s s' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
    | tmul m c => simp

end Shear

section Induced

variable {R : Type u} [CommRing R] {C : Type v} [Ring C] [HopfAlgebra R C] [Module.Flat R C]
variable {D : Type w} [Ring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable (M : Type x) [AddCommGroup M] [Module R M] [Comodule R C M]
variable (V : Type y) [AddCommGroup V] [Module R V] [Comodule R D V]

/-- The algebra morphism `(f ⊗ id) ∘ Δ : C → D ⊗ C`. -/
private def comulLeft : C →ₐ[R] D ⊗[R] C :=
  (Algebra.TensorProduct.map (f : C →ₐ[R] D) (AlgHom.id R C)).comp (Bialgebra.comulAlgHom R C)

/-- The first map of the equalizer that defines the induced comodule. -/
private def coactLeft (V : Type y) [AddCommGroup V] [Module R V] [Comodule R D V] :
    V ⊗[R] C →ₗ[R] V ⊗[R] (D ⊗[R] C) :=
  (TensorProduct.assoc R V D C).toLinearMap ∘ₗ (coact (R := R) (C := D) (M := V)).rTensor C

private theorem mem_induced_iff_coactLeft {t : V ⊗[R] C} :
    t ∈ induced f.toCoalgHom V ↔ coactLeft V t = (comulLeft f).toLinearMap.lTensor V t := by
  rw [mem_induced_iff, LinearEquiv.eq_symm_apply]
  rfl

variable {M V}

omit [Module.Flat R C] [Comodule R D V] in
private theorem lTensor_comulLeft_shear (x : M ⊗[R] (V ⊗[R] C)) :
    (comulLeft f).toLinearMap.lTensor (M ⊗[R] V) (shear M V (AlgHom.id R C) x) =
      shear M V (comulLeft f) (((comulLeft f).toLinearMap.lTensor V).lTensor M x) := by
  induction x with
  | add x x' h h' => simp only [map_add, h, h']
  | tmul m y =>
    rw [LinearMap.lTensor_tmul, shear_tmul_combine, shear_tmul_combine]
    have h := LinearMap.congr_fun
      (lTensor_comp_tensorCombine (M := M) (N := V) (comulLeft f))
      (coact (R := R) (C := C) m ⊗ₜ[R] y)
    simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_id, ← LinearMap.lTensor_def, LinearMap.lTensor_id,
      LinearMap.id_apply] using h

omit [Module.Flat R C] [Comodule R D V] in
private theorem sum_assoc_tensorCombine {m : M} {S : Finset (M × C)}
    (hS : coact (R := R) (C := C) m = ∑ p ∈ S, p.1 ⊗ₜ[R] p.2) (c : C) (y : V ⊗[R] D) :
    ∑ p ∈ S, TensorProduct.assoc R (M ⊗[R] V) D C
      (tensorCombine (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
        (coact (R := R) (C := C) p.1) ⊗ₜ[R] y) ⊗ₜ[R] (p.2 * c)) =
      shear M V (comulLeft f) (m ⊗ₜ[R] TensorProduct.assoc R V D C (y ⊗ₜ[R] c)) := by
  induction y with
  | add y y' h h' =>
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
      Finset.sum_add_distrib, h, h']
  | tmul v d =>
    have h := lTensor_map_comp_comul_rTensor_coact (C := C)
      ((TensorProduct.mk R M V).flip v) (LinearMap.mulRight R d ∘ₗ f.toCoalgHom.toLinearMap)
      (LinearMap.mulRight R c) m
    rw [hS] at h
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, LinearMap.mulRight_apply] at h
    rw [TensorProduct.assoc_tmul, shear_tmul, hS, map_sum]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
      (h.symm.trans (Finset.sum_congr rfl fun p _ ↦ ?_))
    · exact congrArg (fun z ↦ TensorProduct.assoc R (M ⊗[R] V) D C (z ⊗ₜ[R] (p.2 * c)))
        ((shear_tmul_combine (f : C →ₐ[R] D) p.1 (v ⊗ₜ[R] d)).symm.trans
          (shear_tmul (f : C →ₐ[R] D) p.1 v d))
    · rw [TensorProduct.map_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        comulLeft, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, LinearMap.mulRight_tmul]
      have he := LinearMap.congr_fun
        (TensorProduct.map_comp (LinearMap.mulRight R d) (LinearMap.mulRight R c)
          f.toCoalgHom.toLinearMap (LinearMap.id : C →ₗ[R] C)) (Coalgebra.comul p.2)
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
      rw [tensor_coact, tensorCoact_tmul, corestrict_coact_apply]

attribute [local instance] cofree

private theorem shear_mem_induced_iff (x : M ⊗[R] (V ⊗[R] C)) :
    letI : Comodule R D M := Corestrict f.toCoalgHom
    letI : Comodule R D (M ⊗[R] V) := tensor R D M V
    shear M V (AlgHom.id R C) x ∈ induced f.toCoalgHom (M ⊗[R] V) ↔
      (coactLeft V - (comulLeft f).toLinearMap.lTensor V).lTensor M x = 0 := by
  let : Comodule R D M := Corestrict f.toCoalgHom
  let : Comodule R D (M ⊗[R] V) := tensor R D M V
  rw [mem_induced_iff_coactLeft, coactLeft_shear, lTensor_comulLeft_shear,
    (bijective_shear (comulLeft f)).injective.eq_iff, LinearMap.lTensor_sub, LinearMap.sub_apply,
    sub_eq_zero]

private theorem exact_subtype_induced :
    Function.Exact (SMulMemClass.subtype (induced f.toCoalgHom V))
    (coactLeft V - (comulLeft f).toLinearMap.lTensor V : V ⊗[R] C →ₗ[R] V ⊗[R] (D ⊗[R] C)) := by
  intro t
  rw [LinearMap.sub_apply, sub_eq_zero, ← mem_induced_iff_coactLeft f V]
  exact ⟨fun h ↦ ⟨⟨t, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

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
      shear_tmul_combine]
    simp only [AlgHom.toLinearMap_id, TensorProduct.map_id, LinearMap.id_apply]
    have h := LinearMap.congr_fun (tensorCombine_natural (C := C) (LinearMap.id : M →ₗ[R] M)
      (cofreeCounit R C V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V)))
        (coact (R := R) (C := C) m ⊗ₜ[R] coact (R := R) (C := C) t)
    refine h.trans ?_
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_id, LinearMap.id_apply]
    let := Corestrict (M := induced f.toCoalgHom V) f.toCoalgHom
    have he : (inducedEval f.toCoalgHom).toLinearMap =
        cofreeCounit R C V ∘ₗ SMulMemClass.subtype (induced f.toCoalgHom V) :=
      LinearMap.ext fun t ↦ inducedEval_apply f.toCoalgHom t
    have ht := rTensor_inducedEval_coact f.toCoalgHom t
    rw [he] at ht
    exact congrArg (fun y ↦ tensorCombine (coact (R := R) (C := C) m ⊗ₜ[R] y)) ht

variable (M V)

/-- **The comparison map of the tensor identity.** For a morphism `f : C → D` of a Hopf algebra to
a bialgebra, a `C`-comodule `M` and a `D`-comodule `V`, it is the morphism of `C`-comodules
`M ⊗ Ind_f V → Ind_f (M ⊗ V)` that corresponds to `id ⊗ ε` under Frobenius reciprocity. The factor
`M` on the right is the corestriction along `f`. -/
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
        rw [cofreeLift_eq_shear, shear_mem_induced_iff, ← LinearMap.comp_apply,
          ← LinearMap.lTensor_comp, (exact_subtype_induced f).linearMap_comp_eq_zero,
          LinearMap.lTensor_zero, LinearMap.zero_apply])

variable {M V}

private theorem coe_tensorInducedHom (x : M ⊗[R] induced f.toCoalgHom V) :
    (tensorInducedHom f M V x : (M ⊗[R] V) ⊗[R] C) =
      shear M V (AlgHom.id R C) ((SMulMemClass.subtype (induced f.toCoalgHom V)).lTensor M x) :=
  letI : Comodule R C (M ⊗[R] induced f.toCoalgHom V) := tensor R C M _
  (Hom.codRestrict_apply _ _ _ x).trans (cofreeLift_eq_shear f x)

/-- The comparison map sends `m ⊗ ∑ vᵢ ⊗ cᵢ` to `∑ (m₀ ⊗ vᵢ) ⊗ m₁ cᵢ`. -/
@[simp]
theorem coe_tensorInducedHom_tmul (m : M) (t : induced f.toCoalgHom V) :
    (tensorInducedHom f M V (m ⊗ₜ[R] t) : (M ⊗[R] V) ⊗[R] C) =
      tensorCombine (coact (R := R) (C := C) m ⊗ₜ[R] (t : V ⊗[R] C)) := by
  rw [coe_tensorInducedHom, LinearMap.lTensor_tmul, shear_tmul_combine, SMulMemClass.subtype_apply]
  simp only [AlgHom.toLinearMap_id, TensorProduct.map_id, LinearMap.id_apply]

/-- **The tensor identity.** If `M` is flat over the base ring, the comparison map
`M ⊗ Ind_f V → Ind_f (M ⊗ V)` is bijective. -/
theorem bijective_tensorInducedHom [Module.Flat R M] :
    Function.Bijective (tensorInducedHom f M V) := by
  refine ⟨fun x y h ↦ ?_, fun t ↦ ?_⟩
  · have h' := congrArg (Subtype.val) h
    rw [coe_tensorInducedHom, coe_tensorInducedHom] at h'
    exact Module.Flat.lTensor_preserves_injective_linearMap _
      (SMulMemClass.subtype_injective (induced f.toCoalgHom V))
      ((bijective_shear _).injective h')
  · obtain ⟨x, hx⟩ := (bijective_shear (M := M) (V := V) (AlgHom.id R C)).surjective t.val
    have h := (shear_mem_induced_iff f x).mp (hx ▸ t.property)
    obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact M (exact_subtype_induced f) x).mp h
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
    exact bijective_tensorInducedHom f)

variable {M V}

/-- The tensor identity is given by the comparison map. -/
@[simp]
theorem tensorInducedEquiv_apply [Module.Flat R M] (x : M ⊗[R] induced f.toCoalgHom V) :
    tensorInducedEquiv f M V x = tensorInducedHom f M V x :=
  (rfl)

end Induced

end

end TauCeti.Comodule
