/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Invariants of induced comodules

Evaluation at the identity identifies the invariants of an induced comodule with those of
its coefficients.
-/

public section

open CategoryTheory TauCeti TauCeti.Comodule TauCeti.ComoduleCat
open scoped TensorProduct

section

universe u v w y

namespace BialgHom

section Fixed

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)
variable (V : Type y) [AddCommMonoid V] [Module R V] [Comodule R D V]

attribute [local instance] Comodule.cofree

/-- An invariant vector of an induced comodule is the tensor `v ⊗ 1` of its value `v` at the
identity. -/
private theorem eq_tmul_one_of_mem_fixed {t : induced f.toCoalgHom V}
    (ht : t ∈ fixedSubcomodule R C (induced f.toCoalgHom V)) :
    (t : V ⊗[R] C) = cofreeCounit R C V t ⊗ₜ[R] (1 : C) := by
  have h := (Subcomodule.subtype (induced f.toCoalgHom V)).mem_fixedSubcomodule ht
  simp only [Subcomodule.subtype_apply] at h
  exact ((mem_fixedSubcomodule_cofree_iff (R := R) (H := C) (N := V) t.val).mp h).symm

/-- The value at the identity of an invariant vector is invariant. -/
private theorem cofreeCounit_mem_fixed {t : induced f.toCoalgHom V}
    (ht : t ∈ fixedSubcomodule R C (induced f.toCoalgHom V)) :
    cofreeCounit R C V t ∈ fixedSubcomodule R D V := by
  let := Corestrict (M := induced f.toCoalgHom V) f.toCoalgHom
  have h := (inducedEval f.toCoalgHom (M := V)).mem_fixedSubcomodule (m := t) (by
    rw [mem_fixedSubcomodule, corestrict_coact_apply, mem_fixedSubcomodule.mp ht]
    simp)
  rwa [inducedEval_apply] at h

/-- The tensor `v ⊗ 1` with an invariant vector `v` lies in the induced comodule. -/
private theorem tmul_one_mem_induced {v : V} (hv : v ∈ fixedSubcomodule R D V) :
    v ⊗ₜ[R] (1 : C) ∈ induced f.toCoalgHom V := by
  rw [mem_induced_iff, LinearMap.rTensor_tmul, mem_fixedSubcomodule.mp hv]
  simp [Algebra.TensorProduct.one_def]

private theorem tmul_one_mem_fixed {v : V} (hv : v ∈ fixedSubcomodule R D V) :
    (⟨v ⊗ₜ[R] (1 : C), tmul_one_mem_induced f V hv⟩ : induced f.toCoalgHom V) ∈
      fixedSubcomodule R C (induced f.toCoalgHom V) := by
  rw [← Hom.mem_fixedSubcomodule_iff_of_injective
    (Subcomodule.subtype (induced f.toCoalgHom V))
      (Subcomodule.subtype_injective _), mem_fixedSubcomodule]
  simp [Algebra.TensorProduct.one_def]

/-- **Invariants of an induced comodule.** Evaluation at the identity is an isomorphism from the
invariants of `Ind_f V` to the invariants of `V`. -/
noncomputable def fixedInducedEquiv :
    fixedSubcomodule R C (induced f.toCoalgHom V) ≃ₗ[R] fixedSubcomodule R D V where
  toFun t := ⟨cofreeCounit R C V t.val, cofreeCounit_mem_fixed f V t.property⟩
  map_add' s t := Subtype.ext (by simp)
  map_smul' r t := Subtype.ext (by simp)
  invFun v := ⟨⟨v.val ⊗ₜ[R] (1 : C), tmul_one_mem_induced f V v.property⟩,
    tmul_one_mem_fixed f V v.property⟩
  left_inv t := Subtype.ext (Subtype.ext (eq_tmul_one_of_mem_fixed f V t.property).symm)
  right_inv v := Subtype.ext (by simp)

variable {V}

/-- The comparison of invariants applies the counit of `C`. -/
@[simp]
theorem coe_fixedInducedEquiv_apply
    (t : fixedSubcomodule R C (induced f.toCoalgHom V)) :
    (fixedInducedEquiv f V t : V) = cofreeCounit R C V t.val :=
  (rfl)

/-- The inverse comparison of invariants sends `v` to `v ⊗ 1`. -/
@[simp]
theorem coe_fixedInducedEquiv_symm_apply (v : fixedSubcomodule R D V) :
    (((fixedInducedEquiv f V).symm v).val : V ⊗[R] C) = v.val ⊗ₜ[R] (1 : C) :=
  (rfl)

end Fixed

end BialgHom

namespace BialgHom

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable {D : Type w} [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- **Invariants of induced comodules, as functors.** Induction followed by the invariants of `C`
is the functor of invariants of `D`. -/
noncomputable def inducedCompFixedFunctorIso :
    TauCeti.ComoduleCat.inducedFunctor.{u, v, w, max v y} f.toCoalgHom ⋙
      TauCeti.ComoduleCat.fixedFunctor R C ≅
      TauCeti.ComoduleCat.fixedFunctor.{u, w, max v y} R D :=
  NatIso.ofComponents (fun V ↦ (f.fixedInducedEquiv V).toModuleIso) fun {V V'} g ↦ by
    ext t
    refine Subtype.ext ?_
    have h := Comodule.inducedEval_inducedMap f.toCoalgHom g t.val
    rw [Comodule.inducedEval_apply, Comodule.inducedEval_apply] at h
    have h' := TauCeti.ComoduleCat.coe_fixedFunctor_map_hom_apply R C
      ((TauCeti.ComoduleCat.inducedFunctor f.toCoalgHom).map g) t
    refine (congrArg (fun z : Comodule.induced f.toCoalgHom V' ↦ Comodule.cofreeCounit R C V' z)
      h').trans ?_
    exact h.trans
      (TauCeti.ComoduleCat.coe_fixedFunctor_map_hom_apply R D g (f.fixedInducedEquiv V t)).symm

/-- The isomorphism of functors evaluates an invariant vector at the identity. -/
@[simp]
theorem coe_inducedCompFixedFunctorIso_hom_app_apply (V : ComoduleCat.{u, w, max v y} R D)
    (t : Comodule.fixedSubcomodule R C (Comodule.induced f.toCoalgHom V)) :
    Subtype.val (ModuleCat.Hom.hom
      (show (fixedFunctor R C).obj ((inducedFunctor f.toCoalgHom).obj V) ⟶
        (fixedFunctor R D).obj V from (inducedCompFixedFunctorIso f).hom.app V) t) =
      Comodule.cofreeCounit R C V t.val :=
  f.coe_fixedInducedEquiv_apply t

/-- The inverse on invariants tensors with the unit of the source bialgebra. -/
@[simp]
theorem coe_inducedCompFixedFunctorIso_inv_app_apply (V : ComoduleCat.{u, w, max v y} R D)
    (t : Comodule.fixedSubcomodule R D V) :
    Subtype.val (show Comodule.induced f.toCoalgHom V from
      Subtype.val (ModuleCat.Hom.hom
        (show (fixedFunctor R D).obj V ⟶ (fixedFunctor R C).obj
          ((inducedFunctor f.toCoalgHom).obj V) from (inducedCompFixedFunctorIso f).inv.app V)
          t)) = t.val ⊗ₜ[R] (1 : C) :=
  (rfl)

end BialgHom

end
