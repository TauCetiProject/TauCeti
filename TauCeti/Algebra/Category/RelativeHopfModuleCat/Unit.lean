/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal

/-!
# Morphisms out of the unit relative Hopf module

Let `H` be a commutative bialgebra over a commutative semiring `R`, and let `A` be a commutative
`H`-comodule algebra with ring of coinvariants `A^{co H}`. This file shows that the category of
relative Hopf modules is `A^{co H}`-linear, with an `A^{co H}`-bilinear tensor product, and that the
morphisms from the unit `A` to a relative Hopf module `N` are the coinvariants of `N`. It computes
the endomorphisms and the automorphisms of the unit: they are the invariant functions and the
invariant units.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.tensorUnitHomEquiv`: `Hom(A, N) ≃ N^{co H}`, by `f ↦ f 1`.
* `TauCeti.RelativeHopfModuleCat.endTensorUnitEquiv`: `A^{co H} ≃ End A`, as algebras.
* `TauCeti.RelativeHopfModuleCat.autTensorUnitEquiv`: `(A^{co H})ˣ ≃* Aut A`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 1994, Chapter 1, §3, for
  linearised sheaves.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.5.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u v

namespace TauCeti.RelativeHopfModuleCat

open Comodule (coact)
open ComoduleAlgebra (coinvariants)

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  {X Y : RelativeHopfModuleCat.{w} R H A}

/-- A coinvariant `c` of `A` multiplies a morphism of relative Hopf modules. -/
noncomputable instance : SMul (coinvariants R H A) (X ⟶ Y) :=
  ⟨fun c f ↦ ofHom (c • f.hom) fun x ↦ by
    have h : ∀ t : X ⊗[R] H, ((c • f.hom).restrictScalars R).rTensor H t =
        (c : A) • (f.hom.restrictScalars R).rTensor H t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul y h => simp [TensorProduct.smul_tmul', Subalgebra.smul_def]
      | add s t hs ht => simp only [map_add, smul_add, hs, ht]
    rw [h, ← f.map_coact, LinearMap.smul_apply, Subalgebra.smul_def,
      IsRelativeHopfModule.coact_smul_of_mem_coinvariants c.property]⟩

/-- The linear map of `c • f` is `c` times the linear map of `f`. -/
@[simp]
theorem hom_coinvariants_smul (c : coinvariants R H A) (f : X ⟶ Y) : (c • f).hom = c • f.hom :=
  (rfl)

/-- The morphisms of relative Hopf modules form a module over the coinvariants of `A`. -/
noncomputable instance : Module (coinvariants R H A) (X ⟶ Y) :=
  Function.Injective.module (coinvariants R H A)
    ({ toFun f := f.hom, map_zero' := hom_zero, map_add' := hom_add } : (X ⟶ Y) →+ (X →ₗ[A] Y))
    hom_injective hom_coinvariants_smul

/-- The category of relative Hopf modules is linear over the coinvariants of `A`. -/
noncomputable instance : Linear (coinvariants R H A) (RelativeHopfModuleCat.{w} R H A) where
  smul_comp _ _ _ c f g := hom_ext <| LinearMap.ext fun x ↦ by
    simp only [hom_comp, hom_coinvariants_smul, LinearMap.comp_apply, LinearMap.smul_apply,
      Subalgebra.smul_def, map_smul]
  comp_smul _ _ _ f c g := hom_ext <| LinearMap.ext fun x ↦ by simp

/-- The tensor product of morphisms is linear over the coinvariants of `A` in each variable. -/
instance : MonoidalLinear (coinvariants R H A) (RelativeHopfModuleCat.{w} R H A) where
  whiskerLeft_smul _ _ _ _ _ := tensor_ext fun _ _ ↦ by simp [Subalgebra.smul_def]
  smul_whiskerRight c _ _ f _ := tensor_ext fun x y ↦
    (TensorProduct.smul_tmul' (c : A) (f.hom x) y).symm

/-- The algebra map of the coinvariants of `A` takes its values in the coinvariants. -/
theorem algebraMap_mem_coinvariants (c : coinvariants R H A) :
    algebraMap (coinvariants R H A) A c ∈ coinvariants R H A :=
  c.property

/-- The morphisms from the unit `A` to a relative Hopf module `N` are the coinvariants of `N`:
a morphism `f` corresponds to `f 1`. -/
noncomputable def tensorUnitHomEquiv (N : RelativeHopfModuleCat.{w} R H A) :
    (𝟙_ (RelativeHopfModuleCat.{w} R H A) ⟶ N) ≃ₗ[coinvariants R H A]
      IsRelativeHopfModule.coinvariants (R := R) (H := H) (A := A) (coinvariants R H A) N
        algebraMap_mem_coinvariants where
  toFun f := ⟨f.hom (1 : A), by
    have h₁ : coact (R := R) (C := H) (1 : A) = 1 := ComoduleAlgebra.coact_one
    have h : coact (R := R) (C := H) (M := ↑(𝟙_ (RelativeHopfModuleCat.{w} R H A))) (1 : A) =
        (1 : A) ⊗ₜ[R] (1 : H) :=
      (tensorUnit_coact_apply (1 : A)).trans (h₁.trans Algebra.TensorProduct.one_def)
    exact (IsRelativeHopfModule.mem_coinvariants _).2 <| (f.map_coact (1 : A)).trans <|
      (congrArg ((f.hom.restrictScalars R).rTensor H) h).trans <|
        LinearMap.rTensor_tmul H (f.hom.restrictScalars R) (1 : H) (1 : A)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun n := ofHom (LinearMap.toSpanSingleton A N n) fun a ↦ by
    have h : ∀ t : A ⊗[R] H,
        IsRelativeHopfModule.tensorSMul R H A N t ((n : N) ⊗ₜ[R] 1) =
          ((LinearMap.toSpanSingleton A N n).restrictScalars R).rTensor H t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul b h => simp
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    rw [LinearMap.toSpanSingleton_apply, IsRelativeHopfModule.coact_smul_eq_tensorSMul,
      (IsRelativeHopfModule.mem_coinvariants _).1 n.property, h]
  left_inv f := hom_ext <| LinearMap.ext_ring <| one_smul A (f.hom (1 : A))
  right_inv n := Subtype.ext <| one_smul A (n : N)

/-- The coinvariant of a morphism from the unit is its value at `1`. -/
@[simp]
theorem coe_tensorUnitHomEquiv_apply (N : RelativeHopfModuleCat.{w} R H A)
    (f : 𝟙_ (RelativeHopfModuleCat.{w} R H A) ⟶ N) :
    (tensorUnitHomEquiv N f : N) = f.hom (1 : A) :=
  (rfl)

/-- The morphism from the unit given by a coinvariant `n` sends `a` to `a • n`. -/
@[simp↓]
theorem tensorUnitHomEquiv_symm_apply_hom (N : RelativeHopfModuleCat.{w} R H A)
    (n : IsRelativeHopfModule.coinvariants (R := R) (H := H) (A := A) (coinvariants R H A) N
      algebraMap_mem_coinvariants) (a : A) :
    ((tensorUnitHomEquiv N).symm n).hom a = a • (n : N) :=
  (rfl)

variable (R H A) in
/-- The endomorphisms of the unit relative Hopf module `A` are the coinvariants of `A`: an
invariant function acts by multiplication. -/
noncomputable def endTensorUnitEquiv :
    coinvariants R H A ≃ₐ[coinvariants R H A] End (𝟙_ (RelativeHopfModuleCat.{w} R H A)) :=
  AlgEquiv.ofBijective (Algebra.ofId _ _) <| by
    refine ⟨fun c d h ↦ Subtype.ext ?_, fun f ↦ ?_⟩
    · have h₁ := congrArg
        (fun g : End (𝟙_ (RelativeHopfModuleCat.{w} R H A)) ↦ g.asHom.hom (1 : A)) h
      exact (mul_one (c : A)).symm.trans (h₁.trans (mul_one (d : A)))
    · have h := (IsRelativeHopfModule.mem_coinvariants _).1
        (tensorUnitHomEquiv (𝟙_ (RelativeHopfModuleCat.{w} R H A)) f.asHom).property
      exact ⟨⟨f.asHom.hom (1 : A), ComoduleAlgebra.mem_coinvariants.2 h⟩,
        End.ext <| hom_ext <| LinearMap.ext_ring <| mul_one (f.asHom.hom (1 : A) : A)⟩

/-- An invariant function acts on the unit by multiplication. -/
@[simp↓]
theorem endTensorUnitEquiv_apply_hom (c : coinvariants R H A) (a : A) :
    (endTensorUnitEquiv R H A c).asHom.hom a = (c : A) * a :=
  (rfl)

/-- The invariant function of an endomorphism of the unit is its value at `1`. -/
@[simp]
theorem coe_endTensorUnitEquiv_symm_apply (f : End (𝟙_ (RelativeHopfModuleCat.{w} R H A))) :
    ((endTensorUnitEquiv R H A).symm f : A) = f.asHom.hom (1 : A) := by
  obtain ⟨c, rfl⟩ := (endTensorUnitEquiv R H A).surjective f
  exact (congrArg Subtype.val ((endTensorUnitEquiv R H A).symm_apply_apply c)).trans
    (mul_one (c : A)).symm

variable (R H A) in
/-- The automorphisms of the unit relative Hopf module `A` are the invariant units. -/
noncomputable def autTensorUnitEquiv :
    (coinvariants R H A)ˣ ≃* Aut (𝟙_ (RelativeHopfModuleCat.{w} R H A)) :=
  (Units.mapEquiv (endTensorUnitEquiv R H A).toMulEquiv).trans (Aut.unitsEndEquivAut _)

/-- An invariant unit acts on the unit by multiplication. -/
@[simp↓]
theorem autTensorUnitEquiv_apply_hom_hom (u : (coinvariants R H A)ˣ) (a : A) :
    (autTensorUnitEquiv R H A u).asIso.hom.hom a = ((u : coinvariants R H A) : A) * a :=
  (rfl)

/-- The inverse automorphism of an invariant unit `u` is multiplication by `u⁻¹`. -/
@[simp↓]
theorem autTensorUnitEquiv_apply_inv_hom (u : (coinvariants R H A)ˣ) (a : A) :
    (autTensorUnitEquiv R H A u).asIso.inv.hom a =
      (((u⁻¹ : (coinvariants R H A)ˣ) : coinvariants R H A) : A) * a :=
  (rfl)

/-- The invariant unit of an automorphism of the unit is its value at `1`. -/
@[simp]
theorem coe_autTensorUnitEquiv_symm_apply (e : Aut (𝟙_ (RelativeHopfModuleCat.{w} R H A))) :
    (((autTensorUnitEquiv R H A).symm e : coinvariants R H A) : A) =
      e.asIso.hom.hom (1 : A) := by
  obtain ⟨u, rfl⟩ := (autTensorUnitEquiv R H A).surjective e
  exact (congrArg (fun v : (coinvariants R H A)ˣ ↦ ((v : coinvariants R H A) : A))
    ((autTensorUnitEquiv R H A).symm_apply_apply u)).trans
      (mul_one ((u : coinvariants R H A) : A)).symm

end TauCeti.RelativeHopfModuleCat
