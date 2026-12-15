/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Comodules over a coalgebra

This file defines right comodules over an `R`-coalgebra `C` and their morphisms. A right
comodule is an `R`-module `M` equipped with a coaction `ρ : M →ₗ[R] M ⊗[R] C` satisfying
the usual coassociativity and counit identities.

Representations of an affine group scheme represented by a Hopf algebra are comodules over its
coordinate Hopf algebra. The file provides the core definition, the regular right comodule of a
coalgebra over itself, and the basic morphism API.

## Main definitions

* `TauCeti.Comodule`: a right comodule over a coalgebra.
* `TauCeti.Comodule.Hom`: morphisms of comodules.
* `TauCeti.Comodule.instSelf`: the regular right comodule of a coalgebra over itself.
* `TauCeti.Comodule.coactComponent`: the component of a coaction selected by a linear
  functional on the coalgebra.
* `TauCeti.Comodule.leftTensor`: for a comodule `N` and a module `M`, the comodule structure on
  `M ⊗[R] N` given by the coaction of `N` on the second factor, with coaction
  `TauCeti.Comodule.leftTensorCoact`; `TauCeti.Comodule.Hom.leftTensorMap` is its functoriality.

## References

This follows the standard definition of a right comodule over a coalgebra; see for example Sweedler,
*Hopf Algebras*, Chapter 2.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x

/-- A right comodule over an `R`-coalgebra `C`.

The coaction is written as a linear map `coact : M →ₗ[R] M ⊗[R] C`. The coassociativity law
says that coacting twice on the `M` component agrees with coacting once and then
comultiplying the `C` component. The counit law says that applying the coalgebra counit to
the `C` component recovers the original vector, under the canonical `M ⊗ R` presentation. -/
class Comodule (R : Type u) (C : Type v) (M : Type w) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] where
  /-- The coaction of a right comodule. -/
  coact : M →ₗ[R] M ⊗[R] C
  /-- Coassociativity of the right coaction. -/
  coassoc :
    TensorProduct.assoc R M C C ∘ₗ coact.rTensor C ∘ₗ coact =
      Coalgebra.comul.lTensor M ∘ₗ coact
  /-- The right counit law for the coaction. -/
  lTensor_counit_comp_coact :
    Coalgebra.counit.lTensor M ∘ₗ coact = (TensorProduct.mk R M R).flip 1

namespace Comodule

attribute [simp] Comodule.lTensor_counit_comp_coact

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M]

/-- Two right-comodule structures are equal when their coactions are equal. -/
@[ext]
theorem ext {rho sigma : Comodule R C M} (h : rho.coact = sigma.coact) : rho = sigma := by
  cases rho
  cases sigma
  cases h
  rfl

variable [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- Coassociativity of the coaction, as an equality of linear maps. -/
@[simp]
theorem coact_coassoc :
    TensorProduct.assoc R M C C ∘ₗ (coact (R := R) (C := C) (M := M)).rTensor C ∘ₗ
        coact (R := R) (C := C) (M := M) =
      Coalgebra.comul.lTensor M ∘ₗ coact (R := R) (C := C) (M := M) :=
  Comodule.coassoc

/-- Coassociativity of the coaction, evaluated at a vector. -/
@[simp]
theorem coassoc_apply (m : M) :
    TensorProduct.assoc R M C C
        ((coact (R := R) (C := C) (M := M)).rTensor C (coact m)) =
      Coalgebra.comul.lTensor M (coact m) :=
  LinearMap.congr_fun (coact_coassoc (R := R) (C := C) (M := M)) m

/-- The counit law of the coaction, evaluated at a vector. -/
@[simp]
theorem lTensor_counit_coact (m : M) :
    Coalgebra.counit.lTensor M (coact (R := R) (C := C) (M := M) m) = m ⊗ₜ[R] 1 :=
  LinearMap.congr_fun (Comodule.lTensor_counit_comp_coact (R := R) (C := C) (M := M)) m

/-- Coassociativity of the coaction with the inverse associator, evaluated at a vector. -/
@[simp]
theorem coassoc_symm_apply (m : M) :
    (TensorProduct.assoc R M C C).symm
        (Coalgebra.comul.lTensor M (coact (R := R) (C := C) (M := M) m)) =
      (coact (R := R) (C := C) (M := M)).rTensor C (coact m) := by
  rw [(TensorProduct.assoc R M C C).symm_apply_eq, coassoc_apply]

/-- Coassociativity of the coaction with the inverse associator, as an equality of linear
maps. -/
@[simp]
theorem coact_coassoc_symm :
    (TensorProduct.assoc R M C C).symm ∘ₗ Coalgebra.comul.lTensor M ∘ₗ
        coact (R := R) (C := C) (M := M) =
      (coact (R := R) (C := C) (M := M)).rTensor C ∘ₗ coact (R := R) (C := C) (M := M) :=
  LinearMap.ext coassoc_symm_apply

/-- Coassociativity of a coaction `m ↦ ∑ m₀ ⊗ m₁`, read through three linear maps:
`∑ e(m₀) ⊗ f(m₁) ⊗ g(m₂)` may be computed by first applying `g` to the coefficients `m₁` of `m`,
and then `e ⊗ f` to the coaction of `m₀`. -/
theorem lTensor_map_comp_comul_rTensor_coact {D E M' : Type*} [AddCommMonoid D] [Module R D]
    [AddCommMonoid E] [Module R E] [AddCommMonoid M'] [Module R M']
    (e : M →ₗ[R] M') (f : C →ₗ[R] D) (g : C →ₗ[R] E) (m : M) :
    (TensorProduct.map f g ∘ₗ Coalgebra.comul).lTensor M' (e.rTensor C (coact m)) =
      TensorProduct.assoc R M' D E
        ((TensorProduct.map e f ∘ₗ coact).rTensor E (g.lTensor M (coact m))) := by
  have h₁ (s : M ⊗[R] C) : (TensorProduct.map e f ∘ₗ coact).rTensor E (g.lTensor M s) =
      TensorProduct.map (TensorProduct.map e f) g ((coact (R := R) (C := C)).rTensor C s) := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.map_rTensor]
  have h₂ (s : M ⊗[R] C) : (TensorProduct.map f g ∘ₗ Coalgebra.comul).lTensor M' (e.rTensor C s) =
      TensorProduct.map e (TensorProduct.map f g) (Coalgebra.comul.lTensor M s) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.map_lTensor]
  rw [h₁, h₂, ← TensorProduct.map_map_assoc, coassoc_apply]

/-- Contracting the coaction against the counit recovers the vector. -/
theorem rid_lTensor_counit_coact (m : M) :
    TensorProduct.rid R M (Coalgebra.counit.lTensor M (coact (R := R) (C := C) (M := M) m)) =
      m := by
  rw [lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]

/-- The coaction is injective: contracting against the counit is a left inverse. -/
theorem coact_injective : Function.Injective (coact (R := R) (C := C) (M := M)) :=
  Function.LeftInverse.injective
    (g := fun t ↦ TensorProduct.rid R M (Coalgebra.counit.lTensor M t)) rid_lTensor_counit_coact

/-- Two vectors have the same coaction exactly when they are equal. -/
@[simp]
theorem coact_inj {m n : M} :
    coact (R := R) (C := C) (M := M) m = coact n ↔ m = n :=
  coact_injective.eq_iff

/-- The coaction of a vector vanishes exactly when the vector is zero. -/
@[simp]
theorem coact_eq_zero {m : M} : coact (R := R) (C := C) (M := M) m = 0 ↔ m = 0 :=
  (coact (R := R) (C := C) (M := M)).map_eq_zero_iff coact_injective

/-- The coaction vanishes exactly on a subsingleton module. -/
theorem coact_eq_zero_iff : coact (R := R) (C := C) (M := M) = 0 ↔ Subsingleton M := by
  refine ⟨fun h ↦ ⟨fun m n ↦ ?_⟩, fun _ ↦ Subsingleton.elim _ _⟩
  rw [← coact_inj (R := R) (C := C), h, LinearMap.zero_apply, LinearMap.zero_apply]

/-! ## Components selected by linear functionals -/

/-- Taking a tensor component commutes with a coaction on the other factor. -/
theorem coact_comp_tensorComponent (phi : C →ₗ[R] R) :
    coact (R := R) (C := C) (M := M) ∘ₗ
        _root_.LinearMap.tensorComponent (R := R) (M := M) phi =
      _root_.LinearMap.tensorComponent (R := R) (M := M ⊗[R] C) phi ∘ₗ
        (coact (R := R) (C := C) (M := M)).rTensor C := by
  refine TensorProduct.ext' fun m c => ?_
  simp

/-- The component of a coaction selected by a linear functional on the coalgebra. -/
noncomputable def coactComponent (phi : C →ₗ[R] R) : M →ₗ[R] M :=
  _root_.LinearMap.tensorComponent (R := R) (M := M) phi ∘ₗ
    coact (R := R) (C := C) (M := M)

theorem coactComponent_apply (phi : C →ₗ[R] R) (m : M) :
    coactComponent (R := R) (C := C) (M := M) phi m =
      _root_.LinearMap.tensorComponent (R := R) (M := M) phi (coact m) :=
  by rw [coactComponent, LinearMap.coe_comp, Function.comp_apply]

/-- The coaction of a component: `ρ (∑ m₀ φ(m₁)) = ∑ m₀ ⊗ m₁ φ(m₂)`, that is, the coaction
followed by the right contraction of the comultiplication with `φ`. -/
theorem coact_coactComponent (phi : C →ₗ[R] R) (m : M) :
    coact (coactComponent (R := R) (C := C) (M := M) phi m) =
      (_root_.LinearMap.tensorComponent phi ∘ₗ Coalgebra.comul).lTensor M (coact m) := by
  rw [coactComponent_apply, ← _root_.LinearMap.tensorComponent_rTensor,
    ← coassoc_symm_apply, _root_.LinearMap.tensorComponent_assoc_symm,
    LinearMap.lTensor_comp_apply]

/-- A component applied to the first factor of a coaction: `∑ m₀ φ(m₁) ⊗ m₂`, that is, the
coaction followed by the left contraction of the comultiplication with `φ`. -/
theorem rTensor_coactComponent_coact (phi : C →ₗ[R] R) (m : M) :
    (coactComponent (R := R) (C := C) (M := M) phi).rTensor C (coact m) =
      (TensorProduct.lid R C ∘ₗ phi.rTensor C ∘ₗ Coalgebra.comul).lTensor M (coact m) := by
  rw [coactComponent, LinearMap.rTensor_comp_apply,
    ← coassoc_symm_apply, _root_.LinearMap.rTensor_tensorComponent_assoc_symm,
    ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc]

/-- Coassociativity read off by two linear functionals on the coalgebra. -/
theorem coactComponent_coactComponent (phi psi : C →ₗ[R] R) (m : M) :
    coactComponent (R := R) (C := C) (M := M) phi
        (coactComponent (R := R) (C := C) (M := M) psi m) =
      coactComponent (R := R) (C := C) (M := M)
        (phi ∘ₗ _root_.LinearMap.tensorComponent psi ∘ₗ Coalgebra.comul) m := by
  have hcoact := congr($(coact_comp_tensorComponent (R := R) (C := C) (M := M) psi)
    (coact (R := R) (C := C) (M := M) m))
  simp only [LinearMap.comp_apply] at hcoact
  have hpair := congr($(_root_.LinearMap.tensorComponent_comp_tensorComponent
    (R := R) (M := M) phi psi)
      ((coact (R := R) (C := C) (M := M)).rTensor C (coact m)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hpair
  rw [coactComponent_apply, coactComponent_apply, hcoact, hpair, coassoc_apply,
    coactComponent_apply]
  simpa only [LinearMap.id_apply, LinearMap.lTensor_def, LinearMap.comp_assoc] using
    _root_.LinearMap.tensorComponent_map (phi ∘ₗ _root_.LinearMap.tensorComponent psi)
      LinearMap.id Coalgebra.comul (coact (R := R) (C := C) m)

variable (R C) in
/-- The regular right comodule of a coalgebra over itself, with coaction given by the
coalgebra comultiplication. -/
instance instSelf : Comodule R C C where
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  lTensor_counit_comp_coact := Coalgebra.lTensor_counit_comp_comul

/-- The coaction of the regular right comodule is the coalgebra comultiplication. -/
@[simp]
theorem instSelf_coact :
    coact (R := R) (C := C) (M := C) = Coalgebra.comul :=
  rfl

/-- A morphism of right comodules over a fixed coalgebra. -/
structure Hom (R : Type u) (C : Type v) (M : Type w) (N : Type x) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M]
    [Comodule R C M] [AddCommMonoid N] [Module R N] [Comodule R C N]
    extends M →ₗ[R] N where
  /-- A comodule morphism commutes with the two coactions. -/
  map_coact :
    TensorProduct.map toLinearMap LinearMap.id ∘ₗ coact (R := R) (C := C) (M := M) =
      coact (R := R) (C := C) (M := N) ∘ₗ toLinearMap

namespace Hom

variable {P Q : Type*}
variable [AddCommMonoid P] [Module R P] [Comodule R C P]
variable [AddCommMonoid Q] [Module R Q] [Comodule R C Q]

instance funLike : FunLike (Hom R C M N) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    have hlin : f.toLinearMap = g.toLinearMap := LinearMap.ext fun m => congr_fun h m
    cases f
    cases g
    cases hlin
    rfl

/-- Comodule morphisms are linear maps, so Mathlib's generic linearity lemmas apply. -/
instance instLinearMapClass : LinearMapClass (Hom R C M N) R M N where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- See Note [custom simps projection]. -/
def Simps.apply (f : Hom R C M N) : M → N :=
  f

initialize_simps_projections Hom (toFun → apply)

@[simp]
theorem coe_mk {f : M →ₗ[R] N} (h) : ((⟨f, h⟩ : Hom R C M N) : M → N) = f :=
  rfl

@[simp]
theorem coe_toLinearMap (f : Hom R C M N) : ⇑f.toLinearMap = f :=
  rfl

/-- Coercing a comodule morphism to a linear map gives its underlying linear map. -/
@[simp]
theorem ofClass_eq_toLinearMap (f : Hom R C M N) : (f : M →ₗ[R] N) = f.toLinearMap :=
  rfl

/-- A comodule morphism is determined by its underlying linear map. -/
theorem toLinearMap_injective :
    Function.Injective (Hom.toLinearMap : Hom R C M N → M →ₗ[R] N) := by
  intro f g h
  apply DFunLike.coe_injective
  rw [← coe_toLinearMap f, ← coe_toLinearMap g, h]

/-- Two comodule morphisms are equal when their underlying functions are equal. -/
@[ext]
theorem ext {f g : Hom R C M N} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- A comodule morphism commutes with coactions, as an equality of linear maps. -/
@[simp]
theorem map_coact_eq (f : Hom R C M N) :
    TensorProduct.map f.toLinearMap LinearMap.id ∘ₗ coact (R := R) (C := C) (M := M) =
      coact (R := R) (C := C) (M := N) ∘ₗ f.toLinearMap :=
  f.map_coact

/-- A comodule morphism commutes with coactions, evaluated at a vector. -/
@[simp]
theorem map_coact_apply (f : Hom R C M N) (m : M) :
    TensorProduct.map f.toLinearMap LinearMap.id (coact (R := R) (C := C) (M := M) m) =
      coact (R := R) (C := C) (M := N) (f m) :=
  LinearMap.congr_fun (map_coact_eq f) m

/-- Comodule morphisms preserve the vectors `m` with `∑ m₀ ⊗ g(m₁) = m ⊗ χ`: the image of a
vector spanning a line stable under a subgroup spans a line on which the subgroup acts through the
same character. -/
theorem lTensor_coact_apply_eq_tmul {E : Type*} [AddCommMonoid E] [Module R E] (φ : Hom R C M N)
    {g : C →ₗ[R] E} {m : M} {χ : E} (h : g.lTensor M (coact m) = m ⊗ₜ[R] χ) :
    g.lTensor N (coact (φ m)) = φ m ⊗ₜ[R] χ := by
  have hφ : g.lTensor N ∘ₗ TensorProduct.map φ.toLinearMap LinearMap.id =
      TensorProduct.map φ.toLinearMap LinearMap.id ∘ₗ g.lTensor M := by
    rw [LinearMap.lTensor_comp_map, LinearMap.map_comp_lTensor, LinearMap.comp_id,
      LinearMap.id_comp]
  rw [← φ.map_coact_apply, ← LinearMap.comp_apply, hφ, LinearMap.comp_apply, h,
    TensorProduct.map_tmul, LinearMap.id_apply, Hom.coe_toLinearMap]

/-- A comodule morphism commutes with taking a coaction component. -/
@[simp]
theorem map_coactComponent (f : Hom R C M N) (φ : C →ₗ[R] R) (m : M) :
    f (coactComponent φ m) = coactComponent φ (f m) := by
  rw [coactComponent_apply, coactComponent_apply, ← f.map_coact_apply]
  simp only [LinearMap.tensorComponent_map, LinearMap.comp_id, coe_toLinearMap]

variable (R C M) in
/-- The identity morphism of a right comodule. -/
@[expose, simps! -isSimp] def id : Hom R C M M where
  toLinearMap := LinearMap.id
  map_coact := by
    ext m
    simp

/-- Composition of right-comodule morphisms. -/
@[expose, simps!] def comp (g : Hom R C N P) (f : Hom R C M N) : Hom R C M P where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_coact := by
    ext m
    calc
      TensorProduct.map (g.toLinearMap ∘ₗ f.toLinearMap) LinearMap.id
          (coact (R := R) (C := C) (M := M) m)
        = TensorProduct.map g.toLinearMap LinearMap.id
            (TensorProduct.map f.toLinearMap LinearMap.id
              (coact (R := R) (C := C) (M := M) m)) := by
          simpa using (TensorProduct.map_map g.toLinearMap LinearMap.id f.toLinearMap
            LinearMap.id (coact (R := R) (C := C) (M := M) m)).symm
      _ = coact (R := R) (C := C) (M := P) (g (f m)) := by
          rw [map_coact_apply f, map_coact_apply g]

/-- The underlying linear map of the identity morphism is the identity linear map. -/
@[simp]
theorem id_toLinearMap : (id R C M).toLinearMap = LinearMap.id := rfl

/-- The underlying linear map of a composition is the composition of the underlying linear
maps. -/
@[simp]
theorem comp_toLinearMap (g : Hom R C N P) (f : Hom R C M N) :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

/-- The underlying function of a composition is the composition of the underlying functions. -/
@[simp]
theorem coe_comp (g : Hom R C N P) (f : Hom R C M N) : ⇑(g.comp f) = g ∘ f := rfl

/-- The identity morphism is a left identity for composition of comodule morphisms. -/
theorem id_comp (f : Hom R C M N) : comp (id R C N) f = f := by
  ext m
  simp only [comp_apply, id_apply]

/-- The identity morphism is a right identity for composition of comodule morphisms. -/
theorem comp_id (f : Hom R C M N) : comp f (id R C M) = f := by
  ext m
  simp only [comp_apply, id_apply]

@[simp]
theorem comp_assoc (h : Hom R C P Q) (g : Hom R C N P) (f : Hom R C M N) :
    comp (comp h g) f = comp h (comp g f) := by
  ext m
  rfl

end Hom

end Comodule

namespace Comodule

/-! ### A module tensored with a comodule -/

open TensorProduct LinearMap

variable {R : Type*} {C : Type*} {M : Type*} {N : Type*} {M' : Type*} {N' : Type*}
variable [CommSemiring R] [AddCommMonoid C] [Module R C]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
variable [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- **Intertwining on the second factor.** If a linear map `v : N → N'` intertwines linear maps
`ρ : N → N ⊗ C` and `ρ' : N' → N' ⊗ C`, then for every linear map `u : M → M'` the map `u ⊗ v`
intertwines `ρ` and `ρ'` applied to the second factor and followed by reassociation. -/
theorem assoc_symm_comp_lTensor_comp_map {ρ : N →ₗ[R] N ⊗[R] C} {ρ' : N' →ₗ[R] N' ⊗[R] C}
    (u : M →ₗ[R] M') {v : N →ₗ[R] N'} (h : ρ' ∘ₗ v = v.rTensor C ∘ₗ ρ) :
    (TensorProduct.assoc R M' N' C).symm.toLinearMap ∘ₗ ρ'.lTensor M' ∘ₗ TensorProduct.map u v =
      (TensorProduct.map u v).rTensor C ∘ₗ
        (TensorProduct.assoc R M N C).symm.toLinearMap ∘ₗ ρ.lTensor M := by
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [comp_apply, map_tmul, lTensor_tmul, LinearEquiv.coe_toLinearMap,
    ← LinearMap.comp_apply ρ' v, h]
  induction ρ n using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul a c => simp

variable [Coalgebra R C] [Comodule R C N] [Comodule R C N']

variable (R C M N) in
/-- The coaction on `M ⊗[R] N` of a comodule `N` with module coefficients `M`: the coaction of
`N` on the second factor followed by reassociation, `m ⊗ n ↦ ∑ (m ⊗ n₀) ⊗ n₁`. For the regular
comodule `N = C` it is the cofree coaction. -/
@[expose] noncomputable def leftTensorCoact : M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] C :=
  (TensorProduct.assoc R M N C).symm.toLinearMap ∘ₗ (coact (R := R) (C := C) (M := N)).lTensor M

/-- The coaction `leftTensorCoact` is the coaction of `N` on the second factor followed by
reassociation. -/
theorem leftTensorCoact_def :
    leftTensorCoact R C M N = (TensorProduct.assoc R M N C).symm.toLinearMap ∘ₗ
      (coact (R := R) (C := C) (M := N)).lTensor M :=
  (rfl)

/-- The coaction `leftTensorCoact` on a simple tensor. -/
@[simp]
theorem leftTensorCoact_tmul (m : M) (n : N) :
    leftTensorCoact R C M N (m ⊗ₜ n) =
      (TensorProduct.assoc R M N C).symm (m ⊗ₜ coact (R := R) (C := C) (M := N) n) := by
  simp [leftTensorCoact]

/-- Coassociativity of `leftTensorCoact`, from that of the coaction of `N`. -/
theorem leftTensorCoact_coassoc :
    TensorProduct.assoc R (M ⊗[R] N) C C ∘ₗ (leftTensorCoact R C M N).rTensor C ∘ₗ
        leftTensorCoact R C M N =
      Coalgebra.comul.lTensor (M ⊗[R] N) ∘ₗ leftTensorCoact R C M N := by
  -- Applying the coaction twice is `id ⊗ ((ρ ⊗ id) ∘ ρ)` up to reassociation.
  have hassoc : TensorProduct.assoc R (M ⊗[R] N) C C ∘ₗ (leftTensorCoact R C M N).rTensor C ∘ₗ
        leftTensorCoact R C M N =
      (TensorProduct.assoc R M N (C ⊗[R] C)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor M (TensorProduct.assoc R N C C ∘ₗ
          (coact (R := R) (C := C) (M := N)).rTensor C ∘ₗ coact (R := R) (C := C) (M := N)) := by
    refine TensorProduct.ext' fun m n ↦ ?_
    simp only [comp_apply, leftTensorCoact_tmul, LinearEquiv.coe_toLinearMap, lTensor_tmul]
    induction coact (R := R) (C := C) (M := N) n using TensorProduct.inductionOn with
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul a b =>
      simp only [assoc_symm_tmul, rTensor_tmul, leftTensorCoact_tmul]
      induction coact (R := R) (C := C) (M := N) a using TensorProduct.inductionOn with
      | add x y hx hy => simp only [tmul_add, map_add, add_tmul, hx, hy]
      | tmul p q => simp [assoc_symm_tmul, assoc_tmul]
  have h := TensorProduct.map_map_comp_assoc_symm_eq (LinearMap.id : M →ₗ[R] M)
    (LinearMap.id : N →ₗ[R] N) (Coalgebra.comul (R := R) (A := C))
  simp only [← lTensor_def, lTensor_id] at h
  rw [hassoc, Comodule.coassoc, leftTensorCoact, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc,
    ← LinearMap.lTensor_comp]

/-- The counit law of `leftTensorCoact`, from that of the coaction of `N`. -/
theorem lTensor_counit_comp_leftTensorCoact :
    Coalgebra.counit.lTensor (M ⊗[R] N) ∘ₗ leftTensorCoact R C M N =
      (TensorProduct.mk R (M ⊗[R] N) R).flip 1 := by
  have h := TensorProduct.map_map_comp_assoc_symm_eq (LinearMap.id : M →ₗ[R] M)
    (LinearMap.id : N →ₗ[R] N) (Coalgebra.counit (R := R) (A := C))
  simp only [← lTensor_def, lTensor_id] at h
  rw [leftTensorCoact, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
    Comodule.lTensor_counit_comp_coact]
  refine TensorProduct.ext' fun m n ↦ ?_
  simp

/-- **Functoriality of `leftTensorCoact`.** For a linear map `u : M → M'` and a comodule
morphism `v : N → N'`, the map `u ⊗ v` intertwines the coactions `leftTensorCoact`. -/
theorem leftTensorCoact_comp_map (u : M →ₗ[R] M') (v : Hom R C N N') :
    leftTensorCoact R C M' N' ∘ₗ TensorProduct.map u v.toLinearMap =
      (TensorProduct.map u v.toLinearMap).rTensor C ∘ₗ leftTensorCoact R C M N := by
  simpa only [leftTensorCoact_def, LinearMap.comp_assoc] using
    assoc_symm_comp_lTensor_comp_map u (by rw [LinearMap.rTensor_def]; exact v.map_coact_eq.symm)

variable (R C M N) in
/-- The comodule structure on `M ⊗[R] N`, for a comodule `N` and a module `M`, with coaction
`TauCeti.Comodule.leftTensorCoact`: the coaction of `N` on the second factor.

It is not an instance, since `M ⊗[R] N` can carry other coactions. -/
@[expose, implicit_reducible]
noncomputable def leftTensor : Comodule R C (M ⊗[R] N) where
  coact := leftTensorCoact R C M N
  coassoc := leftTensorCoact_coassoc
  lTensor_counit_comp_coact := lTensor_counit_comp_leftTensorCoact

/-- The coaction of `TauCeti.Comodule.leftTensor` is `TauCeti.Comodule.leftTensorCoact`. It has
low priority, so that the coaction lemmas of structures defined through `leftTensor` apply
first. -/
@[simp low]
theorem leftTensor_coact :
    letI := leftTensor R C M N
    coact (R := R) (C := C) (M := M ⊗[R] N) = leftTensorCoact R C M N :=
  (rfl)

/-- **Functoriality of `leftTensor`.** For a linear map `u : M → M'` and a comodule morphism
`v : N → N'`, the map `u ⊗ v` as a morphism of the comodules `TauCeti.Comodule.leftTensor`. -/
noncomputable def Hom.leftTensorMap (u : M →ₗ[R] M') (v : Hom R C N N') :
    @Hom R C (M ⊗[R] N) (M' ⊗[R] N') _ _ _ _ _ _ (leftTensor R C M N) _ _
      (leftTensor R C M' N') :=
  @Hom.mk R C (M ⊗[R] N) (M' ⊗[R] N') _ _ _ _ _ _ (leftTensor R C M N) _ _
    (leftTensor R C M' N') (TensorProduct.map u v.toLinearMap)
    (by rw [← LinearMap.rTensor_def]; exact (leftTensorCoact_comp_map u v).symm)

/-- The morphism `Hom.leftTensorMap u v` is `u ⊗ v`. -/
@[simp]
theorem Hom.leftTensorMap_apply (u : M →ₗ[R] M') (v : Hom R C N N') (t : M ⊗[R] N) :
    Hom.leftTensorMap u v t = TensorProduct.map u v.toLinearMap t :=
  (rfl)

end Comodule

end TauCeti
