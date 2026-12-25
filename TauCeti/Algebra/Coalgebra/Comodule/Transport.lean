/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Shrink
public import TauCeti.Algebra.Coalgebra.Comodule.Cat
import TauCeti.Algebra.Coalgebra.Comodule.OfInjective

/-!
# Transporting comodules across linear equivalences

This file transports right comodule structures and their morphisms along `R`-linear
equivalences. This lets tensor products, unitors, associators, and duals use canonical linear
equivalences to move coactions between their underlying modules.

## Main declarations

* `TauCeti.Comodule.Transport`: the transported right-comodule structure on the target of a
  linear equivalence.
* `TauCeti.Comodule.transportHom`: transport a comodule morphism across linear equivalences on
  source and target.
* `TauCeti.Comodule.instShrink`: the transported comodule structure on the copy `Shrink M` of a
  comodule `M` in a smaller universe, with coaction computed by `TauCeti.Comodule.shrink_coact`.
* `TauCeti.Comodule.toShrink`: the canonical morphism from `M` to `Shrink M`, which is bijective
  (`TauCeti.Comodule.toShrink_bijective`).
* `TauCeti.Comodule.ofShrink`: the canonical morphism from `Shrink M` to `M`, inverse to
  `TauCeti.Comodule.toShrink`.
* `TauCeti.ComoduleCat.transport`: the bundled comodule obtained by transport.
* `TauCeti.ComoduleCat.transportIso`: the bundled isomorphism from the original comodule to
  its transport.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x y z

namespace Comodule

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N]

/-- The coaction obtained by transporting a right-comodule structure across a linear
equivalence `e : M ≃ₗ[R] N`.

It sends `n` to `(e ⊗ id) (ρ (e.symm n))`. -/
def transportCoact (e : M ≃ₗ[R] N) : N →ₗ[R] N ⊗[R] C :=
  TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ coact (R := R) (C := C) (M := M) ∘ₗ
    e.symm.toLinearMap

/-- The transported coaction evaluates as `(e ⊗ id) (ρ (e.symm n))`. -/
@[simp]
theorem transportCoact_apply (e : M ≃ₗ[R] N) (n : N) :
    transportCoact (R := R) (C := C) (M := M) (N := N) e n =
      TensorProduct.map e.toLinearMap LinearMap.id
        (coact (R := R) (C := C) (M := M) (e.symm n)) :=
  (rfl)

/-- Transporting along the identity linear equivalence leaves the coaction unchanged. -/
@[simp]
theorem transportCoact_refl :
    transportCoact (R := R) (C := C) (M := M) (N := M) (LinearEquiv.refl R M) =
      coact (R := R) (C := C) (M := M) := by
  ext m
  simp

/-- Transport a right-comodule structure across a linear equivalence.

If `M` is a right `C`-comodule and `e : M ≃ₗ[R] N`, then `N` becomes a right `C`-comodule by
the coaction `(e ⊗ id) ∘ ρ ∘ e.symm`. This definition is intentionally not a global
instance: the target module may carry several different coactions. -/
@[implicit_reducible]
def Transport (e : M ≃ₗ[R] N) : Comodule R C N :=
  ofInjective (transportCoact (C := C) e) e.symm.toLinearMap e.symm.injective
    (e.symm.rTensor (C ⊗[R] C)).injective (by
      ext n
      simp)

/-- The transported coaction is `(e ⊗ id) ∘ ρ ∘ e.symm`. -/
@[simp low]
theorem transport_coact (e : M ≃ₗ[R] N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    coact (R := R) (C := C) (M := N) =
      transportCoact (R := R) (C := C) (M := M) (N := N) e := by
  exact ofInjective_coact ..

/-- Pointwise form of `transport_coact`. -/
@[simp↓ low]
theorem transport_coact_apply (e : M ≃ₗ[R] N) (n : N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    coact (R := R) (C := C) (M := N) n =
      TensorProduct.map e.toLinearMap LinearMap.id
        (coact (R := R) (C := C) (M := M) (e.symm n)) := by
  rw [transport_coact, transportCoact_apply]

variable {P : Type y} [AddCommMonoid P] [Module R P]

/-- Transported coactions compose in the linear equivalence. -/
@[simp]
theorem transportCoact_trans (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) :
    transportCoact (R := R) (C := C) (M := M) (N := P) (e.trans f) =
      letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
      transportCoact (R := R) (C := C) (M := N) (N := P) f := by
  ext p
  simp only [transportCoact_apply, transport_coact_apply, TensorProduct.map_map,
    LinearMap.comp_id, LinearEquiv.coe_trans, LinearEquiv.symm_trans_apply]

/-- Transporting along the identity linear equivalence gives the original comodule
structure. -/
@[simp]
theorem transport_refl :
    Transport (R := R) (C := C) (M := M) (N := M) (LinearEquiv.refl R M) = ‹Comodule R C M› := by
  ext : 1
  rw [transport_coact, transportCoact_refl]

/-- Transporting along a composite linear equivalence is iterated transport. -/
theorem transport_trans (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) :
    Transport (R := R) (C := C) (M := M) (N := P) (e.trans f) =
      letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
      Transport (R := R) (C := C) (M := N) (N := P) f := by
  let : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
  ext : 1
  rw [transport_coact, transportCoact_trans, transport_coact]

/-- Transporting back along the inverse linear equivalence recovers the original comodule
structure. -/
@[simp]
theorem transport_symm (e : M ≃ₗ[R] N) :
    (letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e;
      Transport (R := R) (C := C) (M := N) (N := M) e.symm) = ‹Comodule R C M› := by
  rw [← transport_trans, LinearEquiv.self_trans_symm, transport_refl]

/-- The transported structure is a given comodule structure on the target exactly when the
linear equivalence intertwines the coaction of the source with that structure. -/
theorem transport_eq_iff (e : M ≃ₗ[R] N) (σ : Comodule R C N) :
    Transport (R := R) (C := C) (M := M) (N := N) e = σ ↔
      TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ coact (R := R) (C := C) (M := M) =
        σ.coact ∘ₗ e.toLinearMap := by
  rw [Comodule.ext_iff, transport_coact, transportCoact, ← LinearMap.comp_assoc,
    LinearEquiv.comp_toLinearMap_symm_eq]

variable {M' : Type y} {N' : Type z}
variable [AddCommMonoid M'] [Module R M'] [Comodule R C M']
variable [AddCommMonoid N'] [Module R N']

/-- Transport a comodule morphism across linear equivalences on source and target. -/
def transportHom (eM : M ≃ₗ[R] N) (eN : M' ≃ₗ[R] N') (f : Hom R C M M') :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) eM
    letI : Comodule R C N' := Transport (R := R) (C := C) (M := M') (N := N') eN
    Hom R C N N' := by
  letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) eM
  letI : Comodule R C N' := Transport (R := R) (C := C) (M := M') (N := N') eN
  exact
    { toLinearMap := eN.toLinearMap ∘ₗ f.toLinearMap ∘ₗ eM.symm.toLinearMap
      map_coact := by
        ext n
        simp [TensorProduct.map_map, LinearMap.comp_assoc, ← Hom.map_coact_apply] }

/-- Transporting a morphism has the conjugated underlying linear map. -/
@[simp]
theorem transportHom_toLinearMap (eM : M ≃ₗ[R] N) (eN : M' ≃ₗ[R] N') (f : Hom R C M M') :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) eM
    letI : Comodule R C N' := Transport (R := R) (C := C) (M := M') (N := N') eN
    (transportHom (R := R) (C := C) (M := M) (M' := M') (N := N) (N' := N') eM eN f).toLinearMap =
      eN.toLinearMap ∘ₗ f.toLinearMap ∘ₗ eM.symm.toLinearMap :=
  (rfl)

/-- Pointwise form of `transportHom_toLinearMap`. -/
@[simp]
theorem transportHom_apply (eM : M ≃ₗ[R] N) (eN : M' ≃ₗ[R] N') (f : Hom R C M M') (n : N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) eM
    letI : Comodule R C N' := Transport (R := R) (C := C) (M := M') (N := N') eN
    transportHom (R := R) (C := C) (M := M) (M' := M') (N := N) (N' := N') eM eN f n =
      eN (f (eM.symm n)) :=
  (rfl)

/-- Transporting the identity morphism gives the identity morphism. -/
@[simp↓]
theorem transportHom_id (e : M ≃ₗ[R] N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    transportHom (R := R) (C := C) (M := M) (M' := M) (N := N) (N' := N) e e
        (Comodule.Hom.id R C M) =
      Comodule.Hom.id R C N := by
  let : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
  ext n
  simp only [transportHom_apply, Comodule.Hom.id_apply, LinearEquiv.apply_symm_apply]

variable {P : Type*} {P' : Type*}
variable [AddCommMonoid P] [Module R P] [Comodule R C P]
variable [AddCommMonoid P'] [Module R P']

/-- Transporting morphisms preserves composition. -/
theorem transportHom_comp (eM : M ≃ₗ[R] N) (eM' : M' ≃ₗ[R] N') (eP : P ≃ₗ[R] P')
    (f : Hom R C M M') (g : Hom R C M' P) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) eM
    letI : Comodule R C N' := Transport (R := R) (C := C) (M := M') (N := N') eM'
    letI : Comodule R C P' := Transport (R := R) (C := C) (M := P) (N := P') eP
    transportHom (R := R) (C := C) (M := M) (M' := P) (N := N) (N' := P') eM eP
        (Comodule.Hom.comp g f) =
      Comodule.Hom.comp
        (transportHom (R := R) (C := C) (M := M') (M' := P) (N := N') (N' := P')
          eM' eP g)
        (transportHom (R := R) (C := C) (M := M) (M' := M') (N := N) (N' := N')
          eM eM' f) := by
  let : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) eM
  let : Comodule R C N' := Transport (R := R) (C := C) (M := M') (N := N') eM'
  let : Comodule R C P' := Transport (R := R) (C := C) (M := P) (N := P') eP
  ext n
  simp [transportHom_apply, Comodule.Hom.comp_apply]

/-- The forward morphism from a comodule to its transport along a linear equivalence. -/
def transportToHom (e : M ≃ₗ[R] N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    Hom R C M N :=
  letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
  { toLinearMap := e.toLinearMap
    map_coact := by
      ext m
      simp [transportCoact] }

/-- The inverse morphism from a transported comodule back to the original comodule. -/
def transportInvHom (e : M ≃ₗ[R] N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    Hom R C N M :=
  letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
  { toLinearMap := e.symm.toLinearMap
    map_coact := by
      ext n
      simp [transportCoact, TensorProduct.map_map] }

/-- The forward transport morphism has the original linear equivalence underneath. -/
@[simp]
theorem transportToHom_toLinearMap (e : M ≃ₗ[R] N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    (transportToHom (R := R) (C := C) (M := M) (N := N) e).toLinearMap =
      e.toLinearMap :=
  (rfl)

/-- The inverse transport morphism has the inverse linear equivalence underneath. -/
@[simp]
theorem transportInvHom_toLinearMap (e : M ≃ₗ[R] N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    (transportInvHom (R := R) (C := C) (M := M) (N := N) e).toLinearMap =
      e.symm.toLinearMap :=
  (rfl)

/-- Pointwise form of `transportToHom_toLinearMap`. -/
@[simp]
theorem transportToHom_apply (e : M ≃ₗ[R] N) (m : M) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    transportToHom (R := R) (C := C) (M := M) (N := N) e m = e m :=
  (rfl)

/-- Pointwise form of `transportInvHom_toLinearMap`. -/
@[simp]
theorem transportInvHom_apply (e : M ≃ₗ[R] N) (n : N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    transportInvHom (R := R) (C := C) (M := M) (N := N) e n = e.symm n :=
  (rfl)

/-- The inverse transport morphism is injective. -/
theorem transportInvHom_injective (e : M ≃ₗ[R] N) :
    letI : Comodule R C N := Transport (R := R) (C := C) (M := M) (N := N) e
    Function.Injective (transportInvHom (R := R) (C := C) (M := M) (N := N) e) :=
  e.symm.injective

section Shrink

variable (R C M) [Small.{y} M]

/-- The copy `Shrink M` of a comodule `M` in a smaller universe is a comodule, by transport. -/
noncomputable instance instShrink : Comodule R C (Shrink.{y} M) :=
  Transport (R := R) (C := C) (Shrink.linearEquiv R M).symm

/-- The coaction on `Shrink M` is transported from that on `M`. -/
@[simp]
theorem shrink_coact :
    coact (R := R) (C := C) (M := Shrink.{y} M) =
      transportCoact (R := R) (C := C) (Shrink.linearEquiv R M).symm :=
  transport_coact _

/-- Pointwise form of `shrink_coact`. -/
@[simp↓]
theorem shrink_coact_apply (x : Shrink.{y} M) :
    coact (R := R) (C := C) x =
      TensorProduct.map (Shrink.linearEquiv R M).symm.toLinearMap LinearMap.id
        (coact (R := R) (C := C) (Shrink.linearEquiv R M x)) :=
  transport_coact_apply _ x

/-- The canonical morphism from a comodule to its copy in a smaller universe. It is an isomorphism
by `TauCeti.Comodule.toShrink_bijective`. -/
noncomputable def toShrink : Hom R C M (Shrink.{y} M) :=
  transportToHom (R := R) (C := C) (Shrink.linearEquiv R M).symm

/-- The canonical morphism to `Shrink M` has the canonical linear equivalence underneath. -/
@[simp]
theorem toShrink_toLinearMap :
    (toShrink R C M).toLinearMap = (Shrink.linearEquiv.{y} R M).symm.toLinearMap :=
  transportToHom_toLinearMap _

/-- Pointwise form of `toShrink_toLinearMap`. -/
@[simp]
theorem toShrink_apply (m : M) : toShrink R C M m = (Shrink.linearEquiv.{y} R M).symm m :=
  transportToHom_apply _ m

/-- A comodule is isomorphic to its copy in a smaller universe. -/
theorem toShrink_bijective : Function.Bijective (toShrink.{u, v, w, y} R C M) := by
  rw [funext (toShrink_apply R C M)]
  exact (Shrink.linearEquiv R M).symm.bijective

/-- The canonical morphism to a comodule from its copy in a smaller universe. It is inverse to
`TauCeti.Comodule.toShrink`. -/
noncomputable def ofShrink : Hom R C (Shrink.{y} M) M :=
  transportInvHom (R := R) (C := C) (Shrink.linearEquiv R M).symm

/-- The canonical morphism from `Shrink M` has the canonical linear equivalence underneath. -/
@[simp]
theorem ofShrink_toLinearMap :
    (ofShrink R C M).toLinearMap = (Shrink.linearEquiv.{y} R M).toLinearMap :=
  transportInvHom_toLinearMap _

/-- Pointwise form of `ofShrink_toLinearMap`. -/
@[simp]
theorem ofShrink_apply (x : Shrink.{y} M) : ofShrink R C M x = Shrink.linearEquiv.{y} R M x :=
  transportInvHom_apply _ x

/-- The canonical morphism from `Shrink M` to `M` is bijective. -/
theorem ofShrink_bijective : Function.Bijective (ofShrink.{u, v, w, y} R C M) := by
  rw [funext (ofShrink_apply R C M)]
  exact (Shrink.linearEquiv R M).bijective

/-- Going to `Shrink M` and back is the identity. -/
@[simp]
theorem ofShrink_comp_toShrink :
    (ofShrink.{u, v, w, y} R C M).comp (toShrink R C M) = Hom.id R C M := by
  ext m
  simp only [Hom.comp_apply, toShrink_apply, ofShrink_apply, LinearEquiv.apply_symm_apply,
    Hom.id_apply]

/-- Going from `Shrink M` to `M` and back is the identity. -/
@[simp]
theorem toShrink_comp_ofShrink :
    (toShrink R C M).comp (ofShrink R C M) = Hom.id R C (Shrink.{y} M) := by
  ext x
  simp only [Hom.comp_apply, toShrink_apply, ofShrink_apply, LinearEquiv.symm_apply_apply,
    Hom.id_apply]

end Shrink

end Comodule

namespace ComoduleCat

variable (R : Type u) [CommSemiring R]
variable (C : Type v) [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
variable {N : Type x} [AddCommMonoid N] [Module R N]

/-- Bundle the transport of a comodule structure across a linear equivalence. -/
@[expose, implicit_reducible]
def transport (e : M ≃ₗ[R] N) : ComoduleCat.{u, v, x} R C where
  carrier := N
  instComodule := Comodule.Transport (R := R) (C := C) (M := M) (N := N) e

/-- The coaction on `ComoduleCat.transport` is the transported coaction. -/
@[simp]
theorem transport_coact (e : M ≃ₗ[R] N) :
    Comodule.coact (R := R) (C := C) (M := transport R C e) =
      Comodule.transportCoact (R := R) (C := C) (M := M) (N := N) e :=
  Comodule.transport_coact e

variable {N₀ : Type w} [AddCommMonoid N₀] [Module R N₀]

/-- The categorical isomorphism from a comodule to its transport along a linear equivalence. -/
def transportIso (e : M ≃ₗ[R] N₀) : of R C M ≅ transport R C e :=
  isoOfLinearEquiv R C (M := of R C M) (N := transport R C e) e (by
    ext m
    simp [Comodule.transportCoact])

/-- The transport isomorphism has the original linear equivalence as its forward map. -/
@[simp]
theorem transportIso_hom_toLinearMap (e : M ≃ₗ[R] N₀) :
    ((transportIso (R := R) (C := C) e).hom).toLinearMap = e.toLinearMap :=
  (rfl)

/-- The transport isomorphism has the inverse linear equivalence as its inverse map. -/
@[simp]
theorem transportIso_inv_toLinearMap (e : M ≃ₗ[R] N₀) :
    ((transportIso (R := R) (C := C) e).inv).toLinearMap = e.symm.toLinearMap :=
  (rfl)

/-- The forward map of the transport isomorphism applies as the original linear equivalence. -/
@[simp↓]
theorem transportIso_hom_apply (e : M ≃ₗ[R] N₀) (m : M) :
    (transportIso (R := R) (C := C) e).hom m = e m :=
  (rfl)

/-- The inverse map of the transport isomorphism applies as the inverse linear equivalence. -/
@[simp↓]
theorem transportIso_inv_apply (e : M ≃ₗ[R] N₀) (n : N₀) :
    (transportIso (R := R) (C := C) e).inv n = e.symm n :=
  (rfl)

end ComoduleCat

end TauCeti
