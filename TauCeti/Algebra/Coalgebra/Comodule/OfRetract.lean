/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.OfSurjective

/-!
# Comodule structures on linear retracts

Let `M` be a right comodule over a coalgebra `C`, and let `N` be a module which is a retract of `M`
by linear maps `i : N → M` and `r : M → N`. If the idempotent `i ∘ r` of `M` commutes with the
coaction, then `N` is a comodule, and `i` and `r` are morphisms of comodules. In particular the
image of an idempotent endomorphism of a comodule is a comodule. No flatness of `C` is needed.

## Main definitions

* `TauCeti.Comodule.ofRetract`: the comodule structure on `N`.
* `TauCeti.Comodule.ofRetractι`, `TauCeti.Comodule.ofRetractProj`: the maps `i` and `r` as
  morphisms of comodules.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C M N : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] [AddCommMonoid N] [Module R N]

variable (i : N →ₗ[R] M) (r : M →ₗ[R] N) (hri : r ∘ₗ i = LinearMap.id)
  (h : TensorProduct.map (i ∘ₗ r) LinearMap.id ∘ₗ coact (R := R) (C := C) = coact ∘ₗ i ∘ₗ r)

include hri h in
/-- The compatibility with the coaction that defines `TauCeti.Comodule.ofRetract`. -/
private theorem map_comp_coact_of_retract :
    TensorProduct.map r LinearMap.id ∘ₗ coact (R := R) (C := C) =
      (TensorProduct.map r LinearMap.id ∘ₗ coact ∘ₗ i) ∘ₗ r := by
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← h, ← LinearMap.comp_assoc,
    ← TensorProduct.map_comp, LinearMap.id_comp, ← LinearMap.comp_assoc r i r, hri,
    LinearMap.id_comp]

/-- The comodule structure on a module `N` which is a retract of a comodule `M` by linear maps `i`
and `r`, when the idempotent `i ∘ r` of `M` commutes with the coaction. It is not an instance,
because a module can carry many coactions. -/
@[implicit_reducible]
def ofRetract : Comodule R C N :=
  ofSurjective r (Function.RightInverse.surjective (LinearMap.congr_fun hri)) _
    (map_comp_coact_of_retract i r hri h)

-- This is not `@[simp]`, because `simp` proves it by `ofSurjective_coact`.
/-- The coaction of `TauCeti.Comodule.ofRetract`. -/
theorem ofRetract_coact :
    letI := ofRetract i r hri h
    coact (R := R) (C := C) (M := N) = TensorProduct.map r LinearMap.id ∘ₗ coact ∘ₗ i :=
  (rfl)

/-- The projection to a retract, as a morphism of comodules to `TauCeti.Comodule.ofRetract`. -/
def ofRetractProj :
    letI := ofRetract i r hri h
    Hom R C M N :=
  ofSurjectiveHom r _ _ (map_comp_coact_of_retract i r hri h)

/-- The underlying linear map of `TauCeti.Comodule.ofRetractProj` is the projection. -/
@[simp]
theorem ofRetractProj_toLinearMap :
    letI := ofRetract i r hri h
    (ofRetractProj i r hri h).toLinearMap = r :=
  ofSurjectiveHom_toLinearMap ..

/-- The value of `TauCeti.Comodule.ofRetractProj` is the value of the projection. -/
@[simp]
theorem ofRetractProj_apply (x : M) :
    letI := ofRetract i r hri h
    ofRetractProj i r hri h x = r x :=
  ofSurjectiveHom_apply ..

/-- The inclusion of a retract, as a morphism of comodules from `TauCeti.Comodule.ofRetract`. -/
def ofRetractι :
    letI := ofRetract i r hri h
    Hom R C N M :=
  letI := ofRetract i r hri h
  { toLinearMap := i
    map_coact := by
      rw [ofRetract_coact, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp,
        ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, LinearMap.comp_assoc, hri,
        LinearMap.comp_id] }

/-- The underlying linear map of `TauCeti.Comodule.ofRetractι` is the inclusion. -/
@[simp]
theorem ofRetractι_toLinearMap :
    letI := ofRetract i r hri h
    (ofRetractι i r hri h).toLinearMap = i :=
  (rfl)

/-- The value of `TauCeti.Comodule.ofRetractι` is the value of the inclusion. -/
@[simp]
theorem ofRetractι_apply (y : N) :
    letI := ofRetract i r hri h
    ofRetractι i r hri h y = i y :=
  (rfl)

end TauCeti.Comodule
