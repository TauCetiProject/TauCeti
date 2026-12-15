/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Hom
public import TauCeti.Algebra.Coalgebra.Comodule.Cat
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-!
# Cofree comodules

For an `R`-coalgebra `C` and an `R`-module `M`, the tensor product `M ⊗[R] C` carries a right
`C`-comodule structure whose coaction is `id ⊗ Δ` followed by reassociation,
`m ⊗ c ↦ ∑ (m ⊗ c₁) ⊗ c₂`. This is the **cofree** (or coinduced) right comodule on `M`: it is
the value at `M` of the right adjoint to the forgetful functor from comodules to modules. The
universal property is `Comodule.Hom.cofreeEquiv`: comodule morphisms from a comodule `P` into
`M ⊗[R] C` are exactly `R`-linear maps `P → M`.

Taking `M = R` recovers (up to the unitor) the regular comodule `Comodule.instSelf`; the cofree
construction generalizes it to an arbitrary module of "coefficients".

The cofree comodule structure is provided as an explicit named definition `Comodule.cofree`,
not as a global instance: an `R`-module can carry many coactions, and the cofree one (which on
`M ⊗[R] C` would otherwise clash with a tensor product of comodules) should be selected
explicitly. This follows the convention already used for `Comodule.trivial` and
`Comodule.groupLike`.

More generally, for a comodule `N` and a module `M`, the coaction of `N` on the second factor
makes `M ⊗[R] N` a comodule, `Comodule.leftTensor`; the cofree comodule takes its comodule laws
from the case of the regular comodule `N = C`.

## Main definitions

* `TauCeti.Comodule.leftTensor`: the comodule structure on `M ⊗[R] N` given by the coaction of
  a comodule `N` on the second factor, with coaction `TauCeti.Comodule.leftTensorCoact`.
* `TauCeti.Comodule.cofree`: the cofree right `C`-comodule structure on `M ⊗[R] C`.
* `TauCeti.Comodule.cofreeCounit`: the counit projection `M ⊗[R] C → M`, `m ⊗ c ↦ ε(c) m`.
* `TauCeti.Comodule.Hom.cofreeMap`: the functoriality of the cofree comodule in `M`, sending an
  `R`-linear map `f : M → N` to the comodule morphism `f ⊗ id`.
* `TauCeti.Comodule.Hom.cofreeUnit`: the coaction `P → P ⊗[R] C` of a comodule `P`, viewed as a
  comodule morphism into its cofree comodule (the unit of the adjunction).
* `TauCeti.Comodule.Hom.cofreeLift`: the comodule morphism `P → M ⊗[R] C` lifting an `R`-linear
  map `P → M`.
* `TauCeti.Comodule.Hom.cofreeEquiv`: the linear cofree adjunction,
  `Hom R C P (M ⊗[R] C) ≃ₗ[R] (P →ₗ[R] M)`.
* `TauCeti.Comodule.Hom.cofreeLTensor`: for a coalgebra morphism `φ : C → D`, the morphism of
  right `D`-comodules `id ⊗ φ` from the corestricted cofree comodule `M ⊗[R] C` to `M ⊗[R] D`.
* `TauCeti.ComoduleCat.cofree`: the cofree comodule, bundled as an object of `ComoduleCat`.

## References

This is the cofree (coinduced) comodule of a coalgebra; see for example Sweedler, *Hopf Algebras*,
Chapter 2.
-/

@[expose] public section

open scoped TensorProduct
open TensorProduct LinearMap

namespace TauCeti

universe u v w x y

namespace Comodule

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x} {P : Type y}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]

section CoalgebraStruct

variable [CoalgebraStruct R C]

variable (R C M) in
/-- The linear map underlying the cofree right coaction on `M ⊗[R] C`, namely `id ⊗ Δ`
followed by reassociation: `m ⊗ c ↦ ∑ (m ⊗ c₁) ⊗ c₂`. Defining this map does not require the
coalgebra laws. It is usable without selecting the cofree instance and unfolds by
`cofreeCoact_def`; for a coalgebra, the characterizations through `Comodule.cofree` are
`Comodule.cofree_coact` and
`Comodule.cofree_coact_tmul`. -/
noncomputable def cofreeCoact : M ⊗[R] C →ₗ[R] (M ⊗[R] C) ⊗[R] C :=
  (TensorProduct.assoc R M C C).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor M

/-- The bare cofree coaction on a simple tensor. -/
@[simp]
theorem cofreeCoact_tmul (m : M) (c : C) :
    cofreeCoact R C M (m ⊗ₜ c) = (TensorProduct.assoc R M C C).symm (m ⊗ₜ Coalgebra.comul c) := by
  simp [cofreeCoact]

/-- The cofree coaction is `id ⊗ Δ` followed by reassociation. -/
theorem cofreeCoact_def :
    cofreeCoact R C M = (TensorProduct.assoc R M C C).symm.toLinearMap ∘ₗ
      Coalgebra.comul.lTensor M :=
  rfl

variable (R C M) in
/-- The counit projection `M ⊗[R] C → M`, `m ⊗ c ↦ ε(c) m`, applying the counit of `C` to the
right factor. -/
noncomputable def cofreeCounit : M ⊗[R] C →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := C)).lTensor M

/-- The counit projection applies the counit to the right factor and then the right unitor. -/
theorem cofreeCounit_def :
    cofreeCounit R C M =
      (TensorProduct.rid R M).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := C)).lTensor M :=
  rfl

/-- The counit projection on a simple tensor. -/
@[simp]
theorem cofreeCounit_tmul (m : M) (c : C) :
    cofreeCounit R C M (m ⊗ₜ c) = Coalgebra.counit (R := R) c • m := by
  simp [cofreeCounit_def]

/-- The counit projection is natural in the coefficient module: it commutes with `h ⊗ id`, for a
linear map `h : M → N`. -/
theorem cofreeCounit_comp_rTensor (h : M →ₗ[R] N) :
    cofreeCounit R C N ∘ₗ h.rTensor C = h ∘ₗ cofreeCounit R C M := by
  refine TensorProduct.ext' fun m c ↦ ?_
  simp

/-- The cofree coaction is natural in the coefficient module: it commutes with `f ⊗ id`. -/
theorem cofreeCoact_comp_rTensor (f : M →ₗ[R] N) :
    cofreeCoact R C N ∘ₗ f.rTensor C = (f.rTensor C).rTensor C ∘ₗ cofreeCoact R C M := by
  refine TensorProduct.ext' fun m c => ?_
  simp only [LinearMap.comp_apply, cofreeCoact_tmul, LinearMap.rTensor_tmul]
  simpa only [rTensor_def, TensorProduct.map_id, map_tmul, LinearMap.id_apply] using
    (TensorProduct.map_map_assoc_symm f (LinearMap.id : C →ₗ[R] C)
      (LinearMap.id : C →ₗ[R] C) (m ⊗ₜ Coalgebra.comul c)).symm

end CoalgebraStruct

variable [Coalgebra R C]

section LeftTensor

variable [Comodule R C N]

variable (R C M N) in
/-- The coaction on `M ⊗[R] N` of a comodule `N` with module coefficients `M`: the coaction of
`N` on the second factor followed by reassociation, `m ⊗ n ↦ ∑ (m ⊗ n₀) ⊗ n₁`. The cofree
coaction `TauCeti.Comodule.cofreeCoact` is the case of the regular comodule `N = C`. -/
noncomputable def leftTensorCoact : M ⊗[R] N →ₗ[R] (M ⊗[R] N) ⊗[R] C :=
  (TensorProduct.assoc R M N C).symm.toLinearMap ∘ₗ (coact (R := R) (C := C) (M := N)).lTensor M

/-- The coaction `leftTensorCoact` is the coaction of `N` on the second factor followed by
reassociation. -/
theorem leftTensorCoact_def :
    leftTensorCoact R C M N = (TensorProduct.assoc R M N C).symm.toLinearMap ∘ₗ
      (coact (R := R) (C := C) (M := N)).lTensor M :=
  rfl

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

variable (R C M N) in
/-- The comodule structure on `M ⊗[R] N`, for a comodule `N` and a module `M`, with coaction
`TauCeti.Comodule.leftTensorCoact`: the coaction of `N` on the second factor.

It is not an instance, since `M ⊗[R] N` can carry other coactions. -/
@[implicit_reducible]
noncomputable def leftTensor : Comodule R C (M ⊗[R] N) where
  coact := leftTensorCoact R C M N
  coassoc := leftTensorCoact_coassoc
  lTensor_counit_comp_coact := lTensor_counit_comp_leftTensorCoact

/-- The coaction of `TauCeti.Comodule.leftTensor` is `TauCeti.Comodule.leftTensorCoact`. -/
theorem leftTensor_coact :
    letI := leftTensor R C M N
    coact (R := R) (C := C) (M := M ⊗[R] N) = leftTensorCoact R C M N :=
  rfl

end LeftTensor

variable (R C M) in
/-- The cofree (coinduced) right `C`-comodule structure on `M ⊗[R] C`, with coaction
`m ⊗ c ↦ ∑ (m ⊗ c₁) ⊗ c₂`. Its comodule laws are those of
`TauCeti.Comodule.leftTensor R C M C`, for the regular comodule `C`.

This is not registered as a global instance: an `R`-module can carry many coactions, and the
cofree one should be selected explicitly with `Comodule.cofree`. -/
@[implicit_reducible]
noncomputable def cofree : Comodule R C (M ⊗[R] C) where
  coact := cofreeCoact R C M
  coassoc := leftTensorCoact_coassoc (N := C)
  lTensor_counit_comp_coact := lTensor_counit_comp_leftTensorCoact (N := C)

-- Register `cofree` as a local instance for the rest of this file, so the cofree comodule on a
-- tensor product `· ⊗[R] C` resolves automatically and need not be threaded through every
-- statement with `letI`. It is deliberately *not* a global instance: an `R`-module can carry many
-- coactions, so a global cofree instance would make `Comodule` resolution non-confluent.
attribute [local instance] cofree

/-- The coaction of the cofree comodule is `id ⊗ Δ` followed by reassociation. -/
@[simp]
theorem cofree_coact :
    coact (R := R) (C := C) (M := M ⊗[R] C)
      = (TensorProduct.assoc R M C C).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor M :=
  rfl

/-- The coaction of the cofree comodule unfolds to its implementation `cofreeCoact`. -/
private theorem cofree_coact_eq_cofreeCoact :
    coact (R := R) (C := C) (M := M ⊗[R] C) = cofreeCoact R C M :=
  rfl

/-- The coaction of the cofree comodule on a simple tensor: `m ⊗ c ↦ ∑ (m ⊗ c₁) ⊗ c₂`. -/
@[simp]
theorem cofree_coact_tmul (m : M) (c : C) :
    coact (R := R) (C := C) (M := M ⊗[R] C) (m ⊗ₜ c)
      = (TensorProduct.assoc R M C C).symm (m ⊗ₜ Coalgebra.comul c) :=
  cofreeCoact_tmul m c

/-- The cofree coaction is retracted by the counit projection on the middle factor. This is the
right-counit law of `C` transported to `M ⊗[R] C`. -/
theorem rTensor_cofreeCounit_comp_cofreeCoact :
    (cofreeCounit R C M).rTensor C ∘ₗ cofreeCoact R C M = LinearMap.id := by
  refine TensorProduct.ext' fun m c ↦ ?_
  simp only [cofreeCounit_def, LinearMap.comp_apply, LinearMap.rTensor_comp, cofreeCoact_tmul]
  have h := TensorProduct.map_map_assoc_symm (LinearMap.id : M →ₗ[R] M)
    (Coalgebra.counit (R := R) (A := C)) (LinearMap.id : C →ₗ[R] C)
    (m ⊗ₜ Coalgebra.comul c)
  simp only [← lTensor_def, ← rTensor_def, lTensor_tmul] at h
  rw [h, Coalgebra.rTensor_counit_comul]
  simp

namespace Hom

/-- Functoriality of the cofree comodule in the coefficient module: an `R`-linear map
`f : M → N` induces the comodule morphism `f ⊗ id : M ⊗[R] C → N ⊗[R] C`. -/
noncomputable def cofreeMap (f : M →ₗ[R] N) :
    Hom R C (M ⊗[R] C) (N ⊗[R] C) := by
  exact
    { toLinearMap := f.rTensor C
      map_coact := by
        simp only [cofree_coact_eq_cofreeCoact, ← rTensor_def]
        exact (cofreeCoact_comp_rTensor f).symm }

/-- The underlying linear map of `cofreeMap f` is `f ⊗ id`. -/
@[simp]
theorem cofreeMap_toLinearMap (f : M →ₗ[R] N) : (cofreeMap (C := C) f).toLinearMap = f.rTensor C :=
  rfl

/-- `cofreeMap f` acts as `f ⊗ id`. -/
@[simp]
theorem cofreeMap_apply (f : M →ₗ[R] N) (x : M ⊗[R] C) :
    cofreeMap (C := C) f x = f.rTensor C x :=
  rfl

/-- The cofree functor preserves identities. -/
@[simp]
theorem cofreeMap_id :
    cofreeMap (C := C) (LinearMap.id : M →ₗ[R] M) = Comodule.Hom.id R C (M ⊗[R] C) := by
  refine Comodule.Hom.ext fun x => ?_
  rw [cofreeMap_apply, LinearMap.rTensor_id_apply]
  rfl

/-- The cofree functor preserves composition. -/
@[simp]
theorem cofreeMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    cofreeMap (C := C) (g.comp f) = comp (cofreeMap (C := C) g) (cofreeMap (C := C) f) := by
  refine Comodule.Hom.ext fun x => ?_
  simp [LinearMap.rTensor_comp]

variable (P) in
/-- The coaction of a comodule `P`, viewed as a comodule morphism `P → P ⊗[R] C` into its cofree
comodule. This is the unit of the cofree adjunction. -/
noncomputable def cofreeUnit [Comodule R C P] :
    Hom R C P (P ⊗[R] C) := by
  exact
    { toLinearMap := coact (R := R) (C := C) (M := P)
      map_coact := by
        rw [cofree_coact_eq_cofreeCoact]
        refine LinearMap.ext fun p => ?_
        simp only [LinearMap.comp_apply, cofreeCoact, LinearEquiv.coe_toLinearMap]
        rw [Comodule.coassoc_symm_apply]
        rfl }

/-- The underlying linear map of `cofreeUnit P` is the coaction of `P`. -/
@[simp]
theorem cofreeUnit_toLinearMap [Comodule R C P] :
    (cofreeUnit (R := R) (C := C) P).toLinearMap = coact (R := R) (C := C) (M := P) :=
  rfl

/-- `cofreeUnit P` acts as the coaction of `P`. -/
@[simp]
theorem cofreeUnit_apply [Comodule R C P] (p : P) :
    cofreeUnit (R := R) (C := C) P p = coact (R := R) (C := C) (M := P) p :=
  rfl

/-- The comodule morphism `P → M ⊗[R] C` lifting an `R`-linear map `g : P → M`, namely
`(g ⊗ id) ∘ ρ_P`. -/
noncomputable def cofreeLift [Comodule R C P] (g : P →ₗ[R] M) :
    Hom R C P (M ⊗[R] C) := by
  exact comp (cofreeMap (C := C) g) (cofreeUnit (R := R) (C := C) P)

/-- The underlying linear map of `cofreeLift g` is `(g ⊗ id) ∘ ρ_P`. -/
@[simp]
theorem cofreeLift_toLinearMap [Comodule R C P] (g : P →ₗ[R] M) :
    (cofreeLift (C := C) g).toLinearMap = g.rTensor C ∘ₗ coact (R := R) (C := C) (M := P) :=
  rfl

/-- `cofreeLift g` acts as `(g ⊗ id) ∘ ρ_P`. -/
@[simp]
theorem cofreeLift_apply [Comodule R C P] (g : P →ₗ[R] M) (p : P) :
    cofreeLift (C := C) g p = g.rTensor C (coact (R := R) (C := C) (M := P) p) :=
  rfl

/-- The cofree lift of `id ⊗ g`, for a linear map `g : C → D`, is `m ⊗ c ↦ ∑ (m ⊗ g c₁) ⊗ c₂`. -/
theorem cofreeLift_lTensor_apply {D : Type*} [AddCommMonoid D] [Module R D] (g : C →ₗ[R] D)
    (t : M ⊗[R] C) :
    cofreeLift (C := C) (g.lTensor M) t =
      (TensorProduct.assoc R M D C).symm ((g.rTensor C ∘ₗ Coalgebra.comul).lTensor M t) := by
  rw [cofreeLift_apply, cofree_coact_eq_cofreeCoact, cofreeCoact_def, LinearMap.lTensor_comp]
  exact LinearMap.congr_fun (congrArg (· ∘ₗ Coalgebra.comul.lTensor M)
    (LinearMap.rTensor_lTensor_comp_assoc_symm C g)) t

/-- Following the cofree lift of `g` by `cofreeMap a` gives the cofree lift of `a ∘ g`. -/
theorem cofreeMap_comp_cofreeLift [Comodule R C P] (a : M →ₗ[R] N) (g : P →ₗ[R] M) :
    comp (cofreeMap (C := C) a) (cofreeLift (C := C) g) = cofreeLift (C := C) (a ∘ₗ g) :=
  Comodule.Hom.ext fun p ↦ by simp [LinearMap.rTensor_comp]

/-- Precomposing the cofree lift of `L` with a comodule morphism `ψ` gives the cofree lift of
`L ∘ ψ`. -/
theorem cofreeLift_comp {Q : Type*} [AddCommMonoid Q] [Module R Q] [Comodule R C P]
    [Comodule R C Q] (L : Q →ₗ[R] M) (ψ : Hom R C P Q) :
    comp (cofreeLift (C := C) L) ψ = cofreeLift (C := C) (L ∘ₗ ψ.toLinearMap) :=
  Comodule.Hom.ext fun p ↦ by
    rw [comp_apply, cofreeLift_apply, cofreeLift_apply, ← map_coact_apply, ← rTensor_def,
      LinearMap.rTensor_comp_apply]

/-- Comodule morphisms `P → M ⊗[R] C` into the cofree comodule on `M` are exactly `R`-linear
maps `P → M`, by an `R`-linear equivalence: this is the universal property of the cofree
comodule (the cofree functor is right adjoint to the forgetful functor). -/
noncomputable def cofreeEquiv [Comodule R C P] :
    Hom R C P (M ⊗[R] C) ≃ₗ[R] (P →ₗ[R] M) := by
  exact
    { toFun φ := cofreeCounit R C M ∘ₗ φ.toLinearMap
      map_add' φ ψ := by simp [LinearMap.comp_add]
      map_smul' r φ := by simp [LinearMap.comp_smul]
      invFun g := cofreeLift (C := C) g
      left_inv φ := by
        refine Comodule.Hom.ext fun p => ?_
        have h1 : φ.toLinearMap.rTensor C (coact (R := R) (C := C) (M := P) p)
            = cofreeCoact R C M (φ p) := φ.map_coact_apply p
        rw [cofreeLift_apply]
        beta_reduce
        rw [LinearMap.rTensor_comp _ _ φ.toLinearMap, LinearMap.comp_apply, h1]
        exact LinearMap.congr_fun rTensor_cofreeCounit_comp_cofreeCoact (φ p)
      right_inv g := by
        refine LinearMap.ext fun p => ?_
        simp only [cofreeCounit_def, LinearMap.comp_apply, cofreeLift_toLinearMap]
        rw [← LinearMap.comp_apply (Coalgebra.counit.lTensor M), lTensor_comp_rTensor,
          ← rTensor_comp_lTensor, LinearMap.comp_apply, Comodule.lTensor_counit_coact]
        simp }

/-- The forward direction of the cofree adjunction sends a comodule morphism to its composite
with the counit projection. -/
@[simp]
theorem cofreeEquiv_apply [Comodule R C P] (φ : Hom R C P (M ⊗[R] C)) :
    cofreeEquiv (R := R) (C := C) (M := M) (P := P) φ = cofreeCounit R C M ∘ₗ φ.toLinearMap :=
  rfl

/-- The inverse direction of the cofree adjunction is `cofreeLift`. -/
@[simp]
theorem cofreeEquiv_symm_apply [Comodule R C P] (g : P →ₗ[R] M) :
    (cofreeEquiv (R := R) (C := C) (M := M) (P := P)).symm g = cofreeLift (C := C) g :=
  rfl

/-- The counit projection of the cofree lift of `g` recovers `g`. -/
theorem cofreeCounit_comp_cofreeLift [Comodule R C P] (g : P →ₗ[R] M) :
    cofreeCounit R C M ∘ₗ (cofreeLift (C := C) g).toLinearMap = g :=
  (cofreeEquiv (R := R) (C := C) (M := M) (P := P)).apply_symm_apply g

/-- A comodule morphism into the cofree comodule is the cofree lift of its counit component. -/
theorem cofreeLift_cofreeCounit_comp [Comodule R C P] (φ : Hom R C P (M ⊗[R] C)) :
    cofreeLift (C := C) (cofreeCounit R C M ∘ₗ φ.toLinearMap) = φ :=
  (cofreeEquiv (R := R) (C := C) (M := M) (P := P)).symm_apply_apply φ

end Hom

/-- A linear map `E` into a cofree comodule whose coaction factors as `(E ⊗ id) ∘ ρ`, for some
linear map `ρ : P → P ⊗[R] C`, is determined by its counit component `π ∘ E`: it equals
`(π ∘ E ⊗ id) ∘ ρ`, where `π` is the counit projection `cofreeCounit`.  For `ρ` the coaction of a
comodule this is the uniqueness half of the cofree universal property; other choices of `ρ` cover
maps which are compatible with the coactions along a coalgebra morphism. -/
theorem eq_rTensor_comp_of_coact_comp_eq (ρ : P →ₗ[R] P ⊗[R] C) {E : P →ₗ[R] M ⊗[R] C}
    (hE : coact (R := R) (C := C) (M := M ⊗[R] C) ∘ₗ E = E.rTensor C ∘ₗ ρ) :
    E = (cofreeCounit R C M ∘ₗ E).rTensor C ∘ₗ ρ := by
  refine LinearMap.ext fun p ↦ ?_
  have h := LinearMap.congr_fun hE p
  rw [LinearMap.comp_apply, cofree_coact_eq_cofreeCoact] at h
  rw [LinearMap.comp_apply, LinearMap.rTensor_comp _ _ E,
    LinearMap.comp_apply, ← LinearMap.comp_apply (E.rTensor C), ← h]
  exact (LinearMap.congr_fun rTensor_cofreeCounit_comp_cofreeCoact (E p)).symm

/-- Tensoring with a coalgebra morphism `φ : C → D` is compatible with the cofree coactions:
`(id ⊗ φ)` followed by the coaction of `M ⊗[R] D` is the coaction of `M ⊗[R] C` followed by
`(id ⊗ φ) ⊗ φ`. -/
theorem coact_comp_lTensor_coalgHom {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (φ : C →ₗc[R] D) :
    coact (R := R) (C := D) (M := M ⊗[R] D) ∘ₗ (φ : C →ₗ[R] D).lTensor M =
      TensorProduct.map ((φ : C →ₗ[R] D).lTensor M) (φ : C →ₗ[R] D) ∘ₗ
        coact (R := R) (C := C) (M := M ⊗[R] C) := by
  refine TensorProduct.ext' fun m c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, cofree_coact_tmul]
  have h : TensorProduct.map (φ : C →ₗ[R] D) (φ : C →ₗ[R] D) (Coalgebra.comul c) =
      Coalgebra.comul ((φ : C →ₗ[R] D) c) :=
    CoalgHomClass.map_comp_comul_apply φ c
  rw [← h]
  simpa only [map_tmul, LinearMap.id_apply, ← lTensor_def, lTensor_tmul] using
    (TensorProduct.map_map_assoc_symm (LinearMap.id : M →ₗ[R] M)
      (φ : C →ₗ[R] D) (φ : C →ₗ[R] D) (m ⊗ₜ Coalgebra.comul c)).symm

end Comodule

end TauCeti

end

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

namespace Comodule

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M]

attribute [local instance] cofree

namespace Hom

/-- A morphism into a cofree comodule vanishes exactly when its counit component vanishes. -/
@[simp]
theorem eq_zero_iff_counit {P : Type*} [AddCommMonoid P] [Module R P] [Comodule R C P]
    (f : Hom R C P (M ⊗[R] C)) :
    f = 0 ↔ cofreeCounit R C M ∘ₗ f.toLinearMap = 0 := by
  simpa only [cofreeEquiv_apply] using
    ((cofreeEquiv (R := R) (C := C) (M := M) (P := P)).map_eq_zero_iff (x := f)).symm

variable (M) in
/-- A coalgebra morphism `φ : C → D` induces the morphism of right `D`-comodules
`id ⊗ φ : M ⊗[R] C → M ⊗[R] D`, from the cofree `C`-comodule corestricted along `φ` to the
cofree `D`-comodule. -/
noncomputable def cofreeLTensor {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (φ : C →ₗc[R] D) :
    letI : Comodule R D (M ⊗[R] C) := Corestrict φ
    Hom R D (M ⊗[R] C) (M ⊗[R] D) :=
  letI : Comodule R D (M ⊗[R] C) := Corestrict φ
  { toLinearMap := (φ : C →ₗ[R] D).lTensor M
    map_coact := by
      rw [corestrict_coact, corestrictCoact, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
        coact_comp_lTensor_coalgHom, LinearMap.comp_id, LinearMap.id_comp]
      rfl }

/-- The underlying linear map of `cofreeLTensor M φ` is `id ⊗ φ`. -/
@[simp]
theorem cofreeLTensor_toLinearMap {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (φ : C →ₗc[R] D) :
    letI : Comodule R D (M ⊗[R] C) := Corestrict φ
    (cofreeLTensor M φ).toLinearMap = (φ : C →ₗ[R] D).lTensor M :=
  (rfl)

/-- `cofreeLTensor M φ` acts as `id ⊗ φ`. -/
@[simp]
theorem cofreeLTensor_apply {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (φ : C →ₗc[R] D) (x : M ⊗[R] C) :
    letI : Comodule R D (M ⊗[R] C) := Corestrict φ
    cofreeLTensor M φ x = (φ : C →ₗ[R] D).lTensor M x :=
  (rfl)

end Hom

section Bialgebra

variable (R M)
variable (A : Type*) [Semiring A] [Bialgebra R A]

/-- The counit projection `M ⊗[R] A → M` is a left inverse of `m ↦ m ⊗ 1`, for a bialgebra `A`. -/
theorem cofreeCounit_comp_mk_flip_one :
    cofreeCounit R A M ∘ₗ (TensorProduct.mk R M A).flip 1 = LinearMap.id := by
  ext x
  simp

end Bialgebra

end Comodule

namespace ComoduleCat

variable (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type w} [AddCommMonoid M] [Module R M]

/-- The cofree right `C`-comodule on a module `M`, bundled as an object of `ComoduleCat`. Its
underlying module is `M ⊗[R] C` and its coaction is `m ⊗ c ↦ ∑ (m ⊗ c₁) ⊗ c₂`. -/
noncomputable abbrev cofree (M : Type w) [AddCommMonoid M] [Module R M] :
    ComoduleCat.{u, v, max w v} R C :=
  letI := Comodule.cofree R C M
  of R C (M ⊗[R] C)

/-- The underlying semimodule of the bundled cofree comodule is `M ⊗[R] C`. -/
@[simp]
theorem cofree_toSemimoduleCat : (cofree R C M).toSemimoduleCat = SemimoduleCat.of R (M ⊗[R] C) :=
  rfl

/-- The coaction on the bundled cofree comodule is `id ⊗ Δ` followed by reassociation. -/
@[simp]
theorem cofree_coact :
    letI := Comodule.cofree R C M
    Comodule.coact (R := R) (C := C) (M := cofree R C M)
      = (TensorProduct.assoc R M C C).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor M :=
  rfl

/-- The coaction on the bundled cofree comodule on a simple tensor is
`m ⊗ c ↦ ∑ (m ⊗ c₁) ⊗ c₂`. -/
@[simp]
theorem cofree_coact_tmul (m : M) (c : C) :
    letI := Comodule.cofree R C M
    Comodule.coact (R := R) (C := C) (M := cofree R C M) (m ⊗ₜ[R] c)
      = (TensorProduct.assoc R M C C).symm (m ⊗ₜ Coalgebra.comul c) :=
  Comodule.cofree_coact_tmul m c

end ComoduleCat

end TauCeti

end
