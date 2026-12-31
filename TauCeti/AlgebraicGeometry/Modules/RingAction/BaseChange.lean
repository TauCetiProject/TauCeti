/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.AlgebraicGeometry.Modules.RingAction
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections over `𝒪_S ⊗ R` under isomorphism and base change

Let `M` be a sheaf of modules on a scheme `S` with an action `act : R →+* End M` of a ring `R`. The
sections of `M` over an open `U` form a module over `Γ(S, U) ⊗[ℤ] R`. This file compares these
modules along an equivariant isomorphism, along the restriction to an open `V ≤ U`, and along a
morphism `f : T ⟶ S`: for opens `V ≤ f⁻¹ U`, pulling back sections of `M` over `U` to sections of
`f^* M` over `V` is semilinear along the ring map `Γ(S, U) ⊗ R → Γ(T, V) ⊗ R`, `s ⊗ r ↦ f^* s ⊗ r`.
This ring map is a base change along `Γ(S, U) → Γ(T, V)`
(`AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsTensorMap`).

If `M` is quasi-coherent and `U`, `V` are affine, then the sections of `f^* M` over `V` are also the
base change of the sections of `M` over `U`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE_appLE`). In that case, properties of
modules over `𝒪_S ⊗ R` that are stable under base change, such as being free or projective, pass
from `M` to `f^* M`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.sectionsTensorLinearEquiv`: an equivariant isomorphism is linear
  over `Γ(S, U) ⊗ R` on sections over `U`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsTensorMap`: the ring map
  `Γ(S, U) ⊗ R → C ⊗ R` is a base change, for every `Γ(S, U)`-algebra `C`, such as `Γ(T, V)`.
* `AlgebraicGeometry.Scheme.Modules.pullbackSectionsLE_sectionsTensorModule_smul`: pulling back
  sections is semilinear along `Γ(S, U) ⊗ R → Γ(T, V) ⊗ R`.
* `AlgebraicGeometry.Scheme.Modules.map_sectionsTensorModule_smul`: restricting sections to
  `V ≤ U` is semilinear along `Γ(S, U) ⊗ R → Γ(S, V) ⊗ R`.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {M : S.Modules} {R : Type*} [Ring R]

/-- An `R`-equivariant isomorphism `e : M ≅ N` induces an isomorphism of the sections over `U` that
is linear over `Γ(S, U) ⊗[ℤ] R`. -/
def sectionsTensorLinearEquiv {N : S.Modules} {act : R →+* End M} {actN : R →+* End N}
    (e : M ≅ N) (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    Γ(M, U) ≃ₗ[Γ(S, U) ⊗[ℤ] R] Γ(N, U) :=
  letI := sectionsTensorModule act U
  letI := sectionsTensorModule actN U
  (sectionsLinearEquiv e U).toAddEquiv.toLinearEquiv fun t m ↦ by
    simpa [sectionsTensorModule_smul] using app_sectionsTensorAction_of_comm he U t m

@[simp]
theorem sectionsTensorLinearEquiv_apply {N : S.Modules} {act : R →+* End M} {actN : R →+* End N}
    (e : M ≅ N) (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens)
    (m : Γ(M, U)) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    sectionsTensorLinearEquiv e he U m = e.hom.app U m :=
  sectionsLinearEquiv_apply e U m

@[simp]
theorem sectionsTensorLinearEquiv_symm_apply {N : S.Modules} {act : R →+* End M}
    {actN : R →+* End N} (e : M ≅ N)
    (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) (U : S.Opens) (n : Γ(N, U)) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule actN U
    (sectionsTensorLinearEquiv e he U).symm n = e.inv.app U n :=
  sectionsLinearEquiv_symm_apply e U n

/-- For every algebra `C` over `Γ(S, U)`, for example `Γ(T, V)` for a morphism `f : T ⟶ S` and an
open `V ≤ f⁻¹ U`, the ring map `Γ(S, U) ⊗ R → C ⊗ R`, `s ⊗ r ↦ s ⊗ r`, exhibits its target as the
base change of its source to `C`. -/
theorem isBaseChange_sectionsTensorMap (U : S.Opens) (C : Type*) [CommRing C] [Algebra Γ(S, U) C]
    (R : Type*) [Ring R] :
    IsBaseChange C
      (Algebra.TensorProduct.map (Algebra.ofId Γ(S, U) C) (AlgHom.id ℤ R)).toLinearMap :=
  isBaseChange_tensorProduct_map C (IsBaseChange.linearMap Γ(S, U) C)

/-- If the algebra structure of `C` over `A` is given by `g`, then `Algebra.ofId A C` and `g` induce
the same map `A ⊗[ℤ] R → C ⊗[ℤ] R`. -/
private theorem map_ofId_eq_map_toIntAlgHom {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    (g : A →+* C) (hg : ∀ a, algebraMap A C a = g a) (t : A ⊗[ℤ] R) :
    Algebra.TensorProduct.map (Algebra.ofId A C) (.id ℤ R) t =
      Algebra.TensorProduct.map g.toIntAlgHom (.id ℤ R) t := by
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, hg,
      RingHom.toIntAlgHom_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **Pullback of sections over `𝒪_S ⊗ R`**: let `U` be an open of `S` and `V ≤ f⁻¹ U` an open
of `T`. Pulling back sections of `M` over `U` to sections of `f^* M` over `V` is semilinear along
the ring map `Γ(S, U) ⊗ R → Γ(T, V) ⊗ R` induced by `f`. The algebra structure of `Γ(T, V)` over
`Γ(S, U)`, which must be given by `f.appLE U V hVU`, is a caller parameter. -/
theorem pullbackSectionsLE_sectionsTensorModule_smul (act : R →+* End M) {T : Scheme.{u}}
    (f : T ⟶ S) {U : S.Opens} {V : T.Opens} (hVU : V ≤ f ⁻¹ᵁ U) [Algebra Γ(S, U) Γ(T, V)]
    (hA : ∀ s, algebraMap Γ(S, U) Γ(T, V) s = f.appLE U V hVU s) (t : Γ(S, U) ⊗[ℤ] R)
    (m : Γ(M, U)) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule (pullbackAction act f) V
    f.pullbackSectionsLE M U V hVU (t • m) =
      Algebra.TensorProduct.map (Algebra.ofId Γ(S, U) Γ(T, V)) (.id ℤ R) t •
        f.pullbackSectionsLE M U V hVU m := by
  rw [sectionsTensorModule_smul, sectionsTensorModule_smul,
    map_ofId_eq_map_toIntAlgHom (f.appLE U V hVU).hom hA]
  exact pullbackSectionsLE_sectionsTensorAction act f hVU t m

/-- **Restriction of sections over `𝒪_S ⊗ R`**: for opens `V ≤ U` of `S`, restricting sections of
`M` from `U` to `V` is semilinear along the ring map `Γ(S, U) ⊗ R → Γ(S, V) ⊗ R` induced by
restriction. The algebra structure of `Γ(S, V)` over `Γ(S, U)`, which must be given by restriction,
is a caller parameter. -/
theorem map_sectionsTensorModule_smul (act : R →+* End M) {U V : S.Opens} (hVU : V ≤ U)
    [Algebra Γ(S, U) Γ(S, V)]
    (hA : ∀ s, algebraMap Γ(S, U) Γ(S, V) s = S.presheaf.map (homOfLE hVU).op s)
    (t : Γ(S, U) ⊗[ℤ] R) (m : Γ(M, U)) :
    letI := sectionsTensorModule act U
    letI := sectionsTensorModule act V
    M.presheaf.map (homOfLE hVU).op (t • m) =
      Algebra.TensorProduct.map (Algebra.ofId Γ(S, U) Γ(S, V)) (.id ℤ R) t •
        M.presheaf.map (homOfLE hVU).op m := by
  rw [sectionsTensorModule_smul, sectionsTensorModule_smul]
  induction t using TensorProduct.inductionOn with
  | tmul s r =>
    rw [sectionsTensorAction_tmul_apply, Algebra.TensorProduct.map_tmul,
      sectionsTensorAction_tmul_apply, Scheme.Modules.map_smul, Algebra.ofId_apply, hA,
      AlgHom.id_apply, Hom.naturality_apply]
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hs, ht]

end AlgebraicGeometry.Scheme.Modules
