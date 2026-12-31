/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.AlgebraicGeometry.Modules.RingAction.Free
import TauCeti.Algebra.Module.Projective.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.RingAction.BaseChange

/-!
# Sheaves that are locally projective over `𝒪_S ⊗ R`

Let `M` be a quasi-coherent sheaf on a scheme `S` with an action `act : R →+* End M` of a ring `R`.
The sections of `M` over an affine open `U` form a module over `Γ(S, U) ⊗[ℤ] R`, and
`IsTensorProjective act` says that `S` is covered by affine opens `U` for which this module is
projective. This is weaker than local freeness (`IsTensorFreeAt`): the fibres of `M` over the
points of `Spec (𝒪_S ⊗ R)` above a point of `S` may have different ranks.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsTensorProjective act`: the sheaf `M` is locally projective
  over `𝒪_S ⊗ R`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isTensorProjective_iff_of_iso`: invariance under equivariant
  isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.IsTensorProjective.pullbackAction`: stability under base change.
* `AlgebraicGeometry.Scheme.Modules.isTensorProjective_of_forall_exists_isTensorFreeAt`: locally
  free sheaves are locally projective.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {M : S.Modules} {R : Type*} [Ring R]

/-- The sheaf `M`, with its action of `R`, is **locally projective over `𝒪_S ⊗ R`**: every point of
`S` has an affine open neighbourhood `U` for which the sections `Γ(M, U)` form a projective module
over `Γ(S, U) ⊗[ℤ] R`. This is meant for quasi-coherent `M`, which are determined over `U` by
`Γ(M, U)`. -/
def IsTensorProjective (act : R →+* End M) : Prop :=
  ∀ x : S, ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U ∧
    letI := sectionsTensorModule act U
    Module.Projective (Γ(S, U) ⊗[ℤ] R) Γ(M, U)

theorem isTensorProjective_iff {act : R →+* End M} :
    IsTensorProjective act ↔ ∀ x : S, ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U ∧
      letI := sectionsTensorModule act U
      Module.Projective (Γ(S, U) ⊗[ℤ] R) Γ(M, U) :=
  Iff.rfl

/-- A sheaf that is free of finite rank over `𝒪_S ⊗ R` near every point is locally projective over
`𝒪_S ⊗ R`. The rank may depend on the point. -/
theorem isTensorProjective_of_forall_exists_isTensorFreeAt {act : R →+* End M}
    (h : ∀ x, ∃ r, IsTensorFreeAt act r x) : IsTensorProjective act := by
  intro x
  obtain ⟨r, hr⟩ := h x
  obtain ⟨U, hU, hxU, ⟨b⟩⟩ := isTensorFreeAt_iff.1 hr
  let := sectionsTensorModule act U
  exact ⟨U, hU, hxU, .of_basis b⟩

/-- Local projectivity over `𝒪_S ⊗ R` passes along an `R`-equivariant isomorphism. -/
theorem IsTensorProjective.of_iso {N : S.Modules} {act : R →+* End M} {actN : R →+* End N}
    (h : IsTensorProjective act) (e : M ≅ N)
    (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) : IsTensorProjective actN := by
  intro x
  obtain ⟨U, hU, hxU, hP⟩ := h x
  let := sectionsTensorModule act U
  let := sectionsTensorModule actN U
  exact ⟨U, hU, hxU, .of_equiv (sectionsTensorLinearEquiv e he U)⟩

/-- Local projectivity over `𝒪_S ⊗ R` is invariant under `R`-equivariant isomorphisms. -/
theorem isTensorProjective_iff_of_iso {N : S.Modules} {act : R →+* End M} {actN : R →+* End N}
    (e : M ≅ N) (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) :
    IsTensorProjective act ↔ IsTensorProjective actN :=
  ⟨fun h ↦ h.of_iso e he, fun h ↦ h.of_iso e.symm fun a ↦ by
    rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, he, e.inv_hom_id_assoc]⟩

/-- **Base change of local projectivity**: if the quasi-coherent sheaf `M` is locally projective
over `𝒪_S ⊗ R`, then `f^* M` is locally projective over `𝒪_T ⊗ R`. -/
theorem IsTensorProjective.pullbackAction [M.IsQuasicoherent] {act : R →+* End M}
    (h : IsTensorProjective act) {T : Scheme.{u}} (f : T ⟶ S) :
    IsTensorProjective (pullbackAction act f) := by
  intro t
  obtain ⟨U, hU, hxU, hP⟩ := h (f t)
  obtain ⟨V, hV, htV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := f ⁻¹ᵁ U) hxU
  refine ⟨V, hV, htV, ?_⟩
  let := (f.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback f).obj M, V) (f.appLE U V hVU).hom
  have := IsScalarTower.of_compHom Γ(S, U) Γ(T, V) Γ((pullback f).obj M, V)
  let := sectionsTensorModule act U
  let := sectionsTensorModule (Scheme.Modules.pullbackAction act f) V
  have := isScalarTower_sectionsTensorModule act U
  have := isScalarTower_sectionsTensorModule (Scheme.Modules.pullbackAction act f) V
  obtain ⟨φ, hφ, h⟩ := exists_algHom_pullbackSectionsLE_smul act f hVU
  exact hφ.projective_of_algHom (f.isBaseChange_pullbackSectionsLE_appLE M hU hV hVU)
    fun a m ↦ by simpa only [LinearMap.coe_toLinearMapOfCompHom] using h a m

end AlgebraicGeometry.Scheme.Modules
