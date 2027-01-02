/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.AlgebraicGeometry.Modules.RingAction.Free
import TauCeti.Algebra.Module.Projective.BaseChange
import TauCeti.Algebra.Module.Projective.LocalizationSpan
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.RingAction.BaseChange
import TauCeti.RingTheory.TensorProduct.BaseChange.OfId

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
* `AlgebraicGeometry.Scheme.Modules.isTensorProjective_iff_forall_isAffineOpen`: for `M` of finite
  type, the condition holds on every affine open, not only on the members of some cover.

## References

* G. Kings and J. Sprang, *Eisenstein-Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, Ann. of Math. 202 (2025); arXiv:1912.03657v4,
  Definition 1.8, p. 9: an abelian scheme `A/S` has complex multiplication by `O_L` if `Lie(A/S)` is
  projective over `O_L ⊗ 𝒪_S`. `IsTensorProjective` is this condition for a sheaf with an action
  of any ring.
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
  exact (Algebra.TensorProduct.isBaseChange_map_ofId ℤ Γ(S, U) Γ(T, V) R).projective_of_algHom
    (f.isBaseChange_pullbackSectionsLE_appLE M hU hV hVU) fun a m ↦ by
      simpa only [LinearMap.coe_toLinearMapOfCompHom] using
        pullbackSectionsLE_sectionsTensorModule_smul act f hVU (fun _ ↦ rfl) a m

/-- If `M` is quasi-coherent and `Γ(M, U)` is projective over `Γ(S, U) ⊗ R` for an affine open `U`,
then `Γ(M, V)` is projective over `Γ(S, V) ⊗ R` for every affine open `V ≤ U`. -/
theorem projective_sectionsTensorModule_of_le [M.IsQuasicoherent] (act : R →+* End M)
    {U V : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)
    (h : letI := sectionsTensorModule act U
      Module.Projective (Γ(S, U) ⊗[ℤ] R) Γ(M, U)) :
    letI := sectionsTensorModule act V
    Module.Projective (Γ(S, V) ⊗[ℤ] R) Γ(M, V) := by
  let := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  let := Module.compHom Γ(M, V) (S.presheaf.map (homOfLE hVU).op).hom
  have := IsScalarTower.of_compHom Γ(S, U) Γ(S, V) Γ(M, V)
  let := sectionsTensorModule act U
  let := sectionsTensorModule act V
  have := isScalarTower_sectionsTensorModule act U
  have := isScalarTower_sectionsTensorModule act V
  exact (Algebra.TensorProduct.isBaseChange_map_ofId ℤ Γ(S, U) Γ(S, V) R).projective_of_algHom
    (M.isBaseChange_sectionsRestrictionLinearMap hU hV hVU fun _ ↦ rfl) fun a m ↦ by
      simpa only [sectionsRestrictionLinearMap_apply] using
        map_sectionsTensorModule_smul act hVU (fun _ ↦ rfl) a m

/-- **Local projectivity on a given affine open**: if the quasi-coherent sheaf `M` of finite type is
locally projective over `𝒪_S ⊗ R`, then `Γ(M, U)` is projective over `Γ(S, U) ⊗ R` for every affine
open `U`, not only for the members of some cover. -/
theorem IsTensorProjective.projective_sectionsTensorModule [M.IsQuasicoherent] [M.IsFiniteType]
    {act : R →+* End M} (h : IsTensorProjective act) {U : S.Opens} (hU : IsAffineOpen U) :
    letI := sectionsTensorModule act U
    Module.Projective (Γ(S, U) ⊗[ℤ] R) Γ(M, U) := by
  let (V : S.Opens) : Module (Γ(S, V) ⊗[ℤ] R) Γ(M, V) := sectionsTensorModule act V
  have (V : S.Opens) : IsScalarTower Γ(S, V) (Γ(S, V) ⊗[ℤ] R) Γ(M, V) :=
    isScalarTower_sectionsTensorModule act V
  have := M.finite_sections_of_isAffineOpen U hU
  have : Module.Finite (Γ(S, U) ⊗[ℤ] R) Γ(M, U) := .of_restrictScalars_finite Γ(S, U) _ _
  -- The functions `a` on `U` for which `M` is projective over the basic open of `a`.
  let s : Set Γ(S, U) :=
    {a | Module.Projective (Γ(S, S.basicOpen a) ⊗[ℤ] R) Γ(M, S.basicOpen a)}
  have hs : Ideal.span s = ⊤ := by
    refine hU.self_le_iSup_basicOpen_iff.1 fun x hx ↦ ?_
    obtain ⟨V, hV, hxV, hP⟩ := h x
    obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨a, projective_sectionsTensorModule_of_le act hV (hU.basicOpen a) haV hP⟩, hxa⟩
  have (a : s) : IsLocalization.Away a.val Γ(S, S.basicOpen a.val) :=
    hU.isLocalization_basicOpen a.val
  have (a : s) : IsLocalizedModule.Away a.val (M.basicOpenRestrict a.val) :=
    M.isLocalizedModule_basicOpenRestrict hU a.val
  have (a : s) : Module.Projective (Γ(S, S.basicOpen a.val) ⊗[ℤ] R) Γ(M, S.basicOpen a.val) :=
    a.property
  let φ (a : s) : Γ(S, U) ⊗[ℤ] R →ₐ[Γ(S, U)] Γ(S, S.basicOpen a.val) ⊗[ℤ] R :=
    Algebra.TensorProduct.map (Algebra.ofId _ _) (.id ℤ R)
  have (a : s) : IsLocalizedModule.Away a.val (φ a).toLinearMap :=
    (isLocalizedModule_iff_isBaseChange (.powers a.val) Γ(S, S.basicOpen a.val) _).2
      (Algebra.TensorProduct.isBaseChange_map_ofId ℤ Γ(S, U) _ R)
  have (a : s) :
      IsScalarTower Γ(S, U) (Γ(S, S.basicOpen a.val) ⊗[ℤ] R) Γ(M, S.basicOpen a.val) :=
    ⟨fun r t m ↦ by
      rw [← algebraMap_smul Γ(S, S.basicOpen a.val) r t, smul_assoc, algebraMap_smul]⟩
  exact Module.projective_of_isLocalized_span s hs φ (fun a ↦ M.basicOpenRestrict a.val)
    fun a t m ↦ by
      simpa only [basicOpenRestrict_apply] using
        map_sectionsTensorModule_smul act (S.basicOpen_le a.val) (fun _ ↦ rfl) t m

/-- **Local projectivity on affine opens**: a quasi-coherent sheaf `M` of finite type, for example a
finite locally free sheaf, is locally projective over `𝒪_S ⊗ R` if and only if `Γ(M, U)` is
projective over `Γ(S, U) ⊗ R` for every affine open `U`. -/
theorem isTensorProjective_iff_forall_isAffineOpen [M.IsQuasicoherent] [M.IsFiniteType]
    {act : R →+* End M} :
    IsTensorProjective act ↔ ∀ U : S.Opens, IsAffineOpen U →
      letI := sectionsTensorModule act U
      Module.Projective (Γ(S, U) ⊗[ℤ] R) Γ(M, U) := by
  refine ⟨fun h _ hU ↦ h.projective_sectionsTensorModule hU, fun h x ↦ ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  exact ⟨U, hU, hxU, h U hU⟩

end AlgebraicGeometry.Scheme.Modules
