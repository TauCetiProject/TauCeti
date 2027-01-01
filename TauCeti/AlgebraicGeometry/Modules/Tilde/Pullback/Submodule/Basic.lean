/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineSubmodule
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Quotients of the pullback of `M~` with prescribed kernels

Let `R` be a commutative ring, `M` an `R`-module and `π : Y ⟶ Spec R` a morphism of schemes. Over an
affine open `U` of `Y` the sections of `π^* M~` are `Γ(Y, U) ⊗[R] M`. Suppose given a submodule
`K U` of `Γ(Y, U) ⊗[R] M` for every affine open `U`, such that for affine opens `V ≤ U` the
submodule `K V` is spanned by the image of `K U`. Then the `K U` are the sections of a
quasi-coherent submodule of `π^* M~`
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeSubmoduleData`), and the sections of its quotient over
`U` are `(Γ(Y, U) ⊗[R] M) ⧸ K U`
(`AlgebraicGeometry.Scheme.Hom.sectionsPullbackTildeQuotientEquiv`). So the quotient is finite
locally free when these modules are finite projective
(`AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFree_pullbackTildeQuotient`). Compatibility with a
morphism `g : Y' ⟶ Y` can be checked on the `K U` as well
(`AlgebraicGeometry.Scheme.Hom.isPullbackAlong_pullbackTildeSubmoduleData`).

The quotients classified by morphisms to Grassmannians are of this form, with `K U` the point of the
Grassmannian classified by the restriction of the morphism to `U`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  quotients of `π^* M~` and the Grassmannian.
-/

public section

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (π : Y ⟶ Spec R) (M : ModuleCat.{u} R)
  (K : ∀ U : Y.affineOpens, letI := π.sectionsAlgebra U; Submodule Γ(Y, U) (Γ(Y, U) ⊗[R] M))
  (hK : ∀ ⦃U V : Y.affineOpens⦄ (h : V.val ≤ U.val),
    letI := π.sectionsAlgebra U
    letI := π.sectionsAlgebra V
    K V = Submodule.span Γ(Y, V) ((π.resₐ h).toLinearMap.rTensor M '' K U))

/-- The quasi-coherent submodule of `π^* M~` whose sections over an affine open `U` are the
submodule `K U` of `Γ(Y, U) ⊗[R] M ≃ Γ(π^* M~, U)`, for a family `K` compatible with
restriction. -/
def pullbackTildeSubmoduleData : ((Modules.pullback π).obj (tilde M)).AffineSubmoduleData where
  submodule U :=
    letI := π.sectionsAlgebra U
    (K U).map (π.pullbackTildeSectionsEquiv M U.property).toLinearMap
  submodule_eq_span {U V} h := by
    let := π.sectionsAlgebra U
    let := π.sectionsAlgebra V
    rw [hK h, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    exact congrArg _ (Set.image_congr fun x _ ↦
      π.pullbackTildeSectionsEquiv_rTensor M U.property V.property h x)

/-- Over an affine open `U`, the submodule given by `K` is `K U`, carried into `Γ(π^* M~, U)`. -/
theorem pullbackTildeSubmoduleData_submodule (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    (π.pullbackTildeSubmoduleData M K hK).submodule U =
      (K U).map (π.pullbackTildeSectionsEquiv M U.property).toLinearMap :=
  (rfl)

/-- Read in `Γ(Y, U) ⊗[R] M`, the submodule over an affine open `U` is `K U`. -/
theorem pullbackTildeSubmoduleData_submodule_map_symm (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    ((π.pullbackTildeSubmoduleData M K hK).submodule U).map
        ((π.pullbackTildeSectionsEquiv M U.property).symm :
          Γ((Modules.pullback π).obj (tilde M), U) →ₗ[Γ(Y, U)] Γ(Y, U) ⊗[R] M) = K U :=
  letI := π.sectionsAlgebra U
  (Submodule.map_symm_eq_iff _).2 (π.pullbackTildeSubmoduleData_submodule M K hK U).symm

/-- The section of `π^* M~` over an affine open `U` corresponding to `x : Γ(Y, U) ⊗[R] M` lies in
the submodule exactly when `x` lies in `K U`. -/
@[simp]
theorem pullbackTildeSectionsEquiv_mem_pullbackTildeSubmoduleData_iff (U : Y.affineOpens)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    π.pullbackTildeSectionsEquiv M U.property x ∈
      (π.pullbackTildeSubmoduleData M K hK).submodule U ↔ x ∈ K U :=
  letI := π.sectionsAlgebra U
  (LinearEquiv.injective _).mem_set_image

/-- **Sections of the quotient.** Over an affine open `U`, the sections of the quotient of `π^* M~`
by the submodule with sections `K U` are `(Γ(Y, U) ⊗[R] M) ⧸ K U`. -/
def sectionsPullbackTildeQuotientEquiv (U : Y.affineOpens) :
    letI := π.sectionsAlgebra U
    Γ((π.pullbackTildeSubmoduleData M K hK).quotient, U) ≃ₗ[Γ(Y, U)] (Γ(Y, U) ⊗[R] M) ⧸ K U :=
  letI := π.sectionsAlgebra U
  (π.pullbackTildeSubmoduleData M K hK).sectionsQuotientEquiv U ≪≫ₗ
    Submodule.Quotient.equiv _ _ (π.pullbackTildeSectionsEquiv M U.property).symm
      (π.pullbackTildeSubmoduleData_submodule_map_symm M K hK U)

/-- Under `sectionsPullbackTildeQuotientEquiv`, the projection from `π^* M~` is the quotient map
`Γ(Y, U) ⊗[R] M → (Γ(Y, U) ⊗[R] M) ⧸ K U`. -/
@[simp]
theorem sectionsPullbackTildeQuotientEquiv_π_app (U : Y.affineOpens)
    (x : letI := π.sectionsAlgebra U; Γ(Y, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    π.sectionsPullbackTildeQuotientEquiv M K hK U
        ((π.pullbackTildeSubmoduleData M K hK).π.app U
          (π.pullbackTildeSectionsEquiv M U.property x)) =
      Submodule.Quotient.mk x := by
  let := π.sectionsAlgebra U
  -- The goal uses `U.property : U ∈ affineOpens` as a proof of `IsAffineOpen U`, so it is not
  -- type-correct at `implicit` transparency and `rw`/`simp` cannot rewrite with
  -- `LinearEquiv.trans_apply`; we compose the named lemmas instead.
  have h := (π.pullbackTildeSubmoduleData M K hK).sectionsQuotientEquiv_π_app U
    (π.pullbackTildeSectionsEquiv M U.property x)
  refine ((LinearEquiv.trans_apply _).trans (congrArg _ h)).trans ?_
  refine ((Submodule.Quotient.equiv_apply _ _ _ _ _).trans (Submodule.mapQ_apply _ _ _ _)).trans ?_
  exact congrArg Submodule.Quotient.mk (LinearEquiv.symm_apply_apply _ x)

/-- The quotient of `π^* M~` by the submodule with sections `K U` is finite locally free when the
modules `(Γ(Y, U) ⊗[R] M) ⧸ K U` are finite projective. -/
theorem isFiniteLocallyFree_pullbackTildeQuotient
    (h : ∀ U : Y.affineOpens, letI := π.sectionsAlgebra U
      Module.Finite Γ(Y, U) ((Γ(Y, U) ⊗[R] M) ⧸ K U) ∧
        Module.Projective Γ(Y, U) ((Γ(Y, U) ⊗[R] M) ⧸ K U)) :
    Modules.isFiniteLocallyFree Y (π.pullbackTildeSubmoduleData M K hK).quotient :=
  (Modules.isFiniteLocallyFree_iff_forall_isAffineOpen _).2 fun U hU ↦
    letI := π.sectionsAlgebra U
    let e := π.sectionsPullbackTildeQuotientEquiv M K hK ⟨U, hU⟩
    have := (h ⟨U, hU⟩).1
    have := (h ⟨U, hU⟩).2
    ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

/-- **Base change.** Let `g : Y' ⟶ Y` be a morphism over `Spec R`. If for affine opens `U` of `Y`
and `V ≤ g⁻¹ U` of `Y'` the submodule `K' V` is spanned by the image of `K U`, then the submodule of
`π'^* M~` given by `K'` is the pullback along `g` of the submodule of `π^* M~` given by `K`. -/
theorem isPullbackAlong_pullbackTildeSubmoduleData {Y' : Scheme.{u}} {π' : Y' ⟶ Spec R}
    (g : Y' ⟶ Y) (hπ : g ≫ π = π')
    (K' : ∀ V : Y'.affineOpens,
      letI := π'.sectionsAlgebra V; Submodule Γ(Y', V) (Γ(Y', V) ⊗[R] M))
    (hK' : ∀ ⦃U V : Y'.affineOpens⦄ (h : V.val ≤ U.val),
      letI := π'.sectionsAlgebra U
      letI := π'.sectionsAlgebra V
      K' V = Submodule.span Γ(Y', V) ((π'.resₐ h).toLinearMap.rTensor M '' K' U))
    (h : ∀ (U : Y.affineOpens) (V : Y'.affineOpens) (hVU : V.val ≤ g ⁻¹ᵁ U.val),
      letI := π.sectionsAlgebra U
      letI := π'.sectionsAlgebra V
      K' V = Submodule.span Γ(Y', V)
        ((Scheme.Hom.appLEₐ g hπ hVU).toLinearMap.rTensor M '' K U)) :
    Modules.AffineSubmoduleData.IsPullbackAlong ((Modules.pullbackCompIsoOfEq hπ).hom.app (tilde M))
      (π.pullbackTildeSubmoduleData M K hK) (π'.pullbackTildeSubmoduleData M K' hK') :=
  .of_forall_submodule_eq_span fun U V hVU ↦ by
    let := π.sectionsAlgebra U
    let := π'.sectionsAlgebra V
    rw [pullbackTildeSubmoduleData_submodule, pullbackTildeSubmoduleData_submodule, h U V hVU,
      Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    exact congrArg _ (Set.image_congr fun x _ ↦
      (g.pullbackCompIsoOfEq_hom_app_pullbackTildeSectionsEquiv M hπ U.property V.property hVU
        x).symm)

end AlgebraicGeometry.Scheme.Hom
