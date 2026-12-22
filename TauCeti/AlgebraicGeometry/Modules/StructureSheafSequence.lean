/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# The structure-sheaf sequence of a dominant morphism

Morphisms into the structure sheaf are determined by pullback along a quasi-compact,
scheme-theoretically dominant morphism. See `VectorBundle/DenseOpen.lean`.

For a quasi-compact, scheme-theoretically dominant morphism `f : X ⟶ Y`, the map
`𝒪_Y → f_* 𝒪_X` is injective. Together with its cokernel it forms a short exact sequence
of sheaves of modules. If `f` is affine, the cokernel is quasicoherent, and its sections over every
affine open `U` of `Y` identify `Γ(Y, U)`-linearly with the quotient `Γ(X, f ⁻¹ᵁ U) ⧸ Γ(Y, U)`
(`AlgebraicGeometry.Scheme.Hom.cokernelUnitToPushforwardSectionsEquiv`). When `f` is finite, the
cokernel is of finite type without any Noetherian hypothesis
(`AlgebraicGeometry.Scheme.Hom.isFiniteType_cokernel_unitToPushforwardObjUnit`).

For a normalization this cokernel measures the failure of regular functions on the
normalization to descend. Its exact sequence is the input to the cohomological comparison
between a curve and its normalization. Quasi-compactness suffices for injectivity, and no
finiteness or Noetherian hypothesis is imposed on the affine cokernel results.

The sequence is Mathlib's `ShortComplex.cokernelSequence`, and its first map is Mathlib's
`SheafOfModules.unitToPushforwardObjUnit`. Its short exactness follows from the generic
`TauCeti.cokernelSequence_shortExact` applied to that monomorphism.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise IV.1.8 (the normalization sequence).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For a quasi-compact scheme-theoretically dominant morphism, pullback of regular functions
is a monomorphism of sheaves of modules. -/
instance mono_unitToPushforwardObjUnit
    [QuasiCompact f] [IsSchemeTheoreticallyDominant f] :
    Mono (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  apply _root_.PresheafOfModules.mono_of_injective
  intro U
  -- The component of the module-sheaf unit is the structure-presheaf map `f.app`.
  exact f.app_injective U.unop

/-- For an affine morphism the quotient of the direct image of the structure sheaf by the
image of the base's structure sheaf is quasicoherent. Injectivity is not required. -/
instance isQuasicoherent_cokernel_unitToPushforwardObjUnit
    [IsAffineHom f] :
    (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)).IsQuasicoherent := by
  have : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_structureSheaf X
  have h := Scheme.Modules.isQuasicoherent_pushforward (SheafOfModules.unit X.ringCatSheaf) f
  have : ((SheafOfModules.pushforward f.toRingCatSheafHom).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent := by
    simpa only [Scheme.Modules.pushforward] using h
  exact Scheme.Modules.isQuasicoherent_cokernel _

private theorem map_range_sectionsUnitToPushforward {U : Y.Opens} :
    letI := (f.app U).hom.toAlgebra
    let φ := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
    ((Scheme.Modules.sectionsFunctor U).map φ).hom.range.map
        (Scheme.Modules.pushforwardUnitSectionsLinearEquiv f U).toLinearMap =
      1 := by
  let _ := (f.app U).hom.toAlgebra
  let φ := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  ext b
  simp only [Submodule.mem_one]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hb⟩
    exact ⟨a, (Scheme.Modules.pushforwardUnitSectionsLinearEquiv_apply f U _).symm.trans hb⟩
  · rintro ⟨a, hb⟩
    exact ⟨((Scheme.Modules.sectionsFunctor U).map φ).hom a, ⟨a, rfl⟩,
      (Scheme.Modules.pushforwardUnitSectionsLinearEquiv_apply f U _).trans hb⟩

/-- Over an affine open `U` of `Y`, the sections of `coker(𝒪_Y ⟶ f_* 𝒪_X)` for an affine morphism
`f : X ⟶ Y` identify `Γ(Y, U)`-linearly with the quotient `Γ(X, f ⁻¹ᵁ U) ⧸ Γ(Y, U)`. -/
def cokernelUnitToPushforwardSectionsEquiv [IsAffineHom f] {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Γ(cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom), U) ≃ₗ[Γ(Y, U)]
      (Γ(X, f ⁻¹ᵁ U) ⧸ (1 : Submodule Γ(Y, U) Γ(X, f ⁻¹ᵁ U))) :=
  letI := (f.app U).hom.toAlgebra
  let M : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let N : Y.Modules := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)
  let φ : M ⟶ N := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let _ : M.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf Y
  let _ : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_structureSheaf X
  let _ : N.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward (SheafOfModules.unit X.ringCatSheaf) f
  (Scheme.Modules.sectionsCokernelEquiv φ hU).trans <|
    Submodule.Quotient.equiv _ _ (Scheme.Modules.pushforwardUnitSectionsLinearEquiv f U)
      (map_range_sectionsUnitToPushforward f)

/-- Under `cokernelUnitToPushforwardSectionsEquiv`, the projection to the cokernel acts on sections
over `U` as the quotient map `Γ(X, f ⁻¹ᵁ U) → Γ(X, f ⁻¹ᵁ U) ⧸ Γ(Y, U)`. -/
@[simp]
theorem cokernelUnitToPushforwardSectionsEquiv_π_app [IsAffineHom f] {U : Y.Opens}
    (hU : IsAffineOpen U) (s : Γ(X, f ⁻¹ᵁ U)) :
    letI := (f.app U).hom.toAlgebra
    f.cokernelUnitToPushforwardSectionsEquiv hU
      (Scheme.Modules.Hom.app
        (cokernel.π (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) U s) =
      Submodule.Quotient.mk s := by
  let _ := (f.app U).hom.toAlgebra
  let M : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let N : Y.Modules := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)
  let φ : M ⟶ N := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have : M.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf Y
  have : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_structureSheaf X
  have : N.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward (SheafOfModules.unit X.ringCatSheaf) f
  let e := Submodule.Quotient.equiv _ _ (Scheme.Modules.pushforwardUnitSectionsLinearEquiv f U)
    (map_range_sectionsUnitToPushforward f)
  -- Compose the section and quotient equations with their section-module presentations fixed.
  unfold cokernelUnitToPushforwardSectionsEquiv
  exact (congrArg e (Scheme.Modules.sectionsCokernelEquiv_π_app φ hU s)).trans
    (congrArg Submodule.Quotient.mk (Scheme.Modules.pushforwardUnitSectionsLinearEquiv_apply f U s))

/-- For a finite morphism `f : X ⟶ Y`, the cokernel `coker(𝒪_Y ⟶ f_* 𝒪_X)` is of finite type,
with no Noetherian hypothesis on `X` or `Y`. -/
instance isFiniteType_cokernel_unitToPushforwardObjUnit [IsFinite f] :
    (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :
      Y.Modules).IsFiniteType := by
  have : (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :
      Y.Modules).IsQuasicoherent :=
    f.isQuasicoherent_cokernel_unitToPushforwardObjUnit
  refine Scheme.Modules.isFiniteType_of_finite_sections
    (cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) fun U hU ↦ ?_
  let := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
  exact .equiv (f.cokernelUnitToPushforwardSectionsEquiv hU).symm

end

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- Morphisms from an `𝒪_X`-module into the structure sheaf are uniquely determined by their
pullback along a quasi-compact, scheme-theoretically dominant morphism. -/
theorem unit_hom_ext_of_pullback_map_eq {U X : Scheme.{u}} (j : U ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {M : X.Modules} {ψ₁ ψ₂ : M ⟶ unit X}
    (h : (pullback j).map ψ₁ = (pullback j).map ψ₂) : ψ₁ = ψ₂ := by
  have htrans := congrArg ((pullbackPushforwardAdjunction j).homEquiv M (unit U))
    (congrArg (· ≫ (pullbackObjUnitIso j).hom) h)
  let m : unit X ⟶ (pushforward j).obj (unit U) :=
    SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  have : Mono m := j.mono_unitToPushforwardObjUnit
  have hunit : (pullbackPushforwardAdjunction j).homEquiv (unit X) (unit U)
      (pullbackObjUnitIso j).hom = m :=
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom j
  apply (cancel_mono m).mp
  simpa only [Adjunction.homEquiv_naturality_left, hunit] using htrans

/-- Morphisms into a finite free `𝒪_X`-module are uniquely determined by their pullback along a
quasi-compact, scheme-theoretically dominant morphism. -/
theorem free_hom_ext_of_pullback_map_eq {U X : Scheme.{u}} (j : U ⟶ X)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {I : Type u} [Finite I] {M : X.Modules}
    {φ₁ φ₂ : M ⟶ _root_.SheafOfModules.free (R := X.ringCatSheaf) I}
    (h : (pullback j).map φ₁ = (pullback j).map φ₂) : φ₁ = φ₂ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let F : X.Modules := _root_.SheafOfModules.free (R := X.ringCatSheaf) I
  let e : F ≅
      ⨁ (fun _ : I ↦ unit X : I → X.Modules) :=
    (TauCeti.SheafOfModules.biproductIsoFree I).symm
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  apply unit_hom_ext_of_pullback_map_eq j
  simp only [Functor.map_comp, h]

end AlgebraicGeometry.Scheme.Modules
