/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.Mul
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections

/-!
# Morphisms out of tensor products of exterior powers of finite locally free sheaves

A morphism of `𝒪_X`-modules out of `⋀ᵃ A ⊗ ⋀ᵇ B`, for finite locally free `A` and `B`, is
determined by its values on the sections `(v₁ ∧ ⋯ ∧ vₐ) ⊗ (w₁ ∧ ⋯ ∧ w_b)` over the affine opens of
`X`, and likewise for three tensor factors. Over an affine open `U`, the sections of `⋀ᵃ A ⊗ ⋀ᵇ B`
are the image of `⋀ᵃ Γ(A, U) ⊗ ⋀ᵇ Γ(B, U)`, because the sections functor is compatible with
exterior powers (`Scheme.Modules.bijective_exteriorPowerSections`) and tensor products
(`Scheme.Modules.bijective_μ_sectionsFunctor`) of quasi-coherent modules. This reduces both
statements to the module-level `ModuleCat.exteriorPower.tensor_hom_ext`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower_tensor_hom_ext`: morphisms out
  of `⋀ᵃ A ⊗ ⋀ᵇ B` agreeing on tensors of wedges over the affine opens are equal;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower_tensor_tensor_hom_ext`: the same
  for `(⋀ᵃ A ⊗ ⋀ᵖ P) ⊗ ⋀^q Q`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

/-- Morphisms of `𝒪_X`-modules agreeing on the sections over every affine open are equal. -/
private lemma hom_ext_of_isAffineOpen {M N : X.Modules} {φ ψ : M ⟶ N}
    (h : ∀ U : X.Opens, IsAffineOpen U → (sectionsFunctor U).map φ = (sectionsFunctor U).map ψ) :
    φ = ψ :=
  SheafOfModules.hom_ext_of_isBasis (B := fun U : X.affineOpens ↦ (U : X.Opens))
    (by simpa using X.isBasis_affineOpens) fun U ↦ ConcreteCategory.congr_hom (h U U.property)

/-- Over an affine open `U`, the sections of `⋀ᵃ A ⊗ ⋀ᵇ B` are the image of
`⋀ᵃ Γ(A, U) ⊗ ⋀ᵇ Γ(B, U)`. -/
private lemma epi_exteriorPowerSections_tensorHom_μ {A B : X.Modules} [A.IsLocallyFree]
    [A.IsFinitePresentation] [B.IsLocallyFree] [B.IsFinitePresentation] {U : X.Opens}
    (hU : IsAffineOpen U) (a b : ℕ) :
    Epi ((A.exteriorPowerSections U a ⊗ₘ B.exteriorPowerSections U b) ≫
      Functor.LaxMonoidal.μ (sectionsFunctor U) D[a,A] D[b,B]) :=
  (ModuleCat.epi_iff_surjective _).2 ((bijective_μ_sectionsFunctor D[a,A] D[b,B] hU).2.comp
    (TensorProduct.map_surjective (A.bijective_exteriorPowerSections hU a).2
      (B.bijective_exteriorPowerSections hU b).2))

/-- A morphism out of `⋀ᵃ A ⊗ ⋀ᵇ B`, for finite locally free `A` and `B`, is determined by its
values on the sections `(v₁ ∧ ⋯ ∧ vₐ) ⊗ (w₁ ∧ ⋯ ∧ w_b)` over the affine opens. -/
theorem exteriorPower_tensor_hom_ext {A B : X.Modules} [A.IsLocallyFree]
    [A.IsFinitePresentation] [B.IsLocallyFree] [B.IsFinitePresentation] {a b : ℕ}
    {T : X.Modules} {φ ψ : D[a,A] ⊗ D[b,B] ⟶ T}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (v : Fin a → Γ(A, U)) (w : Fin b → Γ(B, U)),
      φ.app U (tmulRight D[a,A] (L := D[b,B])
        (B.exteriorPowerSections U b (ModuleCat.exteriorPower.mk w))
        (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v))) =
      ψ.app U (tmulRight D[a,A] (L := D[b,B])
        (B.exteriorPowerSections U b (ModuleCat.exteriorPower.mk w))
        (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v)))) :
    φ = ψ :=
  hom_ext_of_isAffineOpen fun U hU ↦ by
    refine (epi_exteriorPowerSections_tensorHom_μ hU a b).left_cancellation _ _
      (ModuleCat.exteriorPower.tensor_hom_ext (R := Γ(X, U)) fun v w ↦ ?_)
    -- `tmulRight` is the tensor map `μ` of the sections functor applied to a pure tensor.
    exact (congrArg (Hom.app φ U) (tmulRight_apply _ _ _)).symm.trans
      ((h U hU v w).trans (congrArg (Hom.app ψ U) (tmulRight_apply _ _ _)))

/-- A morphism out of `(⋀ᵃ A ⊗ ⋀ᵖ P) ⊗ ⋀^q Q`, for finite locally free `A`, `P` and `Q`, is
determined by its values on the sections `((v₁ ∧ ⋯ ∧ vₐ) ⊗ (w₁ ∧ ⋯ ∧ wₚ)) ⊗ (w'₁ ∧ ⋯ ∧ w'_q)`
over the affine opens. -/
theorem exteriorPower_tensor_tensor_hom_ext {A P Q : X.Modules} [A.IsLocallyFree]
    [A.IsFinitePresentation] [P.IsLocallyFree] [P.IsFinitePresentation] [Q.IsLocallyFree]
    [Q.IsFinitePresentation] {a p q : ℕ} {T : X.Modules}
    {φ ψ : (D[a,A] ⊗ D[p,P]) ⊗ D[q,Q] ⟶ T}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (v : Fin a → Γ(A, U)) (w : Fin p → Γ(P, U))
      (w' : Fin q → Γ(Q, U)),
      φ.app U (tmulRight (D[a,A] ⊗ D[p,P]) (L := D[q,Q])
        (Q.exteriorPowerSections U q (ModuleCat.exteriorPower.mk w'))
        (tmulRight D[a,A] (L := D[p,P]) (P.exteriorPowerSections U p (ModuleCat.exteriorPower.mk w))
          (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v)))) =
      ψ.app U (tmulRight (D[a,A] ⊗ D[p,P]) (L := D[q,Q])
        (Q.exteriorPowerSections U q (ModuleCat.exteriorPower.mk w'))
        (tmulRight D[a,A] (L := D[p,P]) (P.exteriorPowerSections U p (ModuleCat.exteriorPower.mk w))
          (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v))))) :
    φ = ψ :=
  hom_ext_of_isAffineOpen fun U hU ↦ by
    have hAP := (ModuleCat.epi_iff_surjective _).1
      (epi_exteriorPowerSections_tensorHom_μ (A := A) (B := P) hU a p)
    have hπ : Epi ((((A.exteriorPowerSections U a ⊗ₘ P.exteriorPowerSections U p) ≫
        Functor.LaxMonoidal.μ (sectionsFunctor U) D[a,A] D[p,P]) ⊗ₘ
          Q.exteriorPowerSections U q) ≫
        Functor.LaxMonoidal.μ (sectionsFunctor U) (D[a,A] ⊗ D[p,P]) D[q,Q]) :=
      (ModuleCat.epi_iff_surjective _).2 ((bijective_μ_sectionsFunctor _ _ hU).2.comp
        (TensorProduct.map_surjective hAP (Q.bijective_exteriorPowerSections hU q).2))
    refine hπ.left_cancellation _ _ (ModuleCat.hom_ext (TensorProduct.ext (TensorProduct.ext ?_)))
    refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun w' ↦ ?_)
    -- As in `exteriorPower_tensor_hom_ext`, unfold `tmulRight` to the tensor map `μ`.
    exact (congrArg (Hom.app φ U) ((tmulRight_apply _ _ _).trans
        (congrArg (fun t ↦ Functor.LaxMonoidal.μ (sectionsFunctor U) _ _ (t ⊗ₜ _))
          (tmulRight_apply _ _ _)))).symm.trans
      ((h U hU v w w').trans (congrArg (Hom.app ψ U) ((tmulRight_apply _ _ _).trans
        (congrArg (fun t ↦ Functor.LaxMonoidal.μ (sectionsFunctor U) _ _ (t ⊗ₜ _))
          (tmulRight_apply _ _ _)))))

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
