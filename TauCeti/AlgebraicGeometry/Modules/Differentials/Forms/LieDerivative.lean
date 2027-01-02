/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.DeRham
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Forms
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# The Lie derivative of relative differential forms along a vector field

Let `X` be a scheme over commutative rings `k` and `R`, and let `D` be a `k`-linear vector field on
`X`. Suppose that `d (D r) = 0` in the relative differentials for every `r : R`, for instance that
`D` lifts a derivation of `R`. The vector field `D` need not be `R`-linear. The Lie derivatives
`Derivation.deRhamLieDerivForms` along `D_U`, for `U` affine, commute with restriction,
so they glue to an additive endomorphism `L_D` of the sheaf `Ωᵖ_{X/R}`.

## Main declarations

* `AlgebraicGeometry.Scheme.VectorField.lieDerivative`: the Lie derivative `L_D` on `Ωᵖ_{X/R}`.
* `AlgebraicGeometry.Scheme.VectorField.lieDerivative_app_differentialFormsSectionsEquiv`: over an
  affine open `U`, `L_D` is the Lie derivative of algebraic forms along `D_U`.
* `AlgebraicGeometry.Scheme.VectorField.lieDerivative_unique`: the affine formula determines
  the Lie derivative uniquely.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199--213, §3.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.VectorField

variable {k R : Type u} [CommRing k] [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.Over (Spec (.of R))]

attribute [local instance] algebraOfOver

variable (D : X.VectorField k)
  (hD : ∀ (U : X.affineOpens) (r : R),
    KaehlerDifferential.D R Γ(X, U) (D.app U (algebraMap R Γ(X, U) r)) = 0) (p : ℕ)

private lemma map_affineLie {V U : X.affineOpens} (hVU : V.val ≤ U.val)
    (ω : DeRham.Forms R Γ(X, U) p) :
    letI : Algebra Γ(X, U) Γ(X, V) := (Scheme.Hom.appLE (𝟙 X) U.val V.val hVU).hom.toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(X, V) :=
      Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R (𝟙 X) U.val V.val hVU
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVU).op
        (differentialFormsSectionsEquiv R X U p ((D.app U).deRhamLieDerivForms (hD U) p ω)) =
      differentialFormsSectionsEquiv R X V p ((D.app V).deRhamLieDerivForms (hD V) p
        (DeRham.pullback (IsScalarTower.toAlgHom R Γ(X, U) Γ(X, V)) p ω)) := by
  let : Algebra Γ(X, U) Γ(X, V) := (Scheme.Hom.appLE (𝟙 X) U.val V.val hVU).hom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(X, V) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R (𝟙 X) U.val V.val hVU
  rw [map_differentialFormsSectionsEquiv R X hVU p]
  refine congrArg (differentialFormsSectionsEquiv R X V p)
    (Derivation.pullback_deRhamLieDerivForms _ (hD U) (hD V) (fun a ↦ ?_) ω)
  have h (b : Γ(X, U)) : algebraMap Γ(X, U) Γ(X, V) b = X.presheaf.map (homOfLE hVU).op b := by
    simp only [RingHom.algebraMap_toAlgebra, Scheme.Hom.id_appLE]
  rw [IsScalarTower.coe_toAlgHom', h, h]
  exact (D.app_map (homOfLE hVU) a).symm

private def affineLieApp (U : X.affineOpens) :
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.obj (op U.val) ⟶
      (differentialForms R (X ↘ Spec (.of R)) p).presheaf.obj (op U.val) :=
  AddCommGrpCat.ofHom
    ((differentialFormsSectionsEquiv R X U p).toAddEquiv.toAddMonoidHom.comp
      (((D.app U).deRhamLieDerivForms (hD U) p).comp
        (differentialFormsSectionsEquiv R X U p).symm.toAddEquiv.toAddMonoidHom))

private lemma affineLieApp_apply (U : X.affineOpens) (ω : DeRham.Forms R Γ(X, U) p) :
    D.affineLieApp hD p U (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X U p ((D.app U).deRhamLieDerivForms (hD U) p ω) := by
  -- The underlying function of ofHom is the composite of the three additive maps.
  let e := differentialFormsSectionsEquiv R X U p
  exact congrArg (fun x ↦ e ((D.app U).deRhamLieDerivForms (hD U) p x)) (e.symm_apply_apply ω)

private def affineLieHom :
    (inducedFunctor (fun U : X.affineOpens ↦ U.val)).op ⋙
        (differentialForms R (X ↘ Spec (.of R)) p).presheaf ⟶
      (inducedFunctor (fun U : X.affineOpens ↦ U.val)).op ⋙
        (differentialForms R (X ↘ Spec (.of R)) p).presheaf where
  app U := D.affineLieApp hD p U.unop
  naturality U V i := by
    ext ω
    obtain ⟨α, rfl⟩ := (differentialFormsSectionsEquiv R X U.unop p).surjective ω
    let h : V.unop.val ≤ U.unop.val := leOfHom i.unop.hom
    simp only [Functor.comp_map, Functor.op_map, inducedFunctor_map, ConcreteCategory.comp_apply]
    rw [show i.unop.hom = homOfLE h from Subsingleton.elim _ _,
      affineLieApp_apply, map_affineLie D hD p h,
      map_differentialFormsSectionsEquiv R X h p, affineLieApp_apply]

private lemma affineLieHom_app_apply (U : X.affineOpens) (ω : DeRham.Forms R Γ(X, U) p) :
    (D.affineLieHom hD p).app (op U) (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X U p ((D.app U).deRhamLieDerivForms (hD U) p ω) :=
  D.affineLieApp_apply hD p U ω

/-- The Lie derivative along `D` of relative differential `p`-forms, for a vector field `D` with
`d (D r) = 0` in the relative differentials for every `r` in the base ring `R`. -/
def lieDerivative : (differentialForms R (X ↘ Spec (.of R)) p).presheaf ⟶
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _ ⟨_, (differentialForms R (X ↘ Spec (.of R)) p).isSheaf⟩
    X.isBasis_range_affineOpens (D.affineLieHom hD p)

/-- Over an affine open `U`, the Lie derivative along `D` is the Lie derivative of algebraic
differential forms along the derivation `D_U`. -/
@[simp]
theorem lieDerivative_app_differentialFormsSectionsEquiv (U : X.affineOpens)
    (ω : DeRham.Forms R Γ(X, U) p) :
    (D.lieDerivative hD p).app (op U.val) (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X U p ((D.app U).deRhamLieDerivForms (hD U) p ω) := by
  unfold lieDerivative
  rw [TopCat.Sheaf.extend_hom_app _ ⟨_, _⟩ X.isBasis_range_affineOpens, affineLieHom_app_apply]

/-- The formula on affine opens uniquely determines the Lie derivative on relative forms. -/
theorem lieDerivative_unique
    (φ : (differentialForms R (X ↘ Spec (.of R)) p).presheaf ⟶
      (differentialForms R (X ↘ Spec (.of R)) p).presheaf)
    (hφ : ∀ (U : X.affineOpens) (ω : DeRham.Forms R Γ(X, U) p),
      φ.app (op U.val) (differentialFormsSectionsEquiv R X U p ω) =
        differentialFormsSectionsEquiv R X U p ((D.app U).deRhamLieDerivForms (hD U) p ω)) :
    φ = D.lieDerivative hD p := by
  apply TopCat.Sheaf.hom_ext _ ⟨_, (differentialForms R (X ↘ Spec (.of R)) p).isSheaf⟩
    X.isBasis_range_affineOpens
  intro U
  ext ω
  obtain ⟨α, rfl⟩ := (differentialFormsSectionsEquiv R X U p).surjective ω
  exact (hφ U α).trans (D.lieDerivative_app_differentialFormsSectionsEquiv hD p U α).symm

end AlgebraicGeometry.Scheme.VectorField
