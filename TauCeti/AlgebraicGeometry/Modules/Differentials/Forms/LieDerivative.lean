/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.DeRham
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# The Lie derivative of relative differential forms along a vector field

Let `X` be a scheme over commutative rings `k` and `R`, and let `D` be a `k`-linear vector field on
`X`. Suppose that `d (D r) = 0` in the relative differentials for every `r : R`, for instance that
`D` lifts a derivation of `R`. The vector field `D` need not be `R`-linear. The Lie derivatives
`Derivation.deRhamLieDeriv` along the derivations `D_U`, for `U` affine, commute with restriction,
so they glue to an additive endomorphism `L_D` of the sheaf `Ωᵖ_{X/R}`.

## Main declarations

* `AlgebraicGeometry.Scheme.VectorField.lieDerivative`: the Lie derivative `L_D` on `Ωᵖ_{X/R}`.
* `AlgebraicGeometry.Scheme.VectorField.lieDerivative_app_differentialFormsSectionsEquiv`: over an
  affine open `U`, `L_D` is the Lie derivative of algebraic forms along `D_U`.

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

private def affineLie (U : X.affineOpens) : DeRham.Forms R Γ(X, U) p →+ DeRham.Forms R Γ(X, U) p :=
  (((D.app U).deRhamLieDeriv (hD U)).toAddMonoidHom.comp
    (⋀[Γ(X, U)]^p Ω[Γ(X, U)⁄R]).subtype.toAddMonoidHom).codRestrict
      (⋀[Γ(X, U)]^p Ω[Γ(X, U)⁄R]).toAddSubmonoid
      fun ω ↦ (D.app U).deRhamLieDeriv_mem_exteriorPower (hD U) ω.property

private lemma coe_affineLie (U : X.affineOpens) (ω : DeRham.Forms R Γ(X, U) p) :
    (D.affineLie hD p U ω : ExteriorAlgebra Γ(X, U) Ω[Γ(X, U)⁄R]) =
      (D.app U).deRhamLieDeriv (hD U) ω :=
  rfl

private lemma map_affineLie {V U : X.affineOpens} (hVU : V.val ≤ U.val)
    (ω : DeRham.Forms R Γ(X, U) p) :
    letI : Algebra Γ(X, U) Γ(X, V) := (Scheme.Hom.appLE (𝟙 X) U.val V.val hVU).hom.toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(X, V) :=
      Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R (𝟙 X) U.val V.val hVU
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVU).op
        (differentialFormsSectionsEquiv R X U p (D.affineLie hD p U ω)) =
      differentialFormsSectionsEquiv R X V p (D.affineLie hD p V
        (DeRham.pullback (IsScalarTower.toAlgHom R Γ(X, U) Γ(X, V)) p ω)) := by
  let : Algebra Γ(X, U) Γ(X, V) := (Scheme.Hom.appLE (𝟙 X) U.val V.val hVU).hom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(X, V) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R (𝟙 X) U.val V.val hVU
  rw [map_differentialFormsSectionsEquiv R X hVU p]
  refine congrArg (differentialFormsSectionsEquiv R X V p) (Subtype.ext ?_)
  rw [DeRham.coe_pullback, coe_affineLie, coe_affineLie, DeRham.coe_pullback]
  refine Derivation.map_deRhamLieDeriv _ (hD U) (hD V) (fun a ↦ ?_) ω.val
  have h (b : Γ(X, U)) : algebraMap Γ(X, U) Γ(X, V) b = X.presheaf.map (homOfLE hVU).op b := by
    simp only [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact ConcreteCategory.congr_hom (Category.id_comp (X.presheaf.map (homOfLE hVU).op)) b
  rw [IsScalarTower.coe_toAlgHom', h, h]
  exact (D.app_map (homOfLE hVU) a).symm

private def affineLieHom :
    (inducedFunctor (fun U : X.affineOpens ↦ U.val)).op ⋙
        (differentialForms R (X ↘ Spec (.of R)) p).presheaf ⟶
      (inducedFunctor (fun U : X.affineOpens ↦ U.val)).op ⋙
        (differentialForms R (X ↘ Spec (.of R)) p).presheaf where
  app U := AddCommGrpCat.ofHom
    ((differentialFormsSectionsEquiv R X U.unop p).toAddEquiv.toAddMonoidHom.comp
      ((D.affineLie hD p U.unop).comp
        (differentialFormsSectionsEquiv R X U.unop p).symm.toAddEquiv.toAddMonoidHom))
  naturality U V i := by
    ext ω
    obtain ⟨α, rfl⟩ := (differentialFormsSectionsEquiv R X U.unop p).surjective ω
    let h : V.unop.val ≤ U.unop.val := leOfHom i.unop.hom
    let eU := differentialFormsSectionsEquiv R X U.unop p
    let eV := differentialFormsSectionsEquiv R X V.unop p
    refine (congrArg (fun x ↦ eV (D.affineLie hD p V.unop (eV.symm x)))
      (map_differentialFormsSectionsEquiv R X h p α)).trans ?_
    refine (congrArg (fun x ↦ eV (D.affineLie hD p V.unop x)) (eV.symm_apply_apply _)).trans ?_
    refine (D.map_affineLie hD p h α).symm.trans ?_
    exact congrArg (fun x ↦ (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE h).op
      (eU (D.affineLie hD p U.unop x))) (eU.symm_apply_apply α).symm

/-- The Lie derivative along `D` of relative differential `p`-forms, for a vector field `D` with
`d (D r) = 0` in the relative differentials for every `r` in the base ring `R`. -/
def lieDerivative : (differentialForms R (X ↘ Spec (.of R)) p).presheaf ⟶
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _ ⟨_, (differentialForms R (X ↘ Spec (.of R)) p).isSheaf⟩
    X.isBasis_range_affineOpens (D.affineLieHom hD p)

/-- Over an affine open `U`, the Lie derivative along `D` is the Lie derivative of algebraic
differential forms along the derivation `D_U`. -/
theorem lieDerivative_app_differentialFormsSectionsEquiv (U : X.affineOpens)
    (ω : DeRham.Forms R Γ(X, U) p) :
    (D.lieDerivative hD p).app (op U.val) (differentialFormsSectionsEquiv R X U p ω) =
      differentialFormsSectionsEquiv R X U p ⟨(D.app U).deRhamLieDeriv (hD U) ω.val,
        (D.app U).deRhamLieDeriv_mem_exteriorPower (hD U) ω.property⟩ := by
  unfold lieDerivative
  rw [TopCat.Sheaf.extend_hom_app _ ⟨_, _⟩ X.isBasis_range_affineOpens]
  exact congrArg (fun x ↦ differentialFormsSectionsEquiv R X U p (D.affineLie hD p U x))
    ((differentialFormsSectionsEquiv R X U p).symm_apply_apply ω)

/-- The Lie derivative of forms commutes with restriction to smaller opens. -/
theorem map_lieDerivative_app {V W : X.Opens} (hVW : V ≤ W)
    (ω : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    (differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVW).op
        ((D.lieDerivative hD p).app (op W) ω) =
      (D.lieDerivative hD p).app (op V)
        ((differentialForms R (X ↘ Spec (.of R)) p).presheaf.map (homOfLE hVW).op ω) :=
  ((D.lieDerivative hD p).naturality_apply (homOfLE hVW).op ω).symm

end AlgebraicGeometry.Scheme.VectorField
