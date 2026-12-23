/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# The multiplier kernel of a closed subgroup scheme of `GLₙ × 𝔾_m`

Let `I` be a Hopf ideal of the coordinate Hopf algebra of `GLₙ × 𝔾_m`, and `G` the closed subgroup
scheme it cuts out. The second projection restricts to a character `ν : G → 𝔾_m`, `(g, r) ↦ r`,
the *multiplier* when `G` is a group of similitudes. This file describes the kernel of `ν` for
every `I`: its points are the points `(g, r)` of `G` with `r = 1`, naturally in the value algebra.
The similitude groups of a constant form (`TauCeti.ConstantFormSimilitude`), of a quadratic form
(`TauCeti.QuadraticSimilitude`) and of a form with commuting operators
(`TauCeti.EquivariantSimilitude`) are instances.

## Main declarations

* `TauCeti.ConstantFormSimilitude.quotientMultiplierKernelHopfIdeal`: the Hopf ideal of `ker ν` in
  the coordinate Hopf algebra of `G`, and
  `TauCeti.ConstantFormSimilitude.quotientMultiplierKernelCoordinateHopfAlgebra`, its quotient.
* `TauCeti.ConstantFormSimilitude.mem_quotientPointsSubgroup_quotientMultiplierKernelHopfIdeal_iff`:
  a point of `G` lies in `ker ν` exactly when its unit is `1`.
* `TauCeti.ConstantFormSimilitude.quotientMultiplierKernelPointsMulEquiv`: the points of `ker ν`,
  given a description of those of `G` as in
  `TauCeti.ConstantFormSimilitude.quotientPointsMulEquiv`, with the naturality
  `quotientMultiplierKernelPointsMulEquiv_mapValue`.
* `TauCeti.ConstantFormSimilitude.quotient_eq_quotient_of_eq_quotientMultiplierKernelHopfIdeal`
  and `TauCeti.ConstantFormSimilitude.mkQuotient_comp_mkQuotient_comp_eqToHom`: transport of
  `ker ν` along an equality of Hopf ideals.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.ConstantFormSimilitude

universe u w

variable (R : Type u) [CommRing R] (n : ℕ) (I : HopfIdeal R (ambientHopfAlgebra R n))

/-- The Hopf ideal cutting out the kernel of the character `(g, r) ↦ r` of the closed subgroup
scheme of `GLₙ × 𝔾_m` defined by `I`. -/
noncomputable def quotientMultiplierKernelHopfIdeal :
    HopfIdeal R (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I) :=
  CommHopfAlgCat.kernelHopfIdeal (inr R n ≫ CommHopfAlgCat.mkQuotient (ambientHopfAlgebra R n) I)

theorem quotientMultiplierKernelHopfIdeal_def : quotientMultiplierKernelHopfIdeal R n I =
    CommHopfAlgCat.kernelHopfIdeal
      (inr R n ≫ CommHopfAlgCat.mkQuotient (ambientHopfAlgebra R n) I) :=
  (rfl)

/-- The coordinate Hopf algebra of the kernel of the character `(g, r) ↦ r` of the closed subgroup
scheme of `GLₙ × 𝔾_m` defined by `I`. -/
noncomputable abbrev quotientMultiplierKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)
    (quotientMultiplierKernelHopfIdeal R n I)

variable {R n} in
/-- If `K` and `K'` are the kernels of the multiplier for equal Hopf ideals `I` and `J`, their
coordinate Hopf algebras are equal. -/
theorem quotient_eq_quotient_of_eq_quotientMultiplierKernelHopfIdeal
    {I J : HopfIdeal R (ambientHopfAlgebra R n)} (h : I = J)
    {K : HopfIdeal R (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)}
    (hK : K = quotientMultiplierKernelHopfIdeal R n I)
    {K' : HopfIdeal R (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) J)}
    (hK' : K' = quotientMultiplierKernelHopfIdeal R n J) :
    CommHopfAlgCat.quotient (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I) K =
      CommHopfAlgCat.quotient (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) J) K' := by
  subst h hK hK'
  rfl

variable {R n} in
/-- Transporting the kernel of the multiplier along an equality of Hopf ideals transports its
quotient morphism from the coordinate Hopf algebra of `GLₙ × 𝔾_m`. -/
@[reassoc]
theorem mkQuotient_comp_mkQuotient_comp_eqToHom {I J : HopfIdeal R (ambientHopfAlgebra R n)}
    (h : I = J) {K : HopfIdeal R (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)}
    (hK : K = quotientMultiplierKernelHopfIdeal R n I)
    {K' : HopfIdeal R (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) J)}
    (hK' : K' = quotientMultiplierKernelHopfIdeal R n J) :
    CommHopfAlgCat.mkQuotient _ I ≫ CommHopfAlgCat.mkQuotient _ K ≫
        eqToHom (quotient_eq_quotient_of_eq_quotientMultiplierKernelHopfIdeal h hK hK') =
      CommHopfAlgCat.mkQuotient _ J ≫ CommHopfAlgCat.mkQuotient _ K' := by
  subst h hK hK'
  rw [eqToHom_refl, Category.comp_id]

section Points

variable {A : Type w} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- A point of the closed subgroup scheme of `GLₙ × 𝔾_m` defined by `I` lies in the kernel of the
character `(g, r) ↦ r` exactly when the unit of its pair is `1`. -/
theorem mem_quotientPointsSubgroup_quotientMultiplierKernelHopfIdeal_iff
    (f : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)
      (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)
        (quotientMultiplierKernelHopfIdeal R n I) (CommAlgCat.of R A) ↔
      (ambientPointsMulEquiv R n A (CommHopfAlgCat.quotientPointsHom (ambientHopfAlgebra R n) I
        (CommAlgCat.of R A) f)).2 = 1 := by
  rw [quotientMultiplierKernelHopfIdeal_def, ← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    ← MulEquiv.map_eq_one_iff MultiplicativeGroup.pointsMulEquiv, Units.ext_iff, Units.ext_iff,
    coe_ambientPointsMulEquiv_snd, CommHopfAlgCat.quotientPointsHom_apply_apply,
    ← CommHopfAlgCat.mkQuotient_apply]
  simp [MultiplicativeGroup.pointsMulEquiv_apply, multiplierCoord_def]

/-- **The points of the kernel of the multiplier**: if `S` describes the points of the closed
subgroup scheme of `GLₙ × 𝔾_m` defined by `I`, those of the kernel of `(g, r) ↦ r` are the pairs
`(g, r)` in `S` with `r = 1`. -/
noncomputable def quotientMultiplierKernelPointsMulEquiv (S : Subgroup (GL (Fin n) A × Aˣ))
    (hS : ∀ g, g ∈ CommHopfAlgCat.quotientPointsSubgroup (ambientHopfAlgebra R n) I
        (CommAlgCat.of R A) ↔ ambientPointsMulEquiv R n A g ∈ S) :
    HopfAlgebra.points (R := R) (H := quotientMultiplierKernelCoordinateHopfAlgebra R n I)
        (CommAlgCat.of R A) ≃*
      ((MonoidHom.snd (GL (Fin n) A) Aˣ).comp S.subtype).ker :=
  ((CommHopfAlgCat.quotientPointsSubgroupNatIso (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)
      (quotientMultiplierKernelHopfIdeal R n I)).app (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    (Subgroup.congrOfMapEq (quotientPointsMulEquiv R n I S hS) <|
      Subgroup.map_equiv_eq_of_forall_mem_iff _ fun f ↦ by
        rw [mem_quotientPointsSubgroup_quotientMultiplierKernelHopfIdeal_iff,
          quotientPointsMulEquiv_coe R n I S hS, MonoidHom.mem_ker, MonoidHom.comp_apply,
          Subgroup.coe_subtype, MonoidHom.coe_snd])

/-- The pair underlying a point of the kernel of the multiplier is that of its image in the closed
subgroup scheme defined by `I`. -/
theorem coe_quotientMultiplierKernelPointsMulEquiv (S : Subgroup (GL (Fin n) A × Aˣ))
    (hS : ∀ g, g ∈ CommHopfAlgCat.quotientPointsSubgroup (ambientHopfAlgebra R n) I
        (CommAlgCat.of R A) ↔ ambientPointsMulEquiv R n A g ∈ S)
    (f : HopfAlgebra.points (R := R) (H := quotientMultiplierKernelCoordinateHopfAlgebra R n I)
      (CommAlgCat.of R A)) :
    (quotientMultiplierKernelPointsMulEquiv R n I S hS f : S) =
      quotientPointsMulEquiv R n I S hS (CommHopfAlgCat.quotientPointsHom
        (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)
        (quotientMultiplierKernelHopfIdeal R n I) (CommAlgCat.of R A) f) :=
  -- Both sides apply `quotientPointsMulEquiv` to the point of the subgroup scheme underlying `f`.
  (Subgroup.coe_congrOfMapEq_apply (quotientPointsMulEquiv R n I S hS) _ _).trans <|
    congrArg (quotientPointsMulEquiv R n I S hS) <| congrArg Subtype.val <|
      CommHopfAlgCat.quotientPointsSubgroupNatIso_hom_app_apply
        (CommHopfAlgCat.quotient (ambientHopfAlgebra R n) I)
        (quotientMultiplierKernelHopfIdeal R n I) (CommAlgCat.of R A) f

/-- **The points of the kernel of the multiplier are natural in the value algebra.** -/
theorem quotientMultiplierKernelPointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (S : Subgroup (GL (Fin n) A × Aˣ))
    (hS : ∀ g, g ∈ CommHopfAlgCat.quotientPointsSubgroup (ambientHopfAlgebra R n) I
        (CommAlgCat.of R A) ↔ ambientPointsMulEquiv R n A g ∈ S)
    (S' : Subgroup (GL (Fin n) B × Bˣ))
    (hS' : ∀ g, g ∈ CommHopfAlgCat.quotientPointsSubgroup (ambientHopfAlgebra R n) I
        (CommAlgCat.of R B) ↔ ambientPointsMulEquiv R n B g ∈ S')
    (f : HopfAlgebra.points (R := R) (H := quotientMultiplierKernelCoordinateHopfAlgebra R n I)
      (CommAlgCat.of R A)) :
    ((quotientMultiplierKernelPointsMulEquiv R n I S' hS'
        (AlgHom.mapValue (H := quotientMultiplierKernelCoordinateHopfAlgebra R n I) φ f) : S') :
          GL (Fin n) B × Bˣ) =
      Prod.map (GeneralLinearGroup.map (φ : A →+* B)) (Units.map (φ : A →* B))
        (quotientMultiplierKernelPointsMulEquiv R n I S hS f : S) := by
  rw [coe_quotientMultiplierKernelPointsMulEquiv, coe_quotientMultiplierKernelPointsMulEquiv,
    ← CommHopfAlgCat.mapValue_quotientPointsHom, quotientPointsMulEquiv_mapValue R n I φ S hS]

end Points

end TauCeti.ConstantFormSimilitude
