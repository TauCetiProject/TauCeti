/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.ChangeOfRepresentative
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BreveCentralizer
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet

/-!
# The central Newton morphism of the `σ`-centralizer, as a morphism of affine groups

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius, `G = Spec H` an affine group over `E`, and `b ∈ G(Breve E)`. The
Newton morphism `ν_b : D → G` of `b` is defined over `Breve E`; this file does not need a conjugate
of it that is defined over `E`. Its values are central in the `σ`-centralizer

`J_b(A) = {g ∈ G(A ⊗[E] Breve E) | b σ(g) = g b}`,

and `TauCeti.MaxUnramifiedCompletion.newtonCentralizerHom` is the resulting natural homomorphism
`D(A) → J_b(A)` for commutative `E`-algebras `A`.

This file assumes that an affine group `Spec J` over `E` represents the functor `J_b`, through an
isomorphism `α` from its functor of points to `AlgHom.twistedCentralizerFunctor σ b`. For decent `b`
such a group is constructed in `TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer`. Then
the homomorphisms above come from a central morphism `ν_{b,J} : D → J_b` of affine groups over `E`.
It is the unique one whose composite with `J_b → G` over `Breve E` is `ν_b`. If a multiple `r ν_b`
is a cocharacter of `G` over `Breve E`, then `r ν_{b,J}` is a cocharacter of `J_b` over `E`.

## Main definitions

* `CategoryTheory.Iso.centralNewtonHom`: the coordinate map of `ν_{b,J} : D → J_b`.
* `CategoryTheory.Iso.centralCocharacter`: the coordinate map of the cocharacter
  `r ν_{b,J} : 𝔾ₘ → J_b`, for a cocharacter `l = r ν_b` of `G` over `Breve E`.

## Main results

* `CategoryTheory.Iso.hom_app_mapDomain_centralNewtonHom`: the effect on points.
* `CategoryTheory.Iso.isCentralPoint_centralNewtonHom`: `ν_{b,J}` is central.
* `CategoryTheory.Iso.mapValue_productMap_centralNewtonHom` and
  `CategoryTheory.Iso.eq_centralNewtonHom`: `ν_{b,J}` descends `ν_b`, and it is
  determined by this property.
* `CategoryTheory.Iso.centralNewtonHom_comp_isoOfTwistedConj_hom`: compatibility with
  the isomorphism `J_b ≅ J_c` for `c = g b σ(g)⁻¹`.
* `CategoryTheory.Iso.exists_iso_centralNewtonHom_comp_eq`: up to isomorphism, the pair
  of `J_b` and `ν_{b,J}` depends only on the class of `b` in Kottwitz's set `B(G)`.
* `CategoryTheory.Iso.centralNewtonHom_one` and `CategoryTheory.Iso.centralCocharacter_one`:
  `ν_{b,J}` and `r ν_{b,J}` are trivial for `b = 1`.
* `CategoryTheory.Iso.character_one_comp_centralCocharacter`: the cocharacter
  `α.centralCocharacter hl` is `r ν_{b,J}`.
* `CategoryTheory.Iso.exists_pos_character_one_comp_eq_centralNewtonHom`: if `J_b` is
  of finite type, then a positive multiple of `ν_{b,J}` is a central cocharacter of `J_b`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition V.3.6.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open CategoryTheory TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel WithConv
open AlgHom (mapValue twistedCentralizerBaseChange twistedCentralizerFunctor)
open Algebra.TensorProduct (productMap)
open TauCeti.SlopeProtorus (character scale)
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommSemiring H] [HopfAlgebra E H]

/-! ### The natural transformations to `J_b` -/

/-- The homomorphisms `D(A) → J_b(A)` given by `ν_b`, as a natural transformation of functors on
commutative `E`-algebras `A`. -/
noncomputable def newtonCentralizerNatTrans (b : WithConv (H →ₐ[E] Breve E)) :
    HopfAlgebra.pointsFunctor (R := E) (H := SlopeProtorus.CoordinateRing E) ⟶
      twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E) b where
  app A := GrpCat.ofHom (newtonCentralizerHom A b)
  naturality _ _ φ := GrpCat.ext fun z ↦ Subtype.ext <|
    ((mapValue_map_newtonCentralizerHom b φ.hom z).symm.trans
      (AlgHom.coe_twistedCentralizerFunctor_map_apply _ b φ (newtonCentralizerHom _ b z)).symm)

/-- The component of `newtonCentralizerNatTrans` at `A` is `newtonCentralizerHom A b`. -/
@[simp]
theorem newtonCentralizerNatTrans_app (b : WithConv (H →ₐ[E] Breve E)) (A : CommAlgCat.{u} E) :
    (newtonCentralizerNatTrans b).app A = GrpCat.ofHom (newtonCentralizerHom A b) := (rfl)

variable {b : WithConv (H →ₐ[E] Breve E)} {r : ℚ}
  {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
  (hl : (character (Breve E) 1).comp l = (scale (Breve E) r).comp (newtonHom b))

/-- The homomorphisms `Aˣ → J_b(A)` given by a cocharacter `l = r ν_b`, as a natural transformation
of functors on commutative `E`-algebras `A`. -/
noncomputable def cocharacterCentralizerNatTrans :
    HopfAlgebra.pointsFunctor (R := E) (H := LaurentPolynomial E) ⟶
      twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E) b where
  app A := GrpCat.ofHom ((cocharacterCentralizerHom A hl).comp
    (MultiplicativeGroup.pointsMulEquiv (R := E) (A := A)).toMonoidHom)
  naturality _ B φ := GrpCat.ext fun z ↦ Subtype.ext <|
    (congrArg (fun u ↦ (cocharacterCentralizerHom B hl u).val)
      (MultiplicativeGroup.pointsMulEquiv_mapValue φ.hom z)).trans <|
    ((mapValue_map_cocharacterCentralizerHom hl φ.hom _).symm.trans
      (AlgHom.coe_twistedCentralizerFunctor_map_apply _ b φ
        (cocharacterCentralizerHom _ hl _)).symm)

/-- The component of `cocharacterCentralizerNatTrans` at `A` is `cocharacterCentralizerHom A hl`,
for the identification of the `A`-points of `𝔾ₘ` with `Aˣ`. -/
@[simp]
theorem cocharacterCentralizerNatTrans_app (A : CommAlgCat.{u} E) :
    (cocharacterCentralizerNatTrans hl).app A = GrpCat.ofHom ((cocharacterCentralizerHom A hl).comp
      (MultiplicativeGroup.pointsMulEquiv (R := E) (A := A)).toMonoidHom) := (rfl)

end TauCeti.MaxUnramifiedCompletion

namespace CategoryTheory.Iso

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommSemiring H] [HopfAlgebra E H]

variable {b c : WithConv (H →ₐ[E] Breve E)} {J J' : _root_.CommHopfAlgCat.{u} E}
  (α : HopfAlgebra.pointsFunctor (R := E) (H := J) ≅
    twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E) b)
  (α' : HopfAlgebra.pointsFunctor (R := E) (H := J') ≅
    twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E) c)

/-! ### The central Newton morphism -/

/-- **The central Newton morphism `ν_{b,J} : D → J_b`**, on coordinate rings, for an affine group
`J_b = Spec J` over `E` which represents the `σ`-centralizer functor of `b` through `α`. -/
noncomputable def centralNewtonHom : J →ₐc[E] SlopeProtorus.CoordinateRing E :=
  (CommHopfAlgCat.homOfPointsMap (H := CommHopfAlgCat.of E (SlopeProtorus.CoordinateRing E))
    (newtonCentralizerNatTrans b ≫ α.inv)).hom

/-- On points, `centralNewtonHom` is the homomorphism `D(A) → J_b(A)` given by `ν_b`.

This is not a `simp` lemma, because `BialgHom.mapDomain_apply` already rewrites its left side. -/
theorem hom_app_mapDomain_centralNewtonHom (A : CommAlgCat.{u} E)
    (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] A)) :
    α.hom.app A (BialgHom.mapDomain α.centralNewtonHom z) = newtonCentralizerHom A b z :=
  α.hom_app_mapDomain_homOfPointsMap_comp_inv
    (K := CommHopfAlgCat.of E (SlopeProtorus.CoordinateRing E)) (newtonCentralizerNatTrans b) A z

/-- **The morphism `ν_{b,J} : D → J_b` is central**, scheme-theoretically. -/
theorem isCentralPoint_centralNewtonHom :
    HopfAlgebra.IsCentralPoint
      (toConv (α.centralNewtonHom : J →ₐ[E] SlopeProtorus.CoordinateRing E)) :=
  α.isCentralPoint_homOfPointsMap_comp_inv
    (K := CommHopfAlgCat.of E (SlopeProtorus.CoordinateRing E)) (newtonCentralizerNatTrans b)
    fun _ z ↦ newtonCentralizerHom_mem_center b z

/-- **The morphism `ν_{b,J} : D → J_b` descends `ν_b`**: for a `Breve E`-algebra `B`, its composite
with the homomorphism `J_b(B) → G(B)` given by the multiplication `B ⊗[E] Breve E → B` is `ν_b` on
points. -/
theorem mapValue_productMap_centralNewtonHom (B : CommAlgCat.{u} E) [Algebra (Breve E) B]
    [IsScalarTower E (Breve E) B] (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] B)) :
    mapValue (productMap (AlgHom.id E B) (IsScalarTower.toAlgHom E (Breve E) B))
        (Subtype.val (p := fun y ↦
            y ∈ twistedCentralizerBaseChange (MaxUnramifiedCompletion.frobenius E) B b)
          (α.hom.app B (BialgHom.mapDomain α.centralNewtonHom z))) =
      (AlgHom.baseChangePointsMulEquiv (K := Breve E)).symm
        (BialgHom.mapDomain (newtonHom (E := E) b)
          ((DiagonalizableGroup.pointsMulEquiv (R := Breve E)).symm
            (DiagonalizableGroup.pointsMulEquiv (R := E) z))) := by
  rw [hom_app_mapDomain_centralNewtonHom]
  exact mapValue_productMap_newtonCentralizerHom b z

/-- **Uniqueness of the descent of `ν_b`.** A homomorphism `ν : D → J_b` over `E` is `ν_{b,J}` if
for every `Breve E`-algebra `B` its composite with `J_b(B) → G(B)` is `ν_b` on points. -/
theorem eq_centralNewtonHom {ν : J →ₐc[E] SlopeProtorus.CoordinateRing E}
    (hν : ∀ (B : CommAlgCat.{u} E) [Algebra (Breve E) B] [IsScalarTower E (Breve E) B]
      (z : WithConv (SlopeProtorus.CoordinateRing E →ₐ[E] B)),
      mapValue (productMap (AlgHom.id E B) (IsScalarTower.toAlgHom E (Breve E) B))
          (Subtype.val (p := fun y ↦
              y ∈ twistedCentralizerBaseChange (MaxUnramifiedCompletion.frobenius E) B b)
            (α.hom.app B (BialgHom.mapDomain ν z))) =
        (AlgHom.baseChangePointsMulEquiv (K := Breve E)).symm
          (BialgHom.mapDomain (newtonHom (E := E) b)
            ((DiagonalizableGroup.pointsMulEquiv (R := Breve E)).symm
              (DiagonalizableGroup.pointsMulEquiv (R := E) z)))) :
    ν = α.centralNewtonHom := by
  refine α.bialgHom_ext_of_mapValue_productMap fun B _ _ z ↦ ?_
  exact (hν B z).trans (α.mapValue_productMap_centralNewtonHom B z).symm

/-- **Transport under `σ`-conjugation.** Let `c = g b σ(g)⁻¹`. The isomorphism `J_b ≅ J_c` given by
conjugation with `g` carries `ν_{b,J}` to `ν_{c,J}`. -/
theorem centralNewtonHom_comp_isoOfTwistedConj_hom (g : WithConv (H →ₐ[E] Breve E))
    (h : g * b * (mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ = c) :
    α.centralNewtonHom.comp (α.isoOfTwistedConj α' g h).hom.hom =
      α'.centralNewtonHom := by
  subst h
  refine α'.bialgHom_ext_of_pointsIso fun A z ↦ Subtype.ext ?_
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  refine (α.coe_hom_app_mapDomain_isoOfTwistedConj_hom α' g rfl A _).trans ?_
  rw [hom_app_mapDomain_centralNewtonHom, hom_app_mapDomain_centralNewtonHom]
  exact (AlgHom.coe_twistedCentralizerBaseChangeCongr_apply _ g rfl _).symm.trans
    (twistedCentralizerBaseChangeCongr_newtonCentralizerHom b g z)

/-- **Invariance under `σ`-conjugacy.** If `b` and `c` have the same class in Kottwitz's set `B(G)`,
then there is an isomorphism `J_b ≅ J_c` of affine groups over `E` which carries `ν_{b,J}` to
`ν_{c,J}`. -/
theorem exists_iso_centralNewtonHom_comp_eq (h : (.mk _ b : KottwitzSet E H) = .mk _ c) :
    ∃ i : J' ≅ J, α.centralNewtonHom.comp i.hom.hom = α'.centralNewtonHom := by
  obtain ⟨g, hg⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.1 h.symm
  exact ⟨_, α.centralNewtonHom_comp_isoOfTwistedConj_hom α' g hg⟩

/-- For `b = 1` the morphism `ν_{b,J} : D → J_b` is trivial. -/
@[simp]
theorem centralNewtonHom_one (α : HopfAlgebra.pointsFunctor (R := E) (H := J) ≅
      twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E)
        (1 : WithConv (H →ₐ[E] Breve E))) :
    α.centralNewtonHom = (Bialgebra.unitBialgHom E _).comp (Bialgebra.counitBialgHom E J) := by
  refine α.bialgHom_ext_of_pointsIso fun A z ↦ ?_
  rw [hom_app_mapDomain_centralNewtonHom, newtonCentralizerHom_one,
    BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]
  exact (map_one (α.hom.app A).hom).symm

/-! ### Integral multiples -/

section Cocharacter

variable {r : ℚ} {l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
  (hl : (character (Breve E) 1).comp l = (scale (Breve E) r).comp (newtonHom b))

/-- **The central cocharacter `r ν_{b,J} : 𝔾ₘ → J_b`**, on coordinate rings, for a cocharacter
`l = r ν_b` of `G` over `Breve E`. It is defined over `E`. -/
noncomputable def centralCocharacter : J →ₐc[E] LaurentPolynomial E :=
  (CommHopfAlgCat.homOfPointsMap (H := CommHopfAlgCat.of E (LaurentPolynomial E))
    (cocharacterCentralizerNatTrans hl ≫ α.inv)).hom

/-- On points, `centralCocharacter` is the homomorphism `Aˣ → J_b(A)` given by `l = r ν_b`.

This is not a `simp` lemma, because `BialgHom.mapDomain_apply` already rewrites its left side. -/
theorem hom_app_mapDomain_centralCocharacter (A : CommAlgCat.{u} E)
    (z : WithConv (LaurentPolynomial E →ₐ[E] A)) :
    α.hom.app A (BialgHom.mapDomain (α.centralCocharacter hl) z) =
      cocharacterCentralizerHom A hl (MultiplicativeGroup.pointsMulEquiv z) :=
  α.hom_app_mapDomain_homOfPointsMap_comp_inv
    (K := CommHopfAlgCat.of E (LaurentPolynomial E)) (cocharacterCentralizerNatTrans hl) A z

/-- **The cocharacter `r ν_{b,J}` of `J_b` is central**, scheme-theoretically. -/
theorem isCentralPoint_centralCocharacter :
    HopfAlgebra.IsCentralPoint
      (toConv (α.centralCocharacter hl : J →ₐ[E] LaurentPolynomial E)) :=
  α.isCentralPoint_homOfPointsMap_comp_inv
    (K := CommHopfAlgCat.of E (LaurentPolynomial E)) (cocharacterCentralizerNatTrans hl)
    fun _ _ ↦ cocharacterCentralizerHom_mem_center hl _

/-- The cocharacter `α.centralCocharacter hl` of `J_b` is the multiple `r ν_{b,J}`. -/
theorem character_one_comp_centralCocharacter :
    (character E 1).comp (α.centralCocharacter hl) = (scale E r).comp α.centralNewtonHom := by
  refine α.bialgHom_ext_of_pointsIso fun A z ↦ ?_
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  refine (α.hom_app_mapDomain_centralCocharacter hl A _).trans <| Eq.trans ?_
    ((newtonCentralizerHom_mapDomain_scale hl z).symm.trans
      (α.hom_app_mapDomain_centralNewtonHom A _).symm)
  exact congrArg _ (SlopeProtorus.multiplicativeGroupPointsMulEquiv_mapDomain_character 1 z)

/-- A cocharacter of `J_b` which is `r ν_{b,J}` is `α.centralCocharacter hl`. -/
theorem eq_centralCocharacter {l₀ : J →ₐc[E] LaurentPolynomial E}
    (hl₀ : (character E 1).comp l₀ = (scale E r).comp α.centralNewtonHom) :
    l₀ = α.centralCocharacter hl :=
  SlopeProtorus.character_comp_injective E one_ne_zero
    (hl₀.trans (α.character_one_comp_centralCocharacter hl).symm)

/-- **Transport under `σ`-conjugation** for the cocharacter `r ν_{b,J}`: the isomorphism `J_b ≅ J_c`
given by conjugation with `g` carries it to `r ν_{c,J}`. -/
theorem centralCocharacter_comp_isoOfTwistedConj_hom (g : WithConv (H →ₐ[E] Breve E))
    (h : g * b * (mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹ = c)
    {l' : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)}
    (hl' : (character (Breve E) 1).comp l' = (scale (Breve E) r).comp (newtonHom c)) :
    (α.centralCocharacter hl).comp (α.isoOfTwistedConj α' g h).hom.hom =
      α'.centralCocharacter hl' :=
  α'.eq_centralCocharacter hl' <| by
    rw [← BialgHom.comp_assoc, character_one_comp_centralCocharacter, BialgHom.comp_assoc,
      centralNewtonHom_comp_isoOfTwistedConj_hom]

/-- For `b = 1` the cocharacter `r ν_{b,J}` of `J_b` is trivial. -/
@[simp]
theorem centralCocharacter_one (α : HopfAlgebra.pointsFunctor (R := E) (H := J) ≅
      twistedCentralizerFunctor.{u, u, u} (frobenius E : Breve E →ₐ[E] Breve E)
        (1 : WithConv (H →ₐ[E] Breve E)))
    (hl : (character (Breve E) 1).comp l =
      (scale (Breve E) r).comp (newtonHom (1 : WithConv (H →ₐ[E] Breve E)))) :
    α.centralCocharacter hl = (Bialgebra.unitBialgHom E _).comp (Bialgebra.counitBialgHom E J) := by
  refine α.bialgHom_ext_of_pointsIso fun A z ↦ ?_
  rw [hom_app_mapDomain_centralCocharacter, cocharacterCentralizerHom_one,
    BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]
  exact (map_one (α.hom.app A).hom).symm

end Cocharacter

/-- **A positive multiple of `ν_{b,J}` is a central cocharacter of `J_b`**, if `J_b` is of finite
type. For decent `b` it is of finite type if `G` is. -/
theorem exists_pos_character_one_comp_eq_centralNewtonHom [Algebra.FiniteType E J] :
    ∃ n : ℕ, 0 < n ∧ ∃ l₀ : J →ₐc[E] LaurentPolynomial E,
      (character E 1).comp l₀ = (scale E n).comp α.centralNewtonHom ∧
        HopfAlgebra.IsCentralPoint (toConv (l₀ : J →ₐ[E] LaurentPolynomial E)) := by
  obtain ⟨n, hn, l₀, hl₀, -⟩ :=
    SlopeProtorus.exists_pos_existsUnique_character_one_comp_eq α.centralNewtonHom
  exact ⟨n, hn, l₀, hl₀, SlopeProtorus.isCentralPoint_of_character_one_comp_eq hl₀
    α.isCentralPoint_centralNewtonHom⟩

end CategoryTheory.Iso
