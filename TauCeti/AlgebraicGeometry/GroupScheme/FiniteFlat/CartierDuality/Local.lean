/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Pullback
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
import TauCeti.CategoryTheory.Equivalence.Trans

/-!
# Local Cartier duals of finite locally free commutative group schemes

For a scheme `X` and a map `f : Spec R ⟶ X`, the functor `localCartierDualFunctor R f`
takes the Cartier dual of the pullback to `Spec R`. This is contravariant in the group scheme.
For any ring map `R → S`, `localCartierDualFunctorCompIso` identifies the dual on the composite
chart `Spec S ⟶ Spec R ⟶ X` with the pullback of the dual on `Spec R`, naturally in the group
scheme. Coherence for successive ring maps and gluing to a dual over `X` remain separate
questions.

The anti-equivalence `specCartierDuality` transports
`FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDuality` through `affineEquivalence`.
Its inverse counit is the natural biduality isomorphism `specCartierDualDualNatIso`.
Dualization commutes with base change between spectra. The rank of the local dual at each
point is the original rank at its image, even on a disconnected base.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIIA, §3.3.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, (3.22)–(3.24).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

open FiniteLocallyFreeCommAffineGroupSchemeCat
  (cartierDualFunctor cartierDual cartierDualDualNatIso cartierDualDualIso
    cartierDualBaseChangeNatIso)

variable (R S : Type u) [CommRing R] [CommRing S]

/-- Cartier duality on finite locally free commutative group schemes over a spectrum. -/
noncomputable def specCartierDuality :
    (FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)))ᵒᵖ ≌
      FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)) :=
  (affineEquivalence (CommRingCat.of R)).op.trans <|
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDuality R).trans
      (affineEquivalence (CommRingCat.of R)).symm

/-- On a spectrum, take the affine Cartier dual and forget the affine bundling.
On homomorphisms this applies the affine dual functor to the rebundled map. -/
noncomputable abbrev specCartierDualFunctor :=
  (toAffine (CommRingCat.of R)).op ⋙ cartierDualFunctor R ⋙ fromAffine (CommRingCat.of R)

/-- Dualization over a spectrum takes the affine dual with its affine bundling removed. -/
theorem specCartierDualFunctor_obj (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (specCartierDualFunctor R).obj (op G) =
      (fromAffine (CommRingCat.of R)).obj (cartierDual R ((toAffine (CommRingCat.of R)).obj G)) :=
  (rfl)

/-- The forward direction is affine dualization. -/
@[simp]
theorem specCartierDuality_functor :
    (specCartierDuality R).functor = specCartierDualFunctor R :=
  (rfl)

/-- The inverse direction is dualization again. -/
@[simp]
theorem specCartierDuality_inverse :
    (specCartierDuality R).inverse = (specCartierDualFunctor R).rightOp :=
  (rfl)

/-- Biduality over a spectrum, obtained from affine biduality. -/
noncomputable def specCartierDualDualNatIso :
    𝟭 (FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) ≅
      (specCartierDualFunctor R).rightOp ⋙ specCartierDualFunctor R :=
  -- At the source, toAffine followed by fromAffine is definitionally the identity.
  -- Between the two dualizations, fromAffine followed by toAffine also reduces to
  -- the identity, so the target is the double dual over the spectrum.
  Functor.isoWhiskerLeft (toAffine (CommRingCat.of R)) <|
    Functor.isoWhiskerRight (cartierDualDualNatIso R) (fromAffine (CommRingCat.of R))

/-- The biduality map over a spectrum is the affine biduality map. -/
theorem specCartierDualDualNatIso_hom_app
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (specCartierDualDualNatIso R).hom.app G =
      (fromAffine (CommRingCat.of R)).map
        (cartierDualDualIso R ((toAffine (CommRingCat.of R)).obj G)).hom :=
  (rfl)

/-- The inverse biduality map over a spectrum is the inverse affine biduality map. -/
theorem specCartierDualDualNatIso_inv_app
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    (specCartierDualDualNatIso R).inv.app G =
      (fromAffine (CommRingCat.of R)).map
        (cartierDualDualIso R ((toAffine (CommRingCat.of R)).obj G)).inv :=
  (rfl)

/-- After identifying both functors with dualization, biduality is the inverse counit
of the anti-equivalence over the spectrum. -/
theorem specCartierDualDualNatIso_eq_counitIso_symm :
    specCartierDualDualNatIso R = (specCartierDuality R).counitIso.symm ≪≫
      eqToIso (by rw [specCartierDuality_inverse, specCartierDuality_functor]) := by
  have htransport (p : (specCartierDuality R).inverse ⋙ (specCartierDuality R).functor =
      (specCartierDualFunctor R).rightOp ⋙ specCartierDualFunctor R) :
      eqToIso p = Iso.refl _ := rfl
  rw [htransport]
  refine Eq.trans ?_ (Iso.trans_refl (specCartierDuality R).counitIso.symm).symm
  ext G : 3
  -- The affine unit gives the identity at G and the affine counit gives the identity
  -- at its dual. Rebundling preserves both identities definitionally.
  have hcounit : (specCartierDuality R).counitInv.app G =
      (𝟙 _ ≫ (specCartierDualDualNatIso R).hom.app G) ≫
        (specCartierDualFunctor R).map (𝟙 ((specCartierDualFunctor R).rightOp.obj G)) := by
    rw [specCartierDualDualNatIso_hom_app]
    simp only [specCartierDuality, Equivalence.trans_counitInv_app]
    dsimp [Equivalence.counitInv]
    simp only [NatIso.op_hom, NatTrans.op_app, affineEquivalence_unitIso_hom_app,
      affineEquivalence_counitIso_hom_app,
      FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualDualNatIso_hom_app]
    rfl
  rw [Iso.symm_hom, hcounit]
  simp

/-- Duality over a spectrum preserves the entire rank function. -/
@[simp↓]
theorem finrank_specCartierDualFunctor_obj
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    ((specCartierDualFunctor R).obj (op G)).structureMap.finrank = G.structureMap.finrank := by
  rw [specCartierDualFunctor_obj]
  -- Both rebundling functors retain the structure map definitionally. Applying the
  -- affine theorem directly keeps the structure morphism and its dependent source together.
  exact FiniteLocallyFreeCommAffineGroupSchemeCat.finrank_cartierDual R
    ((toAffine (CommRingCat.of R)).obj G)

-- The dependent arguments of finrank prevent simp from rewriting the functor first.
/-- Rank preservation for the forward functor of the equivalence. -/
@[simp↓]
theorem finrank_specCartierDuality_functor_obj
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    ((specCartierDuality R).functor.obj (op G)).structureMap.finrank = G.structureMap.finrank := by
  rw [specCartierDuality_functor, finrank_specCartierDualFunctor_obj]

/-- Rank preservation for the inverse functor after passing back from the opposite category. -/
@[simp↓]
theorem finrank_unop_specCartierDuality_inverse_obj
    (G : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))) :
    ((specCartierDuality R).inverse.obj G).unop.structureMap.finrank = G.structureMap.finrank := by
  rw [specCartierDuality_inverse, Functor.rightOp_obj, unop_op, finrank_specCartierDualFunctor_obj]

section BaseChange

variable [Algebra R S]

-- Expand the affine comparison only when computing these components, so that simp
-- can cancel an isomorphism with its inverse before expanding either map.
attribute [local simp] baseChangeFunctorCompToAffineIso_hom_app
  baseChangeFunctorCompToAffineIso_inv_app

/-- Cartier duality on group schemes over spectra commutes with pullback. -/
@[simps! -isSimp hom_app inv_app]
noncomputable def specCartierDualBaseChangeIso :
    (baseChangeFunctor (Spec.algebraMap R S)).op ⋙ specCartierDualFunctor S ≅
      specCartierDualFunctor R ⋙ baseChangeFunctor (Spec.algebraMap R S) :=
  Functor.isoWhiskerRight (NatIso.op (baseChangeFunctorCompToAffineIso R S)).symm
      (cartierDualFunctor S ⋙ fromAffine (CommRingCat.of S)) ≪≫
    Functor.isoWhiskerLeft (toAffine (CommRingCat.of R)).op
      (Functor.isoWhiskerRight (cartierDualBaseChangeNatIso R S) (fromAffine (CommRingCat.of S))) ≪≫
    Functor.isoWhiskerLeft ((toAffine (CommRingCat.of R)).op ⋙ cartierDualFunctor R)
      (baseChangeFunctorCompFromAffineIso R S)

end BaseChange

variable {X : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ X)

/-- The dual of the restriction to an affine chart, with values in group schemes over that
chart. For any morphism from a spectrum, this sends a homomorphism to the dual of
its pullback. -/
noncomputable abbrev localCartierDualFunctor :=
  (baseChangeFunctor f).op ⋙ specCartierDualFunctor R

/-- Compute the local dual by first pulling back the group scheme. -/
theorem localCartierDualFunctor_obj (G : FiniteFlatCommGroupScheme X) :
    (localCartierDualFunctor R f).obj (op G) =
      (specCartierDualFunctor R).obj (op (G.baseChange f)) :=
  (rfl)

/-- The local dual has the original rank at the image of each point of the chart. -/
@[simp↓]
theorem finrank_localCartierDualFunctor_obj
    (G : FiniteFlatCommGroupScheme X) (x : PrimeSpectrum R) :
    ((localCartierDualFunctor R f).obj (op G)).structureMap.finrank x =
      G.structureMap.finrank (f x) := by
  rw [localCartierDualFunctor_obj, finrank_specCartierDualFunctor_obj]
  exact G.finrank_structureMap_baseChange f x

/-- On the identity chart the local dual recovers the duality over the spectrum. -/
noncomputable def localCartierDualFunctorIdIso :
    localCartierDualFunctor R (𝟙 (Spec (CommRingCat.of R))) ≅ specCartierDualFunctor R :=
  Functor.isoWhiskerRight (NatIso.op (baseChangeFunctorIdIso _)).symm (specCartierDualFunctor R)

/-- Component of the identity-chart comparison. -/
@[simp]
theorem localCartierDualFunctorIdIso_hom_app
    (G : (FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)))ᵒᵖ) :
    (localCartierDualFunctorIdIso R).hom.app G =
      (specCartierDualFunctor R).map ((baseChangeFunctorIdIso _).inv.app G.unop).op :=
  (rfl)

/-- Component of the inverse identity-chart comparison. -/
@[simp]
theorem localCartierDualFunctorIdIso_inv_app
    (G : (FiniteFlatCommGroupScheme (Spec (CommRingCat.of R)))ᵒᵖ) :
    (localCartierDualFunctorIdIso R).inv.app G =
      (specCartierDualFunctor R).map ((baseChangeFunctorIdIso _).hom.app G.unop).op :=
  (rfl)

/-- For a further affine base change, the dual on the composite chart is naturally isomorphic
to the pullback of the dual on the original chart. -/
noncomputable def localCartierDualFunctorCompIso [Algebra R S] :
    localCartierDualFunctor S (Spec.algebraMap R S ≫ f) ≅
      localCartierDualFunctor R f ⋙ baseChangeFunctor (Spec.algebraMap R S) :=
  -- Dualization reverses the comparison from a single pullback to two pullbacks.
  Functor.isoWhiskerRight (NatIso.op (baseChangeFunctorCompIso (Spec.algebraMap R S) f)).symm
      (specCartierDualFunctor S) ≪≫
    Functor.isoWhiskerLeft (baseChangeFunctor f).op (specCartierDualBaseChangeIso R S)

/-- Component of the comparison for a composite chart. -/
theorem localCartierDualFunctorCompIso_hom_app [Algebra R S]
    (G : (FiniteFlatCommGroupScheme X)ᵒᵖ) :
    (localCartierDualFunctorCompIso R S f).hom.app G =
      (specCartierDualFunctor S).map
        ((baseChangeFunctorCompIso (Spec.algebraMap R S) f).inv.app G.unop).op ≫
      (specCartierDualBaseChangeIso R S).hom.app (op (G.unop.baseChange f)) :=
  (rfl)

/-- Component of the inverse comparison for a composite chart. -/
theorem localCartierDualFunctorCompIso_inv_app [Algebra R S]
    (G : (FiniteFlatCommGroupScheme X)ᵒᵖ) :
    (localCartierDualFunctorCompIso R S f).inv.app G =
      (specCartierDualBaseChangeIso R S).inv.app (op (G.unop.baseChange f)) ≫
      (specCartierDualFunctor S).map
        ((baseChangeFunctorCompIso (Spec.algebraMap R S) f).hom.app G.unop).op :=
  (rfl)

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
