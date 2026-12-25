/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map
public import Mathlib.RingTheory.RingHomProperties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Hopf-ideal quotients of commutative Hopf algebras

This file packages the quotient of a commutative Hopf algebra by a Hopf ideal as an object of
`CommHopfAlgCat`, with its quotient morphism, the induced morphisms out of it, its kernel, the
maps between quotients by nested Hopf ideals, and its transport along surjective ambient
morphisms; the quotient by the zero Hopf ideal is the original Hopf algebra. The Hopf algebra
structure and quotient bialgebra morphism are supplied by Mathlib's quotient instances and
morphisms.

The same quotient of a finite-type commutative Hopf algebra is again an object of
`FiniteTypeCommHopfAlgCat`: finite type descends along the surjective quotient algebra map.

## Main declarations

* `CommHopfAlgCat.quotient`: the quotient object in `CommHopfAlgCat`.
* `CommHopfAlgCat.mkQuotient_surjective`: the quotient morphism is surjective.
* `CommHopfAlgCat.mkQuotient_hom_ext`: morphisms out of a quotient are determined
  after precomposition with the quotient morphism.
* `TauCeti.FiniteTypeCommHopfAlgCat.quotient`: the quotient object in
  `FiniteTypeCommHopfAlgCat`.
* `TauCeti.FiniteTypeCommHopfAlgCat.mkQuotient`: the quotient morphism.
* `TauCeti.FiniteTypeCommHopfAlgCat.mkQuotient_hom_ext`: morphisms out of a quotient are
  determined after precomposition with the quotient morphism.
* `TauCeti.FiniteTypeCommHopfAlgCat.mkQuotient_ker`: its kernel characterization.
* `TauCeti.CommHopfAlgCat.liftQuotient`, `TauCeti.CommHopfAlgCat.liftQuotient_unique`: the
  morphism out of a quotient induced by a morphism killing the Hopf ideal, and its uniqueness.
* `CommHopfAlgCat.toIdeal_le_ker_of_mkQuotient_comp`: a morphism factoring through
  the quotient by a Hopf ideal kills that ideal.
* `CommHopfAlgCat.quotient_quotient_eq_of_eq` and
  `CommHopfAlgCat.mkQuotient_comp_mkQuotient_comp_eqToHom`: transport of an iterated quotient and
  of its quotient morphism along an equality of Hopf ideals.
* `CommHopfAlgCat.quotientMapOfLe`: the morphism `H ⧸ I ⟶ H ⧸ J` induced by
  `I ≤ J`.
* `CommHopfAlgCat.quotientMapOfLe_surjective`: quotient-to-quotient coordinate maps are
  surjective.
* `CommHopfAlgCat.quotientMapOfLe_comp_liftQuotient_eq`: a quotient-to-quotient
  coordinate map followed by a lift through the larger ideal is identified by its
  precomposition with the quotient morphism.
* `TauCeti.FiniteTypeCommHopfAlgCat.quotientMapOfLe_surjective`: the finite-type form of
  quotient-to-quotient surjectivity.
* `CommHopfAlgCat.quotientMap`, `TauCeti.FiniteTypeCommHopfAlgCat.quotientMap`: the morphism
  `H ⧸ I ⟶ K ⧸ J` induced by a morphism `f : H ⟶ K` with `I.map f ≤ J`.
* `CommHopfAlgCat.quotientMap_injective_of_comap_le`: that morphism is injective when `I`
  contains the preimage of `J`.
* `CommHopfAlgCat.quotientMap_surjective`: that morphism is surjective when `f` is.
* `CommHopfAlgCat.kerOfSurjective_quotientMapOfLe`: over a commutative ring, the
  Hopf ideal `J/I` is the surjective kernel of the induced quotient map.
* `CommHopfAlgCat.quotientMapOfLe_ker`: the ring-theoretic kernel of the induced quotient
  map is the ideal `J/I`.
* `CommHopfAlgCat.ker_quotientMapOfLe`: over a field, the Hopf ideal `J/I` is the
  kernel of the induced quotient map.
* `CommHopfAlgCat.Hom.quotientIsoQuotientQuotient`,
  `CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoQuotientQuotient_hom`: the third isomorphism
  theorem `H ⧸ J ≅ (H ⧸ I) ⧸ (J / I)` for `I ≤ J`, compatible with the quotient morphisms.
* `CommHopfAlgCat.quotientBotIso`: quotienting by the zero Hopf ideal does not
  change a commutative Hopf algebra.
* `CommHopfAlgCat.isReduced_quotient_bot_iff`: hence the quotient by the zero Hopf ideal is
  reduced exactly when the Hopf algebra is.
* `CommHopfAlgCat.Hom.quotientIsoOfSurjective`: a surjective ambient morphism identifies
  the source quotient by an inverse-image Hopf ideal with the target quotient.
* `CommHopfAlgCat.Hom.isReduced_quotient_comapOfSurjective_iff`: reducedness transfers across
  that identification.
* `TauCeti.CommHopfAlgCat.quotientIsoOfIso`: the specialization to an ambient isomorphism.
* `TauCeti.CommHopfAlgCat.comapOfSurjective_inv_hom`: pulling a Hopf ideal back along the inverse
  of an isomorphism and then along the isomorphism recovers it.
* `TauCeti.CommHopfAlgCat.comapOfSurjective_inv_eq_map_hom`: pulling a Hopf ideal back along the
  inverse of an isomorphism is pushing it forward along the isomorphism.
* `CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso`: the quotient by the kernel of a surjective
  morphism is its target.
* `CommHopfAlgCat.Hom.comp_mkQuotient_eq_quotientKerOfSurjectiveIso_inv`: a morphism with a
  retraction is identified with the quotient by the kernel of the retraction.
* `CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq`: the quotient by a Hopf ideal equal to
  the kernel of a surjective morphism is its target.
* `TauCeti.CommHopfAlgCat.quotientIsoOfComapEq`: an ambient isomorphism pulling one Hopf ideal
  back to another induces an isomorphism of the quotients, computed on classes by
  `TauCeti.CommHopfAlgCat.quotientIsoOfComapEq_hom_mk` and `_inv_mk`; it is an involution when the
  ambient isomorphism is (`TauCeti.CommHopfAlgCat.quotientIsoOfComapEq_hom_comp_self` and
  `TauCeti.CommHopfAlgCat.quotientIsoOfComapEq_symm_eq_self`), and an
  algebra map out of the quotient is fixed by it exactly when its composite with the quotient map
  is fixed by the ambient automorphism
  (`TauCeti.CommHopfAlgCat.comp_quotientIsoOfComapEq_eq_self_iff`).
* `TauCeti.HopfIdeal.comapOfSurjective_eq_of_hom_le_of_inv_le`: two inverse containments under an
  ambient automorphism imply invariance of a Hopf ideal.
* `TauCeti.FiniteTypeCommHopfAlgCat.quotientIsoOfIso`: an ambient isomorphism induces an
  isomorphism between the corresponding finite-type Hopf-ideal quotients.
* `TauCeti.FiniteTypeCommHopfAlgCat.minimal_quotientProperty_comapOfIso`: a minimal Hopf ideal
  among those whose quotient has an isomorphism-closed property pulls back to a minimal one along
  an ambient isomorphism.
* `TauCeti.FiniteTypeCommHopfAlgCat.quotientBotIso`: quotienting by the zero Hopf ideal does
  not change a finite-type commutative Hopf algebra.
* `TauCeti.HopfIdeal.eq_of_le_of_finrank_quotient_le`: nested Hopf ideals over a field are equal
  when the smaller ideal has finite-dimensional quotient of dimension at most the larger's.

## References

The quotient Hopf algebra construction is Mathlib's
(`Mathlib.RingTheory.HopfAlgebra.Quotient`), applied through the instances of
`TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic`; see Sweedler, *Hopf Algebras*, Chapter 4, and
Waterhouse, *Introduction to Affine Group Schemes*, §16. The finite-type descent is Mathlib's
`Algebra.FiniteType.quotient`.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open TauCeti TauCeti.CommHopfAlgCat

universe u v

section CommHopfAlgebras

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace CommHopfAlgCat

/-- The quotient of a commutative Hopf algebra by a Hopf ideal, as a bundled commutative
Hopf algebra. -/
noncomputable abbrev quotient
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    _root_.CommHopfAlgCat.{v} R :=
  _root_.CommHopfAlgCat.of R (H ⧸ I.toIdeal)

/-- The quotient morphism `H ⟶ H ⧸ I` in `CommHopfAlgCat`. -/
noncomputable abbrev mkQuotient
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    H ⟶ quotient H I :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.Quotient.mkBialgHom I.toIdeal)

/-- The quotient morphism has the expected underlying bialgebra morphism. -/
lemma hom_mkQuotient (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    (mkQuotient H I).hom = Bialgebra.Quotient.mkBialgHom I.toIdeal :=
  _root_.CommHopfAlgCat.hom_ofHom _

/-- The quotient morphism sends an element to its quotient class. -/
lemma mkQuotient_apply
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) (h : H) :
    (mkQuotient H I).hom h = Ideal.Quotient.mkₐ R I.toIdeal h := by
  rw [hom_mkQuotient, Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- The linear map underlying the quotient morphism is the ideal quotient map. -/
lemma mkQuotient_toLinearMap
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    (mkQuotient H I).hom.toLinearMap = (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap := by
  ext h
  exact mkQuotient_apply H I h

/-- The ring homomorphism underlying the quotient morphism is the ideal quotient map. -/
lemma mkQuotient_toRingHom
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    ((mkQuotient H I).hom : H →+* quotient H I) = Ideal.Quotient.mk I.toIdeal :=
  RingHom.ext (mkQuotient_apply H I)

/-- The kernel of the quotient morphism is the Hopf ideal being quotiented by. -/
lemma mkQuotient_ker (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    RingHom.ker (mkQuotient H I).hom.toAlgHom.toRingHom = I.toIdeal := by
  rw [hom_mkQuotient]
  exact Ideal.Quotient.mkₐ_ker (R₁ := R) I.toIdeal

/-- An element maps to zero in the quotient exactly when it belongs to the Hopf ideal. -/
lemma mkQuotient_eq_zero_iff
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) (h : H) :
    (mkQuotient H I).hom h = 0 ↔ h ∈ I := by
  rw [mkQuotient_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.trans HopfIdeal.mem_toIdeal

/-- The quotient morphism is surjective. -/
lemma mkQuotient_surjective
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    Function.Surjective ⇑(mkQuotient H I).hom :=
  Ideal.Quotient.mkₐ_surjective R I.toIdeal

/-- A Hopf-algebra quotient morphism is an epimorphism. -/
instance mkQuotient_epi
    {H : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H} :
    Epi (mkQuotient H I) :=
  ConcreteCategory.epi_of_surjective _ (mkQuotient_surjective H I)

/-- Morphisms out of a Hopf-algebra quotient are determined by their composites with the
quotient morphism. -/
@[ext]
theorem mkQuotient_hom_ext {H X : _root_.CommHopfAlgCat.{v} R}
    {I : HopfIdeal R H} {f g : quotient H I ⟶ X}
    (h : mkQuotient H I ≫ f = mkQuotient H I ≫ g) : f = g :=
  (cancel_epi (mkQuotient H I)).mp h

end CommHopfAlgCat

variable {H K : _root_.CommHopfAlgCat.{v} R}

namespace TauCeti.CommHopfAlgCat

/-- A morphism of commutative Hopf algebras out of `H` which kills a Hopf ideal factors
through the quotient object. -/
noncomputable abbrev liftQuotient (I : HopfIdeal R H) (f : H ⟶ K)
    (hf : I.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom) : quotient H I ⟶ K :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.Quotient.liftBialgHom I.toIdeal f.hom hf)

/-- The quotient lift has the expected underlying bialgebra morphism. -/
lemma hom_liftQuotient (I : HopfIdeal R H) (f : H ⟶ K)
    (hf : I.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom) :
    (liftQuotient I f hf).hom = Bialgebra.Quotient.liftBialgHom I.toIdeal f.hom hf :=
  _root_.CommHopfAlgCat.hom_ofHom _

/-- The quotient lift evaluates on quotient classes as the original morphism. -/
lemma liftQuotient_mk (I : HopfIdeal R H) (f : H ⟶ K)
    (hf : I.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom) (h : H) :
    (liftQuotient I f hf).hom (Ideal.Quotient.mkₐ R I.toIdeal h) =
      f.hom h :=
  Bialgebra.Quotient.liftBialgHom_mk I.toIdeal f.hom hf h

end TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat

/-- The quotient lift composed with the quotient morphism is the original morphism. -/
@[simp]
lemma mkQuotient_comp_liftQuotient (I : HopfIdeal R H) (f : H ⟶ K)
    (hf : I.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom) :
    mkQuotient H I ≫ liftQuotient I f hf = f := by
  apply _root_.CommHopfAlgCat.hom_ext
  simpa only [_root_.CommHopfAlgCat.hom_comp, hom_mkQuotient, hom_liftQuotient] using
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal f.hom hf

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

/-- A morphism out of the quotient object is determined by its precomposition with the
quotient morphism. -/
lemma liftQuotient_unique (I : HopfIdeal R H) (f : H ⟶ K)
    (hf : I.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom) (g : quotient H I ⟶ K)
    (hg : mkQuotient H I ≫ g = f) : g = liftQuotient I f hf := by
  apply mkQuotient_hom_ext
  rw [hg, mkQuotient_comp_liftQuotient]

/-- A surjective morphism remains surjective after factoring through a Hopf-ideal quotient. -/
theorem liftQuotient_surjective_of_surjective (I : HopfIdeal R H) (f : H ⟶ K)
    (hf : I.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom)
    (hsurj : Function.Surjective f.hom) :
    Function.Surjective (liftQuotient I f hf).hom := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨Ideal.Quotient.mkₐ R I.toIdeal x, liftQuotient_mk I f hf x⟩

end TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat

/-- Transporting the quotient object along an equality of Hopf ideals transports its quotient
morphism. This is the identity that lets an automorphism preserving a Hopf ideal be compared with
the isomorphism it induces on the quotient. -/
theorem mkQuotient_comp_eqToHom {I J : HopfIdeal R H} (hIJ : I = J) :
    mkQuotient H J ≫ eqToHom (congrArg (quotient H) hIJ.symm) = mkQuotient H I := by
  subst J
  rfl

/-- Let `K` attach to each Hopf ideal `I` of `H` a Hopf ideal of `H ⧸ I`. For equal Hopf ideals
`I` and `J`, the iterated quotients by `I` and `K I` and by `J` and `K J` are equal. -/
theorem quotient_quotient_eq_of_eq (K : ∀ I : HopfIdeal R H, HopfIdeal R (quotient H I))
    {I J : HopfIdeal R H} (hIJ : I = J) {K₁ : HopfIdeal R (quotient H I)} (hK₁ : K₁ = K I)
    {K₂ : HopfIdeal R (quotient H J)} (hK₂ : K₂ = K J) :
    quotient (quotient H I) K₁ = quotient (quotient H J) K₂ := by
  subst hIJ hK₁ hK₂
  rfl

/-- Transporting an iterated quotient along an equality of Hopf ideals transports its quotient
morphism from `H`. -/
@[reassoc]
theorem mkQuotient_comp_mkQuotient_comp_eqToHom
    (K : ∀ I : HopfIdeal R H, HopfIdeal R (quotient H I)) {I J : HopfIdeal R H} (hIJ : I = J)
    {K₁ : HopfIdeal R (quotient H I)} (hK₁ : K₁ = K I)
    {K₂ : HopfIdeal R (quotient H J)} (hK₂ : K₂ = K J) :
    mkQuotient H I ≫ mkQuotient (quotient H I) K₁ ≫
        eqToHom (quotient_quotient_eq_of_eq K hIJ hK₁ hK₂) =
      mkQuotient H J ≫ mkQuotient (quotient H J) K₂ := by
  subst hIJ hK₁ hK₂
  rw [eqToHom_refl, Category.comp_id]

/-- If restriction after a surjective morphism is a quotient map, an ideal killed by
restriction pulls back into that quotient's defining ideal. -/
theorem Hom.comapOfSurjective_le_of_comp_eq_mkQuotient
    (f : H ⟶ K) (hf : Function.Surjective f.hom) (D : HopfIdeal R H)
    (r : K ⟶ quotient H D) (hr : f ≫ r = mkQuotient H D)
    (I : HopfIdeal R K) (hI : I.toIdeal ≤ RingHom.ker r.hom.toAlgHom.toRingHom) :
    I.comapOfSurjective f.hom hf ≤ D := by
  intro z hz
  apply (mkQuotient_eq_zero_iff H D z).mp
  have hcomp := congrArg _root_.CommHopfAlgCat.Hom.hom hr
  have hzero := RingHom.mem_ker.mp (hI (HopfIdeal.mem_comapOfSurjective.mp hz))
  simpa only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] using
    (BialgHom.congr_fun hcomp z).symm.trans hzero

/-- A surjective morphism of commutative Hopf algebras identifies the quotient by the
inverse-image Hopf ideal with the corresponding quotient of the target. -/
noncomputable def Hom.quotientIsoOfSurjective
    (f : H ⟶ K) (hf : Function.Surjective f.hom)
    (I : HopfIdeal R K) : quotient H (I.comapOfSurjective f.hom hf) ≅ quotient K I :=
  eqToIso (congrArg (quotient H) (HopfIdeal.comapOfSurjective_eq_kerOfSurjective I f.hom hf)) ≪≫
    _root_.CommHopfAlgCat.isoMk (HopfIdeal.kerLiftBialgEquiv
      ((Bialgebra.Quotient.mkBialgHom I.toIdeal).comp f.hom)
      ((Ideal.Quotient.mkₐ_surjective R I.toIdeal).comp hf))

/-- The forward quotient isomorphism induced by a surjective morphism commutes with the
quotient morphisms. -/
@[simp]
lemma Hom.mkQuotient_comp_quotientIsoOfSurjective_hom (f : H ⟶ K)
    (hf : Function.Surjective f.hom) (I : HopfIdeal R K) :
    mkQuotient H (I.comapOfSurjective f.hom hf) ≫ (quotientIsoOfSurjective f hf I).hom =
      f ≫ mkQuotient K I := by
  rw [quotientIsoOfSurjective, Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    mkQuotient_comp_eqToHom (HopfIdeal.comapOfSurjective_eq_kerOfSurjective I f.hom hf).symm]
  ext x
  rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply, mkQuotient_apply,
    mkQuotient_apply]
  exact (HopfIdeal.kerLiftBialgEquiv_apply _ _ _).trans (HopfIdeal.kerLiftBialgHom_mk _ _ x)

/-- The forward quotient isomorphism induced by a surjective morphism evaluates on quotient
classes by applying the morphism before taking the target quotient. -/
@[simp↓]
lemma Hom.quotientIsoOfSurjective_hom_mk
    (f : H ⟶ K) (hf : Function.Surjective f.hom)
    (I : HopfIdeal R K) (x : H) :
    (quotientIsoOfSurjective f hf I).hom.hom
        (Ideal.Quotient.mk (I.comapOfSurjective f.hom hf).toIdeal x) =
      Ideal.Quotient.mkₐ R I.toIdeal (f.hom x) :=
  congr($(mkQuotient_comp_quotientIsoOfSurjective_hom f hf I).hom x)

/-- The underlying bialgebra map of the forward quotient isomorphism induced by a surjective
morphism commutes with the quotient maps. -/
lemma Hom.hom_quotientIsoOfSurjective_hom_comp_mkBialgHom (f : H ⟶ K)
    (hf : Function.Surjective f.hom) (I : HopfIdeal R K) :
    (quotientIsoOfSurjective f hf I).hom.hom.comp
        (Bialgebra.Quotient.mkBialgHom (R := R) (I.comapOfSurjective f.hom hf).toIdeal) =
      (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).comp f.hom := by
  simpa only [_root_.CommHopfAlgCat.hom_comp, hom_mkQuotient] using
    congrArg _root_.CommHopfAlgCat.Hom.hom (mkQuotient_comp_quotientIsoOfSurjective_hom f hf I)

/-- The quotient by the inverse image of a Hopf ideal along a surjective morphism is reduced
exactly when the target quotient is. -/
theorem Hom.isReduced_quotient_comapOfSurjective_iff (f : H ⟶ K)
    (hf : Function.Surjective f.hom) (I : HopfIdeal R K) :
    IsReduced (H ⧸ (I.comapOfSurjective f.hom hf).toIdeal) ↔ IsReduced (K ⧸ I.toIdeal) := by
  let e := _root_.CommHopfAlgCat.ofIso (quotientIsoOfSurjective f hf I)
  exact ⟨fun _ ↦ isReduced_of_injective e.symm.toAlgEquiv.toRingHom e.symm.injective,
    fun _ ↦ isReduced_of_injective e.toAlgEquiv.toRingHom e.injective⟩

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

/-- An isomorphism of commutative Hopf algebras induces an isomorphism from the quotient by
the inverse-image Hopf ideal to the corresponding quotient of the target. -/
noncomputable def quotientIsoOfIso (e : H ≅ K) (I : HopfIdeal R K) :
    quotient H (I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2) ≅
      quotient K I :=
  quotientIsoOfSurjective e.hom (ConcreteCategory.bijective_of_isIso e.hom).2 I

/-- The forward map of the quotient isomorphism commutes with the quotient morphisms. -/
@[simp]
lemma mkQuotient_comp_quotientIsoOfIso_hom (e : H ≅ K) (I : HopfIdeal R K) :
    mkQuotient H (I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2) ≫
        (quotientIsoOfIso e I).hom =
      e.hom ≫ mkQuotient K I :=
  mkQuotient_comp_quotientIsoOfSurjective_hom e.hom
    (ConcreteCategory.bijective_of_isIso e.hom).2 I

/-- The inverse map of the quotient isomorphism commutes with the quotient morphisms. -/
@[simp]
lemma mkQuotient_comp_quotientIsoOfIso_inv (e : H ≅ K) (I : HopfIdeal R K) :
    mkQuotient K I ≫ (quotientIsoOfIso e I).inv =
      e.inv ≫ mkQuotient H
        (I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2) := by
  rw [← cancel_mono (quotientIsoOfIso e I).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    mkQuotient_comp_quotientIsoOfIso_hom, Iso.inv_hom_id_assoc]

/-- Pulling a Hopf ideal back along the inverse of an isomorphism of commutative Hopf algebras and
then along the isomorphism recovers it. -/
theorem comapOfSurjective_inv_hom (e : H ≅ K) (I : HopfIdeal R H) :
    (I.comapOfSurjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2).comapOfSurjective
        e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I := by
  simp only [HopfIdeal.comapOfSurjective_comapOfSurjective, ← _root_.CommHopfAlgCat.hom_comp,
    e.hom_inv_id, hom_id_eq_bialgHom_id, HopfIdeal.comapOfSurjective_id]

/-- Pulling a Hopf ideal back along the inverse of an isomorphism of commutative Hopf algebras is
pushing it forward along the isomorphism. -/
theorem comapOfSurjective_inv_eq_map_hom (e : H ≅ K) (I : HopfIdeal R H) :
    I.comapOfSurjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2 =
      I.map e.hom.hom := by
  conv_rhs => rw [← comapOfSurjective_inv_hom e I]
  exact (HopfIdeal.map_comapOfSurjective _ _ _).symm

end TauCeti.CommHopfAlgCat

end CommHopfAlgebras

section HopfIdeals

open CategoryTheory

variable {R : Type u} [CommRing R]
variable {H : _root_.CommHopfAlgCat.{v} R}

namespace TauCeti.HopfIdeal

/-- A Hopf ideal is invariant under an ambient automorphism if both the automorphism and its
inverse pull it into itself. -/
theorem comapOfSurjective_eq_of_hom_le_of_inv_le (e : H ≅ H) (I : HopfIdeal R H)
    (hhom : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 ≤ I)
    (hinv : I.comapOfSurjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2 ≤ I) :
    I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I := by
  apply le_antisymm hhom
  intro x hx
  rw [mem_comapOfSurjective]
  apply hinv
  rw [mem_comapOfSurjective]
  rwa [_root_.CommHopfAlgCat.inv_hom_apply]

end TauCeti.HopfIdeal

end HopfIdeals

section CommHopfAlgebras

open CategoryTheory

variable {R : Type u} [CommRing R]
variable {H K : _root_.CommHopfAlgCat.{v} R}

namespace TauCeti.CommHopfAlgCat

/-- An isomorphism `e : H ≅ K` that pulls the Hopf ideal `I` of `K` back to the Hopf ideal `J`
of `H` induces an isomorphism of the quotients. For `K = H` and `J = I` this is the automorphism
of the quotient induced by an ideal-preserving automorphism. -/
noncomputable def quotientIsoOfComapEq (e : H ≅ K) (I : HopfIdeal R K) {J : HopfIdeal R H}
    (hI : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = J) :
    quotient H J ≅ quotient K I :=
  eqToIso (congrArg (quotient H) hI.symm) ≪≫ quotientIsoOfIso e I

/-- The quotient isomorphism induced by an ideal-matching ambient isomorphism commutes with the
quotient morphisms. -/
@[reassoc (attr := simp)]
lemma mkQuotient_comp_quotientIsoOfComapEq_hom (e : H ≅ K) (I : HopfIdeal R K)
    {J : HopfIdeal R H}
    (hI : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = J) :
    mkQuotient H J ≫ (quotientIsoOfComapEq e I hI).hom = e.hom ≫ mkQuotient K I := by
  rw [quotientIsoOfComapEq, Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    mkQuotient_comp_eqToHom, mkQuotient_comp_quotientIsoOfIso_hom]
  exact hI

/-- The inverse of the quotient isomorphism induced by an ideal-matching ambient isomorphism
commutes with the quotient morphisms. -/
@[reassoc (attr := simp)]
lemma mkQuotient_comp_quotientIsoOfComapEq_inv (e : H ≅ K) (I : HopfIdeal R K)
    {J : HopfIdeal R H}
    (hI : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = J) :
    mkQuotient K I ≫ (quotientIsoOfComapEq e I hI).inv = e.inv ≫ mkQuotient H J := by
  rw [← cancel_mono (quotientIsoOfComapEq e I hI).hom]
  simp

/-- The quotient isomorphism induced by an ideal-matching ambient isomorphism `e` sends the class
of `x` to the class of `e x`. -/
@[simp↓]
lemma quotientIsoOfComapEq_hom_mk (e : H ≅ K) (I : HopfIdeal R K) {J : HopfIdeal R H}
    (hI : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = J)
    (x : H) :
    (quotientIsoOfComapEq e I hI).hom.hom (Ideal.Quotient.mk J.toIdeal x) =
      Ideal.Quotient.mk I.toIdeal (e.hom.hom x) := by
  have h := congr($(mkQuotient_comp_quotientIsoOfComapEq_hom e I hI).hom x)
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp, Function.comp_apply] at h
  rwa [mkQuotient_apply, mkQuotient_apply] at h

/-- The inverse of the quotient isomorphism induced by an ideal-matching ambient isomorphism `e`
sends the class of `y` to the class of `e⁻¹ y`. -/
@[simp↓]
lemma quotientIsoOfComapEq_inv_mk (e : H ≅ K) (I : HopfIdeal R K) {J : HopfIdeal R H}
    (hI : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = J)
    (y : K) :
    (quotientIsoOfComapEq e I hI).inv.hom (Ideal.Quotient.mk I.toIdeal y) =
      Ideal.Quotient.mk J.toIdeal (e.inv.hom y) := by
  have h := congr($(mkQuotient_comp_quotientIsoOfComapEq_inv e I hI).hom y)
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp, Function.comp_apply] at h
  rwa [mkQuotient_apply, mkQuotient_apply] at h

/-- The automorphism of `H ⧸ I` induced by an involution `θ` of `H` is an involution. -/
lemma quotientIsoOfComapEq_hom_comp_self {θ : H ≅ H} (hθ : θ.hom ≫ θ.hom = 𝟙 H)
    (I : HopfIdeal R H)
    (hI : I.comapOfSurjective θ.hom.hom (ConcreteCategory.bijective_of_isIso θ.hom).2 = I) :
    (quotientIsoOfComapEq θ I hI).hom ≫ (quotientIsoOfComapEq θ I hI).hom =
      𝟙 (quotient H I) := by
  ext : 1
  simp [reassoc_of% hθ]

/-- The automorphism of `H ⧸ I` induced by an involution `θ` of `H` is its own inverse. -/
lemma quotientIsoOfComapEq_symm_eq_self {θ : H ≅ H} (hθ : θ.hom ≫ θ.hom = 𝟙 H)
    (I : HopfIdeal R H)
    (hI : I.comapOfSurjective θ.hom.hom (ConcreteCategory.bijective_of_isIso θ.hom).2 = I) :
    (quotientIsoOfComapEq θ I hI).symm = quotientIsoOfComapEq θ I hI :=
  Iso.ext <| by
    rw [Iso.symm_hom, ← cancel_epi (quotientIsoOfComapEq θ I hI).hom, Iso.hom_inv_id,
      quotientIsoOfComapEq_hom_comp_self hθ]

/-- **Fixed points pass to a stable quotient.** For an automorphism `θ` of `H` mapping the Hopf
ideal `I` onto itself, an algebra map `p` out of `H ⧸ I` is fixed by the induced automorphism of
`H ⧸ I` exactly when its composite with the quotient map is fixed by `θ`. -/
lemma comp_quotientIsoOfComapEq_eq_self_iff {θ : H ≅ H} (I : HopfIdeal R H)
    (hI : I.comapOfSurjective θ.hom.hom (ConcreteCategory.bijective_of_isIso θ.hom).2 = I)
    {A : Type*} [CommRing A] [Algebra R A] (p : H ⧸ I.toIdeal →ₐ[R] A) :
    p.comp ((quotientIsoOfComapEq θ I hI).hom.hom : H ⧸ I.toIdeal →ₐ[R] H ⧸ I.toIdeal) = p ↔
      (p.comp (Ideal.Quotient.mkₐ R I.toIdeal)).comp (θ.hom.hom : H →ₐ[R] H) =
        p.comp (Ideal.Quotient.mkₐ R I.toIdeal) := by
  have hmk (x : H) : (quotientIsoOfComapEq θ I hI).hom.hom (Ideal.Quotient.mk I.toIdeal x) =
      Ideal.Quotient.mk I.toIdeal (θ.hom.hom x) := quotientIsoOfComapEq_hom_mk θ I hI x
  constructor
  · intro hp
    ext x
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    conv_rhs => rw [← hp]
    exact congrArg p (hmk x).symm
  · intro hp
    refine Ideal.Quotient.algHom_ext R (AlgHom.ext fun x ↦ ?_)
    have h := congr($hp x)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h ⊢
    exact (congrArg p (hmk x)).trans h

/-- The forward quotient isomorphism induced by an ambient isomorphism evaluates on quotient
classes by applying the ambient isomorphism before taking the target quotient. -/
@[simp↓]
lemma quotientIsoOfIso_hom_mk (e : H ≅ K) (I : HopfIdeal R K) (x : H) :
    (quotientIsoOfIso e I).hom.hom
        (Ideal.Quotient.mk
          (I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2).toIdeal x) =
      Ideal.Quotient.mkₐ R I.toIdeal (e.hom.hom x) :=
  quotientIsoOfSurjective_hom_mk e.hom
    (ConcreteCategory.bijective_of_isIso e.hom).2 I x

/-- The inverse quotient isomorphism induced by an ambient isomorphism evaluates on quotient
classes by applying the inverse ambient isomorphism before taking the source quotient. -/
@[simp↓]
lemma quotientIsoOfIso_inv_mk (e : H ≅ K) (I : HopfIdeal R K) (y : K) :
    (quotientIsoOfIso e I).inv.hom (Ideal.Quotient.mk I.toIdeal y) =
      Ideal.Quotient.mkₐ R
        (I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2).toIdeal
        (e.inv.hom y) := by
  have h := congr($(mkQuotient_comp_quotientIsoOfIso_inv e I) y)
  rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply,
    mkQuotient_apply, mkQuotient_apply] at h
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using h

end TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat

/-- Quotienting a commutative Hopf algebra by the zero Hopf ideal gives an isomorphic object
of `CommHopfAlgCat`. -/
noncomputable def quotientBotIso (H : _root_.CommHopfAlgCat.{v} R) :
    quotient H (⊥ : HopfIdeal R H) ≅ H where
  hom := liftQuotient (⊥ : HopfIdeal R H) (𝟙 H) bot_le
  inv := mkQuotient H (⊥ : HopfIdeal R H)
  hom_inv_id := by
    apply mkQuotient_hom_ext
    rw [← Category.assoc, mkQuotient_comp_liftQuotient (⊥ : HopfIdeal R H) (𝟙 H) bot_le]
    simp only [Category.id_comp, Category.comp_id]
  inv_hom_id := mkQuotient_comp_liftQuotient
    (⊥ : HopfIdeal R H) (𝟙 H) bot_le

/-- The forward map of the quotient-by-zero isomorphism is the lift of the identity. -/
@[simp]
lemma quotientBotIso_hom (H : _root_.CommHopfAlgCat.{v} R) :
    (quotientBotIso H).hom =
      liftQuotient (⊥ : HopfIdeal R H) (𝟙 H) bot_le :=
  (rfl)

/-- The inverse map of the quotient-by-zero isomorphism is the quotient morphism. -/
@[simp]
lemma quotientBotIso_inv (H : _root_.CommHopfAlgCat.{v} R) :
    (quotientBotIso H).inv = mkQuotient H (⊥ : HopfIdeal R H) :=
  (rfl)

/-- The quotient of a commutative Hopf algebra by the zero Hopf ideal is reduced exactly when the
Hopf algebra itself is, since the two are isomorphic. -/
theorem isReduced_quotient_bot_iff (H : _root_.CommHopfAlgCat.{v} R) :
    IsReduced (quotient H (⊥ : HopfIdeal R H)) ↔ IsReduced H := by
  let e := _root_.CommHopfAlgCat.ofIso (quotientBotIso H)
  exact ⟨fun _ ↦ isReduced_of_injective e.symm.toAlgEquiv.toRingHom e.symm.injective,
    fun _ ↦ isReduced_of_injective e.toAlgEquiv.toRingHom e.injective⟩

/-- A surjective morphism of commutative Hopf algebras identifies the quotient by its Hopf-ideal
kernel with its target. -/
noncomputable def Hom.quotientKerOfSurjectiveIso
    (f : H ⟶ K) (hf : Function.Surjective f.hom) :
    quotient H (HopfIdeal.kerOfSurjective f.hom hf) ≅ K :=
  _root_.CommHopfAlgCat.isoMk (HopfIdeal.kerLiftBialgEquiv f.hom hf)

/-- The kernel quotient isomorphism identifies the quotient morphism with the original
surjective morphism. -/
@[reassoc (attr := simp)]
lemma Hom.mkQuotient_comp_quotientKerOfSurjectiveIso_hom (f : H ⟶ K)
    (hf : Function.Surjective f.hom) :
    mkQuotient H (HopfIdeal.kerOfSurjective f.hom hf) ≫ (quotientKerOfSurjectiveIso f hf).hom =
      f := by
  ext x
  simp [quotientKerOfSurjectiveIso]

/-- The inverse of the kernel quotient isomorphism identifies the original surjective morphism
with the quotient morphism. -/
@[reassoc (attr := simp)]
lemma Hom.comp_quotientKerOfSurjectiveIso_inv
    (f : H ⟶ K) (hf : Function.Surjective f.hom) :
    f ≫ (quotientKerOfSurjectiveIso f hf).inv =
      mkQuotient H (HopfIdeal.kerOfSurjective f.hom hf) :=
  (Iso.comp_inv_eq _).mpr (mkQuotient_comp_quotientKerOfSurjectiveIso_hom f hf).symm

/-- If `p ≫ q = 𝟙`, then `p` followed by the quotient by the kernel of `q` is the inverse of the
identification of that quotient with the target of `q`. Geometrically, a homomorphism with a
retraction maps isomorphically onto the closed subgroup cut out by the kernel of the retraction. -/
lemma Hom.comp_mkQuotient_eq_quotientKerOfSurjectiveIso_inv {p : K ⟶ H} {q : H ⟶ K}
    (hq : p ≫ q = 𝟙 K) :
    p ≫ mkQuotient H (HopfIdeal.kerOfSurjective q.hom (surjective_of_comp_eq_id hq)) =
      (quotientKerOfSurjectiveIso q (surjective_of_comp_eq_id hq)).inv := by
  rw [← comp_quotientKerOfSurjectiveIso_inv q (surjective_of_comp_eq_id hq), reassoc_of% hq]

/-- A surjective morphism of commutative Hopf algebras identifies the quotient by any Hopf ideal
equal to its Hopf-ideal kernel with its target. -/
noncomputable def Hom.quotientIsoOfKerOfSurjectiveEq
    (f : H ⟶ K) (hf : Function.Surjective f.hom)
    {I : HopfIdeal R H} (hI : HopfIdeal.kerOfSurjective f.hom hf = I) : quotient H I ≅ K :=
  eqToIso (congrArg (quotient H) hI.symm) ≪≫ quotientKerOfSurjectiveIso f hf

/-- The identification of a quotient by the kernel of a surjective morphism with its target
identifies the quotient morphism with the original surjective morphism. -/
@[reassoc (attr := simp)]
lemma Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom (f : H ⟶ K)
    (hf : Function.Surjective f.hom) {I : HopfIdeal R H}
    (hI : HopfIdeal.kerOfSurjective f.hom hf = I) :
    mkQuotient H I ≫ (quotientIsoOfKerOfSurjectiveEq f hf hI).hom = f := by
  rw [quotientIsoOfKerOfSurjectiveEq, Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    mkQuotient_comp_eqToHom hI]
  exact mkQuotient_comp_quotientKerOfSurjectiveIso_hom f hf

/-- The inverse identification of a quotient by the kernel of a surjective morphism with its
target identifies the original surjective morphism with the quotient morphism. -/
@[reassoc (attr := simp)]
lemma Hom.comp_quotientIsoOfKerOfSurjectiveEq_inv (f : H ⟶ K)
    (hf : Function.Surjective f.hom) {I : HopfIdeal R H}
    (hI : HopfIdeal.kerOfSurjective f.hom hf = I) :
    f ≫ (quotientIsoOfKerOfSurjectiveEq f hf hI).inv = mkQuotient H I :=
  (Iso.comp_inv_eq _).mpr (mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom f hf hI).symm

/-- If `I ≤ J`, then the quotient map by `J` kills every element of `I`. -/
lemma toIdeal_le_ker_mkQuotient_of_le
    (H : _root_.CommHopfAlgCat.{v} R) {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    I.toIdeal ≤ RingHom.ker (mkQuotient H J).hom.toAlgHom.toRingHom := by
  rw [mkQuotient_ker]
  exact HopfIdeal.toIdeal_le_toIdeal.mpr hIJ

/-- A morphism out of `H` that factors through the quotient by `I` kills `I`. -/
lemma toIdeal_le_ker_of_mkQuotient_comp
    {I : HopfIdeal R H} {g : quotient H I ⟶ K}
    {f : H ⟶ K} (hg : mkQuotient H I ≫ g = f) :
    I.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom := by
  rw [← hg, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom,
    AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, ← RingHom.comap_ker]
  exact (mkQuotient_ker H I).ge.trans (Ideal.ker_le_comap _)

/-- The coordinate morphism `H ⧸ I ⟶ H ⧸ J` induced by an inclusion `I ≤ J` of Hopf
ideals.

It is the unique morphism out of `H ⧸ I` whose composite with `H ⟶ H ⧸ I` is the quotient
map `H ⟶ H ⧸ J`. -/
noncomputable abbrev quotientMapOfLe (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) : quotient H I ⟶ quotient H J :=
  liftQuotient I (mkQuotient H J) (toIdeal_le_ker_mkQuotient_of_le H hIJ)

/-- The quotient-to-quotient morphism sends the class of `h` modulo `I` to its class
modulo `J`. -/
lemma quotientMapOfLe_mk
    (H : _root_.CommHopfAlgCat.{v} R) {I J : HopfIdeal R H}
    (hIJ : I ≤ J) (h : H) :
    (quotientMapOfLe H hIJ).hom (Ideal.Quotient.mkₐ R I.toIdeal h) =
      Ideal.Quotient.mkₐ R J.toIdeal h := by
  rw [quotientMapOfLe, liftQuotient_mk, mkQuotient_apply]

/-- A quotient-to-quotient coordinate morphism induced by an inclusion of Hopf ideals is
surjective. -/
theorem quotientMapOfLe_surjective (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    Function.Surjective (quotientMapOfLe H hIJ).hom :=
  liftQuotient_surjective_of_surjective I (mkQuotient H J)
    (toIdeal_le_ker_mkQuotient_of_le H hIJ) (mkQuotient_surjective H J)

/-- The surjective kernel Hopf ideal of the induced map `H ⧸ I ⟶ H ⧸ J` is the image
of `J` in `H ⧸ I`. -/
@[simp]
theorem kerOfSurjective_quotientMapOfLe (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    HopfIdeal.kerOfSurjective
        (Bialgebra.Quotient.liftBialgHom I.toIdeal
          (Bialgebra.Quotient.mkBialgHom J.toIdeal)
          (by simpa only [hom_mkQuotient] using
            toIdeal_le_ker_mkQuotient_of_le H hIJ))
        (quotientMapOfLe_surjective H hIJ) =
      J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal) := by
  apply HopfIdeal.ext
  intro x
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [HopfIdeal.mem_kerOfSurjective, Bialgebra.Quotient.liftBialgHom_mk,
    Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem, HopfIdeal.mem_toIdeal]
  conv_lhs => rw [← HopfIdeal.comapOfSurjective_map_mkBialgHom hIJ]
  rw [HopfIdeal.mem_comapOfSurjective, Bialgebra.Quotient.mkBialgHom_apply]

/-- The kernel of the induced map `H ⧸ I ⟶ H ⧸ J` is the image of `J` in `H ⧸ I`. -/
theorem quotientMapOfLe_ker (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    RingHom.ker (quotientMapOfLe H hIJ).hom.toAlgHom.toRingHom =
      (J.map (mkQuotient H I).hom).toIdeal := by
  ext x
  rw [hom_mkQuotient, ← kerOfSurjective_quotientMapOfLe H hIJ]
  simp only [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective, RingHom.mem_ker,
    hom_liftQuotient, hom_mkQuotient, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    BialgHom.coe_toAlgHom]

/-- Over a field, the kernel Hopf ideal of the induced map `H ⧸ I ⟶ H ⧸ J` is the
image of `J` in `H ⧸ I`. -/
@[simp]
theorem ker_quotientMapOfLe {k : Type u} [Field k]
    (H : _root_.CommHopfAlgCat.{v} k) {I J : HopfIdeal k H} (hIJ : I ≤ J) :
    HopfIdeal.ker
        (Bialgebra.Quotient.liftBialgHom I.toIdeal
          (Bialgebra.Quotient.mkBialgHom J.toIdeal)
          (by simpa only [hom_mkQuotient] using
            toIdeal_le_ker_mkQuotient_of_le H hIJ)) =
      J.map (Bialgebra.Quotient.mkBialgHom I.toIdeal) := by
  simpa only [HopfIdeal.kerOfSurjective_eq_ker] using
    kerOfSurjective_quotientMapOfLe H hIJ

/-- Composing the quotient map `H ⟶ H ⧸ I` with the quotient-to-quotient morphism for
`I ≤ J` gives the quotient map `H ⟶ H ⧸ J`. -/
@[reassoc]
lemma mkQuotient_comp_quotientMapOfLe (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    mkQuotient H I ≫ quotientMapOfLe H hIJ = mkQuotient H J :=
  mkQuotient_comp_liftQuotient I (mkQuotient H J)
    (toIdeal_le_ker_mkQuotient_of_le H hIJ)

/-- **Third isomorphism theorem.** For Hopf ideals `I ≤ J` of `H`, the quotient of `H` by `J` is
the quotient of `H ⧸ I` by the image of `J`: it is the inverse of the identification of that
quotient with `H ⧸ J` along `quotientMapOfLe`. The quotient morphism `q : H ⟶ H ⧸ I` is taken
together with `hq : q = mkQuotient H I`, so that this applies verbatim to a coordinate map that
is only propositionally the quotient morphism. -/
noncomputable def _root_.CommHopfAlgCat.Hom.quotientIsoQuotientQuotient
    {I J : HopfIdeal R H} (q : H ⟶ quotient H I)
    (hq : q = mkQuotient H I) (hIJ : I ≤ J) :
    quotient H J ≅ quotient (quotient H I) (J.map q.hom) :=
  (quotientIsoOfKerOfSurjectiveEq (quotientMapOfLe H hIJ) (quotientMapOfLe_surjective H hIJ)
    (by rw [hq, hom_mkQuotient]; exact kerOfSurjective_quotientMapOfLe H hIJ)).symm

/-- The third isomorphism `H ⧸ J ≅ (H ⧸ I) ⧸ (J / I)` commutes with the quotient morphisms
from `H`. -/
@[reassoc (attr := simp)]
lemma _root_.CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoQuotientQuotient_hom
    {I J : HopfIdeal R H} (q : H ⟶ quotient H I)
    (hq : q = mkQuotient H I) (hIJ : I ≤ J) :
    mkQuotient H J ≫ (q.quotientIsoQuotientQuotient hq hIJ).hom =
      q ≫ mkQuotient (quotient H I) (J.map q.hom) := by
  subst hq
  rw [← mkQuotient_comp_quotientMapOfLe H hIJ, Category.assoc, quotientIsoQuotientQuotient,
    Iso.symm_hom, comp_quotientIsoOfKerOfSurjectiveEq_inv]

/-- **A lift through the larger of two Hopf ideals is recognized by its precomposition with the
quotient morphism.** Composing `H ⧸ I ⟶ H ⧸ J` with the lift of `f : H ⟶ K` through `H ⧸ J` gives
the unique morphism `g : H ⧸ I ⟶ K` with `mkQuotient H I ≫ g = f`. -/
lemma quotientMapOfLe_comp_liftQuotient_eq (H : _root_.CommHopfAlgCat.{v} R)
    {K : _root_.CommHopfAlgCat.{v} R} {I J : HopfIdeal R H} (hIJ : I ≤ J) (f : H ⟶ K)
    (hf : J.toIdeal ≤ RingHom.ker f.hom.toAlgHom.toRingHom) (g : quotient H I ⟶ K)
    (hg : mkQuotient H I ≫ g = f) :
    quotientMapOfLe H hIJ ≫ liftQuotient J f hf = g := by
  apply mkQuotient_hom_ext
  rw [mkQuotient_comp_quotientMapOfLe_assoc, mkQuotient_comp_liftQuotient, hg]

/-- The quotient-to-quotient morphism for `I ≤ I` is the identity morphism. -/
@[simp]
lemma quotientMapOfLe_refl
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    quotientMapOfLe H (le_refl I) = 𝟙 (quotient H I) := by
  apply mkQuotient_hom_ext
  simp only [mkQuotient_comp_quotientMapOfLe, Category.comp_id]

/-- Quotient-to-quotient morphisms compose along inclusions of Hopf ideals. -/
@[simp]
lemma quotientMapOfLe_comp (H : _root_.CommHopfAlgCat.{v} R)
    {I J K : HopfIdeal R H} (hIJ : I ≤ J) (hJK : J ≤ K) :
    quotientMapOfLe H hIJ ≫ quotientMapOfLe H hJK =
      quotientMapOfLe H (hIJ.trans hJK) := by
  apply mkQuotient_hom_ext
  rw [mkQuotient_comp_quotientMapOfLe_assoc, mkQuotient_comp_quotientMapOfLe,
    mkQuotient_comp_quotientMapOfLe]

/-- The quotient-to-quotient morphism induced by an inclusion `I ≤ J` of Hopf ideals is
injective exactly when `I = J`. -/
theorem quotientMapOfLe_injective_iff (H : _root_.CommHopfAlgCat.{v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    Function.Injective (quotientMapOfLe H hIJ).hom ↔ I = J := by
  constructor
  · intro hinj
    refine le_antisymm hIJ fun x hx ↦ ?_
    rw [← HopfIdeal.mem_toIdeal, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R]
    apply hinj
    rw [quotientMapOfLe_mk, map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact HopfIdeal.mem_toIdeal.mpr hx
  · rintro rfl
    rw [quotientMapOfLe_refl]
    exact Function.injective_id

/-- The coordinate morphism `H ⧸ I ⟶ K ⧸ J` induced by a morphism `f : H ⟶ K` with
`I.map f ≤ J`. If `f` is the coordinate arrow of a homomorphism `φ : G' → G` mapping the closed
subgroup `N'` cut out by `J` into the closed subgroup `N` cut out by `I`, this is the coordinate
arrow of the restriction `N' → N`.

It is the unique morphism out of `H ⧸ I` whose composite with `H ⟶ H ⧸ I` is
`f ≫ (K ⟶ K ⧸ J)`. -/
noncomputable def quotientMap (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map f.hom ≤ J) : quotient H I ⟶ quotient K J :=
  liftQuotient I (f ≫ mkQuotient K J) fun _ ha ↦
    (mkQuotient_eq_zero_iff K J _).mpr (HopfIdeal.map_le_iff.mp h ha)

/-- The induced quotient morphism sends the class of `a` modulo `I` to the class of `f a`
modulo `J`. -/
@[simp]
lemma quotientMap_mk (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map f.hom ≤ J) (a : H) :
    (quotientMap I J f h).hom (Ideal.Quotient.mk I.toIdeal a) =
      Ideal.Quotient.mk J.toIdeal (f.hom a) :=
  Bialgebra.Quotient.liftBialgHom_mk _ _ _ a

/-- The induced quotient morphism commutes with the quotient morphisms. -/
@[reassoc (attr := simp)]
lemma mkQuotient_comp_quotientMap (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map f.hom ≤ J) :
    mkQuotient H I ≫ quotientMap I J f h = f ≫ mkQuotient K J :=
  mkQuotient_comp_liftQuotient _ _ _

/-- A ring-homomorphism property stable under base change passes to the quotient morphism
induced by `f` when the target Hopf ideal is the extension of the source ideal. -/
theorem quotientMap_property_of_eq_map
    {P : ∀ {A B : Type v} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) (I : HopfIdeal R H) (J : HopfIdeal R K)
    (f : H ⟶ K) (hJ : J = I.map f.hom) (hf : P f.hom.toAlgHom.toRingHom) :
    P (quotientMap I J f hJ.ge).hom.toAlgHom.toRingHom := by
  have hmap : J.toIdeal = I.toIdeal.map f.hom.toAlgHom.toRingHom :=
    (congrArg HopfIdeal.toIdeal hJ).trans (HopfIdeal.map_toIdeal _ _)
  have hle : I.toIdeal ≤ J.toIdeal.comap f.hom.toAlgHom.toRingHom := by
    rw [hmap]
    exact Ideal.le_comap_map
  convert hP.quotientMap_of_eq_map f.hom.toAlgHom.toRingHom hmap hle hf using 1
  apply Ideal.Quotient.ringHom_ext
  ext x
  exact quotientMap_mk I J f hJ.ge x

/-- Along the identity morphism, the induced quotient morphism is the quotient-to-quotient
morphism of the inclusion `I ≤ J`. -/
@[simp]
lemma quotientMap_id (I J : HopfIdeal R H) (h : I.map (𝟙 H : H ⟶ H).hom ≤ J) :
    quotientMap I J (𝟙 H) h = quotientMapOfLe H (by rwa [← HopfIdeal.map_id I]) := by
  apply mkQuotient_hom_ext
  rw [mkQuotient_comp_quotientMap, mkQuotient_comp_quotientMapOfLe, Category.id_comp]

/-- Induced quotient morphisms compose along composites of morphisms. -/
@[simp]
lemma quotientMap_comp {L : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H)
    (J : HopfIdeal R K) (M : HopfIdeal R L) (f : H ⟶ K) (g : K ⟶ L)
    (hf : I.map f.hom ≤ J) (hg : J.map g.hom ≤ M) :
    quotientMap I J f hf ≫ quotientMap J M g hg =
      quotientMap I M (f ≫ g) (by
        rw [hom_comp, ← HopfIdeal.map_map]
        exact (HopfIdeal.map_mono g.hom hf).trans hg) := by
  apply mkQuotient_hom_ext
  rw [mkQuotient_comp_quotientMap_assoc, mkQuotient_comp_quotientMap,
    mkQuotient_comp_quotientMap, Category.assoc]

/-- The induced quotient morphism is injective when `I` contains the preimage of `J`. If `f` is
the coordinate arrow of a homomorphism `φ`, then for `I` the preimage of `J` this says that `φ`
restricted to the closed subgroup cut out by `J` is schematically dominant onto its
scheme-theoretic image. -/
theorem quotientMap_injective_of_comap_le (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map f.hom ≤ J) (hJI : J.toIdeal.comap (f.hom : H →+* K) ≤ I.toIdeal) :
    Function.Injective (quotientMap I J f h).hom := by
  have hIJ : I.toIdeal ≤ J.toIdeal.comap (f.hom : H →+* K) := fun _ hx ↦
    HopfIdeal.mem_toIdeal.mpr (HopfIdeal.map_le_iff.mp h (HopfIdeal.mem_toIdeal.mp hx))
  convert Ideal.quotientMap_injective' (H := hIJ) hJI using 1
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientMap_mk, Ideal.quotientMap_mk, RingHom.coe_coe]

/-- The induced quotient morphism is surjective when `f` is. If `f` is the coordinate arrow of a
closed immersion `φ`, this says that the restriction of `φ` to the closed subgroup cut out by `J`
is again a closed immersion. -/
theorem quotientMap_surjective (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map f.hom ≤ J) (hf : Function.Surjective f.hom) :
    Function.Surjective (quotientMap I J f h).hom :=
  liftQuotient_surjective_of_surjective I (f ≫ mkQuotient K J) _
    ((mkQuotient_surjective K J).comp hf)

end CommHopfAlgCat

namespace TauCeti.HopfIdeal

/-- Two nested Hopf ideals over a field are equal once the smaller ideal has finite-dimensional
quotient of dimension at most that of the larger ideal's quotient. -/
theorem eq_of_le_of_finrank_quotient_le {k : Type u} [Field k] {A : _root_.CommHopfAlgCat.{v} k}
    {I J : HopfIdeal k A} (hIJ : I ≤ J)
    [Module.Finite k (_root_.CommHopfAlgCat.quotient A I)]
    (hdim : Module.finrank k (_root_.CommHopfAlgCat.quotient A I) ≤
      Module.finrank k (_root_.CommHopfAlgCat.quotient A J)) : I = J := by
  have hsurj := _root_.CommHopfAlgCat.quotientMapOfLe_surjective A hIJ
  have : Module.Finite k (_root_.CommHopfAlgCat.quotient A J) :=
    Module.Finite.of_surjective (_root_.CommHopfAlgCat.quotientMapOfLe A hIJ).hom.toLinearMap hsurj
  have heq := le_antisymm hdim (LinearMap.finrank_le_finrank_of_surjective hsurj)
  exact (_root_.CommHopfAlgCat.quotientMapOfLe_injective_iff A hIJ).mp
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj)

end TauCeti.HopfIdeal

end CommHopfAlgebras

section FiniteTypeCommHopfAlgebras

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace TauCeti.FiniteTypeCommHopfAlgCat

/-- The quotient of a finite-type commutative Hopf algebra by a Hopf ideal, as a bundled
finite-type commutative Hopf algebra. -/
noncomputable abbrev quotient (H : FiniteTypeCommHopfAlgCat.{u, v} R) (I : HopfIdeal R H) :
    FiniteTypeCommHopfAlgCat.{u, v} R :=
  ⟨CommHopfAlgCat.quotient H.obj I, inferInstanceAs (Algebra.FiniteType R (H ⧸ I.toIdeal))⟩

/-- Quotienting a finite-type commutative Hopf algebra by the zero Hopf ideal gives an
isomorphic finite-type commutative Hopf algebra. -/
noncomputable def quotientBotIso (H : FiniteTypeCommHopfAlgCat.{u, v} R) :
    quotient H (⊥ : HopfIdeal R H) ≅ H :=
  ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBotIso H.obj)

/-- The quotient morphism `H ⟶ H ⧸ I` in `FiniteTypeCommHopfAlgCat`. -/
noncomputable abbrev mkQuotient (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    (I : HopfIdeal R H) : H ⟶ quotient H I :=
  ObjectProperty.homMk (CommHopfAlgCat.mkQuotient H.obj I)

/-- The finite-type quotient morphism forgets to the `CommHopfAlgCat` quotient morphism. -/
lemma forget₂_commHopfAlgCat_map_mkQuotient (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    (I : HopfIdeal R H) :
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R) (_root_.CommHopfAlgCat.{v} R)).map
      (mkQuotient H I) = CommHopfAlgCat.mkQuotient H.obj I :=
  rfl

/-- Morphisms out of a finite-type Hopf-algebra quotient are determined by their composites
with the quotient morphism. -/
@[ext]
theorem mkQuotient_hom_ext {H X : FiniteTypeCommHopfAlgCat.{u, v} R}
    {I : HopfIdeal R H} {f g : quotient H I ⟶ X}
    (h : mkQuotient H I ≫ f = mkQuotient H I ≫ g) : f = g := by
  apply ObjectProperty.hom_ext
  apply CommHopfAlgCat.mkQuotient_hom_ext
  rw [← forget₂_commHopfAlgCat_map_mkQuotient]
  exact congrArg (fun q ↦ q.hom) h

/-- The forward map of the finite-type quotient-by-zero isomorphism is the lift of the identity. -/
@[simp]
lemma quotientBotIso_hom (H : FiniteTypeCommHopfAlgCat.{u, v} R) :
    (quotientBotIso H).hom =
      ObjectProperty.homMk
        (CommHopfAlgCat.liftQuotient (⊥ : HopfIdeal R H) (𝟙 H.obj) bot_le) := by
  rw [quotientBotIso]
  apply ObjectProperty.hom_ext
  exact CommHopfAlgCat.quotientBotIso_hom H.obj

/-- The inverse map of the finite-type quotient-by-zero isomorphism is the quotient morphism. -/
@[simp]
lemma quotientBotIso_inv (H : FiniteTypeCommHopfAlgCat.{u, v} R) :
    (quotientBotIso H).inv = mkQuotient H (⊥ : HopfIdeal R H) := by
  rw [quotientBotIso]
  apply ObjectProperty.hom_ext
  exact CommHopfAlgCat.quotientBotIso_inv H.obj

/-- The kernel of the finite-type quotient morphism is the Hopf ideal being quotiented by. -/
lemma mkQuotient_ker (H : FiniteTypeCommHopfAlgCat.{u, v} R) (I : HopfIdeal R H) :
    RingHom.ker (toBialgHom (mkQuotient H I)).toAlgHom.toRingHom = I.toIdeal :=
  CommHopfAlgCat.mkQuotient_ker H.obj I

/-- An element maps to zero in the finite-type quotient exactly when it belongs to the Hopf
ideal. -/
lemma mkQuotient_eq_zero_iff (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    (I : HopfIdeal R H) (h : H) : toBialgHom (mkQuotient H I) h = 0 ↔ h ∈ I :=
  CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj I h

variable {H K : FiniteTypeCommHopfAlgCat.{u, v} R}

/-- An isomorphism of finite-type commutative Hopf algebras induces an isomorphism from the
quotient by the inverse-image Hopf ideal to the corresponding quotient of the target. -/
noncomputable def quotientIsoOfIso (e : H ≅ K) (I : HopfIdeal R K) :
    quotient H
        (I.comapOfSurjective (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2) ≅
      quotient K I :=
  ObjectProperty.isoMk _ <|
    CommHopfAlgCat.quotientIsoOfIso
      ((forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
        (_root_.CommHopfAlgCat.{v} R)).mapIso e) I

/-- If `I` is a minimal Hopf ideal of `K` among those whose quotient satisfies the
isomorphism-closed property `P`, then its inverse image along an isomorphism `e : H ≅ K` is a
minimal such Hopf ideal of `H`. -/
theorem minimal_quotientProperty_comapOfIso
    (P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, v} R)) [P.IsClosedUnderIsomorphisms]
    (I : HopfIdeal R K)
    (hI : Minimal (fun J : HopfIdeal R K ↦ P (quotient K J)) I) (e : H ≅ K) :
    Minimal (fun J : HopfIdeal R H ↦ P (quotient H J))
      (I.comapOfSurjective (toBialgHom e.hom)
        (ConcreteCategory.bijective_of_isIso e.hom).2) := by
  let f := toBialgHom e.hom
  let hf := (ConcreteCategory.bijective_of_isIso e.hom).2
  let g := toBialgHom e.inv
  let hg := (ConcreteCategory.bijective_of_isIso e.inv).2
  refine ⟨P.prop_of_iso (quotientIsoOfIso e I).symm hI.prop, ?_⟩
  intro J hJ hJpulled
  let J' := J.comapOfSurjective g hg
  have hJ' : P (quotient K J') :=
    P.prop_of_iso (quotientIsoOfIso e.symm J).symm hJ
  have hJ'comap : J'.comapOfSurjective f hf = J :=
    HopfIdeal.comapOfSurjective_bialgEquiv_symm_apply J
      (_root_.CommHopfAlgCat.ofIso <|
        (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
          (_root_.CommHopfAlgCat.{v} R)).mapIso e)
  have hJ'I : J' ≤ I := by
    rw [← HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff f hf, hJ'comap]
    exact hJpulled
  have hIJ' : I ≤ J' := hI.le_of_le hJ' hJ'I
  calc
    I.comapOfSurjective f hf ≤ J'.comapOfSurjective f hf :=
      HopfIdeal.comapOfSurjective_mono f hf hIJ'
    _ = J := hJ'comap

/-- Transporting a finite-type quotient object along an equality of Hopf ideals transports its
quotient morphism. -/
theorem mkQuotient_comp_eqToHom {I J : HopfIdeal R H} (hIJ : I = J) :
    mkQuotient H J ≫ eqToHom (congrArg (quotient H) hIJ.symm) = mkQuotient H I := by
  subst J
  rfl

/-- The forward finite-type quotient isomorphism commutes with the quotient morphisms. -/
@[simp]
lemma mkQuotient_comp_quotientIsoOfIso_hom (e : H ≅ K) (I : HopfIdeal R K) :
    mkQuotient H
          (I.comapOfSurjective (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2) ≫
        (quotientIsoOfIso e I).hom =
      e.hom ≫ mkQuotient K I := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.mkQuotient_comp_quotientIsoOfIso_hom
    ((forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
      (_root_.CommHopfAlgCat.{v} R)).mapIso e) I

/-- The inverse finite-type quotient isomorphism commutes with the quotient morphisms. -/
@[simp]
lemma mkQuotient_comp_quotientIsoOfIso_inv (e : H ≅ K) (I : HopfIdeal R K) :
    mkQuotient K I ≫ (quotientIsoOfIso e I).inv =
      e.inv ≫ mkQuotient H
        (I.comapOfSurjective (toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2) := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.mkQuotient_comp_quotientIsoOfIso_inv
    ((forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
      (_root_.CommHopfAlgCat.{v} R)).mapIso e) I

/-- The finite-type coordinate morphism `H ⧸ I ⟶ H ⧸ J` induced by an inclusion `I ≤ J` of
Hopf ideals. -/
noncomputable abbrev quotientMapOfLe (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) : quotient H I ⟶ quotient H J :=
  ObjectProperty.homMk (CommHopfAlgCat.quotientMapOfLe H.obj hIJ)

/-- The finite-type quotient-to-quotient morphism sends the class of `h` modulo `I` to its
class modulo `J`. -/
lemma quotientMapOfLe_mk (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) (h : H) :
    (toBialgHom (quotientMapOfLe H hIJ)) (Ideal.Quotient.mkₐ R I.toIdeal h) =
      Ideal.Quotient.mkₐ R J.toIdeal h :=
  CommHopfAlgCat.quotientMapOfLe_mk H.obj hIJ h

/-- A finite-type quotient-to-quotient coordinate morphism induced by an inclusion of Hopf
ideals is surjective. -/
theorem quotientMapOfLe_surjective (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    Function.Surjective (toBialgHom (quotientMapOfLe H hIJ)) :=
  CommHopfAlgCat.quotientMapOfLe_surjective H.obj hIJ

/-- Composing the finite-type quotient map `H ⟶ H ⧸ I` with the quotient-to-quotient
morphism for `I ≤ J` gives the quotient map `H ⟶ H ⧸ J`. -/
@[reassoc (attr := simp)]
lemma mkQuotient_comp_quotientMapOfLe (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    mkQuotient H I ≫ quotientMapOfLe H hIJ = mkQuotient H J := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe H.obj hIJ

/-- The finite-type quotient-to-quotient morphism for `I ≤ I` is the identity morphism. -/
@[simp]
lemma quotientMapOfLe_refl (H : FiniteTypeCommHopfAlgCat.{u, v} R) (I : HopfIdeal R H) :
    quotientMapOfLe H (le_refl I) = 𝟙 (quotient H I) := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.quotientMapOfLe_refl H.obj I

/-- Finite-type quotient-to-quotient morphisms compose along inclusions of Hopf ideals. -/
@[simp]
lemma quotientMapOfLe_comp (H : FiniteTypeCommHopfAlgCat.{u, v} R)
    {I J K : HopfIdeal R H} (hIJ : I ≤ J) (hJK : J ≤ K) :
    quotientMapOfLe H hIJ ≫ quotientMapOfLe H hJK =
      quotientMapOfLe H (hIJ.trans hJK) := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.quotientMapOfLe_comp H.obj hIJ hJK

/-- The finite-type coordinate morphism `H ⧸ I ⟶ K ⧸ J` induced by a morphism `f : H ⟶ K` with
`I.map f ≤ J`: the coordinate arrow of the restriction to closed subgroups of the homomorphism
with coordinate arrow `f`. -/
noncomputable def quotientMap (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map (toBialgHom f) ≤ J) : quotient H I ⟶ quotient K J :=
  ObjectProperty.homMk (CommHopfAlgCat.quotientMap I J f.hom h)

/-- The finite-type induced quotient morphism sends the class of `a` modulo `I` to the class of
`f a` modulo `J`. -/
@[simp]
lemma quotientMap_mk (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map (toBialgHom f) ≤ J) (a : H) :
    toBialgHom (quotientMap I J f h) (Ideal.Quotient.mk I.toIdeal a) =
      Ideal.Quotient.mk J.toIdeal (toBialgHom f a) :=
  CommHopfAlgCat.quotientMap_mk I J f.hom h a

/-- The finite-type induced quotient morphism commutes with the quotient morphisms. -/
@[reassoc (attr := simp)]
lemma mkQuotient_comp_quotientMap (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K)
    (h : I.map (toBialgHom f) ≤ J) :
    mkQuotient H I ≫ quotientMap I J f h = f ≫ mkQuotient K J := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.mkQuotient_comp_quotientMap I J f.hom h

/-- Along the identity morphism, the finite-type induced quotient morphism is the
quotient-to-quotient morphism of the inclusion `I ≤ J`. -/
@[simp]
lemma quotientMap_id (I J : HopfIdeal R H) (h : I.map (toBialgHom (𝟙 H)) ≤ J) :
    quotientMap I J (𝟙 H) h = quotientMapOfLe H (by rwa [← HopfIdeal.map_id I]) := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.quotientMap_id I J h

/-- Finite-type induced quotient morphisms compose along composites of morphisms. -/
@[simp]
lemma quotientMap_comp {L : FiniteTypeCommHopfAlgCat.{u, v} R} (I : HopfIdeal R H)
    (J : HopfIdeal R K) (M : HopfIdeal R L) (f : H ⟶ K) (g : K ⟶ L)
    (hf : I.map (toBialgHom f) ≤ J) (hg : J.map (toBialgHom g) ≤ M) :
    quotientMap I J f hf ≫ quotientMap J M g hg =
      quotientMap I M (f ≫ g) (by
        rw [toBialgHom_comp, ← HopfIdeal.map_map]
        exact (HopfIdeal.map_mono (toBialgHom g) hf).trans hg) := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, v} R)
    (_root_.CommHopfAlgCat.{v} R)).map_injective
  exact CommHopfAlgCat.quotientMap_comp I J M f.hom g.hom hf hg

end TauCeti.FiniteTypeCommHopfAlgCat

end FiniteTypeCommHopfAlgebras
