/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Product
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
public import TauCeti.LinearAlgebra.RootSystem.Pi
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Map
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Homomorphism

/-!
# Products of split maximal tori

Let `G k`, for `k` in a finite type, be affine groups of finite type over a ring `R`, with split
maximal tori `T k` of ranks `r k`. The product of the tori is a split maximal torus of `∏ k, G k`.

The coordinates of a split maximal torus of rank `n` are indexed by `Fin n`, so its character
lattice is the standard lattice. The product of the character lattices of the `T k` is presented
as this lattice by an isomorphism `φ`, which is an argument of the construction.
`SplitTorus.piLatticeEquiv` gives such an isomorphism for a bijection of the coordinates.

Maximality on a geometric fibre follows from `HopfIdeal.isMaximalTorus_of_comap_le_of_le_iSup_map`
for the projections to the factors: the image in `G k` of a torus containing the product torus is a
torus containing `T k`, so it is `T k`.

## Main definitions

* `TauCeti.SplitMaximalTorus.pi`: the product of split maximal tori.

## Main results

* `TauCeti.SplitMaximalTorus.eq_pi_iff`: the product torus is determined by its projections.
* `TauCeti.SplitMaximalTorus.definingIdeal_pi`: the ideal of the product torus.
* `TauCeti.SplitMaximalTorus.reindex_pi`: change of the presentation of the character lattice.
* `TauCeti.SplitMaximalTorus.iteratedTensorProductPointsMulEquiv_pointsHom_cocharacter_pi` and
  `TauCeti.SplitMaximalTorus.corootPoints_pi`: the cocharacters and coroots of the product torus for
  the orthogonal sum of root data.
* `TauCeti.SplitMaximalTorus.corootVector_pi`: the coroot vectors of the product torus.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1.
-/

public section

open CategoryTheory WithConv

universe u v w

namespace TauCeti

namespace SplitMaximalTorus

variable {R : Type u} [CommRing R] {κ : Type*} [Finite κ] [DecidableEq κ]
  {H : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}
  (T : ∀ k, SplitMaximalTorus R (H k) (r k))
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- The product of the character groups of the factors is the character group of the product. -/
private noncomputable def characterEquiv :
    (∀ k, SplitTorus.characterGroup (ULift.{u} (Fin (r k)))) ≃*
      SplitTorus.characterGroup (ULift.{u} (Fin n)) :=
  (MulEquiv.piMultiplicative fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ).symm.trans
    (AddEquiv.toMultiplicative φ : Multiplicative (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃*
      Multiplicative (ULift.{u} (Fin n) →₀ ℤ))

omit [Finite κ] [DecidableEq κ] in
private theorem characterEquiv_apply (x : ∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) :
    characterEquiv φ (fun k ↦ .ofAdd (x k)) = .ofAdd (φ x) :=
  (rfl)

omit [Finite κ] [DecidableEq κ] in
private theorem characterEquiv_symm_ofAdd_apply (χ : ULift.{u} (Fin n) →₀ ℤ) (k : κ) :
    (characterEquiv φ).symm (.ofAdd χ) k = .ofAdd (φ.symm χ k) :=
  (rfl)

omit [Finite κ] in
/-- The character map `SplitTorus.piInclusion` in terms of `characterEquiv`. -/
private theorem piInclusion_eq_ofHom (k : κ) :
    SplitTorus.piInclusion φ k = FGCommGrpCat.ofHom
      ((characterEquiv φ : _ →* SplitTorus.characterGroup (ULift.{u} (Fin n))).comp
        (MonoidHom.mulSingle (fun k ↦ SplitTorus.characterGroup (ULift.{u} (Fin (r k)))) k)) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  have h : Pi.mulSingle (M := fun k ↦ Multiplicative (ULift.{u} (Fin (r k)) →₀ ℤ)) k (.ofAdd χ) =
      fun j ↦ .ofAdd (Pi.single (M := fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k χ j) :=
    funext (Pi.mulSingle_multiplicativeOfAdd_eq (M := fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k χ)
  rw [FGCommGrpCat.hom_hom_ofHom, MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
  exact (SplitTorus.piInclusion_ofAdd φ k χ).trans
    ((congrArg (characterEquiv φ) h).trans (characterEquiv_apply φ _)).symm

omit [Finite κ] [DecidableEq κ] in
/-- The character map `SplitTorus.piProjection` in terms of `characterEquiv`. -/
private theorem piProjection_eq_ofHom (k : κ) :
    SplitTorus.piProjection φ k = FGCommGrpCat.ofHom
      ((Pi.evalMonoidHom (fun k ↦ SplitTorus.characterGroup (ULift.{u} (Fin (r k)))) k).comp
        ((characterEquiv φ).symm : SplitTorus.characterGroup (ULift.{u} (Fin n)) →* _)) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  rw [FGCommGrpCat.hom_hom_ofHom, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  exact (SplitTorus.piProjection_ofAdd φ k χ).trans (characterEquiv_symm_ofAdd_apply φ χ k).symm

/-- The coordinate map of the product torus: the product of those of the factors, followed by the
presentation of the product of the split tori. -/
private noncomputable def piCoordinateMap : CommHopfAlgCat.iteratedTensorProduct.{u, u} R H ⟶
    (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin n)))).obj :=
  CommHopfAlgCat.iteratedTensorProductMap.{u, u} R (fun k ↦ (T k).coordinateMap) ≫
    (DiagonalizableGroup.piCoordinateRingIso R (characterEquiv φ)).hom

private theorem includeFactor_comp_piCoordinateMap (k : κ) :
    CommHopfAlgCat.includeFactor.{u, u} R H k ≫ piCoordinateMap T φ =
      (T k).coordinateMap ≫
        (DiagonalizableGroup.coordinateMap R (SplitTorus.piInclusion φ k)).hom := by
  rw [piCoordinateMap, CommHopfAlgCat.includeFactor_iteratedTensorProductMap_assoc,
    DiagonalizableGroup.includeFactor_piCoordinateRingIso_hom, piInclusion_eq_ofHom]

private theorem projectFactor_comp_coordinateMap (k : κ) :
    CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (T k).coordinateMap =
      piCoordinateMap T φ ≫
        (DiagonalizableGroup.coordinateMap R (SplitTorus.piProjection φ k)).hom := by
  rw [piCoordinateMap, Category.assoc, piProjection_eq_ofHom,
    DiagonalizableGroup.piCoordinateRingIso_hom_coordinateMap,
    CommHopfAlgCat.iteratedTensorProductMap_projectFactor]

private theorem piCoordinateMap_surjective : Function.Surjective (piCoordinateMap T φ).hom :=
  CommHopfAlgCat.comp_iso_hom_surjective
    (CommHopfAlgCat.iteratedTensorProductMap_surjective R _ fun k ↦ (T k).surjective) _

private theorem kerOfSurjective_piCoordinateMap :
    HopfIdeal.kerOfSurjective (piCoordinateMap T φ).hom (piCoordinateMap_surjective T φ) =
      ⨆ k, (T k).definingIdeal.map (CommHopfAlgCat.includeFactor.{u, u} R H k).hom := by
  have hs := CommHopfAlgCat.iteratedTensorProductMap_surjective.{u, u} R
    (fun k ↦ (T k).coordinateMap) fun k ↦ (T k).surjective
  refine (CommHopfAlgCat.kerOfSurjective_comp_iso_hom hs _
    (piCoordinateMap_surjective T φ)).trans ?_
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal, HopfIdeal.iSup_toIdeal,
    HopfIdeal.kerOfSurjective_toIdeal]
  simp only [HopfIdeal.map_toIdeal, definingIdeal_eq_kerOfSurjective,
    HopfIdeal.kerOfSurjective_toIdeal]
  exact Ideal.ext_iff.1 (CommHopfAlgCat.ker_iteratedTensorProductMap.{u, u} R
    (fun k ↦ (T k).coordinateMap) fun k ↦ (T k).surjective) x

/-- The restriction of the ideal of the product torus to a factor is contained in the ideal of the
torus of that factor. -/
private theorem map_projectFactor_le (k : κ) :
    (HopfIdeal.kerOfSurjective (piCoordinateMap T φ).hom (piCoordinateMap_surjective T φ)).map
      (CommHopfAlgCat.projectFactor.{u, u} R H k).hom ≤ (T k).definingIdeal :=
  HopfIdeal.map_le_iff.2 fun x hx ↦ by
    rw [HopfIdeal.mem_kerOfSurjective] at hx
    rw [mem_definingIdeal]
    have h := congr($(projectFactor_comp_coordinateMap T φ k).hom x)
    rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
      BialgHom.comp_apply] at h
    refine h.trans ?_
    exact (congrArg (DiagonalizableGroup.coordinateMap R (SplitTorus.piProjection φ k)).hom.hom
      hx).trans (map_zero _)

private theorem isMaximalTorus_piCoordinateMap (F : Type u) [Field F] [Algebra R F]
    [IsAlgClosed F] :
    HopfIdeal.IsMaximalTorus F
      (CommHopfAlgCat.baseChange (K := F) (CommHopfAlgCat.iteratedTensorProduct.{u, u} R H))
      (CommHopfAlgCat.baseChangeHopfIdeal (K := F)
        (HopfIdeal.kerOfSurjective (piCoordinateMap T φ).hom
          (piCoordinateMap_surjective T φ))) := by
  set I := HopfIdeal.kerOfSurjective (piCoordinateMap T φ).hom (piCoordinateMap_surjective T φ)
    with hI
  refine HopfIdeal.isMaximalTorus_of_comap_le_of_le_iSup_map
    (fun k ↦ CommHopfAlgCat.baseChangeMap (K := F) (CommHopfAlgCat.includeFactor.{u, u} R H k))
    (fun k ↦ (T k).isMaximalTorus_geometricFiber F) ?_ (fun k x hx ↦ ?_) ?_
  · have hsplit : splitTorusCommHopfAlgProperty R (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of R (CommHopfAlgCat.iteratedTensorProduct.{u, u} R H)) I) :=
      (splitTorusCommHopfAlgProperty_iff _ _).2 ⟨n, ⟨(ObjectProperty.isoMk _
        (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso (piCoordinateMap T φ)
          (piCoordinateMap_surjective T φ))).symm⟩⟩
    exact splitTorusCommHopfAlgProperty.torus _ _ <|
      (splitTorusCommHopfAlgProperty F).prop_of_iso
        (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := F) I).symm)
        (hsplit.baseChange F)
  · have hle := CommHopfAlgCat.baseChangeHopfIdeal_mono (K := F) (map_projectFactor_le T φ k)
    rw [CommHopfAlgCat.baseChangeHopfIdeal_map] at hle
    have hid := CommHopfAlgCat.baseChangeMap_comp (K := F)
      (CommHopfAlgCat.includeFactor.{u, u} R H k) (CommHopfAlgCat.projectFactor.{u, u} R H k)
    rw [CommHopfAlgCat.includeFactor_projectFactor_self, CommHopfAlgCat.baseChangeMap_id] at hid
    have := HopfIdeal.map_le_iff.1 hle (HopfIdeal.mem_comap.1 hx)
    rwa [← CommHopfAlgCat.comp_apply, ← hid, CommHopfAlgCat.id_apply] at this
  · rw [← HopfIdeal.toIdeal_le_toIdeal, HopfIdeal.iSup_toIdeal,
      CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, hI, kerOfSurjective_piCoordinateMap,
      HopfIdeal.iSup_toIdeal, Ideal.map_iSup]
    refine iSup_mono fun k ↦ ?_
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_map]

/-- **The product of split maximal tori.** Let `T k` be a split maximal torus of rank `r k` of the
affine group `G k`, for `k` in a finite type. The product of the tori is a split maximal torus of
`∏ k, G k`. Its character lattice is the product of those of the `T k`, and the isomorphism `φ`
presents this product as the standard lattice of rank `n`. -/
noncomputable def pi : SplitMaximalTorus R (CommHopfAlgCat.iteratedTensorProduct.{u, u} R H) n where
  coordinateMap := piCoordinateMap T φ
  surjective := piCoordinateMap_surjective T φ
  maximal := isMaximalTorus_piCoordinateMap T φ

/-- The projection of the product torus to the factor `k` is the projection of split tori given by
the inclusion of the character lattice of `T k`. -/
@[reassoc (attr := simp)]
theorem includeFactor_pi_coordinateMap (k : κ) :
    CommHopfAlgCat.includeFactor.{u, u} R H k ≫ (pi T φ).coordinateMap =
      (T k).coordinateMap ≫
        (DiagonalizableGroup.coordinateMap R (SplitTorus.piInclusion φ k)).hom :=
  includeFactor_comp_piCoordinateMap T φ k

/-- The embedding of the factor `k` maps `T k` to the product torus, through the embedding of split
tori given by the projection to the character lattice of `T k`. -/
@[reassoc]
theorem projectFactor_coordinateMap (k : κ) :
    CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (T k).coordinateMap =
      (pi T φ).coordinateMap ≫
        (DiagonalizableGroup.coordinateMap R (SplitTorus.piProjection φ k)).hom :=
  projectFactor_comp_coordinateMap T φ k

/-- The ideal of the product torus is generated by the ideals of the factors. -/
theorem definingIdeal_pi :
    (pi T φ).definingIdeal =
      ⨆ k, (T k).definingIdeal.map (CommHopfAlgCat.includeFactor.{u, u} R H k).hom :=
  (definingIdeal_eq_kerOfSurjective _).trans (kerOfSurjective_piCoordinateMap T φ)

/-- The product torus is the only split maximal torus whose projections to the factors are the
given tori with their coordinates. -/
theorem eq_pi_iff {S : SplitMaximalTorus R (CommHopfAlgCat.iteratedTensorProduct.{u, u} R H) n} :
    S = pi T φ ↔ ∀ k, CommHopfAlgCat.includeFactor.{u, u} R H k ≫ S.coordinateMap =
      (T k).coordinateMap ≫
        (DiagonalizableGroup.coordinateMap R (SplitTorus.piInclusion φ k)).hom :=
  ⟨fun h k ↦ h ▸ includeFactor_pi_coordinateMap T φ k, fun h ↦
    ext <| CommHopfAlgCat.iteratedTensorProduct_hom_ext.{u, u} R H fun k ↦
      (h k).trans (includeFactor_pi_coordinateMap T φ k).symm⟩

/-- A reparametrization of the product torus changes the presentation of the character lattice. -/
@[simp]
theorem reindex_pi (ψ : (ULift.{u} (Fin n) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)) :
    (pi T φ).reindex ψ = pi T (φ.trans ψ) :=
  (eq_pi_iff T _).2 fun k ↦ by
    rw [reindex_coordinateMap, includeFactor_pi_coordinateMap_assoc,
      SplitTorus.characterCoordinateRingIso_hom, SplitTorus.piInclusion_trans,
      ← DiagonalizableGroup.coordinateRingFunctor_map R (_ ≫ _), Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, DiagonalizableGroup.coordinateRingFunctor_map,
      DiagonalizableGroup.coordinateRingFunctor_map]
    -- What is left is that `coordinateRingFunctor R` is `coordinateRing R` on objects.
    rfl

section Points

variable {A : Type v} [CommRing A] [Algebra R A]

/-- **Points of the product torus.** The component at `k` of a point of the product torus is the
point of `T k` whose character is the restriction to the factor `k`. The rule fires before the
evaluation of the tuple at `k`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_mapDomain_pi_coordinateMap
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) →ₐ[R] A)) (k : κ) :
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, v, u} R (CommAlgCat.of R A) H
        ((pi T φ).coordinateMap.hom.mapDomain t) k =
      (T k).coordinateMap.hom.mapDomain
        (DiagonalizableGroup.pointsMap (SplitTorus.piInclusion φ k).hom.hom t) := by
  rw [CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply,
    ← CommHopfAlgCat.mapDomain_eq_pointsFunctor_map]
  refine WithConv.ext (AlgHom.ext fun x ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, DiagonalizableGroup.pointsMap, BialgHom.mapDomain_apply_apply]
  have h := congr($(includeFactor_pi_coordinateMap T φ k).hom x)
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    BialgHom.comp_apply] at h
  exact congrArg t.ofConv h

end Points

/-! ### Cocharacters and coroots -/

section Cocharacter

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {H : κ → CommHopfAlgCat.{u} R}
  [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ} (T : ∀ k, SplitMaximalTorus R (H k) (r k))
  {ι Y : κ → Type*} [∀ k, AddCommGroup (Y k)]
  {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (e : (RootPairing.pi P).Equiv Q) {A : Type v} [CommRing A] [Algebra R A]

/-- **Cocharacters of the product torus.** Let the root datum `Q` be isomorphic to the orthogonal
sum of the root data `P k`. The component at `k` of the cocharacter of a coweight `y` of `Q` is the
cocharacter of the component of `y` at `k`. The rule fires before the evaluation of the tuple at
`k`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_pointsHom_cocharacter_pi (y : Y') (c : Aˣ) (k : κ) :
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, v, u} R (CommAlgCat.of R A) H
        (Cocharacter.pointsHom A ((pi T e.weightEquiv.toAddEquiv).cocharacter Q y) c) k =
      Cocharacter.pointsHom A ((T k).cocharacter (P k) (e.coweightMap y k)) c := by
  rw [cocharacter_def, cocharacter_def, BialgHom.pointsHom_cocharacter,
    BialgHom.pointsHom_cocharacter,
    iteratedTensorProductPointsMulEquiv_mapDomain_pi_coordinateMap]
  refine congrArg _ ((DiagonalizableGroup.pointsMap_cocharPoints _ _ _).trans ?_)
  refine congrArg (fun ψ ↦ DiagonalizableGroup.cocharPoints ψ _) (MonoidHom.ext fun χ ↦ ?_)
  rw [MonoidHom.comp_apply, LinearMap.coweightCocharacter_apply,
    LinearMap.coweightCocharacter_apply]
  refine congrArg Multiplicative.ofAdd ?_
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective (α := _ →₀ ℤ) χ
  refine (congrArg (fun x : Multiplicative (_ →₀ ℤ) ↦ Q.toLinearMap x.toAdd y)
    (SplitTorus.piInclusion_ofAdd e.weightEquiv.toAddEquiv k χ)).trans ?_
  rw [toAdd_ofAdd, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]
  exact (RootPairing.Equiv.toLinearMap_weightEquiv e (Pi.single k χ) y).trans
    (RootPairing.toLinearMap_pi_single_left P k χ _)

/-- **Coroots of the product torus.** The coroot of a root of the factor `k` is the coroot of that
factor, followed by the embedding of the factor. -/
theorem corootPoints_pi (k : κ) (i : ι k) (c : Aˣ) :
    (pi T e.weightEquiv.toAddEquiv).corootPoints Q (e.indexEquiv ⟨k, i⟩) c =
      (CommHopfAlgCat.projectFactor.{u, u} R H k).hom.mapDomain
        ((T k).corootPoints (P k) i c) := by
  refine (CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, v, u} R
    (CommAlgCat.of R A) H).injective (funext fun j ↦ ?_)
  rw [corootPoints_def, iteratedTensorProductPointsMulEquiv_pointsHom_cocharacter_pi,
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_mapDomain_projectFactor,
    RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply, RootPairing.coroot_pi]
  obtain rfl | h := eq_or_ne j k
  · rw [Pi.single_eq_same, Pi.mulSingle_eq_same, corootPoints_def]
  · rw [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h, pointsHom_cocharacter_zero]

/-- **Coroot vectors of the product torus.** The coroot vector of a root of the factor `k` is the
coroot vector of that factor, embedded in the Lie algebra of the product. -/
theorem corootVector_pi (k : κ) (i : ι k) :
    (pi T e.weightEquiv.toAddEquiv).corootVector Q (e.indexEquiv ⟨k, i⟩) =
      derivationComp (CommHopfAlgCat.projectFactor.{u, u} R H k).hom
        ((T k).corootVector (P k) i) := by
  refine Derivation.dualNumberPoint_injective ?_
  rw [dualNumberPoint_corootVector, corootPoints_pi, ← dualNumberPoint_corootVector,
    Derivation.mapDomain_dualNumberPoint]

end Cocharacter

end SplitMaximalTorus

end TauCeti
