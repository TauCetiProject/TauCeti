/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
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

* `TauCeti.SplitTorus.piInclusion` and `TauCeti.SplitTorus.piProjection`: the character maps of the
  projection of a product of split tori to a factor, and of the embedding of a factor.
* `TauCeti.SplitTorus.piLatticeEquiv`: a product of standard lattices is a standard lattice.
* `TauCeti.SplitMaximalTorus.pi`: the product of split maximal tori.

## Main results

* `TauCeti.SplitMaximalTorus.eq_pi_iff`: the product torus is determined by its projections.
* `TauCeti.SplitMaximalTorus.definingIdeal_pi`: the ideal of the product torus.
* `TauCeti.SplitMaximalTorus.reindex_pi`: change of the presentation of the character lattice.
* `TauCeti.SplitMaximalTorus.iteratedTensorProductPointsMulEquiv_pointsHom_cocharacter_pi` and
  `TauCeti.SplitMaximalTorus.corootPoints_pi`: the cocharacters and coroots of the product torus for
  the orthogonal sum of root data.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1.
-/

public section

open CategoryTheory WithConv

universe u v w

namespace TauCeti

namespace SplitTorus

variable {κ : Type*} [DecidableEq κ] {r : κ → ℕ} {n : ℕ}
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- Let `φ` present the standard lattice of rank `n` as the product of the standard lattices of
ranks `r k`. This is the inclusion of the factor `k`, on character groups: the character group map
of the projection of a product of split tori to its factor `k`. -/
noncomputable def piInclusion (k : κ) :
    characterGroup (ULift.{u} (Fin (r k))) ⟶ characterGroup (ULift.{u} (Fin n)) :=
  FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
    (φ.toAddMonoidHom.comp (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k)))

/-- The inclusion of the factor `k` extends a character by `0` to the other factors. -/
@[simp]
theorem piInclusion_ofAdd (k : κ) (χ : ULift.{u} (Fin (r k)) →₀ ℤ) :
    (piInclusion φ k).hom.hom (.ofAdd χ) = .ofAdd (φ (Pi.single k χ)) :=
  (rfl)

omit [DecidableEq κ] in
/-- The projection to the factor `k`, on character groups: the character group map of the embedding
of the factor `k` in a product of split tori. -/
noncomputable def piProjection (k : κ) :
    characterGroup (ULift.{u} (Fin n)) ⟶ characterGroup (ULift.{u} (Fin (r k))) :=
  FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
    ((Pi.evalAddMonoidHom (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k).comp φ.symm.toAddMonoidHom))

omit [DecidableEq κ] in
/-- The projection to the factor `k` takes the component at `k` of a character. -/
@[simp]
theorem piProjection_ofAdd (k : κ) (χ : ULift.{u} (Fin n) →₀ ℤ) :
    (piProjection φ k).hom.hom (.ofAdd χ) = .ofAdd (φ.symm χ k) :=
  (rfl)

/-- The standard lattice of rank `n` as the product of the standard lattices of ranks `r k`, for a
bijection `e` of the coordinates. -/
noncomputable def piLatticeEquiv {κ : Type*} [Fintype κ] {r : κ → ℕ} {n : ℕ}
    (e : (Σ k, Fin (r k)) ≃ Fin n) :
    (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin n) →₀ ℤ) :=
  (Finsupp.sigmaFinsuppLEquivPiFinsupp ℤ).symm ≪≫ₗ
    Finsupp.domLCongr ((Equiv.sigmaCongrRight fun _ ↦ Equiv.ulift).trans (e.trans Equiv.ulift.symm))

/-- The coordinate at `e ⟨k, i⟩` of a tuple of lattice elements is the coordinate at `i` of its
component at `k`. -/
@[simp]
theorem piLatticeEquiv_apply {κ : Type*} [Fintype κ] {r : κ → ℕ} {n : ℕ}
    (e : (Σ k, Fin (r k)) ≃ Fin n) (χ : ∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) (k : κ)
    (i : Fin (r k)) : piLatticeEquiv e χ ⟨e ⟨k, i⟩⟩ = χ k ⟨i⟩ := by
  simp only [piLatticeEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.ulift_apply, Equiv.symm_apply_apply, Finsupp.sigmaFinsuppLEquivPiFinsupp_symm_apply]
  -- What is left is that `Equiv.sigmaCongrRight` acts on the second component.
  rfl

end SplitTorus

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
  rw [piCoordinateMap, CommHopfAlgCat.includeFactor_iteratedTensorProductMap_assoc]
  exact congrArg _
    (DiagonalizableGroup.includeFactor_piCoordinateRingIso_hom R (characterEquiv φ) k)

private theorem projectFactor_comp_coordinateMap (k : κ) :
    CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (T k).coordinateMap =
      piCoordinateMap T φ ≫
        (DiagonalizableGroup.coordinateMap R (SplitTorus.piProjection φ k)).hom := by
  rw [piCoordinateMap, Category.assoc]
  refine (CommHopfAlgCat.iteratedTensorProductMap_projectFactor.{u, u} R
    (fun k ↦ (T k).coordinateMap) k).symm.trans ?_
  exact congrArg _
    (DiagonalizableGroup.piCoordinateRingIso_hom_coordinateMap R (characterEquiv φ) k).symm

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
  exact (CommHopfAlgCat.ker_iteratedTensorProductMap.{u, u} R (fun k ↦ (T k).coordinateMap)
    fun k ↦ (T k).surjective) ▸ Iff.rfl

/-- The restriction of the ideal of the product torus to a factor is contained in the ideal of the
torus of that factor. -/
private theorem map_projectFactor_le (k : κ) :
    (HopfIdeal.kerOfSurjective (piCoordinateMap T φ).hom (piCoordinateMap_surjective T φ)).map
      (CommHopfAlgCat.projectFactor.{u, u} R H k).hom ≤ (T k).definingIdeal :=
  HopfIdeal.map_le_iff.2 fun x hx ↦ by
    rw [HopfIdeal.mem_kerOfSurjective] at hx
    rw [mem_definingIdeal]
    refine (congr($(projectFactor_comp_coordinateMap T φ k).hom x)).trans ?_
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
    rwa [← CommHopfAlgCat.comp_apply, ← hid] at this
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
      SplitTorus.characterCoordinateRingIso_hom]
    -- The inclusion of a factor for `φ.trans ψ` is the inclusion for `φ` followed by `ψ`.
    exact congrArg (fun f ↦ (T k).coordinateMap ≫ f.hom)
      ((DiagonalizableGroup.coordinateRingFunctor R).map_comp (SplitTorus.piInclusion φ k) _).symm

section Points

variable {A : Type v} [CommRing A] [Algebra R A]

/-- **Points of the product torus.** The component at `k` of a point of the product torus is the
point of `T k` whose character is the restriction to the factor `k`. -/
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
  exact congrArg t.ofConv (congr($(includeFactor_pi_coordinateMap T φ k).hom x))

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
cocharacter of the component of `y` at `k`. -/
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
  -- The inclusion of the factor `k` sends `χ` to `e.weightEquiv (Pi.single k χ)`.
  exact congrArg Multiplicative.ofAdd
    ((RootPairing.Equiv.toLinearMap_weightEquiv e (Pi.single k χ.toAdd) y).trans
      (RootPairing.toLinearMap_pi_single_left P k χ.toAdd _))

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

end Cocharacter

end SplitMaximalTorus

end TauCeti
