/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Product
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Product.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.IteratedTensorProduct

/-!
# Root groups of a product of split reductive groups

Let `G k`, for `k` in a finite type, be affine groups over a ring `R`, each with a split maximal
torus `T k`, a root datum `P k` on its character lattice and a system of root groups
(`SplitMaximalTorus.RootGroups`). The root groups of the factors, embedded in the product
`∏ k, G k`, are a system of root groups for the product torus and the orthogonal sum of the `P k`.

The roots of the product are pairs of an index `k` and a root of `P k`. The torus acts on the root
group of `⟨k, i⟩` through the root `i` of the factor `k`. Two opposite root groups lie in one
factor, where they satisfy the relation of `SL₂`. The Lie algebra of the product is the sum of those
of the factors.

The character lattice of a split maximal torus of rank `n` is by definition the standard lattice, so
the orthogonal sum of the `P k` has to be transported to this lattice. The construction takes any
root datum `Q` on it, with an isomorphism `e` from the orthogonal sum.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.pi`: the root groups of the product.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.pi_rootHom` and
  `TauCeti.SplitMaximalTorus.RootGroups.pi_rootPoints`: the root group of a root of a factor is the
  root group of this factor, followed by its embedding.
* `TauCeti.SplitMaximalTorus.RootGroups.pi_rootVector`: the root vector of a root of a factor is the
  root vector of this factor, embedded in the product.
* `TauCeti.SplitMaximalTorus.RootGroups.coe_pi_rootSpaceEquiv_apply`: the root space of a root of a
  factor is trivialized through the embedding of this factor.
* `TauCeti.SplitMaximalTorus.RootGroups.iteratedTensorProductPointsMulEquiv_pi_rootPoints`: the
  components of its points.
* `TauCeti.SplitMaximalTorus.RootGroups.iteratedTensorProductPointsMulEquiv_pi_weylElement`: the
  components of the Weyl elements of the product.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13 (split
  reductive groups).
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 (orthogonal sums).
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv

universe u v

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {H : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}
  {T : ∀ k, SplitMaximalTorus R (H k) (r k)} {ι Y : κ → Type*} [∀ k, AddCommGroup (Y k)]
  {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (D : ∀ k, (T k).RootGroups (P k)) (e : (RootPairing.pi P).Equiv Q)

omit [Fintype κ] [DecidableEq κ] in
/-- On points, a root group of the product is the root group of the factor, followed by the
embedding of the factor. -/
private theorem mapDomain_projectFactor_comp_rootHom [Finite κ] {A : Type v} [CommRing A]
    [Algebra R A] (k : κ) (i : ι k) (a : WithConv (SymmetricAlgebra R R →ₐ[R] A)) :
    (CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (D k).rootHom i).hom.mapDomain a =
      (CommHopfAlgCat.projectFactor.{u, u} R H k).hom.mapDomain
        (((D k).rootHom i).hom.mapDomain a) :=
  DFunLike.congr_fun (BialgHom.mapDomain_comp _ _) a

/-- The product torus acts on a root group of a factor through the root, on points. -/
private theorem mapDomain_mul_mapDomain_projectFactor_comp_rootHom {A : Type v} [CommRing A]
    [Algebra R A] (k : κ) (i : ι k)
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) →ₐ[R] A)) (a : A) :
    (SplitMaximalTorus.pi T e.weightEquiv.toAddEquiv).coordinateMap.hom.mapDomain t *
        (CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (D k).rootHom i).hom.mapDomain
          (gaPointsMulEquiv.symm (.ofAdd a)) =
      (CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (D k).rootHom i).hom.mapDomain
          (gaPointsMulEquiv.symm (.ofAdd
            (t.ofConv (MonoidAlgebra.single (.ofAdd (Q.root (e.indexEquiv ⟨k, i⟩))) 1) * a))) *
        (SplitMaximalTorus.pi T e.weightEquiv.toAddEquiv).coordinateMap.hom.mapDomain t := by
  refine (CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, v, u} R
    (CommAlgCat.of R A) H).injective (funext fun j ↦ ?_)
  rw [mapDomain_projectFactor_comp_rootHom, mapDomain_projectFactor_comp_rootHom, map_mul, map_mul,
    Pi.mul_apply, Pi.mul_apply,
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_mapDomain_projectFactor,
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_mapDomain_projectFactor,
    iteratedTensorProductPointsMulEquiv_mapDomain_pi_coordinateMap]
  obtain rfl | h := eq_or_ne j k
  · have he : e.weightEquiv.toAddEquiv (Pi.single j ((P j).root i)) =
        Q.root (e.indexEquiv ⟨j, i⟩) := by
      rw [LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, e.weightEquiv_single_root]
    have hroot : (SplitTorus.piInclusion e.weightEquiv.toAddEquiv j).hom.hom
        (.ofAdd ((P j).root i)) = .ofAdd (Q.root (e.indexEquiv ⟨j, i⟩)) :=
      (SplitTorus.piInclusion_ofAdd _ j _).trans (congrArg Multiplicative.ofAdd he)
    have h := (((D j).hasConjugationWeight i).mapDomainBialgHom_comp
      (SplitTorus.piInclusion e.weightEquiv.toAddEquiv j).hom.hom).mapDomain_mul_mapDomain t a
    rw [hroot, BialgHom.mapDomain_comp, MonoidHom.comp_apply] at h
    rwa [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, DiagonalizableGroup.pointsMap]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, one_mul, mul_one]

/-- The product torus acts on a root group of a factor through the root. -/
private theorem hasConjugationWeight_projectFactor_comp_rootHom (k : κ) (i : ι k) :
    (CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (D k).rootHom i).hom.HasConjugationWeight
      (SplitMaximalTorus.pi T e.weightEquiv.toAddEquiv).coordinateMap.hom
      (.ofAdd (Q.root (e.indexEquiv ⟨k, i⟩))) := by
  refine BialgHom.hasConjugationWeight_iff_forall.2 fun A _ _ t a ↦ ?_
  -- The criterion takes commutative semirings `A` over `R`, and the points lemma takes rings.
  let : CommRing A := (algebraMap R A).commSemiringToCommRing
  exact mapDomain_mul_mapDomain_projectFactor_comp_rootHom D e k i t a

/-- The Lie algebra of the product is the sum of those of the torus and the root groups. -/
private theorem range_sup_iSup_range_projectFactor_comp_rootHom_eq_top :
    LinearMap.range (Derivation.dualCotangentMap
        (SplitMaximalTorus.pi T e.weightEquiv.toAddEquiv).coordinateMap.hom) ⊔
      ⨆ i : Σ k, ι k, LinearMap.range (Derivation.dualCotangentMap
        (CommHopfAlgCat.projectFactor.{u, u} R H i.1 ≫ (D i.1).rootHom i.2).hom) = ⊤ := by
  refine top_le_iff.1 <|
    (CommHopfAlgCat.iSup_range_dualCotangentMap_projectFactor.{u, u} R H).ge.trans
      (iSup_le fun k ↦ ?_)
  rw [LinearMap.range_eq_map, ← (D k).range_sup_iSup_range_eq_top, Submodule.map_sup,
    Submodule.map_iSup]
  refine sup_le_sup ?_ (iSup_le fun i ↦ ?_)
  · -- The embedding of the factor maps `T k` to the product torus.
    rw [← LinearMap.range_comp, ← Derivation.dualCotangentMap_comp, ← CommHopfAlgCat.hom_comp,
      projectFactor_coordinateMap T e.weightEquiv.toAddEquiv k, CommHopfAlgCat.hom_comp,
      Derivation.dualCotangentMap_comp]
    exact LinearMap.range_comp_le_range _ _
  · rw [← LinearMap.range_comp, ← Derivation.dualCotangentMap_comp, ← CommHopfAlgCat.hom_comp]
    exact le_iSup (fun i : Σ k, ι k ↦ LinearMap.range (Derivation.dualCotangentMap
      (CommHopfAlgCat.projectFactor.{u, u} R H i.1 ≫ (D i.1).rootHom i.2).hom)) ⟨k, i⟩

/-- **The root groups of a product of split reductive groups.** For `k` in a finite type, let
`D k` be a system of root groups of the affine group `G k` for the split maximal torus `T k` and
the root datum `P k`. Let `e` be an isomorphism of the orthogonal sum of the `P k` with a root datum
`Q` on the standard lattice. The root groups of the factors, embedded in `∏ k, G k`, are a system of
root groups for the product torus and `Q`: the root group of `e.indexEquiv ⟨k, i⟩` is the root group
of `i` in the factor `k`. -/
noncomputable def pi : (SplitMaximalTorus.pi T e.weightEquiv.toAddEquiv).RootGroups Q where
  rootHom i := CommHopfAlgCat.projectFactor.{u, u} R H (e.indexEquiv.symm i).1 ≫
    (D (e.indexEquiv.symm i).1).rootHom (e.indexEquiv.symm i).2
  rootHom_surjective i := by
    rw [CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact ((D _).rootHom_surjective _).comp <| CommHopfAlgCat.Hom.surjective_of_comp_eq_id
      (CommHopfAlgCat.includeFactor_projectFactor_self.{u, u} R H _)
  hasConjugationWeight i := by
    obtain ⟨⟨k, i⟩, rfl⟩ := e.indexEquiv.surjective i
    rw [Equiv.symm_apply_apply]
    exact hasConjugationWeight_projectFactor_comp_rootHom D e k i
  range_sup_iSup_range_eq_top := by
    rw [e.indexEquiv.symm.iSup_comp (g := fun i : Σ k, ι k ↦ LinearMap.range
      (Derivation.dualCotangentMap
        (CommHopfAlgCat.projectFactor.{u, u} R H i.1 ≫ (D i.1).rootHom i.2).hom))]
    exact range_sup_iSup_range_projectFactor_comp_rootHom_eq_top D e
  mapDomain_mul_opposite i A _ _ a b c hc := by
    obtain ⟨⟨k, i⟩, rfl⟩ := e.indexEquiv.surjective i
    have hi : Q.reflectionPerm (e.indexEquiv ⟨k, i⟩) (e.indexEquiv ⟨k, i⟩) =
        e.indexEquiv ⟨k, (P k).reflectionPerm i i⟩ := by
      rw [← RootPairing.Hom.indexEquiv_reflectionPerm, RootPairing.reflectionPerm_pi_mk_mk]
    rw [hi, Equiv.symm_apply_apply, Equiv.symm_apply_apply, corootPoints_pi]
    dsimp only
    rw [mapDomain_projectFactor_comp_rootHom, mapDomain_projectFactor_comp_rootHom,
      mapDomain_projectFactor_comp_rootHom, mapDomain_projectFactor_comp_rootHom,
      ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ ((D k).mapDomain_mul_opposite i A a b c hc)

/-- The root group of a root of the factor `k` is the root group of that factor, embedded in the
product. -/
@[simp]
theorem pi_rootHom (k : κ) (i : ι k) :
    (pi D e).rootHom (e.indexEquiv ⟨k, i⟩) =
      CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (D k).rootHom i := by
  have h : ∀ s : Σ k, ι k, s = ⟨k, i⟩ →
      CommHopfAlgCat.projectFactor.{u, u} R H s.1 ≫ (D s.1).rootHom s.2 =
        CommHopfAlgCat.projectFactor.{u, u} R H k ≫ (D k).rootHom i := by
    rintro _ rfl
    rfl
  exact h _ (e.indexEquiv.symm_apply_apply _)

/-- The root vector of a root of the factor `k` is the root vector of that factor, embedded in the
product. -/
@[simp]
theorem pi_rootVector (k : κ) (i : ι k) :
    (pi D e).rootVector (e.indexEquiv ⟨k, i⟩) =
      derivationComp (CommHopfAlgCat.projectFactor.{u, u} R H k).hom ((D k).rootVector i) := by
  rw [rootVector_def, rootVector_def, pi_rootHom, CommHopfAlgCat.hom_comp, derivationComp_comp,
    LinearMap.comp_apply]

/-- The root space of a root of the factor `k` is trivialized in the product as in this factor. -/
-- Not a simp lemma: `simp` writes this vector as a multiple of the root vector, which
-- `pi_rootVector` computes.
theorem coe_pi_rootSpaceEquiv_apply [∀ k, Module.Projective R (Bialgebra.CotangentSpace R (H k))]
    (k : κ) (i : ι k) (c : R) :
    ((pi D e).rootSpaceEquiv (e.indexEquiv ⟨k, i⟩) c :
        Module.Dual R (Bialgebra.CotangentSpace R
          (CommHopfAlgCat.iteratedTensorProduct.{u, u} R H))) =
      Derivation.dualCotangentMap (CommHopfAlgCat.projectFactor.{u, u} R H k).hom
        ((D k).rootSpaceEquiv i c) := by
  rw [coe_rootSpaceEquiv_apply_eq_dualCotangentMap, coe_rootSpaceEquiv_apply_eq_dualCotangentMap,
    pi_rootHom, CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp, LinearMap.comp_apply]

/-- On points, the root group of a root of the factor `k` is the root group of that factor, embedded
in the product. -/
theorem pi_rootPoints {A : Type v} [CommRing A] [Algebra R A] (k : κ) (i : ι k)
    (a : Multiplicative A) :
    (pi D e).rootPoints (e.indexEquiv ⟨k, i⟩) a =
      (CommHopfAlgCat.projectFactor.{u, u} R H k).hom.mapDomain ((D k).rootPoints i a) := by
  rw [← ofAdd_toAdd a, rootPoints_ofAdd, rootPoints_ofAdd, pi_rootHom,
    mapDomain_projectFactor_comp_rootHom]

/-- The components of a point of a root group of the product: the root group of a root of the factor
`k` lies in this factor. The rule fires before the evaluation of the tuple at an index. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_pi_rootPoints {A : Type v} [CommRing A] [Algebra R A]
    (k : κ) (i : ι k) (a : Multiplicative A) :
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, v, u} R (CommAlgCat.of R A) H
        ((pi D e).rootPoints (e.indexEquiv ⟨k, i⟩) a) =
      Pi.mulSingle k ((D k).rootPoints i a) := by
  rw [pi_rootPoints]
  exact CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_mapDomain_projectFactor.{u, v, u}
    R H _ k _

/-- The components of a Weyl element of the product: the Weyl element of a root of the factor `k`
lies in this factor. The rule fires before the evaluation of the tuple at an index. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_pi_weylElement {A : Type v} [CommRing A] [Algebra R A]
    (k : κ) (i : ι k) (u : Aˣ) :
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, v, u} R (CommAlgCat.of R A) H
        ((pi D e).weylElement (e.indexEquiv ⟨k, i⟩) u) =
      Pi.mulSingle k ((D k).weylElement i u) := by
  have hi : Q.reflectionPerm (e.indexEquiv ⟨k, i⟩) (e.indexEquiv ⟨k, i⟩) =
      e.indexEquiv ⟨k, (P k).reflectionPerm i i⟩ := by
    rw [← RootPairing.Hom.indexEquiv_reflectionPerm, RootPairing.reflectionPerm_pi_mk_mk]
  simp only [weylElement_def, hi, map_mul, Pi.mulSingle_mul]
  rw [iteratedTensorProductPointsMulEquiv_pi_rootPoints,
    iteratedTensorProductPointsMulEquiv_pi_rootPoints]

end TauCeti.SplitMaximalTorus.RootGroups
