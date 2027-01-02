/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Action
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Product
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
public import TauCeti.LinearAlgebra.RootSystem.Pi.Automorphism
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.WeylProduct
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum

/-!
# Root models and pinned actions on finite products

Let `G k`, for `k` in a finite type, be affine groups over a ring `R` with connected spectrum,
with split maximal tori `T k` and subgroups `B k` which realize based root data `(P k, b k)` in
the sense of `TauCeti.SplitMaximalTorus.RootModel`. Then the products of the `T k` and of the
`B k` realize the orthogonal sum of the based root data. The characters, the roots and the simple
roots of the product are known from those of the factors. What has to be shown is that the Weyl
group of the product torus is that of the orthogonal sum. By
`TauCeti.SplitMaximalTorus.mem_weylGroup_pi_iff` it is the product of the Weyl groups of the
`T k`, and by `RootPairing.weylGroup_pi` the Weyl group of the orthogonal sum is the product of
those of the `P k`.

For pinned groups, the product of pinned isomorphisms is pinned over the sum of the equivalences of
root data. So if a monoid `Q` acts on every `(P k, b k)`, and these actions lift to the pinned
groups `G k`, then the action of `Q` on the product, factor by factor, lifts the action on the
orthogonal sum.

The character lattice of the product torus is presented by an isomorphism `φ` with the standard
lattice, as in `TauCeti.SplitMaximalTorus.pi`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.pi`: the root model of a product of tori.
* `TauCeti.SplitMaximalTorus.RootModel.pinningPi`: the same model for the product of pinnings.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pi`: the product of pinned actions.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.iteratedTensorProductPointsMulEquiv_torusPoints_pi`: the
  components of a point of the product torus.
* `TauCeti.SplitMaximalTorus.RootModel.pinningPi_simpleRootVector`: the simple root vectors of a
  product are those of the factors.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.piPointsEquivOfIso_torusPoints` and
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.mem_quotientPointsSubgroup_borel_iff_forall`: a
  pinned isomorphism with a product, on the points of the tori and of the Borel subgroups.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.pi`: products of pinned isomorphisms are pinned.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.piAction_hom_comp`: a pinned isomorphism with a
  product is equivariant, over a domain of characteristic zero.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Theorem 6.1.17.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Définition 1.1.
-/

public section

noncomputable section

open CategoryTheory CommHopfAlgCat
open TauCeti.CommHopfAlgCat (quotientPointsSubgroup)

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section ConnectedSpace

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι X Y : κ → Type*} [∀ k, AddCommGroup (X k)]
  [∀ k, AddCommGroup (Y k)] {P : ∀ k, RootDatum (ι k) (X k) (Y k)} {b : ∀ k, (P k).Base}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : κ → CommHopfAlgCat.{u} R}
  [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}

section Torus

variable [∀ k, Module.Projective R (Bialgebra.CotangentSpace R (H k))]
  {T : ∀ k, SplitMaximalTorus R (H k) (r k)} {B : ∀ k, HopfIdeal R (H k)}
  (M : ∀ k, (T k).RootModel (B k) (b k))
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- The character lattice of the product torus as the product of the weight lattices. -/
private def piCharacterEquiv : (∀ k, X k) ≃ₗ[ℤ] (ULift.{u} (Fin n) →₀ ℤ) :=
  (LinearEquiv.piCongrRight fun k ↦ (M k).characterEquiv).trans φ.toIntLinearEquiv

omit [Fintype κ] in
private theorem piCharacterEquiv_single (k : κ) (x : X k) :
    piCharacterEquiv M φ (Pi.single k x) = φ (Pi.single k ((M k).characterEquiv x)) := by
  rw [piCharacterEquiv, LinearEquiv.trans_apply, AddEquiv.coe_toIntLinearEquiv]
  exact congrArg φ (funext
    (Pi.apply_single (fun k ↦ (M k).characterEquiv) (fun _ ↦ map_zero _) k x))

/-- An automorphism `w` of the characters which acts on every factor as `u k` acts on the whole
lattice as the product of the `u k`. -/
private theorem forall_single_iff (u : ∀ k, (P k).weylGroup)
    (w : MulAut (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) :
    (∀ k χ, w (.ofAdd (φ (Pi.single k χ))) =
        .ofAdd (φ (Pi.single k (((M k).weylGroupEquiv.symm (u k)).val (.ofAdd χ)).toAdd))) ↔
      ∀ x, w (.ofAdd (piCharacterEquiv M φ x)) =
        .ofAdd (piCharacterEquiv M φ
          (RootPairing.Equiv.piAut P (fun k ↦ (u k : (P k).Aut)) • x)) := by
  have hs (k : κ) (x : X k) :
      RootPairing.Equiv.piAut P (fun k ↦ (u k : (P k).Aut)) • (Pi.single k x : ∀ k, X k) =
        Pi.single k (u k • x) := by
    rw [RootPairing.Equiv.piAut_smul]
    funext l
    obtain rfl | hl := eq_or_ne l k
    · simp [Subgroup.smul_def]
    · simp [hl]
  refine ⟨fun h x ↦ ?_, fun h k χ ↦ ?_⟩
  · induction x using Pi.single_induction with
    | zero => simp
    | add x y hx hy => rw [map_add, ofAdd_add, map_mul, hx, hy, smul_add, map_add, ofAdd_add]
    | single k x =>
      rw [hs, piCharacterEquiv_single, piCharacterEquiv_single, h, weylGroupEquiv_symm_apply]
      -- The weights are typed by the carrier of the bundled character group here, so `rw` does not
      -- find `toAdd_ofAdd`.
      exact congrArg (fun χ ↦ Multiplicative.ofAdd (φ (Pi.single k χ))) (toAdd_ofAdd _)
  · obtain ⟨x, rfl⟩ := (M k).characterEquiv.surjective χ
    rw [← piCharacterEquiv_single, h, hs, piCharacterEquiv_single, weylGroupEquiv_symm_apply]
    exact congrArg (fun χ ↦ Multiplicative.ofAdd (φ (Pi.single k χ))) (toAdd_ofAdd _).symm

/-- The Weyl group of the product torus is that of the orthogonal sum, transported to the character
lattice. -/
private theorem weylGroup_pi_eq :
    BialgHom.weylGroup (pi T φ).coordinateMap.hom (pi T φ).surjective =
      ((RootPairing.pi P).mapDual (.refl _) (piCharacterEquiv M φ)).weylGroup.map
        (MulDistribMulAction.toMulAut _ (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) := by
  let e := (RootPairing.pi P).equivMapDual (.refl _) (piCharacterEquiv M φ)
  have he (v : (RootPairing.pi P).Aut) (w : MulAut (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) :
      MulDistribMulAction.toMulAut _ _ (e.autCongr v) = w ↔
        ∀ x, w (.ofAdd (piCharacterEquiv M φ x)) = .ofAdd (piCharacterEquiv M φ (v • x)) := by
    simpa only [e, RootPairing.equivMapDual_weightEquiv] using e.toMulAut_autCongr_eq_iff
  refine le_antisymm (fun w hw ↦ ?_) (BialgHom.map_weylGroup_le_weylGroup fun i ↦ ?_)
  · obtain ⟨v, hv⟩ := (mem_weylGroup_pi_iff T φ).1 hw
    have hv' := (forall_single_iff M φ (fun k ↦ (M k).weylGroupEquiv (v k)) w).1 (by simpa using hv)
    refine ⟨e.autCongr _, ?_, (he _ w).2 hv'⟩
    rw [SetLike.mem_coe, ← e.map_weylGroup]
    exact Subgroup.mem_map_of_mem _
      (RootPairing.Equiv.piAut_mem_weylGroup_iff.2 fun k ↦ Subtype.property _)
  · let u : ∀ k, (P k).weylGroup := Pi.mulSingle i.1 (RootPairing.weylGroup.ofIdx (P i.1) i.2)
    have hu : RootPairing.Equiv.piAut P (fun k ↦ (u k : (P k).Aut)) =
        RootPairing.Equiv.reflection (RootPairing.pi P) i := by
      rw [← RootPairing.Equiv.piAut_mulSingle_reflection]
      congr 1
      funext k
      exact Pi.apply_mulSingle (fun k ↦ ((↑) : (P k).weylGroup → (P k).Aut)) (fun _ ↦ rfl) i.1 _ k
    have hr : RootPairing.Equiv.reflection ((RootPairing.pi P).mapDual (.refl _)
        (piCharacterEquiv M φ)) i =
          e.autCongr (RootPairing.Equiv.reflection (RootPairing.pi P) i) := by
      rw [e.autCongr_reflection]
      simp [e]
    refine (mem_weylGroup_pi_iff T φ).2 ⟨fun k ↦ (M k).weylGroupEquiv.symm (u k), ?_⟩
    refine (forall_single_iff M φ u _).2 ?_
    rw [hu, hr]
    exact (he _ _).1 rfl

/-- **The root model of a product.** If the `T k` and `B k` realize the based root data
`(P k, b k)`, then the products of the tori and of the subgroups realize the orthogonal sum. A
weight of the sum is a family of weights of the `P k`, and its character is the family of their
characters, in the presentation `φ` of the character lattice of the product torus. -/
protected def pi : (SplitMaximalTorus.pi T φ).RootModel (HopfIdeal.pi.{u, u} B)
    (RootPairing.Base.pi b) where
  characterEquiv := piCharacterEquiv M φ
  range_root_eq := by
    ext χ
    obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
    rw [mem_nontrivialAdjointWeights_pi_iff]
    simp only [Set.mem_range, RootPairing.root_pi, piCharacterEquiv_single, Sigma.exists]
    refine exists_congr fun k ↦ ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (M k).root_mem_nontrivialAdjointWeights i, rfl⟩
    · rintro ⟨α, hα, rfl⟩
      obtain ⟨i, hi⟩ := ((M k).mem_nontrivialAdjointWeights_iff _).1 hα
      exact ⟨i, congrArg (fun χ ↦ Multiplicative.ofAdd (φ (Pi.single k χ)))
        (Multiplicative.ofAdd.injective hi)⟩
  isSimpleRoot_root_iff i := by
    rw [RootPairing.root_pi, piCharacterEquiv_single, isSimpleRoot_pi_single_iff,
      (M i.1).isSimpleRoot_root_iff, RootPairing.Base.mem_support_pi_iff]
  weylGroupEquiv := (BialgHom.weylGroupEquiv (M := ULift.{u} (Fin n) →₀ ℤ)
      (weylGroup_pi_eq M φ)).trans
    ((RootPairing.pi P).equivMapDual (.refl _) (piCharacterEquiv M φ)).weylGroupEquiv.symm
  weylGroupEquiv_apply w x := by
    let e := (RootPairing.pi P).equivMapDual (.refl _) (piCharacterEquiv M φ)
    let f := BialgHom.weylGroupEquiv (M := ULift.{u} (Fin n) →₀ ℤ) (weylGroup_pi_eq M φ)
    have h := e.weylGroupEquiv_smul (e.weylGroupEquiv.symm (f w)) x
    rw [MulEquiv.apply_symm_apply] at h
    simp only [e, RootPairing.equivMapDual_weightEquiv] at h
    rw [MulEquiv.trans_apply]
    -- The Weyl group of the torus acts on the carrier of the bundled character group, so the
    -- lattice has to be given, and `rw` does not find `BialgHom.weylGroupEquiv_smul`.
    exact h.symm.trans (BialgHom.weylGroupEquiv_smul (M := ULift.{u} (Fin n) →₀ ℤ)
      (weylGroup_pi_eq M φ) w _)

/-- The root model of a product identifies the characters factor by factor. -/
@[simp]
theorem pi_characterEquiv : (RootModel.pi M φ).characterEquiv =
    (LinearEquiv.piCongrRight fun k ↦ (M k).characterEquiv).trans φ.toIntLinearEquiv :=
  (rfl)

/-- The character of a weight of the factor `k` in the root model of a product is its character in
the model of this factor, extended by zero to the other factors. The rule fires before the rewriting
of `characterEquiv`. -/
@[simp↓]
theorem pi_characterEquiv_single (k : κ) (x : X k) :
    (RootModel.pi M φ).characterEquiv (Pi.single k x) =
      φ (Pi.single k ((M k).characterEquiv x)) := by
  rw [pi_characterEquiv, ← piCharacterEquiv, piCharacterEquiv_single]

/-- **The torus embedding of a product.** The component at `k` of the point of a homomorphism `t` on
the weights of the orthogonal sum is the point of the restriction of `t` to the weights of `P k`.
The rule fires before the evaluation of the tuple at `k`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_torusPoints_pi {A : Type*} [CommRing A] [Algebra R A]
    (t : Multiplicative (∀ k, X k) →* Aˣ) (k : κ) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H
        ((RootModel.pi M φ).torusPoints t) k =
      (M k).torusPoints
        (t.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.single X k))) := by
  rw [torusPoints_eq_mapDomain, torusPoints_eq_mapDomain,
    iteratedTensorProductPointsMulEquiv_mapDomain_pi_coordinateMap]
  refine congrArg _ (DiagonalizableGroup.pointsMulEquiv.injective (MonoidHom.ext fun χ ↦ ?_))
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective (α := _ →₀ ℤ) χ
  obtain ⟨x, rfl⟩ := (M k).characterEquiv.surjective χ
  rw [pointsMulEquiv_torusPointsMulEquiv, LinearEquiv.symm_apply_apply, MonoidHom.comp_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, AddMonoidHom.single_apply,
    DiagonalizableGroup.pointsMulEquiv_pointsMap, MonoidHom.comp_apply]
  -- The characters are typed by the carrier of the bundled character group here, so `rw` does not
  -- find `SplitTorus.piInclusion_ofAdd`.
  refine (congrArg (DiagonalizableGroup.pointsMulEquiv _)
    ((SplitTorus.piInclusion_ofAdd φ k _).trans
      (congrArg Multiplicative.ofAdd (pi_characterEquiv_single M φ k x).symm))).trans ?_
  exact (pointsMulEquiv_torusPointsMulEquiv _ _ _).trans
    (congrArg (fun x ↦ t (.ofAdd x)) (LinearEquiv.symm_apply_apply _ _))

end Torus

section Pinning

variable [∀ k, Algebra.Smooth R (H k)] {p : ∀ k, Pinning R (H k) (r k)}
  (M : ∀ k, (p k).torus.RootModel (p k).borel (b k))
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- **The root model of a product of pinned groups**: the model
`TauCeti.SplitMaximalTorus.RootModel.pi` for the torus and the Borel subgroup of the product of the
pinnings. -/
def pinningPi : (Pinning.pi p φ).torus.RootModel (Pinning.pi p φ).borel (RootPairing.Base.pi b) :=
  (RootModel.pi M φ).copy (Pinning.pi_torus p φ) (Pinning.pi_borel p φ)

/-- The root model of a product of pinned groups identifies the characters factor by factor. -/
@[simp]
theorem pinningPi_characterEquiv : (pinningPi M φ).characterEquiv =
    (LinearEquiv.piCongrRight fun k ↦ (M k).characterEquiv).trans φ.toIntLinearEquiv := by
  rw [pinningPi, copy_characterEquiv, pi_characterEquiv]

/-- The character of a weight of the factor `k` in the root model of a product of pinned groups, as
in `TauCeti.SplitMaximalTorus.RootModel.pi_characterEquiv_single`. -/
@[simp↓]
theorem pinningPi_characterEquiv_single (k : κ) (x : X k) :
    (pinningPi M φ).characterEquiv (Pi.single k x) =
      φ (Pi.single k ((M k).characterEquiv x)) := by
  rw [pinningPi, copy_characterEquiv, pi_characterEquiv_single]

/-- **The simple root vectors of a product** are those of the factors: if the node `j` of the
orthogonal sum is the node `i` of the factor `k`, then its root vector is the image of that of `i`
under the embedding of this factor. -/
theorem pinningPi_simpleRootVector (k : κ) (i : (b k).support)
    (j : (RootPairing.Base.pi b).support) (hj : j.val = ⟨k, i⟩) :
    (pinningPi M φ).simpleRootVector j =
      Derivation.dualCotangentMap (projectFactor.{u, u} R H k).hom ((M k).simpleRootVector i) := by
  obtain ⟨j, hj'⟩ := j
  obtain rfl : j = ⟨k, i⟩ := hj
  rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector]
  refine Pinning.pi_rootVector_of_single_eq p φ _ ⟨k, _⟩ ?_
  exact ((congrArg _ (RootPairing.root_pi P ⟨k, i⟩)).trans
    (pinningPi_characterEquiv_single M φ k _)).symm

/-- The torus embedding of a product of pinned groups, as in
`TauCeti.SplitMaximalTorus.RootModel.iteratedTensorProductPointsMulEquiv_torusPoints_pi`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_torusPoints_pinningPi {A : Type*} [CommRing A]
    [Algebra R A] (t : Multiplicative (∀ k, X k) →* Aˣ) (k : κ) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) H
        ((pinningPi M φ).torusPoints t) k =
      (M k).torusPoints
        (t.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.single X k))) := by
  rw [pinningPi, copy_torusPoints, iteratedTensorProductPointsMulEquiv_torusPoints_pi]

section OfIso

variable {φ M} {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum ι' X' Y'}
  {c : Q.Base} {G : CommHopfAlgCat.{u} R} [Algebra.FiniteType R G] [Algebra.Smooth R G]
  {q : Pinning R G n} {N : q.torus.RootModel q.borel c} {g : (RootPairing.pi P).Equiv Q}
  {e : iteratedTensorProduct.{u, u} R H ≅ G} (he : (pinningPi M φ).IsPinnedIso N g e)
  {A : Type*} [CommRing A] [Algebra R A]

include he

/-- **The tori under a pinned isomorphism with a product.** Let `e` be a pinned isomorphism
between a product and a pinned group with root datum `Q`, over an equivalence `g` of the
orthogonal sum with `Q`. The component at `k` of the point of a homomorphism `t` on the weights of
`Q` is the point of the restriction of `t`, along `g`, to the weights of `P k`. -/
theorem IsPinnedIso.piPointsEquivOfIso_torusPoints (t : Multiplicative X' →* Aˣ) (k : κ) :
    piPointsEquivOfIso A e (N.torusPoints t) k =
      (M k).torusPoints ((t.comp g.weightEquiv.toAddMonoidHom.toMultiplicative).comp
        (AddMonoidHom.toMultiplicative (AddMonoidHom.single X k))) := by
  rw [piPointsEquivOfIso_apply, he.mapDomain_torusPoints,
    ← iteratedTensorProductPointsMulEquiv_torusPoints_pinningPi,
    iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain]

/-- **The Borel subgroups under a pinned isomorphism with a product.** A point lies in the Borel
subgroup exactly when its components lie in the Borel subgroups of the factors. -/
theorem IsPinnedIso.mem_quotientPointsSubgroup_borel_iff_forall {x : WithConv (G →ₐ[R] A)} :
    x ∈ quotientPointsSubgroup G q.borel (.of R A) ↔
      ∀ k, piPointsEquivOfIso A e x k ∈ quotientPointsSubgroup (H k) (p k).borel (.of R A) := by
  rw [← he.mapDomain_mem_quotientPointsSubgroup_borel_iff, Pinning.pi_borel,
    HopfIdeal.mem_quotientPointsSubgroup_pi_iff]
  refine forall_congr' fun k ↦ ?_
  rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain, piPointsEquivOfIso_apply]

end OfIso

variable {φ} {ι' X' Y' : κ → Type*} [∀ k, AddCommGroup (X' k)] [∀ k, AddCommGroup (Y' k)]
  {P' : ∀ k, RootDatum (ι' k) (X' k) (Y' k)} {b' : ∀ k, (P' k).Base}
  {H' : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H' k)]
  [∀ k, Algebra.Smooth R (H' k)] {p' : ∀ k, Pinning R (H' k) (r k)}
  {M' : ∀ k, (p' k).torus.RootModel (p' k).borel (b' k)} {M}
  {g : ∀ k, (P k).Equiv (P' k)} {e : ∀ k, H k ≅ H' k}

variable {φ' : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)} in
/-- **Products of pinned isomorphisms are pinned.** If every `e k` is pinned over the equivalence
`g k` of root data, then the product of the `e k` is pinned over the orthogonal sum of the `g k`.
The character lattices of the two product tori can have different presentations `φ` and `φ'`. -/
theorem IsPinnedIso.pi (he : ∀ k, (M k).IsPinnedIso (M' k) (g k) (e k)) :
    (pinningPi M φ).IsPinnedIso (pinningPi M' φ') (RootPairing.Equiv.pi g)
      (iteratedTensorProductMapIso R e) := by
  refine isPinnedIso_iff_forall.2 ⟨?_, fun f ↦ ?_, fun i j hij ↦ ?_⟩
  · refine (iteratedTensorProductPointsMulEquiv R (.of R _) H).injective (funext fun k ↦ ?_)
    rw [iteratedTensorProductMapIso_hom,
      iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductMap,
      iteratedTensorProductPointsMulEquiv_torusPoints_pinningPi,
      iteratedTensorProductPointsMulEquiv_torusPoints_pinningPi, (he k).mapDomain_torusPoints]
    refine congrArg _ (MonoidHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hx : (RootPairing.Equiv.pi g).weightEquiv (Pi.single k x) =
        Pi.single k ((g k).weightEquiv x) := by
      rw [RootPairing.Equiv.weightEquiv_pi]
      exact funext (Pi.apply_single (fun k ↦ (g k).weightEquiv) (fun _ ↦ map_zero _) k x)
    simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
      AddMonoidHom.single_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, hx]
  · rw [Pinning.pi_borel, Pinning.pi_borel, iteratedTensorProductMapIso_hom]
    refine ⟨fun h ↦ ?_, HopfIdeal.iteratedTensorProductMap_mem_pi fun k x ↦
      ((he k).hom_mem_borel_iff x).2⟩
    have h := HopfIdeal.iteratedTensorProductMap_mem_pi (f := fun k ↦ (e k).inv)
      (J := fun k ↦ (p k).borel) (fun k x hx ↦ (he k).symm.hom_mem_borel_iff x |>.2 hx) h
    rwa [← iteratedTensorProductMapIso_hom, ← iteratedTensorProductMapIso_inv,
      ← _root_.CommHopfAlgCat.comp_apply, Iso.hom_inv_id, _root_.CommHopfAlgCat.id_apply] at h
  · obtain ⟨⟨k, i⟩, hi⟩ := i
    have hi' : i ∈ (b k).support := (RootPairing.Base.mem_support_pi_iff b).1 hi
    have hij' : j.val = ⟨k, (g k).indexEquiv i⟩ := by rw [← hij]; simp
    have hj' : (g k).indexEquiv i ∈ (b' k).support :=
      (RootPairing.Base.mem_support_pi_iff b').1 (hij' ▸ j.property)
    rw [pinningPi_simpleRootVector M φ k ⟨i, hi'⟩ _ rfl,
      pinningPi_simpleRootVector M' φ' k ⟨_, hj'⟩ _ hij',
      ← (he k).dualCotangentMap_simpleRootVector ⟨i, hi'⟩ ⟨_, hj'⟩ rfl, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← Derivation.dualCotangentMap_comp,
      ← Derivation.dualCotangentMap_comp, ← _root_.CommHopfAlgCat.hom_comp,
      ← _root_.CommHopfAlgCat.hom_comp, iteratedTensorProductMapIso_hom,
      iteratedTensorProductMap_projectFactor]

variable (φ) in
/-- **The product of pinned actions.** Lifts `L k` of the based actions `a k` to the pinned groups
`G k` give a lift of the action on the orthogonal sum: the action on `∏ k, G k`, factor by
factor. -/
def PinnedAction.pi {Q : Type*} [Monoid Q] {a : ∀ k, Q →* (b k).basedAut}
    (L : ∀ k, (M k).PinnedAction (a k)) :
    (pinningPi M φ).PinnedAction ((RootPairing.Base.piBasedAut b).comp (MonoidHom.pi a)) :=
  .ofIsPinnedIso (piAction fun k ↦ (L k).coordinate) fun q ↦ by
    rw [piAction_asIso, MonoidHom.comp_apply, RootPairing.Base.coe_piBasedAut_apply,
      RootPairing.Equiv.piAut_apply]
    exact .pi fun k ↦ (L k).isPinnedIso_coordinate q

variable (φ) in
/-- The product of pinned actions acts on the coordinate ring of the product factor by factor. -/
@[simp]
theorem PinnedAction.pi_coordinate {Q : Type*} [Monoid Q] {a : ∀ k, Q →* (b k).basedAut}
    (L : ∀ k, (M k).PinnedAction (a k)) :
    (PinnedAction.pi φ L).coordinate = piAction fun k ↦ (L k).coordinate :=
  PinnedAction.ofIsPinnedIso_coordinate _ _

end Pinning

end ConnectedSpace

section Domain

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι X Y : κ → Type*} [∀ k, AddCommGroup (X k)]
  [∀ k, AddCommGroup (Y k)] {P : ∀ k, RootDatum (ι k) (X k) (Y k)} {b : ∀ k, (P k).Base}
  {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {r : κ → ℕ} {n : ℕ}
  {H : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)] [∀ k, Algebra.Smooth R (H k)]
  {G : CommHopfAlgCat.{u} R} [Algebra.FiniteType R G] [Algebra.Smooth R G]
  {p : ∀ k, Pinning R (H k) (r k)} {q : Pinning R G n}
  {M : ∀ k, (p k).torus.RootModel (p k).borel (b k)} {N : q.torus.RootModel q.borel c}
  {φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)}
  {g : (RootPairing.pi P).Equiv Q} {e : iteratedTensorProduct.{u, u} R H ≅ G}

/-- **A pinned isomorphism with a product is equivariant.** Let `e` be pinned over an equivalence
`g` of root data which carries the action of `Γ` on the orthogonal sum, given by the actions `a k`
on the factors, to the action `a'`. Then `e` intertwines the product of the lifts of the `a k` with
the lift of `a'`. -/
theorem IsPinnedIso.piAction_hom_comp (he : (pinningPi M φ).IsPinnedIso N g e) {Γ : Type*}
    [Monoid Γ] {a : ∀ k, Γ →* (b k).basedAut} {a' : Γ →* c.basedAut}
    (L : ∀ k, (M k).PinnedAction (a k)) (L' : N.PinnedAction a') {γ : Γ}
    (ha : (a' γ : Q.Aut) =
      g.autCongr ((RootPairing.Base.piBasedAut b).comp (MonoidHom.pi a) γ)) :
    (piAction.{u, u} (fun k ↦ (L k).coordinate) γ).asIso.hom ≫ e.hom =
      e.hom ≫ (L'.coordinate γ).asIso.hom := by
  rw [← PinnedAction.pi_coordinate φ L]
  exact he.coordinate_hom_comp _ L' ha

end Domain

end TauCeti.SplitMaximalTorus.RootModel
