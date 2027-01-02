/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness

/-!
# Isomorphisms of pinned groups over an isomorphism of root data

Let `G = Spec H` and `G' = Spec H'` be pinned reductive groups with root models for based root data
`(P, b)` and `(P', b')`, and let `g : P ≃ P'` be an equivalence of root data. An isomorphism
`G' ≅ G`, given by `e : H ≅ H'` on coordinate rings, is *pinned over `g`* if it carries the pinning
of `G'` to that of `G` and acts on the characters of the tori as `g`
(`TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso`). Then `g` matches the bases.

Pinned isomorphisms contain the identities and are closed under composition and inverses. Over a
domain of characteristic zero there is at most one over each `g`, by the uniqueness of isomorphisms
of pinned groups (`TauCeti.Pinning.comapOfIso_injective`). The existence is not treated here.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.characterCongr`: the isomorphism of the character lattices of
  the tori of two root models given by an equivalence of the root data.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso`: isomorphisms of pinned groups over an
  equivalence of root data.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.isPinnedIso_iff_forall`: the description of pinned
  isomorphisms by their effect on the torus, the Borel subgroup and the simple root vectors.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.refl`,
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.symm` and
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.trans`: the groupoid laws.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.hom_comp_coordinateMap`: the restriction of a
  pinned isomorphism to the tori.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.coordinateMap_comp_hom`: the action of a pinned
  automorphism of one root model on the characters of its torus.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.map_base_eq`: the equivalence of root data below
  a pinned isomorphism matches the bases.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.eq`: uniqueness of pinned isomorphisms.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Theorem 6.1.17.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y''] {P : RootDatum ι X Y}
  {P' : RootDatum ι' X' Y'} {P'' : RootDatum ι'' X'' Y''} {b : P.Base} {b' : P'.Base}
  {b'' : P''.Base} {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)]
  {H H' H'' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.FiniteType k H''] {r : ℕ}

section CharacterCongr

variable [Module.Projective k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H')]
  [Module.Projective k (Bialgebra.CotangentSpace k H'')]
  {T : SplitMaximalTorus k H r} {T' : SplitMaximalTorus k H' r} {T'' : SplitMaximalTorus k H'' r}
  {B : HopfIdeal k H} {B' : HopfIdeal k H'} {B'' : HopfIdeal k H''}
  (M : T.RootModel B b) (M' : T'.RootModel B' b') (M'' : T''.RootModel B'' b'')

/-- **The isomorphism of the character lattices of the tori** of two root models which is given by
an equivalence of the root data on weights. -/
def characterCongr (g : P.Equiv P') :
    (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ) :=
  ((M.characterEquiv.symm.trans g.weightEquiv).trans M'.characterEquiv).toAddEquiv

/-- The character of a weight goes to the character of its image. -/
@[simp]
theorem characterCongr_characterEquiv (g : P.Equiv P') (x : X) :
    M.characterCongr M' g (M.characterEquiv x) = M'.characterEquiv (g.weightEquiv x) := by
  simp [characterCongr]

/-- The isomorphism of character lattices is characterized by its values on the characters of the
weights. -/
theorem eq_characterCongr_iff {g : P.Equiv P'}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} :
    φ = M.characterCongr M' g ↔
      ∀ x, φ (M.characterEquiv x) = M'.characterEquiv (g.weightEquiv x) := by
  refine ⟨?_, fun h ↦ AddEquiv.ext fun α ↦ ?_⟩
  · rintro rfl x
    exact M.characterCongr_characterEquiv M' g x
  · obtain ⟨x, rfl⟩ := M.characterEquiv.surjective α
    rw [h, characterCongr_characterEquiv]

/-- The character of the root `i` goes to the character of the root `g i`. -/
theorem characterCongr_characterEquiv_root (g : P.Equiv P') (i : ι) :
    M.characterCongr M' g (M.characterEquiv (P.root i)) =
      M'.characterEquiv (P'.root (g.indexEquiv i)) := by
  rw [characterCongr_characterEquiv, RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Hom.root_weightMap_apply]

/-- For the map of weights of an equivalence of root data, `characterMap` is the isomorphism
`characterCongr`. -/
@[simp]
theorem characterMap_weightMap_toHom (g : P.Equiv P') :
    M.characterMap M' g.toHom.weightMap = M.characterCongr M' g := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  simp

/-- The inverse isomorphism of character lattices is given by the inverse equivalence. -/
@[simp]
theorem characterCongr_symm (g : P.Equiv P') :
    (M.characterCongr M' g).symm = M'.characterCongr M (RootPairing.Equiv.symm _ _ g) := by
  refine AddEquiv.ext fun x ↦ (AddEquiv.symm_apply_eq _).mpr ?_
  obtain ⟨x, rfl⟩ := M'.characterEquiv.surjective x
  rw [characterCongr_characterEquiv, characterCongr_characterEquiv,
    RootPairing.Equiv.weightEquiv_symm, LinearEquiv.apply_symm_apply]

/-- The isomorphisms of character lattices compose. -/
@[simp]
theorem characterCongr_trans (g : P.Equiv P') (g' : P'.Equiv P'') :
    (M.characterCongr M' g).trans (M'.characterCongr M'' g') =
      M.characterCongr M'' (RootPairing.Equiv.comp g' g) :=
  (M.eq_characterCongr_iff M'').mpr fun x ↦ by
    rw [AddEquiv.trans_apply, characterCongr_characterEquiv, characterCongr_characterEquiv,
      RootPairing.Equiv.weightEquiv_comp, LinearEquiv.trans_apply]

/-- The identity of the root datum gives the identity of the character lattice. -/
@[simp]
theorem characterCongr_id : M.characterCongr M (RootPairing.Equiv.id P) = AddEquiv.refl _ :=
  ((M.eq_characterCongr_iff M).mpr fun x ↦ by simp).symm

/-- The isomorphism of character lattices depends on the root models only through their
identifications of the characters. The models can belong to tori over different base rings. -/
theorem characterCongr_congr {S : Type u} [CommRing S] [ConnectedSpace (PrimeSpectrum S)]
    {L L' : _root_.CommHopfAlgCat.{u} S} [Algebra.FiniteType S L] [Algebra.FiniteType S L']
    [Module.Projective S (Bialgebra.CotangentSpace S L)]
    [Module.Projective S (Bialgebra.CotangentSpace S L')]
    {U : SplitMaximalTorus S L r} {U' : SplitMaximalTorus S L' r} {C : HopfIdeal S L}
    {C' : HopfIdeal S L'} {N : U.RootModel C b} {N' : U'.RootModel C' b'}
    {M : T.RootModel B b} {M' : T'.RootModel B' b'}
    (h : N.characterEquiv = M.characterEquiv) (h' : N'.characterEquiv = M'.characterEquiv)
    (g : P.Equiv P') : N.characterCongr N' g = M.characterCongr M' g := by
  rw [characterCongr, characterCongr, h, h']

/-- The isomorphism from a model to its transport along `g` is the identity of the character
lattice. -/
@[simp]
theorem characterCongr_map (g : P.Equiv P') (h : b.map g = b') :
    M.characterCongr (M.map g h) g = AddEquiv.refl _ :=
  ((M.eq_characterCongr_iff _).mpr fun x ↦ by
    rw [map_characterEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      AddEquiv.refl_apply]).symm

/-- The homomorphism of tori given by the map of weights of an equivalence of root data is the
isomorphism given by `characterCongr`. -/
theorem torusHom_weightMap_toHom (g : P.Equiv P') : M.torusHom M' g.toHom.weightMap =
    (SplitTorus.characterCoordinateRingIso k (M.characterCongr M' g)).hom := by
  rw [← RootPairing.Equiv.coe_weightEquiv, torusHom_linearEquiv, characterCongr]

/-- In split coordinates, the point of a homomorphism `t` on the weights of `P'` restricts along
`characterCongr` to the point of the composite of `t` with `g`. -/
theorem torusPointsMulEquiv_apply_characterCoordinateRingIso {R : Type*} [CommSemiring R]
    [Algebra k R] (g : P.Equiv P') (t : Multiplicative X' →* Rˣ)
    (f : MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :
    (M'.torusPointsMulEquiv t).ofConv
        ((SplitTorus.characterCoordinateRingIso k (M.characterCongr M' g)).hom.hom f) =
      (M.torusPointsMulEquiv (t.comp g.weightEquiv.toAddMonoidHom.toMultiplicative)).ofConv f := by
  rw [characterCongr, ← torusHom_linearEquiv]
  exact M.torusPointsMulEquiv_apply_hom_torusHom M' g.weightEquiv.toLinearMap t f

end CharacterCongr

section IsPinnedIso

variable [Algebra.Smooth k H] [Algebra.Smooth k H'] [Algebra.Smooth k H'']
  {p : Pinning k H r} {p' : Pinning k H' r} {p'' : Pinning k H'' r}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')
  (M'' : p''.torus.RootModel p''.borel b'')

/-- **Pinned isomorphisms over an equivalence of root data.** Let `M` and `M'` be root models on the
pinned groups `Spec H` and `Spec H'`, and let `g` be an equivalence of their root data. An
isomorphism `e : H ≅ H'` of coordinate rings is pinned over `g` if it transports the pinning of
`Spec H'` to that of `Spec H`, with the characters of the tori identified through `g`. -/
def IsPinnedIso (g : P.Equiv P') (e : H ≅ H') : Prop :=
  p'.comapOfIso e = p.reindex (M.characterCongr M' g)

variable {M M' M''} {g : P.Equiv P'} {g' : P'.Equiv P''} {e : H ≅ H'} {e' : H' ≅ H''}

/-- An isomorphism is pinned over `g` exactly when it transports one pinning to the reindexing of
the other by the isomorphism of character lattices given by `g`. -/
theorem isPinnedIso_iff :
    M.IsPinnedIso M' g e ↔ p'.comapOfIso e = p.reindex (M.characterCongr M' g) :=
  Iff.rfl

variable (M) in
/-- The identity is pinned over the identity. -/
@[simp]
theorem IsPinnedIso.refl : M.IsPinnedIso M (RootPairing.Equiv.id P) (Iso.refl H) := by
  rw [isPinnedIso_iff, characterCongr_id, Pinning.reindex_refl, Pinning.comapOfIso_refl]

/-- The inverse of a pinned isomorphism is pinned over the inverse equivalence. -/
theorem IsPinnedIso.symm (h : M.IsPinnedIso M' g e) :
    M'.IsPinnedIso M (RootPairing.Equiv.symm _ _ g) e.symm := by
  rw [isPinnedIso_iff, ← characterCongr_symm]
  exact Pinning.comapOfIso_symm_eq_reindex (isPinnedIso_iff.mp h)

/-- The composite of pinned isomorphisms is pinned over the composite of the equivalences. -/
theorem IsPinnedIso.trans (h : M.IsPinnedIso M' g e) (h' : M'.IsPinnedIso M'' g' e') :
    M.IsPinnedIso M'' (RootPairing.Equiv.comp g' g) (e ≪≫ e') := by
  rw [isPinnedIso_iff, ← characterCongr_trans M M' M'']
  exact Pinning.comapOfIso_trans_eq_reindex (isPinnedIso_iff.mp h') (isPinnedIso_iff.mp h)

variable (M) in
/-- The identity of a pinned group is pinned over `g` from a root model to its transport along
`g`. -/
theorem isPinnedIso_map (g : P.Equiv P') (h : b.map g = b') :
    M.IsPinnedIso (M.map g h) g (Iso.refl H) := by
  rw [isPinnedIso_iff, characterCongr_map, Pinning.reindex_refl, Pinning.comapOfIso_refl]

/-- **Uniqueness of pinned isomorphisms.** Over a domain of characteristic zero there is at most one
pinned isomorphism over each equivalence of root data. -/
theorem IsPinnedIso.eq [IsDomain k] [CharZero k] {f : H ≅ H'} (he : M.IsPinnedIso M' g e)
    (hf : M.IsPinnedIso M' g f) : e = f :=
  p'.comapOfIso_injective ((isPinnedIso_iff.mp he).trans (isPinnedIso_iff.mp hf).symm)

/-- A pinned isomorphism over `g` acts on the characters of the tori as `g`. -/
@[reassoc]
theorem IsPinnedIso.hom_comp_coordinateMap (h : M.IsPinnedIso M' g e) :
    e.hom ≫ p'.torus.coordinateMap =
      p.torus.coordinateMap ≫
        (SplitTorus.characterCoordinateRingIso k (M.characterCongr M' g)).hom :=
  Pinning.hom_comp_coordinateMap_of_comapOfIso_eq_reindex (isPinnedIso_iff.mp h)

/-- A pinned isomorphism over `g` restricts to the homomorphism of tori given by the morphism of
root data underlying `g`. -/
theorem IsPinnedIso.hom_comp_coordinateMap_torusHom (h : M.IsPinnedIso M' g e) :
    e.hom ≫ p'.torus.coordinateMap =
      p.torus.coordinateMap ≫ M.torusHom M' g.toHom.weightMap := by
  rw [h.hom_comp_coordinateMap, torusHom_weightMap_toHom]

/-- **A pinned automorphism over `δ` acts on the characters of the torus through `δ`.** -/
theorem IsPinnedIso.coordinateMap_comp_hom {δ : P.Aut} {e : H ≅ H} (h : M.IsPinnedIso M δ e) :
    p.torus.coordinateMap.hom.comp e.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k (M.characterAut δ).toMonoidHom).comp
        p.torus.coordinateMap.hom := by
  have h' := congrArg _root_.CommHopfAlgCat.Hom.hom h.hom_comp_coordinateMap_torusHom
  rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp, hom_torusHom] at h'
  refine h'.trans (congrArg (fun f ↦ (MonoidAlgebra.mapDomainBialgHom k f).comp _) ?_)
  ext x
  simp [RootPairing.Equiv.weightMap_apply_eq_smul]

/-- **A pinned isomorphism on the points of the tori.** The point of a homomorphism `t` on the
weights of `P'` goes to the point of the composite of `t` with `g`. -/
theorem IsPinnedIso.mapDomain_torusPoints (h : M.IsPinnedIso M' g e) {R : Type*} [CommSemiring R]
    [Algebra k R] (t : Multiplicative X' →* Rˣ) :
    BialgHom.mapDomain e.hom.hom (M'.torusPoints t) =
      M.torusPoints (t.comp g.weightEquiv.toAddMonoidHom.toMultiplicative) :=
  M.mapDomain_torusPoints M' (p := g.weightEquiv.toLinearMap)
    (by rw [h.hom_comp_coordinateMap, torusHom_linearEquiv, characterCongr]) t

/-- A pinned isomorphism preserves the Borel subgroups. -/
theorem IsPinnedIso.hom_mem_borel_iff (h : M.IsPinnedIso M' g e) (f : H) :
    e.hom.hom f ∈ p'.borel ↔ f ∈ p.borel := by
  rw [← Pinning.comapOfSurjective_borel_of_comapOfIso_eq_reindex (isPinnedIso_iff.mp h),
    HopfIdeal.mem_comapOfSurjective]

/-- **The equivalence of root data below a pinned isomorphism matches the bases.** -/
theorem IsPinnedIso.map_base_eq (h : M.IsPinnedIso M' g e) : b.map g = b' := by
  classical
  refine RootPairing.Base.ext (Finset.ext fun j ↦ ?_)
  obtain ⟨i, rfl⟩ := g.indexEquiv.surjective j
  have hα := Pinning.isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex (isPinnedIso_iff.mp h)
    (M'.characterEquiv (P'.root (g.indexEquiv i)))
  rw [← characterCongr_characterEquiv_root M M', AddEquiv.symm_apply_apply,
    characterCongr_characterEquiv_root, isSimpleRoot_root_iff, isSimpleRoot_root_iff] at hα
  rw [← hα]
  simp

/-- **A pinned isomorphism matches the simple root vectors.** -/
theorem IsPinnedIso.dualCotangentMap_simpleRootVector (h : M.IsPinnedIso M' g e) (i : b.support)
    (j : b'.support) (hij : g.indexEquiv i = j) :
    Derivation.dualCotangentMap e.hom.hom (M'.simpleRootVector j) = M.simpleRootVector i := by
  rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector,
    Pinning.dualCotangentMap_rootVector_of_comapOfIso_eq_reindex (isPinnedIso_iff.mp h)]
  refine congrArg p.rootVector (Subtype.ext ((AddEquiv.symm_apply_eq _).mpr ?_))
  rw [characterCongr_characterEquiv_root, hij]

/-- **Pinned isomorphisms in terms of the torus, the Borel subgroup and the simple root vectors.**
On the torus it suffices to test the universal point, whose coordinates are the weights of `P'`. -/
theorem isPinnedIso_iff_forall :
    M.IsPinnedIso M' g e ↔
      (BialgHom.mapDomain e.hom.hom
          (M'.torusPoints (MonoidAlgebra.of k (Multiplicative X')).toHomUnits) =
        M.torusPoints ((MonoidAlgebra.of k (Multiplicative X')).toHomUnits.comp
          g.weightEquiv.toAddMonoidHom.toMultiplicative)) ∧
      (∀ f, e.hom.hom f ∈ p'.borel ↔ f ∈ p.borel) ∧
      ∀ (i : b.support) (j : b'.support), g.indexEquiv i = j →
        Derivation.dualCotangentMap e.hom.hom (M'.simpleRootVector j) = M.simpleRootVector i := by
  refine ⟨fun h ↦ ⟨h.mapDomain_torusPoints _, h.hom_mem_borel_iff,
    h.dualCotangentMap_simpleRootVector⟩, fun ⟨htorus, hborel, hroot⟩ ↦ ?_⟩
  -- The coordinate maps of the tori agree after composition with the injective universal point.
  have hc : e.hom ≫ p'.torus.coordinateMap = p.torus.coordinateMap ≫
      (SplitTorus.characterCoordinateRingIso k (M.characterCongr M' g)).hom := by
    refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun f ↦
      M'.torusPointsMulEquiv_universal_injective ?_)
    have hf := DFunLike.congr_fun (congrArg WithConv.ofConv htorus) f
    rw [BialgHom.mapDomain_apply_apply, torusPoints_apply, torusPoints_apply,
      ← torusPointsMulEquiv_apply_characterCoordinateRingIso M M'] at hf
    rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply]
    exact hf
  refine isPinnedIso_iff.mpr <|
    Pinning.ext_rootVector (SplitMaximalTorus.ext ?_) ?_ fun α hα hα' ↦ ?_
  · rwa [Pinning.comapOfIso_torus, Pinning.reindex_torus,
      SplitMaximalTorus.comapOfIso_coordinateMap, SplitMaximalTorus.reindex_coordinateMap]
  · ext f
    rw [Pinning.comapOfIso_borel, Pinning.reindex_borel, HopfIdeal.mem_comapOfSurjective, hborel]
  · -- A simple root of both pinnings comes from a simple root of `P` and from its image in `P'`.
    obtain ⟨i, hi, hiα⟩ := (M.isSimpleRoot_iff _).mp ((p.isSimpleRoot_reindex_iff _ _).mp hα')
    have hj : M'.characterEquiv (P'.root (g.indexEquiv i)) = α := by
      rw [← characterCongr_characterEquiv_root M M', hiα, AddEquiv.apply_symm_apply]
    have hj' : g.indexEquiv i ∈ b'.support := by
      rw [← M'.isSimpleRoot_root_iff, hj, ← p'.isSimpleRoot_comapOfIso_iff e]
      exact hα
    have hv := hroot ⟨i, hi⟩ ⟨_, hj'⟩ rfl
    rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector] at hv
    rw [Pinning.comapOfIso_rootVector, Pinning.reindex_rootVector]
    simpa only [hj, hiα] using hv

end IsPinnedIso

end TauCeti.SplitMaximalTorus.RootModel
