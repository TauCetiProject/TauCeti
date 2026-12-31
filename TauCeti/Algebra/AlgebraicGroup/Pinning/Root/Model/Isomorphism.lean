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

* `TauCeti.SplitMaximalTorus.RootModel.characterMap`: the homomorphism of the character lattices of
  the tori of two root models given by a morphism of the root data.
* `TauCeti.SplitMaximalTorus.RootModel.characterCongr`: the isomorphism of the character lattices of
  the tori of two root models given by an equivalence of the root data.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso`: isomorphisms of pinned groups over an
  equivalence of root data.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.mapDomain_torusPointsMulEquiv`: the effect of a morphism of
  root data on the points of the split tori.
* `TauCeti.SplitMaximalTorus.RootModel.isPinnedIso_iff_forall`: the description of pinned
  isomorphisms by their effect on the torus, the Borel subgroup and the simple root vectors.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.refl`,
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.symm` and
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.trans`: the groupoid laws.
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
  [Algebra.FiniteType k H''] {r r' r'' : ℕ}

section CharacterMap

variable [Module.Projective k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H')]
  [Module.Projective k (Bialgebra.CotangentSpace k H'')]
  {T : SplitMaximalTorus k H r} {T' : SplitMaximalTorus k H' r'} {T'' : SplitMaximalTorus k H'' r''}
  {B : HopfIdeal k H} {B' : HopfIdeal k H'} {B'' : HopfIdeal k H''}
  (M : T.RootModel B b) (M' : T'.RootModel B' b') (M'' : T''.RootModel B'' b'')

/-- **The homomorphism of the character lattices of the tori** of two root models which is given by
a morphism of the root data on weights. -/
def characterMap (f : P.Hom P') : (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r') →₀ ℤ) :=
  (M'.characterEquiv.toLinearMap ∘ₗ f.weightMap ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom

/-- The character of a weight goes to the character of its image. -/
@[simp]
theorem characterMap_characterEquiv (f : P.Hom P') (x : X) :
    M.characterMap M' f (M.characterEquiv x) = M'.characterEquiv (f.weightMap x) := by
  simp [characterMap]

/-- The character of the root `i` goes to the character of the root `f i`. -/
theorem characterMap_characterEquiv_root (f : P.Hom P') (i : ι) :
    M.characterMap M' f (M.characterEquiv (P.root i)) =
      M'.characterEquiv (P'.root (f.indexEquiv i)) := by
  rw [characterMap_characterEquiv, RootPairing.Hom.root_weightMap_apply]

/-- The identity of the root datum gives the identity of the character lattice. -/
@[simp]
theorem characterMap_id : M.characterMap M (.id P) = .id _ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  simp

/-- The homomorphisms of character lattices compose. -/
theorem characterMap_comp (f' : P'.Hom P'') (f : P.Hom P') :
    M.characterMap M'' (f'.comp f) = (M'.characterMap M'' f').comp (M.characterMap M' f) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  simp

/-- The homomorphism of character lattices is injective if the map of weights is. -/
theorem characterMap_injective {f : P.Hom P'} (hf : Function.Injective f.weightMap) :
    Function.Injective (M.characterMap M' f) :=
  M'.characterEquiv.injective.comp (hf.comp M.characterEquiv.symm.injective)

/-- The characters in the image are those of the weights in the image. -/
theorem range_characterMap (f : P.Hom P') : (M.characterMap M' f).toMultiplicative.range =
    (M'.quotientCharacter f.weightMap.range).ker := by
  rw [ker_quotientCharacter]
  ext x
  rw [Subgroup.mem_map_equiv]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨M.characterEquiv.symm y.toAdd, by simp [characterMap]⟩
  · rintro ⟨y, hy⟩
    exact ⟨.ofAdd (M.characterEquiv y), by simp [hy]⟩

/-- **A morphism of root data on the points of the tori.** The homomorphism of split tori given by
`characterMap` sends the point of a homomorphism `t` on the weights of `P'` to the point of the
composite of `t` with `f`. -/
theorem mapDomain_torusPointsMulEquiv {R : Type*} [CommSemiring R] [Algebra k R] (f : P.Hom P')
    (t : Multiplicative X' →* Rˣ) :
    BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' f).toMultiplicative)
        (M'.torusPointsMulEquiv t) =
      M.torusPointsMulEquiv (t.comp f.weightMap.toAddMonoidHom.toMultiplicative) := by
  refine WithConv.ofConv_injective (MonoidAlgebra.algHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _))
  obtain ⟨x, rfl⟩ := (M.characterEquiv.toEquiv.trans Multiplicative.ofAdd).surjective χ
  simp

end CharacterMap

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

/-- The character of the root `i` goes to the character of the root `g i`. -/
theorem characterCongr_characterEquiv_root (g : P.Equiv P') (i : ι) :
    M.characterCongr M' g (M.characterEquiv (P.root i)) =
      M'.characterEquiv (P'.root (g.indexEquiv i)) := by
  rw [characterCongr_characterEquiv, RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Hom.root_weightMap_apply]

/-- For an equivalence of root data this is the isomorphism `characterCongr`. -/
@[simp]
theorem characterMap_toHom (g : P.Equiv P') :
    M.characterMap M' g.toHom = M.characterCongr M' g := by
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
      M.characterCongr M'' (RootPairing.Equiv.comp g' g) := by
  refine AddEquiv.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  rw [AddEquiv.trans_apply, characterCongr_characterEquiv, characterCongr_characterEquiv,
    characterCongr_characterEquiv, RootPairing.Equiv.weightEquiv_comp, LinearEquiv.trans_apply]

/-- The identity of the root datum gives the identity of the character lattice. -/
@[simp]
theorem characterCongr_id : M.characterCongr M (RootPairing.Equiv.id P) = AddEquiv.refl _ := by
  refine AddEquiv.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  rw [characterCongr_characterEquiv, AddEquiv.refl_apply]
  simp

/-- The isomorphism from a model to its transport along `g` is the identity of the character
lattice. -/
@[simp]
theorem characterCongr_map (g : P.Equiv P') (h : b.map g = b') :
    M.characterCongr (M.map g h) g = AddEquiv.refl _ := by
  refine AddEquiv.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  rw [characterCongr_characterEquiv, map_characterEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, AddEquiv.refl_apply]

/-- The coordinate map of the isomorphism of split tori given by `characterCongr` is the one induced
by `characterMap`. -/
theorem hom_characterCoordinateRingIso_characterCongr (g : P.Equiv P') :
    (SplitTorus.characterCoordinateRingIso k (M.characterCongr M' g)).hom.hom =
      MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' g.toHom).toMultiplicative := by
  rw [SplitTorus.hom_characterCoordinateRingIso_hom, characterMap_toHom]
  refine MonoidAlgebra.bialgHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _)
  simp

/-- In split coordinates, the point of a homomorphism `t` on the weights of `P'` restricts along
`characterCongr` to the point of the composite of `t` with `g`. -/
theorem torusPointsMulEquiv_apply_characterCoordinateRingIso {R : Type*} [CommSemiring R]
    [Algebra k R] (g : P.Equiv P') (t : Multiplicative X' →* Rˣ)
    (f : MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :
    (M'.torusPointsMulEquiv t).ofConv
        ((SplitTorus.characterCoordinateRingIso k (M.characterCongr M' g)).hom.hom f) =
      (M.torusPointsMulEquiv (t.comp g.weightEquiv.toAddMonoidHom.toMultiplicative)).ofConv f := by
  have hw : g.toHom.weightMap = g.weightEquiv.toLinearMap := LinearMap.ext fun x ↦ by simp
  rw [hom_characterCoordinateRingIso_characterCongr, ← BialgHom.mapDomain_apply_apply,
    mapDomain_torusPointsMulEquiv, hw]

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

/-- **A pinned isomorphism on the points of the tori.** The point of a homomorphism `t` on the
weights of `P'` goes to the point of the composite of `t` with `g`. -/
theorem IsPinnedIso.mapDomain_torusPoints (h : M.IsPinnedIso M' g e) {R : Type*} [CommSemiring R]
    [Algebra k R] (t : Multiplicative X' →* Rˣ) :
    BialgHom.mapDomain e.hom.hom (M'.torusPoints t) =
      M.torusPoints (t.comp g.weightEquiv.toAddMonoidHom.toMultiplicative) := by
  ext f
  rw [BialgHom.mapDomain_apply_apply, torusPoints_apply, torusPoints_apply,
    ← torusPointsMulEquiv_apply_characterCoordinateRingIso M M', ← CommHopfAlgCat.comp_apply,
    ← CommHopfAlgCat.comp_apply, h.hom_comp_coordinateMap]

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
