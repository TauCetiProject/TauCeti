/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness

/-!
# Homomorphisms of pinned groups over a morphism of root data

Let `G = Spec H` and `G' = Spec H'` be pinned reductive groups with root models for based root data
`(P, b)` and `(P', b')`. A morphism `f : P → P'` of root data maps the weights of `P` to those of
`P'`, so it corresponds to a homomorphism `T' → T` of the split maximal tori. A homomorphism
`G' → G`, given by `φ : H ⟶ H'` on coordinate rings, is *pinned over `f`* if it restricts to this
homomorphism of tori, maps the Borel subgroup of `G'` into that of `G` and matches the simple root
vectors, where `f` matches the simple roots (`TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom`).
The two groups may have different ranks.

The main example is the homomorphism of dual groups given by a central isogeny `G₁ → G₂` of
reductive groups with maximal tori `T₁ → T₂`. It is pinned over the inclusion `X_*(T₁) → X_*(T₂)`
of the cocharacter lattices.

Pinned homomorphisms contain the pinned isomorphisms and are closed under composition. Over a
domain of characteristic zero there is at most one over each `f`. So they are equivariant for lifts
of actions on the two based root data which `f` intertwines. The existence is not treated here.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.characterMap`: the homomorphism of the character lattices of
  the tori of two root models given by a morphism of the root data.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom`: homomorphisms of pinned groups over a morphism
  of root data.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.mapDomain_torusPoints`: the effect of a pinned
  homomorphism on the points of the tori.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.id` and
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.comp`: the category laws.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.isPinnedHom`: pinned isomorphisms are pinned
  homomorphisms.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.eq`: uniqueness of pinned homomorphisms.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.coordinate_hom_comp`: pinned homomorphisms are
  equivariant.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Theorem 6.1.16.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §§4.1 and 5.3.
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

/-- For an equivalence of root data this is the isomorphism `characterCongr`. -/
@[simp]
theorem characterMap_toHom {T' : SplitMaximalTorus k H' r} (M' : T'.RootModel B' b')
    (g : P.Equiv P') : M.characterMap M' g.toHom = M.characterCongr M' g := by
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

variable [Algebra.Smooth k H] [Algebra.Smooth k H'] [Algebra.Smooth k H'']
  {p : Pinning k H r} {p' : Pinning k H' r'} {p'' : Pinning k H'' r''}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')
  (M'' : p''.torus.RootModel p''.borel b'')

/-- **Pinned homomorphisms over a morphism of root data.** Let `M` and `M'` be root models on the
pinned groups `Spec H` and `Spec H'`, and let `f : P → P'` be a morphism of their root data. A
homomorphism `Spec H' → Spec H` with coordinate map `φ : H ⟶ H'` is pinned over `f` if `f` matches
the bases, `φ` acts on the characters of the tori as `f`, and the homomorphism maps the Borel
subgroup into the Borel subgroup and matches the simple root vectors. -/
structure IsPinnedHom (f : P.Hom P') (φ : H ⟶ H') : Prop where
  /-- The morphism of root data matches the bases. -/
  indexEquiv_mem_support_iff : ∀ i, f.indexEquiv i ∈ b'.support ↔ i ∈ b.support
  /-- The homomorphism restricts to the homomorphism of tori given by `f`. -/
  comp_coordinateMap : p'.torus.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' f).toMultiplicative).comp
      p.torus.coordinateMap.hom
  /-- The homomorphism maps the Borel subgroup into the Borel subgroup. -/
  hom_mem_borel : ∀ x ∈ p.borel, φ.hom x ∈ p'.borel
  /-- The differential matches the simple root vectors. -/
  dualCotangentMap_simpleRootVector : ∀ (i : b.support) (j : b'.support), f.indexEquiv i = j →
    Derivation.dualCotangentMap φ.hom (M'.simpleRootVector j) = M.simpleRootVector i

variable {M M' M''} {f : P.Hom P'} {f' : P'.Hom P''} {φ : H ⟶ H'} {φ' : H' ⟶ H''}

/-- **A pinned homomorphism on the points of the tori.** The point of a homomorphism `t` on the
weights of `P'` goes to the point of the composite of `t` with `f`. -/
theorem IsPinnedHom.mapDomain_torusPoints (h : M.IsPinnedHom M' f φ) {R : Type*} [CommSemiring R]
    [Algebra k R] (t : Multiplicative X' →* Rˣ) :
    BialgHom.mapDomain φ.hom (M'.torusPoints t) =
      M.torusPoints (t.comp f.weightMap.toAddMonoidHom.toMultiplicative) := by
  ext x
  rw [BialgHom.mapDomain_apply_apply, torusPoints_apply, torusPoints_apply,
    ← mapDomain_torusPointsMulEquiv M M', BialgHom.mapDomain_apply_apply, ← BialgHom.comp_apply,
    h.comp_coordinateMap, BialgHom.comp_apply]

/-- Pinned isomorphisms are pinned homomorphisms. -/
theorem IsPinnedIso.isPinnedHom {p' : Pinning k H' r} {M' : p'.torus.RootModel p'.borel b'}
    {g : P.Equiv P'} {e : H ≅ H'} (h : M.IsPinnedIso M' g e) : M.IsPinnedHom M' g.toHom e.hom where
  indexEquiv_mem_support_iff i := by
    classical
    rw [← h.map_base_eq]
    simp
  comp_coordinateMap := by
    have he := congrArg _root_.CommHopfAlgCat.Hom.hom h.hom_comp_coordinateMap
    rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
      SplitTorus.hom_characterCoordinateRingIso_hom] at he
    rw [characterMap_toHom, he]
    congr 1
  hom_mem_borel x := (h.hom_mem_borel_iff x).mpr
  dualCotangentMap_simpleRootVector := h.dualCotangentMap_simpleRootVector

variable (M) in
/-- The identity is pinned over the identity. -/
@[simp]
theorem IsPinnedHom.id : M.IsPinnedHom M (.id P) (𝟙 H) :=
  (IsPinnedIso.refl M).isPinnedHom

/-- The composite of pinned homomorphisms is pinned over the composite of the morphisms of root
data. -/
theorem IsPinnedHom.comp (h' : M'.IsPinnedHom M'' f' φ') (h : M.IsPinnedHom M' f φ) :
    M.IsPinnedHom M'' (f'.comp f) (φ ≫ φ') where
  indexEquiv_mem_support_iff i :=
    (h'.indexEquiv_mem_support_iff _).trans (h.indexEquiv_mem_support_iff i)
  comp_coordinateMap := by
    rw [_root_.CommHopfAlgCat.hom_comp, ← BialgHom.comp_assoc, h'.comp_coordinateMap,
      BialgHom.comp_assoc, h.comp_coordinateMap, ← BialgHom.comp_assoc,
      ← MonoidAlgebra.mapDomainBialgHom_comp, M.characterMap_comp M' M'']
    rfl
  hom_mem_borel x hx := h'.hom_mem_borel _ (h.hom_mem_borel x hx)
  dualCotangentMap_simpleRootVector i j hij := by
    have hi := (h.indexEquiv_mem_support_iff i).mpr i.property
    rw [_root_.CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp, LinearMap.comp_apply,
      h'.dualCotangentMap_simpleRootVector ⟨_, hi⟩ j hij,
      h.dualCotangentMap_simpleRootVector i _ rfl]

section CharZero

variable [IsDomain k] [CharZero k]

/-- **Uniqueness of pinned homomorphisms.** Over a domain of characteristic zero there is at most
one pinned homomorphism over each morphism of root data. -/
theorem IsPinnedHom.eq {ψ : H ⟶ H'} (hφ : M.IsPinnedHom M' f φ) (hψ : M.IsPinnedHom M' f ψ) :
    φ = ψ := by
  refine p'.hom_ext (_root_.CommHopfAlgCat.hom_ext
    (hφ.comp_coordinateMap.trans hψ.comp_coordinateMap.symm)) fun ⟨α, hα⟩ ↦ ?_
  obtain ⟨j, hj, rfl⟩ := (M'.isSimpleRoot_iff α).mp hα
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective j
  have hi := (hφ.indexEquiv_mem_support_iff i).mp hj
  rw [← M'.simpleRootVector_eq_rootVector ⟨_, hj⟩,
    hφ.dualCotangentMap_simpleRootVector ⟨i, hi⟩ _ rfl,
    hψ.dualCotangentMap_simpleRootVector ⟨i, hi⟩ _ rfl]

/-- **Pinned homomorphisms are equivariant.** Let `φ` be pinned over a morphism `f` of root data
that intertwines the actions of `q` on the two based root data. Then `φ` intertwines the
automorphisms of `q` in lifts of these actions to the pinned groups. -/
@[reassoc]
theorem IsPinnedHom.coordinate_hom_comp (h : M.IsPinnedHom M' f φ) {Q : Type*} [Monoid Q]
    {a : Q →* b.basedAut} {a' : Q →* b'.basedAut} (L : M.PinnedAction a) (L' : M'.PinnedAction a')
    {q : Q} (ha : (a' q : P'.Aut).toHom.comp f = f.comp (a q : P.Aut).toHom) :
    (L.coordinate q).asIso.hom ≫ φ = φ ≫ (L'.coordinate q).asIso.hom := by
  have h₁ := h.comp (L.isPinnedIso_coordinate q).isPinnedHom
  have h₂ := (L'.isPinnedIso_coordinate q).isPinnedHom.comp h
  rw [ha] at h₂
  exact h₁.eq h₂

end CharZero

end TauCeti.SplitMaximalTorus.RootModel
