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
  coordinateMap_comp_hom : p'.torus.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' f.weightMap).toMultiplicative).comp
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
      M.torusPoints (t.comp f.weightMap.toAddMonoidHom.toMultiplicative) :=
  M.mapDomain_torusPoints M' h.coordinateMap_comp_hom t

/-- Pinned isomorphisms are pinned homomorphisms. -/
theorem IsPinnedIso.isPinnedHom {p' : Pinning k H' r} {M' : p'.torus.RootModel p'.borel b'}
    {g : P.Equiv P'} {e : H ≅ H'} (h : M.IsPinnedIso M' g e) : M.IsPinnedHom M' g.toHom e.hom where
  indexEquiv_mem_support_iff i := by
    classical
    rw [← h.map_base_eq]
    simp
  coordinateMap_comp_hom := h.coordinateMap_comp_hom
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
  indexEquiv_mem_support_iff i := by
    rw [RootPairing.Hom.comp_indexEquiv_apply, h'.indexEquiv_mem_support_iff,
      h.indexEquiv_mem_support_iff]
  coordinateMap_comp_hom := by
    have hc : (M.characterMap M'' (f'.comp f).weightMap).toMultiplicative =
        (M'.characterMap M'' f'.weightMap).toMultiplicative.comp
          (M.characterMap M' f.weightMap).toMultiplicative := by
      have hw : (f'.comp f).weightMap = f'.weightMap ∘ₗ f.weightMap := by ext; simp
      refine MonoidHom.ext fun x ↦ ?_
      simp [hw, -characterMap_comp_characterMap, ← M.characterMap_comp_characterMap M' M'']
    calc p''.torus.coordinateMap.hom.comp (φ ≫ φ').hom
      _ = (p''.torus.coordinateMap.hom.comp φ'.hom).comp φ.hom := by
        rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_assoc]
      _ = (MonoidAlgebra.mapDomainBialgHom k
            (M'.characterMap M'' f'.weightMap).toMultiplicative).comp
              (p'.torus.coordinateMap.hom.comp φ.hom) := by
        rw [h'.coordinateMap_comp_hom, BialgHom.comp_assoc]
      _ = _ := by
        rw [h.coordinateMap_comp_hom, hc, MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc]
  hom_mem_borel x hx := h'.hom_mem_borel _ (h.hom_mem_borel x hx)
  dualCotangentMap_simpleRootVector i j hij := by
    rw [RootPairing.Hom.comp_indexEquiv_apply] at hij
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
    (hφ.coordinateMap_comp_hom.trans hψ.coordinateMap_comp_hom.symm)) fun ⟨α, hα⟩ ↦ ?_
  obtain ⟨j, hj, rfl⟩ := (M'.isSimpleRoot_iff α).mp hα
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective j
  have hi := (hφ.indexEquiv_mem_support_iff i).mp hj
  rw [← M'.simpleRootVector_eq_rootVector ⟨_, hj⟩,
    hφ.dualCotangentMap_simpleRootVector ⟨i, hi⟩ _ rfl,
    hψ.dualCotangentMap_simpleRootVector ⟨i, hi⟩ _ rfl]

/-- **Pinned homomorphisms are equivariant.** Over a domain of characteristic zero, let `φ` be
pinned over a morphism `f` of root data that intertwines the actions of `q` on the two based root
data. Then `φ` intertwines the automorphisms of `q` in lifts of these actions to the pinned
groups. -/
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
