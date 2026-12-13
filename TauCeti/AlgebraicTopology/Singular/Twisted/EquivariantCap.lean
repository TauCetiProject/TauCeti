/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.LinearYoneda
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Relative
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Cap
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Coordinates
public import TauCeti.AlgebraicTopology.Singular.Twisted.QuotientCovering
public import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor
import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Naturality

/-!
# Twisted homology of a quotient pair from an equivariant cap product

Let a group `G` act on a pair `(X, A)` with an equivariant embedding and on a space `Y`, let
`p₀ : X ⟶ Y` be equivariant, and let `φ` be a relative cocycle of degree `n` of `(X, A)` which is
semi-invariant for a character `χ : G →* kˣ` (`TopPair.IsSemiInvariantCocycle`). Capping with `φ`
and pushing forward along `p₀` is a chain map of complexes of representations

`C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]`

(`TopPair.singularChainsRepCap`). Suppose that `(X, A)` maps to a pair `(Q, Q₀)` by quotient
covering maps `X ⟶ Q` and `A ⟶ Q₀`, and that `Y ⟶ Z` is a quotient covering map, all for the
action of `G`. This file shows that any quasi-isomorphism `C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` of
complexes of representations, such as the equivariant cap product when it is one, computes for
every representation `D` of `G` the homology of `(Q, Q₀)` twisted by the local system `L_D`
associated to `D` as the homology of `Z` twisted by the local system associated to `D ⊗ k_χ`,
shifted by `n`:

`H_{q + n}(Q, Q₀; L_D) ≅ H_q(Z; L_{D ⊗ k_χ})`

(`TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`). For the trivial representation `D = k`
the local system `L_D` is the constant system `k`, which gives
`H_{q + n}(Q, Q₀; k) ≅ H_q(Z; L_{k_χ})`
(`TopPair.singularHomologyIsoTwistedHomologyOfQuasiIso`).

Both come from one chain map. Applying the tensor coinvariants `(D ⊗ -)_G` to any chain map
`f : C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` gives a chain map
`C(Q, Q₀; L_D) ⟶ C(Z; L_{D ⊗ k_χ})[n]` (`TopPair.coinvariantsTwistedChainMap`). On the source the
coinvariants are the relative chains of `(Q, Q₀)` twisted by `L_D`
(`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`). On the target they commute with the shift
(`HomologicalComplex.mapExtendIso`), and `(D ⊗ (k_χ ⊗ C(Y; k)))_G ≅ ((D ⊗ k_χ) ⊗ C(Y; k))_G` by the
associator (`Rep.tensorLeftCompCoinvariantsTensorObjIso`), which is the chain complex of `Z` twisted
by the local system associated to `D ⊗ k_χ`
(`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`). The free actions make both
complexes of representations projective, so when `f` is a quasi-isomorphism its tensor coinvariants
are a chain homotopy equivalence (`TopPair.homotopyEquivalences_coinvariantsTensor_map`), and so is
the chain map (`TopPair.homotopyEquivalences_coinvariantsTwistedChainMap`). The isomorphisms in
homology are induced by it, followed by the removal of the shift
(`HomologicalComplex.extendHomologyIso`). Since `Hom(-, N)` preserves chain homotopy equivalences,
the same chain map also gives, for every `k`-module `N`, the isomorphism in cohomology
`Hᵖ⁺ⁿ(Q, Q₀; L_D, N) ≅ Hᵖ(Z; L_{D ⊗ k_χ}, N)`
(`TopPair.twistedCohomologyIsoTwistedCohomologyOfQuasiIso`), with the shift removed by
`ChainComplex.linearYonedaObjExtendHomologyIso`.

The intended use is the Thom pair of a vector bundle `E' → B'` pulled back to the orientation double
cover `B'` of a real vector bundle `E → B`, with `G = ℤˣ` acting by the deck involution, `χ` the
sign character, `p₀` the projection, and `φ` a cocycle representing a Thom class of `E'` which the
deck involution negates. The equivariant cap product with `φ` is then a quasi-isomorphism
(`TauCeti.quasiIso_singularChainsRepCap_thomPair`), `(Q, Q₀)` is the Thom pair of `E` and `Z` is
`B`, and the isomorphism here with `D` trivial identifies `H_{q + r}(E, E₀; k)` with the homology of
`B` with coefficients in the local system associated to the representation
`Rep.of (Representation.ofLinearCharacter sign)` of `ℤˣ`. The orientation local system of `E` is
the local system associated to `Rep.ofDistribMulAction k ℤˣ k`
(`TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso`), so this becomes the Thom
isomorphism of `E` with orientation-twisted coefficients, over any commutative ring, once these two
sign representations are identified. Neither that identification nor the production of such a
cocycle `φ` is done in this file.

## Main definitions

* `TopPair.coinvariantsTwistedChainMap`: a chain map `C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` of
  complexes of representations gives a chain map `C(Q, Q₀; L_D) ⟶ C(Z; L_{D ⊗ k_χ})[n]`, which is
  a chain homotopy equivalence when the first one is a quasi-isomorphism
  (`TopPair.homotopyEquivalences_coinvariantsTwistedChainMap`).
* `TopPair.coinvariantsTwistedChainMapHomotopy`: homotopic equivariant chain maps give homotopic
  twisted chain maps.
* `TopPair.coinvariantsTwistedChainMap_naturality`: the chain maps
  `C(Q, Q₀; L_D) ⟶ C(Z; L_{D ⊗ k_χ})[n]` commute with the pushforwards along equivariant maps of
  the covers, when the equivariant chain maps they come from commute with the pushforwards.
* `TopPair.associatedLocalSystemTrivialIso_twistedChainComplex_inv_naturality_over`:
  reading relative chains with constant coefficients as chains twisted by the local system of a
  trivial representation commutes with the pushforwards along equivariant maps of the covers.
* `TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`: a quasi-isomorphism
  `C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` identifies `H_{q + n}(Q, Q₀; L_D)` with
  `H_q(Z; L_{D ⊗ k_χ})`.
* `TopPair.singularHomologyIsoTwistedHomologyOfQuasiIso`: the case of the trivial
  representation, `H_{q + n}(Q, Q₀; k) ≅ H_q(Z; L_{k_χ})`.
* `TopPair.twistedCohomologyIsoTwistedCohomologyOfQuasiIso`: a quasi-isomorphism
  `C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` identifies `Hᵖ⁺ⁿ(Q, Q₀; L_D, N)` with
  `Hᵖ(Z; L_{D ⊗ k_χ}, N)` for every `k`-module `N`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Sections II.4 and III.1.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace TopPair

variable {P' P : TopPair.{u}} {k : Type u} [CommRing k] {G : Type u} [Group G]
  [MulAction G P'.fst] [MulAction G P'.snd] {π : P' ⟶ P}
  (hfst : IsQuotientCoveringMap (Hom.fst π) G) (hsnd : IsQuotientCoveringMap (Hom.snd π) G)
  (hP : ∀ (g : G) x, P'.map (g • x) = g • P'.map x)
  {Y Z : TopCat.{u}} [MulAction G Y] {p : Y ⟶ Z} (hY : IsQuotientCoveringMap p G)
  (χ : G →* kˣ) {n : ℕ} (D : Rep.{u} k G)

/-- **The twisted chain map of a quotient pair induced by a shifted equivariant chain map.** Let
`G` act on a pair `(X, A)` and on a space `Y`, let `(X, A) ⟶ (Q, Q₀)` restrict to quotient covering
maps `X ⟶ Q` and `A ⟶ Q₀` and let `Y ⟶ Z` be a quotient covering map, all for the action of `G`. A
chain map `f : C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` of complexes of representations, for a character
`χ : G →* kˣ`, gives for every representation `D` of `G` a chain map
`C(Q, Q₀; L_D) ⟶ C(Z; L_{D ⊗ k_χ})[n]`, where `L_D` and `L_{D ⊗ k_χ}` are the local systems
associated to `D` and to `D ⊗ k_χ`. It is the tensor coinvariants `(D ⊗ f)_G`, read through the
identification of `(D ⊗ C(X, A; k))_G` with `C(Q, Q₀; L_D)`
(`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`), the commutation of the coinvariants with
the shift (`HomologicalComplex.mapExtendIso`), the associator
(`Rep.tensorLeftCompCoinvariantsTensorObjIso`) and the identification of
`((D ⊗ k_χ) ⊗ C(Y; k))_G` with `C(Z; L_{D ⊗ k_χ})`
(`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`). The main example of `f`
is the equivariant cap product `TopPair.singularChainsRepCap` with a semi-invariant relative
cocycle. -/
def coinvariantsTwistedChainMap
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n)) :
    P.twistedChainComplex (hfst.associatedLocalSystem k D) ⟶
      (LocalCoefficientSystem.twistedChainComplex
        (hY.associatedLocalSystem k (D ⊗ Rep.of (Representation.ofLinearCharacter χ)))).extend
        (ComplexShape.embeddingDownNatAdd n) :=
  haveI := hfst.toContinuousConstSMul
  haveI := hsnd.toContinuousConstSMul
  haveI := hY.toContinuousConstSMul
  (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).inv ≫
    (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f ≫
    (HomologicalComplex.mapExtendIso _ _ (ComplexShape.embeddingDownNatAdd n)).hom ≫
    ((ComplexShape.embeddingDownNatAdd n).extendFunctor _).map
      ((Functor.mapHomologicalComplexCompIso
          (Rep.tensorLeftCompCoinvariantsTensorObjIso D
            (Rep.of (Representation.ofLinearCharacter χ))) _).app
          (TauCeti.singularChainsRep k Y G) ≪≫
        hY.coinvariantsTensorSingularChainsRepIsoTwisted k
          (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom

/-- The chain map `coinvariantsTwistedChainMap` is the tensor coinvariants `(D ⊗ f)_G`, between the
identification of `(D ⊗ C(X, A; k))_G` with `C(Q, Q₀; L_D)` and the identification of
`(D ⊗ (k_χ ⊗ C(Y; k))[n])_G` with `C(Z; L_{D ⊗ k_χ})[n]`. -/
theorem coinvariantsTwistedChainMap_def
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n)) :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    haveI := hY.toContinuousConstSMul
    coinvariantsTwistedChainMap hfst hsnd hP hY χ D f =
      (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).inv ≫
        (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f ≫
        (HomologicalComplex.mapExtendIso _ _ (ComplexShape.embeddingDownNatAdd n)).hom ≫
        ((ComplexShape.embeddingDownNatAdd n).extendFunctor _).map
          ((Functor.mapHomologicalComplexCompIso
              (Rep.tensorLeftCompCoinvariantsTensorObjIso D
                (Rep.of (Representation.ofLinearCharacter χ))) _).app
              (TauCeti.singularChainsRep k Y G) ≪≫
            hY.coinvariantsTensorSingularChainsRepIsoTwisted k
              (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom :=
  (rfl)

/-- **Equivariantly homotopic chain maps induce homotopic twisted chain maps.** Under the
hypotheses of `TopPair.coinvariantsTwistedChainMap`, a homotopy between chain maps
`f f' : C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` of complexes of representations gives a homotopy between
the chain maps `C(Q, Q₀; L_D) ⟶ C(Z; L_{D ⊗ k_χ})[n]` they induce: the tensor coinvariants are an
additive functor. -/
def coinvariantsTwistedChainMapHomotopy
    {f f' : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n)}
    (h : _root_.Homotopy f f') :
    _root_.Homotopy (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f)
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f') :=
  ((((Rep.coinvariantsTensor k G).obj D).mapHomotopy h).compRight _).compLeft _

/-- **A shifted equivariant quasi-isomorphism induces a twisted chain homotopy equivalence.** Under
the hypotheses of `TopPair.coinvariantsTwistedChainMap`, if `f` is a quasi-isomorphism then the
chain map `C(Q, Q₀; L_D) ⟶ C(Z; L_{D ⊗ k_χ})[n]` is a chain homotopy equivalence: the free actions
make both complexes projective, so the tensor coinvariants of `f` are a chain homotopy equivalence
(`TopPair.homotopyEquivalences_coinvariantsTensor_map`), and the other factors are isomorphisms. -/
theorem homotopyEquivalences_coinvariantsTwistedChainMap
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] :
    HomologicalComplex.homotopyEquivalences _ _
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f) := by
  have := hY.toContinuousConstSMul
  have := hY.isCancelSMul
  exact MorphismProperty.comp_mem _ _ _ (.of_isIso _) <| MorphismProperty.comp_mem _ _ _
    (P'.homotopyEquivalences_coinvariantsTensor_map k hfst hsnd hP D f) <|
      MorphismProperty.comp_mem _ _ _ (.of_isIso _) (.of_isIso _)

/-- **Twisted homology of a quotient pair from a shifted twisted quasi-isomorphism.** Let `G` act
on a pair `(X, A)` and on a space `Y`, let `(X, A) ⟶ (Q, Q₀)` restrict to quotient covering maps
`X ⟶ Q` and `A ⟶ Q₀` and let `Y ⟶ Z` be a quotient covering map, all for the action of `G`. A
quasi-isomorphism `f : C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` of complexes of representations, for a
character `χ : G →* kˣ`, gives for every representation `D` of `G`
`H_{q + n}(Q, Q₀; L_D) ≅ H_q(Z; L_{D ⊗ k_χ})`, where `L_D` and `L_{D ⊗ k_χ}` are the local systems
associated to `D` and to `D ⊗ k_χ`. It is induced by the chain homotopy equivalence
`TopPair.coinvariantsTwistedChainMap`. The main example of `f` is the equivariant cap product
`TopPair.singularChainsRepCap` with a semi-invariant relative cocycle. -/
def twistedHomologyIsoTwistedHomologyOfQuasiIso
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    P.twistedHomology (hfst.associatedLocalSystem k D) (q + n) ≅
      LocalCoefficientSystem.twistedHomology
        (hY.associatedLocalSystem k (D ⊗ Rep.of (Representation.ofLinearCharacter χ))) q :=
  haveI : QuasiIso (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (homotopyEquivalences_coinvariantsTwistedChainMap hfst hsnd hP hY χ D f)
  asIso (HomologicalComplex.homologyMap (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f)
      (q + n)) ≪≫
    HomologicalComplex.extendHomologyIso _ (ComplexShape.embeddingDownNatAdd n)
      (ComplexShape.embeddingDownNatAdd_f n q)

/-- The isomorphism `twistedHomologyIsoTwistedHomologyOfQuasiIso` is the map induced in homology
by `coinvariantsTwistedChainMap`, followed by the removal of the shift. -/
theorem twistedHomologyIsoTwistedHomologyOfQuasiIso_hom
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    (twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ D f q).hom =
      HomologicalComplex.homologyMap (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f) (q + n) ≫
        (HomologicalComplex.extendHomologyIso _ (ComplexShape.embeddingDownNatAdd n)
          (ComplexShape.embeddingDownNatAdd_f n q)).hom :=
  (rfl)

/-- **Homology of a quotient pair from a shifted twisted quasi-isomorphism.** Under the hypotheses
of `TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`, the relative singular homology of
`(Q, Q₀)` with coefficients in `k` is the homology of `Z` twisted by the local system associated to
the one-dimensional representation `k_χ`, shifted by `n`: `H_{q + n}(Q, Q₀; k) ≅ H_q(Z; L_{k_χ})`.
It is the case of the trivial representation `D = k`, whose associated local system is the constant
system `k` (`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`). -/
def singularHomologyIsoTwistedHomologyOfQuasiIso
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    P.singularHomology (ModuleCat.of k k) (q + n) ≅
      LocalCoefficientSystem.twistedHomology
        (hY.associatedLocalSystem k (Rep.of (Representation.ofLinearCharacter χ))) q :=
  (P.twistedHomologyConstantIso (ModuleCat.of k k) (q + n)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (q + n)).mapIso
      (P.twistedChainComplexCoefficientIso (hfst.associatedLocalSystemTrivialIso k k).symm) ≪≫
    twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ (Rep.trivial k G k) f q ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapIso
      (LocalCoefficientSystem.twistedChainComplexCoefficientIso
        ((hY.associatedLocalSystemFunctor k).mapIso
          (λ_ (Rep.of (Representation.ofLinearCharacter χ)))))

/-- The isomorphism `singularHomologyIsoTwistedHomologyOfQuasiIso` is
`twistedHomologyIsoTwistedHomologyOfQuasiIso` for the trivial representation `k`, between the
identification of the constant system `k` with the local system associated to `k` and the left
unitor `k ⊗ k_χ ≅ k_χ`. -/
theorem singularHomologyIsoTwistedHomologyOfQuasiIso_def
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    singularHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ f q =
      (P.twistedHomologyConstantIso (ModuleCat.of k k) (q + n)).symm ≪≫
        (HomologicalComplex.homologyFunctor _ _ (q + n)).mapIso
          (P.twistedChainComplexCoefficientIso (hfst.associatedLocalSystemTrivialIso k k).symm) ≪≫
        twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ (Rep.trivial k G k) f q ≪≫
        (HomologicalComplex.homologyFunctor _ _ q).mapIso
          (LocalCoefficientSystem.twistedChainComplexCoefficientIso
            ((hY.associatedLocalSystemFunctor k).mapIso
              (λ_ (Rep.of (Representation.ofLinearCharacter χ))))) :=
  (rfl)

/-- **Twisted cohomology of a quotient pair from a shifted twisted quasi-isomorphism.** Under the
hypotheses of `TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`, a quasi-isomorphism
`f : C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` of complexes of representations gives for every
representation `D` of `G` and every `k`-module `N` the isomorphism
`Hᵖ⁺ⁿ(Q, Q₀; L_D, N) ≅ Hᵖ(Z; L_{D ⊗ k_χ}, N)` of cohomology with values in `N`. The chain map
`TopPair.coinvariantsTwistedChainMap` is a chain homotopy equivalence, and `Hom(-, N)` preserves
chain homotopy equivalences, so no hypothesis on `N` is needed; the shift is removed by
`ChainComplex.linearYonedaObjExtendHomologyIso`. -/
def twistedCohomologyIsoTwistedCohomologyOfQuasiIso
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (N : ModuleCat.{u} k) (q : ℕ) :
    P.twistedCohomology (hfst.associatedLocalSystem k D) k N (q + n) ≅
      LocalCoefficientSystem.twistedCohomology k N
        (hY.associatedLocalSystem k (D ⊗ Rep.of (Representation.ofLinearCharacter χ))) q :=
  haveI : QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f).op) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (TauCeti.ChainComplex.homotopyEquivalences_linearYonedaFunctor_map k N
        (homotopyEquivalences_coinvariantsTwistedChainMap hfst hsnd hP hY χ D f))
  (asIso (HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f).op) (q + n))).symm ≪≫
    _root_.ChainComplex.linearYonedaObjExtendHomologyIso N _ (ComplexShape.embeddingDownNatAdd n)
      (ComplexShape.embeddingDownNatAdd_f n q)

/-- The inverse of `twistedCohomologyIsoTwistedCohomologyOfQuasiIso` is the removal of the shift,
followed by the map induced in cohomology by precomposition with `coinvariantsTwistedChainMap`. -/
theorem twistedCohomologyIsoTwistedCohomologyOfQuasiIso_inv
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (N : ModuleCat.{u} k) (q : ℕ) :
    (twistedCohomologyIsoTwistedCohomologyOfQuasiIso hfst hsnd hP hY χ D f N q).inv =
      (_root_.ChainComplex.linearYonedaObjExtendHomologyIso N _
        (ComplexShape.embeddingDownNatAdd n) (ComplexShape.embeddingDownNatAdd_f n q)).inv ≫
        HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
          (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f).op) (q + n) :=
  (rfl)


section Naturality

variable {Q' Q : TopPair.{u}} [MulAction G Q'.fst] [MulAction G Q'.snd] {ψ : Q' ⟶ Q}
  (hfst' : IsQuotientCoveringMap (Hom.fst ψ) G) (hsnd' : IsQuotientCoveringMap (Hom.snd ψ) G)
  (hQ : ∀ (g : G) x, Q'.map (g • x) = g • Q'.map x)
  {Y' Z' : TopCat.{u}} [MulAction G Y'] {p' : Y' ⟶ Z'} (hY' : IsQuotientCoveringMap p' G)
  (e : P'.fst ⟶ Q'.fst) (he : ∀ (g : G) x, e (g • x) = g • e x) (b : P ⟶ Q)
  (hb : Hom.fst π ≫ Hom.fst b = e ≫ Hom.fst ψ)
  (y : Y ⟶ Y') (hy : ∀ (g : G) x, y (g • x) = g • y x) (z : Z ⟶ Z') (hz : p ≫ z = y ≫ p')
  (γ : haveI := hY.toContinuousConstSMul
    haveI := hY'.toContinuousConstSMul
    TauCeti.singularChainsRep k Y G ⟶ TauCeti.singularChainsRep k Y' G)
  (hγ : ∀ m c, (γ.f m).hom c = ((singularChains k).map y).f m c)

include hγ in
/-- On the shifted target of `TopPair.coinvariantsTwistedChainMap`, the tensor coinvariants of the
equivariant pushforward along `y` read, through the associator and the identification of
coinvariant chains with twisted chains, as the twisted pushforward along `z`. -/
private theorem coinvariantsTensor_map_tensorLeft_map_comp_isoTwisted_hom :
    haveI := hY.toContinuousConstSMul
    haveI := hY'.toContinuousConstSMul
    (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
          γ) ≫
        ((Functor.mapHomologicalComplexCompIso
            (Rep.tensorLeftCompCoinvariantsTensorObjIso D
              (Rep.of (Representation.ofLinearCharacter χ))) _).app
            (TauCeti.singularChainsRep k Y' G) ≪≫
          hY'.coinvariantsTensorSingularChainsRepIsoTwisted k
            (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom =
      ((Functor.mapHomologicalComplexCompIso
            (Rep.tensorLeftCompCoinvariantsTensorObjIso D
              (Rep.of (Representation.ofLinearCharacter χ))) _).app
            (TauCeti.singularChainsRep k Y G) ≪≫
          hY.coinvariantsTensorSingularChainsRepIsoTwisted k
            (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom ≫
        hY.associatedTwistedChainMap hY' k (φ := MonoidHom.id G) y hy z hz
          (𝟙 (D ⊗ Rep.of (Representation.ofLinearCharacter χ))) := by
  have := hY.toContinuousConstSMul
  have := hY'.toContinuousConstSMul
  -- `γ` is the pushforward along `y`, read as a chain map along the identity of `G`.
  have hγ' : γ = singularChainsRepResMap k (φ := MonoidHom.id G) y hy :=
    HomologicalComplex.hom_ext _ _ fun m ↦ Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun c ↦ (hγ m c).trans (singularChainsRepResMap_f_hom_apply k y hy m c).symm))
  have h := hY.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over hY' k
    (φ := MonoidHom.id G) y hy z hz (A := D ⊗ Rep.of (Representation.ofLinearCharacter χ))
    (D := D ⊗ Rep.of (Representation.ofLinearCharacter χ)) (𝟙 _)
  have hn := (Functor.mapHomologicalComplexCompIso (Rep.tensorLeftCompCoinvariantsTensorObjIso D
    (Rep.of (Representation.ofLinearCharacter χ))) (ComplexShape.down ℕ)).hom.naturality γ
  rw [Functor.comp_map] at hn
  -- The associator moves `γ` to the coinvariants for `D ⊗ k_χ`, which are the change of groups
  -- along the identity of `G`, where the naturality of the absolute identification applies.
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, reassoc_of% hn,
    ← MonoidHom.coinvariantsTensorChainMap_id γ, hγ', h, Category.assoc]

include hγ in
/-- **Naturality of the twisted chain map of a quotient pair.** Let `(X, A) ⟶ (B, B₀)`,
`(X', A') ⟶ (B', B'₀)`, `Y ⟶ Z` and `Y' ⟶ Z'` be quotient covers for actions of `G`, let
`e : X ⟶ X'` be equivariant and lie over a map of pairs `b : (B, B₀) ⟶ (B', B'₀)`, and let
`y : Y ⟶ Y'` be equivariant and lie over `z : Z ⟶ Z'`. Let `α : C(X, A; k) ⟶ C(X', A'; k)` and
`γ : C(Y; k) ⟶ C(Y'; k)` be equivariant chain maps pushing the classes of chains forward along `e`
and along `y`, and let `f : C(X, A; k) ⟶ (k_χ ⊗ C(Y; k))[n]` and
`f' : C(X', A'; k) ⟶ (k_χ ⊗ C(Y'; k))[n]` be chain maps of complexes of representations with
`α ≫ f' = f ≫ (k_χ ⊗ γ)[n]`, such as equivariant cap products with cocycles related by pull-back
along `e`. Then the twisted chain maps they induce
(`TopPair.coinvariantsTwistedChainMap`) commute with the pushforwards: the relative pushforward
`C(B, B₀; L_D) ⟶ C(B', B'₀; L_D)` along `b` and the pushforward
`C(Z; L_{D ⊗ k_χ})[n] ⟶ C(Z'; L_{D ⊗ k_χ})[n]` along `z`, each after the comparison of the local
system associated to `D ⊗ k_χ` or `D` with its pull-back
(`IsQuotientCoveringMap.associatedLocalSystemMapOver`). -/
@[reassoc]
theorem coinvariantsTwistedChainMap_naturality
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    (f' : haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      haveI := hY'.toContinuousConstSMul
      Q'.singularChainsRep k G hQ ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y' G)).extend (ComplexShape.embeddingDownNatAdd n))
    (α : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶ Q'.singularChainsRep k G hQ)
    (hα : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      P'.singularChainsRepπ k G hP ≫ α =
        singularChainsRepResMap k (φ := MonoidHom.id G) e he ≫ Q'.singularChainsRepπ k G hQ)
    (hf : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      haveI := hY'.toContinuousConstSMul
      α ≫ f' = f ≫ HomologicalComplex.extendMap
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
          γ)
        (ComplexShape.embeddingDownNatAdd n)) :
    coinvariantsTwistedChainMap hfst hsnd hP hY χ D f ≫
        HomologicalComplex.extendMap
          (hY.associatedTwistedChainMap hY' k (φ := MonoidHom.id G) y hy z hz
            (𝟙 (D ⊗ Rep.of (Representation.ofLinearCharacter χ))))
          (ComplexShape.embeddingDownNatAdd n) =
      P.twistedChainComplexCoefficientMap
          (hfst.associatedLocalSystemMapOver k hfst' (φ := MonoidHom.id G) e he (Hom.fst b) hb
            (𝟙 D)) ≫
        twistedChainComplexMap b (hfst'.associatedLocalSystem k D) ≫
        coinvariantsTwistedChainMap hfst' hsnd' hQ hY' χ D f' := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  have := hY.toContinuousConstSMul
  have := hfst'.toContinuousConstSMul
  have := hsnd'.toContinuousConstSMul
  have := hY'.toContinuousConstSMul
  -- The relative identification carries the pushforward along `b` to the coinvariants of `α`.
  have hA := coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over k hfst hsnd hP D
    hfst' hsnd' hQ (θ := MonoidHom.id G) e he b hb (𝟙 D) α hα
  rw [MonoidHom.coinvariantsTensorChainMap_id] at hA
  rw [coinvariantsTwistedChainMap_def, coinvariantsTwistedChainMap_def,
    reassoc_of% (Iso.eq_inv_comp _).2 hA.symm, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    hf, Functor.map_comp_assoc, HomologicalComplex.mapExtendIso_hom_naturality_assoc,
    ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map]
  simp only [Category.assoc]
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    coinvariantsTensor_map_tensorLeft_map_comp_isoTwisted_hom (hγ := hγ)]

omit [MulAction G P'.snd] [MulAction G Q'.snd] in
/-- **Naturality of the constant coefficients of a quotient pair as the local system of the
trivial representation.** Let `(X, A) ⟶ (B, B₀)` and `(X', A') ⟶ (B', B'₀)` be quotient covers for
actions of `G`, and let `e : X ⟶ X'` be equivariant and lie over a map of pairs
`b : (B, B₀) ⟶ (B', B'₀)`. Reading the relative chains of `(B', B'₀)` with coefficients in a
`k`-module `M` as chains twisted by the local system `L_M` of the trivial representation on `M`
(`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`), the push-forward along `b` is the
push-forward of twisted chains along `b`, after the comparison of `L_M` on `(B, B₀)` with its
pull-back along `b` induced by `e` (`IsQuotientCoveringMap.associatedLocalSystemMapOver`). -/
@[reassoc]
theorem associatedLocalSystemTrivialIso_twistedChainComplex_inv_naturality_over
    (M : Type u) [AddCommGroup M] [Module k M] :
    singularChainComplexMap b (ModuleCat.of k M) ≫ (Q.twistedChainComplexConstantIso
        (ModuleCat.of k M)).inv ≫
      (Q.twistedChainComplexCoefficientIso (hfst'.associatedLocalSystemTrivialIso k M)).inv =
    (P.twistedChainComplexConstantIso (ModuleCat.of k M)).inv ≫
      (P.twistedChainComplexCoefficientIso (hfst.associatedLocalSystemTrivialIso k M)).inv ≫
      P.twistedChainComplexCoefficientMap (hfst.associatedLocalSystemMapOver k hfst'
        (φ := MonoidHom.id G) e he (Hom.fst b) hb (𝟙 (Rep.trivial k G M))) ≫
      twistedChainComplexMap b (hfst'.associatedLocalSystem k (Rep.trivial k G M)) := by
  rw [twistedChainComplexConstantIso_inv_pair_naturality_assoc,
    twistedChainComplexCoefficientIso_inv, twistedChainComplexCoefficientIso_inv,
    twistedChainComplexMap_naturality, ← twistedChainComplexCoefficientMap_comp_assoc,
    ← twistedChainComplexCoefficientMap_comp_assoc]
  refine congrArg (fun η ↦ _ ≫ P.twistedChainComplexCoefficientMap η ≫ _) ?_
  have h := hfst.associatedLocalSystemTrivialIso_hom_naturality_over k M hfst' (φ := MonoidHom.id G)
    e he (Hom.fst b) hb
  rw [IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso_hom] at h
  rw [Iso.eq_inv_comp, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  -- The identities of `Rep.res (MonoidHom.id G) (Rep.trivial k G M)` and of `Rep.trivial k G M`
  -- agree by definition (`Rep.res_id`); `rw` cannot use that lemma, as the morphism's type
  -- depends on the object.
  rfl

end Naturality

end TopPair
