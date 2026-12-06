/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Singular.EilenbergZilber

/-!
# Cross products in singular cohomology

The external product sends classes on `X` and `Y` to a class on `X × Y`. It uses the
Alexander–Whitney map with a coefficient pairing `M ⊗ N ⟶ P`, and is natural in both spaces.
Pulling it back along the diagonal gives the cup product. Equivalently, the external product
is the cup product of the pullbacks along the two projections; along any other coefficient
morphism `u`, that cup product is the external product followed by the coefficient change induced
by `u` (`TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross`).

The Eilenberg–Zilber isomorphism identifies cohomology of the product with cohomology of
`Hom(C(X; R) ⊗ C(Y; S), P)`. Under this isomorphism the external product is represented by
the tensor product of cocycles. This comparison uses the shuffle–Alexander–Whitney chain
homotopy; it does not assert a Künneth decomposition of cohomology.

The Kronecker pairing of the external product with the homology cross product is the product of
the Kronecker pairings, `⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)`
(`TopCat.singularHomologyCross_comp_singularKronecker_singularCross`), and it vanishes when the
degrees of `a` and `x` differ
(`TopCat.singularHomologyCross_comp_singularKronecker_singularCross_of_ne`).  Under
Eilenberg–Zilber both cross products are represented by tensor products, so this is the
algebraic identity `ChainComplex.homologyCross_comp_kronecker_cup`.

For any commutative ring `k` of coefficients, it follows that the cup product of the pullbacks
along the two projections satisfies `⟨pr₁^* a ⌣ pr₂^* b, x × y⟩ = ⟨a, x⟩ ⟨b, y⟩`, where the
homology cross product `x × y ∈ Hₙ(X × Y; k)` is read with coefficients `k` instead of `k ⊗ k`
(`TopCat.singularKronecker_singularCup_fst_snd_singularHomologyCross`). This detects nonzero cup
products on products of spaces over any commutative ring, without a Künneth isomorphism.

A class pulled back along the second projection `pr₂ : X × Y → Y` evaluates to zero on every cross
product `a × b` whose first factor `a` has positive degree
(`TopCat.singularKronecker_singularCohomologyMap_snd_singularHomologyCrossBilinear_eq_zero`):
`⟨pr₂^* ψ, a × b⟩ = ⟨ψ, pr₂_*(a × b)⟩`, and `pr₂_*(a × b) = 0`. For instance, on `S¹ × Y`, every
class pulled back from `Y` vanishes on the summand `[S¹] × H₁(Y)` of `H₂(S¹ × Y)`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2, for cross products and the diagonal formula.
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953).

The construction uses `TauCeti.ChainComplex.cup`, and the comparison uses
`TopCat.eilenbergZilberHomotopyEquiv` and `HomotopyEquiv.linearYonedaFunctorMap`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

universe w v u

namespace TauCeti

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  (k : Type*) {R S M N P : C}

section CrossProduct

variable [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- The bilinear external product in singular cohomology, induced by the Alexander–Whitney
map and the coefficient pairing `μ`. -/
def singularCross (X Y : TopCat.{w}) (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    X.singularCohomology R k M p →ₗ[k] Y.singularCohomology S k N q →ₗ[k]
      (X ⊗ Y).singularCohomology (R ⊗ S) k P n :=
  ChainComplex.cup k (TopCat.alexanderWhitney X Y R S) μ p q n h

/-- The external product is the cohomology cup product along Alexander–Whitney. -/
lemma singularCross_def (X Y : TopCat.{w}) (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n) :
    singularCross k X Y μ p q n h =
      ChainComplex.cup k (TopCat.alexanderWhitney X Y R S) μ p q n h :=
  (rfl)

/-- The external product of classes of cocycles is represented by their tensor cochain
precomposed with the Alexander–Whitney map. -/
@[simp]
lemma singularCross_homologyπ (X Y : TopCat.{w}) (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n)
    (a : (X.singularCochainComplex R k M).cycles p)
    (b : (Y.singularCochainComplex S k N).cycles q) :
    singularCross k X Y μ p q n h ((X.singularCochainComplex R k M).homologyπ p a)
        ((Y.singularCochainComplex S k N).homologyπ q b) =
      ((X ⊗ Y).singularCochainComplex (R ⊗ S) k P).homologyπ n
        (ChainComplex.cupCycles k (TopCat.alexanderWhitney X Y R S) μ p q n h a b) :=
  ChainComplex.cup_homologyπ _ _ _ _ _ _ _ _

/-- External products commute with pullback along a product of continuous maps. -/
lemma singularCross_naturality {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (a : X'.singularCohomology R k M p) (b : Y'.singularCohomology S k N q) :
    singularCross k X Y μ p q n h (TopCat.singularCohomologyMap f p a)
        (TopCat.singularCohomologyMap g q b) =
      TopCat.singularCohomologyMap (f ⊗ₘ g) n (singularCross k X' Y' μ p q n h a b) :=
  ChainComplex.cup_naturality _ μ _ _ _ _ (TopCat.alexanderWhitney_naturality f g R S)
    p q n h a b

/-- Pulling the external product back along the diagonal gives the cup product. -/
lemma singularCross_diagonal (X : TopCat.{w}) (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : X.singularCohomology S k N q) :
    TopCat.singularCohomologyMap (lift (𝟙 X) (𝟙 X)) n
        (singularCross k X X μ p q n h a b) =
      X.singularCup k (𝟙 (R ⊗ S)) μ p q n h a b := by
  simpa [singularCross_def, singularCup_def, alexanderWhitneyDiagonal_def] using
    (ChainComplex.cup_precomp (TopCat.alexanderWhitney X X R S) μ
      (SSet.chainComplexMap (TopCat.toSSet.map (lift (𝟙 X) (𝟙 X))) (R ⊗ S))
      p q n h a b).symm

/-- The external product is the cup product of pullbacks along the two projections. -/
lemma singularCross_eq_singularCup (X Y : TopCat.{w}) (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    singularCross k X Y μ p q n h a b =
      (X ⊗ Y).singularCup k (𝟙 (R ⊗ S)) μ p q n h
        (TopCat.singularCohomologyMap (fst X Y) p a)
        (TopCat.singularCohomologyMap (snd X Y) q b) := by
  have hdiag : lift (𝟙 (X ⊗ Y)) (𝟙 (X ⊗ Y)) ≫ (fst X Y ⊗ₘ snd X Y) = 𝟙 (X ⊗ Y) := by
    ext <;> simp
  have hD := TopCat.alexanderWhitney_naturality (fst X Y) (snd X Y) R S
  have hD' : TopCat.alexanderWhitney X Y R S =
      (X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (R ⊗ S)) ≫
        HomologicalComplex.tensorHom
          (SSet.chainComplexMap (TopCat.toSSet.map (fst X Y)) R)
          (SSet.chainComplexMap (TopCat.toSSet.map (snd X Y)) S) := by
    rw [alexanderWhitneyDiagonal_def, (SSet.chainComplexFunctor C).map_id]
    simp only [NatTrans.id_app, Category.id_comp, Category.assoc]
    -- The singular-chain tensor notation is Mathlib's totalized tensor morphism.
    have hD'' : SSet.chainComplexMap (TopCat.toSSet.map (fst X Y ⊗ₘ snd X Y)) (R ⊗ S) ≫
        TopCat.alexanderWhitney X Y R S =
      TopCat.alexanderWhitney (X ⊗ Y) (X ⊗ Y) R S ≫
        HomologicalComplex.tensorHom
          (SSet.chainComplexMap (TopCat.toSSet.map (fst X Y)) R)
          (SSet.chainComplexMap (TopCat.toSSet.map (snd X Y)) S) := hD
    rw [← hD'']
    rw [← Category.assoc, ← ((SSet.chainComplexFunctor C).obj (R ⊗ S)).map_comp,
      ← TopCat.toSSet.map_comp, hdiag, TopCat.toSSet.map_id,
      ((SSet.chainComplexFunctor C).obj (R ⊗ S)).map_id, Category.id_comp]
  simpa [singularCross_def, singularCup_def] using
    (ChainComplex.cup_naturality (TopCat.alexanderWhitney X Y R S) μ
      ((X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (R ⊗ S))) (𝟙 _) _ _
      (by simpa using hD') p q n h a b).symm

/-- The cup product, along a coefficient morphism `u : T ⟶ R ⊗ S`, of the pullbacks of `a` and `b`
along the two projections is the external product `a × b` followed by the coefficient change
`Hⁿ(X × Y; R ⊗ S, P) ⟶ Hⁿ(X × Y; T, P)` induced by `u`. For coefficients in a commutative ring `k`,
`R = S = T = k` and `u = (λ_ _).inv`, this identifies `pr₁^* a ⌣ pr₂^* b` with `a × b`. -/
lemma singularCup_fst_snd_eq_homologyMap_singularCross (X Y : TopCat.{w}) {T : C}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    (X ⊗ Y).singularCup k u μ p q n h (TopCat.singularCohomologyMap (fst X Y) p a)
        (TopCat.singularCohomologyMap (snd X Y) q b) =
      homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k P).map
        (((SSet.chainComplexFunctor C).map u).app (TopCat.toSSet.obj (X ⊗ Y))).op) n
        (singularCross k X Y μ p q n h a b) := by
  rw [TopCat.singularCup_eq_homologyMap_singularCup, singularCross_eq_singularCup]

end CrossProduct

section EilenbergZilber

variable [Ring k] [Linear k C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

/-- The Eilenberg–Zilber isomorphism on cohomology with arbitrary target coefficients `P`.
Its forward map is pullback along the shuffle map, and its inverse is pullback along
Alexander–Whitney. -/
def singularEilenbergZilberCohomologyIso (X Y : TopCat.{w}) (R S P : C) (n : ℕ) :
    (X ⊗ Y).singularCohomology (R ⊗ S) k P n ≅
      (_root_.ChainComplex.linearYonedaObj
        (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X).chainComplex R)
          ((TopCat.toSSet.obj Y).chainComplex S)) k P).homology n :=
  (_root_.HomotopyEquiv.linearYonedaFunctorMap k P
    (TopCat.eilenbergZilberHomotopyEquiv X Y R S).symm).toHomologyIso n

/-- The forward Eilenberg–Zilber comparison is induced by precomposition with the shuffle map. -/
@[simp]
lemma singularEilenbergZilberCohomologyIso_hom (X Y : TopCat.{w}) (R S P : C) (n : ℕ) :
    (singularEilenbergZilberCohomologyIso k X Y R S P n).hom =
      homologyMap
        (K := (X ⊗ Y).singularCochainComplex (R ⊗ S) k P)
        (L := _root_.ChainComplex.linearYonedaObj
          (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X).chainComplex R)
            ((TopCat.toSSet.obj Y).chainComplex S)) k P)
        ((ChainComplex.linearYonedaFunctor k P).map (TopCat.shuffle X Y R S).op) n := by
  simp only [singularEilenbergZilberCohomologyIso, _root_.HomotopyEquiv.toHomologyIso,
    _root_.HomotopyEquiv.linearYonedaFunctorMap_hom, _root_.HomotopyEquiv.symm_hom,
    TopCat.eilenbergZilberHomotopyEquiv_inv]
  rfl

/-- The inverse Eilenberg–Zilber comparison is induced by precomposition with Alexander–Whitney. -/
@[simp]
lemma singularEilenbergZilberCohomologyIso_inv (X Y : TopCat.{w}) (R S P : C) (n : ℕ) :
    (singularEilenbergZilberCohomologyIso k X Y R S P n).inv =
      homologyMap
        (K := _root_.ChainComplex.linearYonedaObj
          (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X).chainComplex R)
            ((TopCat.toSSet.obj Y).chainComplex S)) k P)
        (L := (X ⊗ Y).singularCochainComplex (R ⊗ S) k P)
        ((ChainComplex.linearYonedaFunctor k P).map
          (TopCat.alexanderWhitney X Y R S).op) n := by
  simp only [singularEilenbergZilberCohomologyIso, _root_.HomotopyEquiv.toHomologyIso,
    _root_.HomotopyEquiv.linearYonedaFunctorMap_inv, _root_.HomotopyEquiv.symm_inv,
    TopCat.eilenbergZilberHomotopyEquiv_hom]
  rfl

/-- The Eilenberg–Zilber comparison commutes with pullback along maps in both spaces. -/
@[reassoc]
lemma singularEilenbergZilberCohomologyIso_hom_naturality
    {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (R S P : C) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R ⊗ S) (k := k) (M := P) (f ⊗ₘ g) n ≫
        (singularEilenbergZilberCohomologyIso k X Y R S P n).hom =
      (singularEilenbergZilberCohomologyIso k X' Y' R S P n).hom ≫
        homologyMap
          (K := _root_.ChainComplex.linearYonedaObj
            (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X').chainComplex R)
              ((TopCat.toSSet.obj Y').chainComplex S)) k P)
          (L := _root_.ChainComplex.linearYonedaObj
            (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X).chainComplex R)
              ((TopCat.toSSet.obj Y).chainComplex S)) k P)
          ((ChainComplex.linearYonedaFunctor k P).map
            (HomologicalComplex.tensorHom
              (SSet.chainComplexMap (TopCat.toSSet.map f) R)
              (SSet.chainComplexMap (TopCat.toSSet.map g) S)).op) n := by
  let F := ChainComplex.linearYonedaFunctor k P ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n
  have hF := congrArg F.map (congrArg Quiver.Hom.op (TopCat.shuffle_naturality f g R S))
  rw [op_comp, op_comp, F.map_comp, F.map_comp] at hF
  rw [singularEilenbergZilberCohomologyIso_hom, singularEilenbergZilberCohomologyIso_hom]
  exact hF.symm

/-- The inverse Eilenberg–Zilber comparison commutes with pullback in both spaces. -/
@[reassoc]
lemma singularEilenbergZilberCohomologyIso_inv_naturality
    {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (R S P : C) (n : ℕ) :
    (singularEilenbergZilberCohomologyIso k X' Y' R S P n).inv ≫
        TopCat.singularCohomologyMap (R := R ⊗ S) (k := k) (M := P) (f ⊗ₘ g) n =
      homologyMap
          (K := _root_.ChainComplex.linearYonedaObj
            (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X').chainComplex R)
              ((TopCat.toSSet.obj Y').chainComplex S)) k P)
          (L := _root_.ChainComplex.linearYonedaObj
            (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X).chainComplex R)
              ((TopCat.toSSet.obj Y).chainComplex S)) k P)
          ((ChainComplex.linearYonedaFunctor k P).map
            (HomologicalComplex.tensorHom
              (SSet.chainComplexMap (TopCat.toSSet.map f) R)
              (SSet.chainComplexMap (TopCat.toSSet.map g) S)).op) n ≫
        (singularEilenbergZilberCohomologyIso k X Y R S P n).inv := by
  apply (cancel_mono (singularEilenbergZilberCohomologyIso k X Y R S P n).hom).1
  rw [Category.assoc, singularEilenbergZilberCohomologyIso_hom_naturality,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end EilenbergZilber

section Comparison

variable [CommRing k] [Linear k C] [MonoidalLinear k C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

/-- Under Eilenberg–Zilber, the external product is the class of the tensor product of cocycles.
Here the cup product along the identity is the product on the tensor chain complex itself. -/
lemma singularEilenbergZilberCohomologyIso_hom_singularCross (X Y : TopCat.{w})
    (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    (singularEilenbergZilberCohomologyIso k X Y R S P n).hom
        (singularCross k X Y μ p q n h a b) =
      ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj ((TopCat.toSSet.obj X).chainComplex R)
        ((TopCat.toSSet.obj Y).chainComplex S))) μ p q n h a b := by
  rw [singularEilenbergZilberCohomologyIso_hom]
  exact (ChainComplex.cup_precomp (TopCat.alexanderWhitney X Y R S) μ
    (TopCat.shuffle X Y R S) p q n h a b).symm.trans
      (ChainComplex.cup_eq_of_homotopy _ μ
        (TopCat.shuffleAlexanderWhitneyHomotopy X Y R S) p q n h a b)

end Comparison

end TauCeti

namespace TopCat

open AlgebraicTopology

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section KroneckerPairing

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  {R S M N P : C} (μ : M ⊗ N ⟶ P)

/-- The Kronecker pairing on `X × Y` of the cohomology cross product, restricted along the shuffle
map, is the Kronecker pairing on the tensor product of singular chain complexes of the cross
product of cocycles, by Eilenberg–Zilber. -/
private lemma homologyMap_shuffle_comp_singularKronecker_singularCross (X Y : TopCat.{w})
    (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    homologyMap (shuffle X Y R S) n ≫
        TauCeti.ChainComplex.kronecker k ((toSSet.obj (X ⊗ Y)).chainComplex (R ⊗ S)) P n
          (TauCeti.singularCross k X Y μ p q n h a b) =
      TauCeti.ChainComplex.kronecker k
        (HomologicalComplex.tensorObj ((toSSet.obj X).chainComplex R)
          ((toSSet.obj Y).chainComplex S)) P n
        (TauCeti.ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj
          ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S))) μ p q n h a b) := by
  rw [← TauCeti.singularEilenbergZilberCohomologyIso_hom_singularCross,
    TauCeti.singularEilenbergZilberCohomologyIso_hom]
  exact (TauCeti.ChainComplex.kronecker_naturality (k := k) (shuffle X Y R S) n _).symm

variable (X Y : TopCat.{w}) (p q : ℕ)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The Kronecker pairing of cross products**, `⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)`: the
evaluation of the cohomology cross product `a × b ∈ Hⁿ(X × Y; R ⊗ S, P)` on the image of the
homology cross product `Hₚ(X; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)` is the tensor product of the
evaluations of `a` and `b`, followed by the coefficient pairing `μ`. -/
theorem singularHomologyCross_comp_singularKronecker_singularCross (n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : Y.singularCohomology S k N q) :
    singularHomologyCross X Y R S p q n h ≫
        (X ⊗ Y).singularKronecker k n (TauCeti.singularCross k X Y μ p q n h a b) =
      (X.singularKronecker k p a ⊗ₘ Y.singularKronecker k q b) ≫ μ := by
  simp only [singularHomologyCross_def, singularKronecker_def]
  -- the homology cross product is the algebraic one followed by the shuffle map
  exact (Category.assoc _ _ _).trans
    ((_ ≫= homologyMap_shuffle_comp_singularKronecker_singularCross μ X Y p q n h a b).trans
      (ChainComplex.homologyCross_comp_kronecker_cup _ _ μ p q n h a b))

/-- **The Kronecker pairing of cross products of different degrees vanishes**: for `p ≠ p'`, the
cohomology cross product of classes of degrees `p'` and `q'` evaluates to zero on the image of the
homology cross product `Hₚ(X; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)`. -/
theorem singularHomologyCross_comp_singularKronecker_singularCross_of_ne {p' q' n : ℕ}
    (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p')
    (a : X.singularCohomology R k M p') (b : Y.singularCohomology S k N q') :
    singularHomologyCross X Y R S p q n h ≫
      (X ⊗ Y).singularKronecker k n (TauCeti.singularCross k X Y μ p' q' n h' a b) = 0 := by
  simp only [singularHomologyCross_def, singularKronecker_def]
  -- the homology cross product is the algebraic one followed by the shuffle map
  exact (Category.assoc _ _ _).trans
    ((_ ≫= homologyMap_shuffle_comp_singularKronecker_singularCross μ X Y p' q' n h' a b).trans
      (ChainComplex.homologyCross_comp_kronecker_cup_of_ne _ _ μ p q h h' hp a b))

end KroneckerPairing

section CupProduct

variable {k : Type w} [CommRing k] (X Y : TopCat.{w})

/-- **The cup product of pullbacks along the projections evaluates multiplicatively on a homology
cross product.** For `a ∈ Hᵖ(X; k)`, `b ∈ H^q(Y; k)`, `x ∈ Hₚ(X; k)` and `y ∈ H_q(Y; k)`, let
`x × y ∈ Hₙ(X × Y; k)` be the homology cross product of `x` and `y`, read with coefficients `k`
instead of `k ⊗ k` through the left unitor `k ⊗ k ≅ k`. Then
`⟨pr₁^* a ⌣ pr₂^* b, x × y⟩ = ⟨a, x⟩ ⟨b, y⟩`. The cup product is the one of the commutative ring
`k`, with the unitors of `ModuleCat k` as diagonal and multiplication. -/
theorem singularKronecker_singularCup_fst_snd_singularHomologyCross {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
    (y : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) :
    (X ⊗ Y).singularKronecker k n ((X ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom p q n h
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) p a)
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) q b))
      (((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app
        (X ⊗ Y) (singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q n h
          (x ⊗ₜ y))) =
      X.singularKronecker k p a x * Y.singularKronecker k q b y := by
  -- Changing the chain coefficients along `λ⁻¹ : k ⟶ k ⊗ k` turns the cross product, whose
  -- Alexander–Whitney diagonal has coefficients `k ⊗ k`, into the cup product with coefficients
  -- `k`.
  let e := ((SSet.chainComplexFunctor (ModuleCat.{w} k)).map (λ_ (𝟙_ (ModuleCat.{w} k))).inv).app
    (toSSet.obj (X ⊗ Y))
  have hcup := TauCeti.ChainComplex.cup_precomp (k := k)
    ((X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))))
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom e p q n h
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) p a)
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) q b)
  have hD : e ≫ (X ⊗ Y).alexanderWhitneyDiagonal
      (𝟙 (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k))) =
      (X ⊗ Y).alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{w} k))).inv := by
    simp [e, TauCeti.alexanderWhitneyDiagonal_def]
  rw [hD, ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
    ← TauCeti.singularCross_eq_singularCup] at hcup
  have hxy := ConcreteCategory.congr_hom
    (singularHomologyCross_comp_singularKronecker_singularCross
      (μ := (λ_ (𝟙_ (ModuleCat.{w} k))).hom) (k := k) X Y p q n h a b) (x ⊗ₜ y)
  simp only [ConcreteCategory.comp_apply, singularKronecker_def] at hxy
  -- The coefficient change `e` undoes the coefficient change `λ` on homology.
  have hid : ((singularHomologyFunctor (ModuleCat.{w} k) n).map
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (X ⊗ Y) ≫ homologyMap e n = 𝟙 _ := by
    have hunit : ((SSet.chainComplexFunctor (ModuleCat.{w} k)).map
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (toSSet.obj (X ⊗ Y)) ≫ e = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app]
    -- By Mathlib's definition of `singularHomologyFunctor` as a functor composite, the first
    -- factor of `hid` is `homologyMap` of the singular chain map of `λ`, which is the first factor
    -- of `hunit` by `TauCeti.singularChainComplexFunctor_map_app`.
    exact (homologyMap_comp _ _ n).symm.trans
      ((congrArg (homologyMap · n) hunit).trans (homologyMap_id _ n))
  have hz : homologyMap e n (((singularHomologyFunctor (ModuleCat.{w} k) n).map
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (X ⊗ Y) (singularHomologyCross X Y
        (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q n h (x ⊗ₜ y))) =
      singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) p q n h (x ⊗ₜ y) :=
    ConcreteCategory.congr_hom hid _
  rw [hcup, singularKronecker_def]
  refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e n _) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [hz]
  refine hxy.trans ?_
  simp [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    singularKronecker_def]

/-- **Classes pulled back from the second factor vanish on cross products with a positive-degree
first factor.** For `ψ ∈ Hⁿ(B; M)`, a class `a ∈ Hₚ(A; k)` with `p ≠ 0` and any `b ∈ H_q(B; k)`,
`⟨pr₂^* ψ, a × b⟩ = 0` for the projection `pr₂ : A × B → B`, since `pr₂_*(a × b) = 0`. -/
theorem singularKronecker_singularCohomologyMap_snd_singularHomologyCrossBilinear_eq_zero
    {A B : Type w} [TopologicalSpace A] [TopologicalSpace B] {M : ModuleCat.{w} k} {p q n : ℕ}
    (h : p + q = n) (hp : p ≠ 0) (ψ : (of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n)
    (a : ((TauCeti.singularChains k).obj (of A)).homology p)
    (b : ((TauCeti.singularChains k).obj (of B)).homology q) :
    ((of (A × B)).singularKronecker (C := ModuleCat.{w} k) (R := 𝟙_ (ModuleCat.{w} k)) k n
        (TopCat.singularCohomologyMap (ofHom (ContinuousMap.snd : C(A × B, B))) n ψ)).hom
      (singularHomologyCrossBilinear k (of A) (of B) p q n h a b) = 0 := by
  have h0 := singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero k h hp a b
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h0
  rw [singularKronecker_naturality, ModuleCat.hom_comp]
  exact (congrArg (ModuleCat.Hom.hom ((of B).singularKronecker k n ψ)) h0).trans (map_zero _)

end CupProduct

end TopCat
