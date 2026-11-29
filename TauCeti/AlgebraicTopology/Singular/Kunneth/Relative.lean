/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.CrossProduct.Relative
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Shuffle.Relative
import TauCeti.AlgebraicTopology.Singular.EilenbergZilber.Basic

/-!
# The relative Künneth theorem for singular homology

Let `X` and `Y` be topological spaces and `B ⊆ X`. The product pair `(X, B) × Y` is
`(X × Y, B × Y)`; here `B × Y` is written as the preimage `fst⁻¹(B)` of `B` under the first
projection, so that the pair is `TopPair.ofSubset (Prod.fst ⁻¹' B)`. The shuffle map
`C(X; R) ⊗ C(Y; S) ⟶ C(X × Y; R ⊗ S)` (`TopCat.shuffle`) descends to the **relative shuffle map**
(`TopCat.shuffleRel`)

`C(X, B; R) ⊗ C(Y; S) ⟶ C(X × Y, fst⁻¹(B); R ⊗ S)`.

The inclusion `C(B; R) ⟶ C(X; R)` splits in each degree, so tensoring on the right with
`C(Y; S)` preserves the short exact sequence `C(B) ⟶ C(X) ⟶ C(X, B)`. The three shuffle maps form
a morphism from this tensored sequence to the sequence of the pair `(X × Y, fst⁻¹(B))`
(`TopCat.shuffleShortComplexMap`). The absolute shuffle maps are quasi-isomorphisms by the
Eilenberg–Zilber theorem, and `B × Y ⟶ fst⁻¹(B)` is a homeomorphism, so by the five lemma the
relative shuffle map is a quasi-isomorphism (`TopCat.quasiIso_shuffleRel`). This is the
**relative Eilenberg–Zilber theorem**, with the pair in the first factor.

The relative cross product `TopCat.singularHomologyCrossRel` and its properties are constructed in
`TauCeti.AlgebraicTopology.Singular.CrossProduct.Relative`. The relative Künneth map
`⨁_{p + q = n} Hₚ(X, B; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y, fst⁻¹(B); R ⊗ S)`
(`TopCat.singularHomologyKunnethRel`) is an isomorphism exactly when the algebraic Künneth map of
the chain complexes is (`TopCat.isIso_singularHomologyKunnethRel_iff`), for instance over a
commutative semisimple ring such as a field (`TopCat.isIso_singularHomologyKunnethRel`). Whenever
the cycles of the two chain complexes split off their terms, for instance for projective
coefficients over a principal ideal domain, it is a split monomorphism
(`TopCat.isSplitMono_singularHomologyKunnethRel`), so the relative cross product is injective
(`TopCat.mono_singularHomologyCrossRel`).

The chain-level constructions are stated for coefficients in any abelian monoidal category with
coproducts, as for the absolute Künneth map (`TopCat.singularHomologyKunneth`); only the splitting
results are specific to modules over a commutative ring.

The pair is written with a subset rather than an arbitrary `TopPair` because relative homology
modulo the complement of a fibre, which this cross product is used to compute, is stated for
pairs of the form `TopPair.ofSubset`.

This adapts the relative cubical cross product `TauCeti.cubicalCrossProductRel`
(`TauCeti/AlgebraicTopology/Singular/Cubical/Kunneth/Relative.lean`), which has the pair in the
second factor, to the simplicial shuffle map, with the pair in the first factor.

## Main definitions

* `TopCat.singularHomologyKunnethRel`: the relative Künneth map, and
  `TopCat.singularHomologyKunnethRelIso`: the relative Künneth isomorphism when the cycles and the
  homology split off.

## Main results

* `TopCat.quasiIso_shuffleRel`: the relative Eilenberg–Zilber theorem.
* `TopCat.isIso_singularHomologyKunnethRel`: the relative Künneth theorem.
* `TopCat.isSplitMono_singularHomologyKunnethRel`, `TopCat.mono_singularHomologyCrossRel`: the
  relative Künneth map is a split monomorphism, and the relative cross product injective, when the
  cycles split off.
* `TopCat.isIso_singularHomologyCrossRel_of_isZero`: the relative cross product is an isomorphism
  when the cycles and the homology split off and the pair has relative homology in one degree only.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the relative cross product and the relative Künneth formula.
* E. H. Spanier, *Algebraic Topology*, Chapter 5, Section 3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomologicalComplex Limits
  AlgebraicTopology

universe w v u

namespace TopCat

section General

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y : TopCat.{w}) (B : Set X) (R S : C)

/-- **The relative Eilenberg–Zilber theorem**: the relative shuffle map
`C(X, B; R) ⊗ C(Y; S) ⟶ C(X × Y, fst⁻¹(B); R ⊗ S)` is a quasi-isomorphism. By the five lemma, this
follows from the absolute Eilenberg–Zilber theorem for `B × Y` and `X × Y`. -/
instance quasiIso_shuffleRel : QuasiIso (shuffleRel X Y B R S) := by
  have h1 : QuasiIso (shuffle (TopPair.ofSubset B).snd Y R S ≫
      SSet.chainComplexMap (toSSet.map (prodPreimageFstIso X Y B).hom) (R ⊗ S)) :=
    inferInstance
  have h2 : QuasiIso (shuffle X Y R S) := inferInstance
  rw [← shuffleShortComplexMap_τ₁] at h1
  rw [← shuffleShortComplexMap_τ₂ X Y B R S] at h2
  rw [← shuffleShortComplexMap_τ₃]
  exact HomologySequence.quasiIso_τ₃ (shuffleShortComplexMap X Y B R S)
    (shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B R S)
    ((TopPair.ofSubset (fst X Y ⁻¹' B)).shortExact_singularChainComplexShortComplex (R ⊗ S))
    h1 h2

section Kunneth

variable (n : ℕ)
  [∀ p, PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The relative Künneth map**
`⨁_{p + q = n} Hₚ(X, B; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y, fst⁻¹(B); R ⊗ S)`: the algebraic Künneth map of
the chain complexes `C(X, B; R)` and `C(Y; S)` followed by the map induced by the relative shuffle
map. -/
def singularHomologyKunnethRel :
    GradedObject.Monoidal.tensorObj (fun p ↦ (TopPair.ofSubset B).singularHomology R p)
        (fun q ↦ ((singularHomologyFunctor _ q).obj S).obj Y) n ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  homologyKunneth ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
    n ≫ homologyMap (shuffleRel X Y B R S) n

/-- The relative Künneth map is the algebraic Künneth map followed by the map induced by the
relative shuffle map. -/
theorem singularHomologyKunnethRel_def :
    singularHomologyKunnethRel X Y B R S n =
      homologyKunneth ((TopPair.ofSubset B).singularChainComplex R)
        ((toSSet.obj Y).chainComplex S) n ≫ homologyMap (shuffleRel X Y B R S) n :=
  (rfl)

/-- The relative Künneth map restricts to the relative cross product on each summand. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyKunnethRel (p q : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (TopPair.ofSubset B).singularHomology R p)
        (fun q ↦ ((singularHomologyFunctor _ q).obj S).obj Y) p q n h ≫
      singularHomologyKunnethRel X Y B R S n = singularHomologyCrossRel X Y B R S p q n h := by
  rw [singularHomologyKunnethRel_def, singularHomologyCrossRel_def]
  exact ι_homologyKunneth_assoc ((TopPair.ofSubset B).singularChainComplex R)
    ((toSSet.obj Y).chainComplex S) n p q h _

/-- The relative Künneth map is an isomorphism exactly when the algebraic Künneth map of the
chain complexes `C(X, B; R)` and `C(Y; S)` is, since the relative shuffle map is a
quasi-isomorphism. -/
theorem isIso_singularHomologyKunnethRel_iff :
    IsIso (singularHomologyKunnethRel X Y B R S n) ↔
      IsIso (homologyKunneth ((TopPair.ofSubset B).singularChainComplex R)
        ((toSSet.obj Y).chainComplex S) n) :=
  have := (quasiIsoAt_iff_isIso_homologyMap (shuffleRel X Y B R S) n).1 inferInstance
  isIso_comp_right_iff _ (homologyMap (shuffleRel X Y B R S) n)

end Kunneth

end General

section Split

variable {k : Type w} [CommRing k] (X Y : TopCat.{w}) (B : Set X) (R S : ModuleCat.{w} k)

/-- **The relative Künneth theorem**: if the cycles of `C(X, B; R)` and `C(Y; S)` split off their
terms and their homology splits off their cycles, the relative Künneth map
`⨁_{p + q = n} Hₚ(X, B; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y, fst⁻¹(B); R ⊗ S)` is an isomorphism. This
holds for all coefficient modules over a commutative semisimple ring, for instance a field. -/
instance isIso_singularHomologyKunnethRel
    [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (n : ℕ) :
    IsIso (singularHomologyKunnethRel X Y B R S n) :=
  (isIso_singularHomologyKunnethRel_iff X Y B R S n).2 inferInstance

/-- **The relative Künneth isomorphism**
`⨁_{p + q = n} Hₚ(X, B; R) ⊗ H_q(Y; S) ≅ Hₙ(X × Y, fst⁻¹(B); R ⊗ S)` when the cycles and the
homology of `C(X, B; R)` and `C(Y; S)` split off, for instance over a field. -/
def singularHomologyKunnethRelIso
    [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (n : ℕ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (TopPair.ofSubset B).singularHomology R p)
        (fun q ↦ ((singularHomologyFunctor _ q).obj S).obj Y) n ≅
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  asIso (singularHomologyKunnethRel X Y B R S n)

@[simp]
theorem singularHomologyKunnethRelIso_hom
    [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (n : ℕ) :
    (singularHomologyKunnethRelIso X Y B R S n).hom = singularHomologyKunnethRel X Y B R S n :=
  (rfl)

variable [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
  [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]

/-- **The relative Künneth map is a split monomorphism** when the cycles of `C(X, B; R)` and
`C(Y; S)` split off their terms, for instance for projective coefficient modules over a principal
ideal domain. The retraction depends on chosen splittings of the cycles and need not be natural. -/
theorem isSplitMono_singularHomologyKunnethRel (n : ℕ) :
    IsSplitMono (singularHomologyKunnethRel X Y B R S n) :=
  have := isSplitMono_homologyKunneth ((TopPair.ofSubset B).singularChainComplex R)
    ((toSSet.obj Y).chainComplex S) n
  have := (quasiIsoAt_iff_isIso_homologyMap (shuffleRel X Y B R S) n).1 inferInstance
  inferInstanceAs (IsSplitMono (homologyKunneth _ _ n ≫ homologyMap (shuffleRel X Y B R S) n))

/-- When the cycles of `C(X, B; R)` and `C(Y; S)` split off their terms, for instance over a
commutative semisimple ring or for projective coefficients over a principal ideal domain, each
relative cross product `Hₚ(X, B; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y, fst⁻¹(B))` is a monomorphism: it is the
inclusion of a summand followed by the relative Künneth map, a split monomorphism. -/
instance mono_singularHomologyCrossRel (p q n : ℕ) (h : p + q = n) :
    Mono (singularHomologyCrossRel X Y B R S p q n h) :=
  have := isSplitMono_singularHomologyKunnethRel X Y B R S n
  ι_singularHomologyKunnethRel X Y B R S n p q h ▸ mono_comp _ _

/-- **A relative cross product that is the whole relative Künneth map.** If the cycles and the
homology of `C(X, B; R)` and `C(Y; S)` split off, for instance over a field, and `(X, B)` has no
relative homology outside degree `p`, the relative cross product
`Hₚ(X, B; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y, fst⁻¹(B); R ⊗ S)` is an isomorphism: it is the summand
`(p, q)` of the relative Künneth isomorphism, whose other summands vanish. -/
theorem isIso_singularHomologyCrossRel_of_isZero
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (p q n : ℕ) (h : p + q = n)
    (hB : ∀ a ≠ p, IsZero ((TopPair.ofSubset B).singularHomology R a)) :
    IsIso (singularHomologyCrossRel X Y B R S p q n h) := by
  have := GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left
    (fun a ↦ (TopPair.ofSubset B).singularHomology R a)
    (fun b ↦ ((singularHomologyFunctor _ b).obj S).obj Y) hB q n h
  rw [← ι_singularHomologyKunnethRel]
  infer_instance

end Split

end TopCat
