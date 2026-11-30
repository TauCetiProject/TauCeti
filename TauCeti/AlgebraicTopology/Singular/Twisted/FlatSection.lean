/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.ConstantNaturality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# Pushing ordinary homology forward along a flat section

Let `f : X ⟶ Y` be a continuous map, `K` a local coefficient system on `Y` and `M` a module. A
morphism `s` from the constant system `M` on `X` to the pullback `f*K`, that is, a family of
linear maps `s x : M ⟶ K(f x)` compatible with transport, is a flat section of `f*K` with values
in `Hom(M, -)`. It turns ordinary singular homology of `X` with coefficients in `M` into twisted
homology of `Y` with coefficients in `K`:

`Hₖ(X; M) ≅ Hₖ(X; M) (twisted, constant) ⟶ Hₖ(X; f*K) ⟶ Hₖ(Y; K)`,

the comparison of constant twisted coefficients with ordinary coefficients, the change of
coefficients along `s`, and the map induced by `f`
(`TauCeti.LocalCoefficientSystem.sectionHomologyMap`). On chains a simplex `σ` with coefficient
`m` goes to the simplex `f ∘ σ` with coefficient `s (σ 0) m`. The same composite is defined for a
map of pairs (`TopPair.sectionHomologyMap`), and it commutes with the maps from absolute to
relative homology (`TopPair.singularHomologyπ_comp_sectionHomologyMap`), with the connecting
morphisms of pairs (`TopPair.singularHomologyδ_comp_sectionHomologyMap`) and of triples
(`TauCeti.TopTriple.singularHomologyδ_comp_sectionHomologyMap`), the flat section being restricted
to the subspace, and with changes of coefficients
(`TopPair.sectionHomologyMap_comp_twistedHomologyCoefficientMap`).

For a Serre fibration `p : E → B` and `K` the local system `b ↦ H₀(p⁻¹(b); R)`, the classes of
the points of `E` in their fibres form such a section; the resulting map relates the homology of
`E` to the homology of the base with coefficients in the components of the fibres.

## Main definitions

* `TauCeti.LocalCoefficientSystem.sectionHomologyMap`: `Hₖ(X; M) ⟶ Hₖ(Y; K)` for a flat section
  of `f*K`.
* `TopPair.sectionHomologyMap`: its relative form, for a map of pairs.
* `TopPair.subspaceSection`: the restriction of a flat section to the subspace of a pair.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for homology with local coefficients.
-/

public section

noncomputable section

open CategoryTheory

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X Y : TopCat.{v}} (f : X ⟶ Y)
  (K : LocalCoefficientSystem.{u, v, max v w} R Y) {M : ModuleCat.{max v w} R}
  (s : (constantFunctor X).obj M ⟶ (pullback f.hom).obj K)

/-- **Pushing ordinary homology forward along a flat section.** For a continuous map `f : X ⟶ Y`,
a local system `K` on `Y` and a morphism `s` from the constant system `M` on `X` to `f*K`, the map
`Hₖ(X; M) ⟶ Hₖ(Y; K)`: ordinary homology as twisted homology with constant coefficients, followed
by the change of coefficients along `s` and the map induced by `f`. -/
def sectionHomologyMap (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v w} R) k).obj M).obj X ⟶
      twistedHomology K k :=
  (twistedHomologyConstantIso X M k).inv ≫ twistedHomologyCoefficientMap s k ≫
    twistedHomologyMap f K k

lemma sectionHomologyMap_def (k : ℕ) :
    sectionHomologyMap f K s k =
      (twistedHomologyConstantIso X M k).inv ≫ twistedHomologyCoefficientMap s k ≫
        twistedHomologyMap f K k :=
  (rfl)

end TauCeti.LocalCoefficientSystem

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {P Q : TopPair.{v}} (f : P ⟶ Q)
  (K : LocalCoefficientSystem.{u, v, max v w} R Q.fst) {M : ModuleCat.{max v w} R}
  (s : (constantFunctor P.fst).obj M ⟶ (pullback (Hom.fst f).hom).obj K)

/-- **Pushing ordinary relative homology forward along a flat section.** For a map of pairs
`f : P ⟶ Q`, a local system `K` on `Q` and a morphism `s` from the constant system `M` on `P` to
`f*K`, the map `Hₖ(P; M) ⟶ Hₖ(Q; K)`: ordinary relative homology as relative twisted homology with
constant coefficients, followed by the change of coefficients along `s` and the map induced by
`f`. -/
def sectionHomologyMap (k : ℕ) : P.singularHomology M k ⟶ Q.twistedHomology K k :=
  (P.twistedHomologyConstantIso M k).inv ≫ P.twistedHomologyCoefficientMap s k ≫
    twistedHomologyMap f K k

lemma sectionHomologyMap_def (k : ℕ) :
    sectionHomologyMap f K s k =
      (P.twistedHomologyConstantIso M k).inv ≫ P.twistedHomologyCoefficientMap s k ≫
        twistedHomologyMap f K k :=
  (rfl)

/-- The pushforward along a flat section commutes with the maps from absolute to relative
homology. -/
@[reassoc]
lemma singularHomologyπ_comp_sectionHomologyMap (k : ℕ) :
    P.singularHomologyπ M k ≫ sectionHomologyMap f K s k =
      LocalCoefficientSystem.sectionHomologyMap (Hom.fst f) K s k ≫ Q.twistedHomologyπ K k := by
  -- Ordinary homology as twisted homology with constant coefficients commutes with the quotient
  -- maps. The two sides are stated on different but definitionally equal presentations of the
  -- singular homology of `P.fst`, so the equation is assembled in term mode.
  have hc : P.singularHomologyπ M k ≫ (P.twistedHomologyConstantIso M k).inv =
      (LocalCoefficientSystem.twistedHomologyConstantIso P.fst M k).inv ≫
        P.twistedHomologyπ ((constantFunctor P.fst).obj M) k :=
    (Iso.comp_inv_eq _).2 (((Iso.eq_inv_comp _).2
      (P.twistedHomologyπ_comp_twistedHomologyConstantIso_hom M k).symm).trans
        (Category.assoc _ _ _).symm)
  have key : (LocalCoefficientSystem.twistedHomologyConstantIso P.fst M k).inv ≫
      P.twistedHomologyπ ((constantFunctor P.fst).obj M) k ≫ P.twistedHomologyCoefficientMap s k ≫
        twistedHomologyMap f K k =
      LocalCoefficientSystem.sectionHomologyMap (Hom.fst f) K s k ≫ Q.twistedHomologyπ K k := by
    rw [LocalCoefficientSystem.sectionHomologyMap_def, Category.assoc, Category.assoc,
      twistedHomologyπ_naturality,
      ← P.twistedHomologyπ_comp_twistedHomologyCoefficientMap_assoc s k]
  exact ((Category.assoc _ _ _).symm.trans (hc =≫ _)).trans ((Category.assoc _ _ _).trans key)

/-- The pushforward along a flat section followed by a change of coefficients on the target is the
pushforward along the section followed by the pulled-back change of coefficients. -/
@[reassoc]
lemma sectionHomologyMap_comp_twistedHomologyCoefficientMap
    {K' : LocalCoefficientSystem.{u, v, max v w} R Q.fst} (η : K ⟶ K') (k : ℕ) :
    sectionHomologyMap f K s k ≫ Q.twistedHomologyCoefficientMap η k =
      sectionHomologyMap f K' (s ≫ (pullback (Hom.fst f).hom).map η) k := by
  rw [sectionHomologyMap_def, sectionHomologyMap_def, Category.assoc, Category.assoc,
    twistedHomologyMap_naturality, twistedHomologyCoefficientMap_comp, Category.assoc]

/-- The restriction of a flat section `s` of `f*K` over `P` to the subspace of `P`: a flat
section of the pullback, along the map of subspaces, of the restriction of `K` to the subspace of
`Q`. -/
def subspaceSection :
    (constantFunctor P.snd).obj M ⟶ (pullback (Hom.snd f).hom).obj (Q.subspaceSystem K) :=
  (pullbackConstantIso P.map.hom M).inv ≫ (pullback P.map.hom).map s ≫
    (subspaceSystemPullbackIso f K).hom

/-- The restriction of a flat section to the subspace takes at a point of the subspace the value
of the section at its image, read in the restricted system. -/
@[simp]
lemma subspaceSection_app (x : FundamentalGroupoid P.snd) :
    (subspaceSection f K s).app x =
      s.app ((FundamentalGroupoid.map P.map.hom).obj x) ≫
        (subspaceSystemPullbackIso f K).hom.app x := by
  simp [subspaceSection]

/-- The pushforward along a flat section commutes with the connecting morphisms of pairs, the
section being restricted to the subspaces (`TopPair.subspaceSection`). -/
@[reassoc]
lemma singularHomologyδ_comp_sectionHomologyMap (n m : ℕ) (h : m + 1 = n) :
    P.singularHomologyδ M n m h ≫
        LocalCoefficientSystem.sectionHomologyMap (Hom.snd f) (Q.subspaceSystem K)
          (subspaceSection f K s) m =
      sectionHomologyMap f K s n ≫ Q.twistedHomologyδ K n m h := by
  -- The comparison of constant twisted coefficients with ordinary coefficients commutes with
  -- the connecting morphisms, up to restricting the constant system to the subspace. The two sides
  -- are stated on different but definitionally equal presentations of the singular homology of
  -- `P.snd`, so the equations are assembled in term mode.
  have hc : (P.twistedHomologyConstantIso M n).inv ≫
      P.twistedHomologyδ ((constantFunctor P.fst).obj M) n m h ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          (pullbackConstantIso P.map.hom M).hom m ≫
        (LocalCoefficientSystem.twistedHomologyConstantIso P.snd M m).hom =
      P.singularHomologyδ M n m h := by
    rw [P.twistedHomologyδ_comp_twistedHomologyConstantIso_hom M n m h]
    exact Iso.inv_hom_id_assoc _ _
  have key : (P.twistedHomologyConstantIso M n).inv ≫
      P.twistedHomologyδ ((constantFunctor P.fst).obj M) n m h ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap ((pullback P.map.hom).map s) m ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          (subspaceSystemPullbackIso f K).hom m ≫
        LocalCoefficientSystem.twistedHomologyMap (Hom.snd f) (Q.subspaceSystem K) m =
      sectionHomologyMap f K s n ≫ Q.twistedHomologyδ K n m h := by
    rw [sectionHomologyMap_def, Category.assoc, Category.assoc,
      ← twistedHomologyδ_naturality f K n m h,
      ← P.twistedHomologyδ_naturality_coefficient_assoc s n m h]
  refine (hc.symm =≫ _).trans (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).trans key)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
  simp only [subspaceSection, LocalCoefficientSystem.twistedHomologyCoefficientMap_comp,
    Category.assoc]
  rw [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp_assoc, Iso.hom_inv_id,
    LocalCoefficientSystem.twistedHomologyCoefficientMap_id, Category.id_comp]

end TopPair

namespace TauCeti.TopTriple

open LocalCoefficientSystem

variable {R : Type u} [Ring R] {T T' : TopTriple.{v}} (φ : T ⟶ T')
  (K : LocalCoefficientSystem.{u, v, max v w} R T'.fst) {M : ModuleCat.{max v w} R}
  (s : (constantFunctor T.fst).obj M ⟶ (pullback (homFst φ).hom).obj K)

/-- **The pushforward along a flat section commutes with the connecting morphisms of triples.**
For a map of triples `φ : (X, A, B) ⟶ (X', A', B')`, a local system `K` on `X'` and a flat section
`s` of `φ*K` over `X`, the connecting morphism `Hₙ(X, A; M) ⟶ Hₘ(A, B; M)` followed by the
pushforward along the restriction of `s` to `A` is the pushforward along `s` followed by the
connecting morphism `Hₙ(X', A'; K) ⟶ Hₘ(A', B'; K)`. -/
@[reassoc]
lemma singularHomologyδ_comp_sectionHomologyMap (n m : ℕ) (h : m + 1 = n) :
    T.singularHomologyδ M n m h ≫
        TopPair.sectionHomologyMap (innerPair.map φ) ((outerPair.obj T').subspaceSystem K)
          (TopPair.subspaceSection (outerPair.map φ) K s) m =
      TopPair.sectionHomologyMap (outerPair.map φ) K s n ≫ T'.twistedHomologyδ K n m h := by
  -- Both connecting morphisms factor through the connecting morphisms of the outer pairs and the
  -- quotient maps of the inner pairs.
  rw [T.singularHomologyδ_eq_comp_singularHomologyπ_assoc M n m h,
    T'.twistedHomologyδ_eq_comp_twistedHomologyπ K n m h]
  exact (congrArg (_ ≫ ·) (TopPair.singularHomologyπ_comp_sectionHomologyMap _ _ _ m)).trans
    ((Category.assoc _ _ _).symm.trans
      ((TopPair.singularHomologyδ_comp_sectionHomologyMap (outerPair.map φ) K s n m h =≫ _).trans
        (Category.assoc _ _ _)))

end TauCeti.TopTriple
