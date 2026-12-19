/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Constant.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Triple

/-!
# Pulling cohomology with values in a local system back to ordinary cohomology

Let `f : X ⟶ Y` be a continuous map, `K` a local coefficient system on `Y` and `M` a module over a
commutative ring `R`. A morphism `s` from the pullback `f*K` to the constant system `M` on `X`, that
is, a family of linear maps `s x : K(f x) ⟶ M` compatible with transport, is a flat section of the
local system `Hom(f*K, M)`, a cosection of `f*K` with values in `M`. It turns cohomology of `Y`
with values in `K` into ordinary singular cohomology of `X` with values in `M`:

`Hⁿ(Y; K) ⟶ Hⁿ(X; f*K) ⟶ Hⁿ(X; M) ≅ Hⁿ(X; R, M)`,

the pullback along `f`, the change of coefficients along `s`, and the comparison of cohomology
with values in a constant system with singular cohomology
(`TauCeti.LocalCoefficientSystem.sectionCohomologyMap`). On cochains, a cochain `c` with values in
`K` goes to the cochain `σ ↦ s (σ 0) (c (f ∘ σ))`. The same composite is defined for a map of pairs
(`TopPair.sectionCohomologyMap`), and it commutes with the maps from relative to absolute
cohomology (`TopPair.sectionCohomologyMap_comp_singularCohomologyπ`), with the connecting
morphisms of pairs (`TopPair.sectionCohomologyMap_comp_singularCohomologyδ`) and of triples
(`TauCeti.TopTriple.sectionCohomologyMap_comp_singularCohomologyδ`), the flat section being
restricted to the subspace, and with changes of coefficients
(`TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap`).

This is the cohomological counterpart of `TauCeti.LocalCoefficientSystem.sectionHomologyMap`,
which pushes ordinary homology forward along a flat section of `Hom(M, f*K)`. For a Serre
fibration `p : E → B` and `K` the local system `b ↦ H⁰(p⁻¹(b); M)`, evaluation at the points of
`E` is such a section; the resulting map relates the cohomology of the base with values in `H⁰` of
the fibres to the cohomology of `E`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.sectionCohomologyMap`: `Hⁿ(Y; K) ⟶ Hⁿ(X; R, M)` for a flat
  section of `Hom(f*K, M)`.
* `TopPair.sectionCohomologyMap`: its relative form, for a map of pairs.
* `TopPair.subspaceCosection`: the restriction of a cosection to the subspace of a pair.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for cohomology with local coefficients.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y)
  (K : LocalCoefficientSystem.{u, u, u} R Y) {M : ModuleCat.{u} R}
  (s : (pullback f.hom).obj K ⟶ (constantFunctor X).obj M)

/-- **Pulling cohomology with values in a local system back along a flat section.** For a
continuous map `f : X ⟶ Y`, a local system `K` on `Y` and a morphism `s` from `f*K` to the constant
system `M` on `X`, the map `Hⁿ(Y; K) ⟶ Hⁿ(X; R, M)`: the pullback along `f`, followed by the change
of coefficients along `s` and the comparison of cohomology with values in the constant system with
singular cohomology. -/
def sectionCohomologyMap (n : ℕ) :
    cohomology K n ⟶ X.singularCohomology (ModuleCat.of R R) R M n :=
  cohomologyPullback f K n ≫ cohomologyCoefficientMap s n ≫ (cohomologyConstantIso X M n).hom

lemma sectionCohomologyMap_def (n : ℕ) :
    sectionCohomologyMap f K s n =
      cohomologyPullback f K n ≫ cohomologyCoefficientMap s n ≫
        (cohomologyConstantIso X M n).hom :=
  (rfl)

end TauCeti.LocalCoefficientSystem

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {P Q : TopPair.{u}} (f : P ⟶ Q)
  (K : LocalCoefficientSystem.{u, u, u} R Q.fst) {M : ModuleCat.{u} R}
  (s : (pullback (Hom.fst f).hom).obj K ⟶ (constantFunctor P.fst).obj M)

/-- **Pulling relative cohomology with values in a local system back along a flat section.** For a
map of pairs `f : P ⟶ Q`, a local system `K` on `Q` and a morphism `s` from `f*K` to the constant
system `M` on `P`, the map `Hⁿ(Q; K) ⟶ Hⁿ(P; R, M)`: the map induced by `f`, followed by the change
of coefficients along `s` and the comparison of relative cohomology with values in the constant
system with relative singular cohomology. -/
def sectionCohomologyMap (n : ℕ) :
    Q.directCohomology K n ⟶ P.singularCohomology (ModuleCat.of R R) R M n :=
  directCohomologyMap f K n ≫ P.directCohomologyCoefficientMap s n ≫
    (P.directCohomologyConstantIso M n).hom

lemma sectionCohomologyMap_def (n : ℕ) :
    sectionCohomologyMap f K s n =
      directCohomologyMap f K n ≫ P.directCohomologyCoefficientMap s n ≫
        (P.directCohomologyConstantIso M n).hom :=
  (rfl)

/-- The pullback along a flat section commutes with the maps from relative to absolute
cohomology. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyπ (n : ℕ) :
    sectionCohomologyMap f K s n ≫ P.singularCohomologyπ (ModuleCat.of R R) R M n =
      Q.directCohomologyπ K n ≫ LocalCoefficientSystem.sectionCohomologyMap (Hom.fst f) K s n := by
  rw [sectionCohomologyMap_def, Category.assoc, Category.assoc,
    directCohomologyConstantIso_hom_comp_singularCohomologyπ,
    directCohomologyπ_naturality_coefficient_assoc, directCohomologyπ_naturality_assoc,
    LocalCoefficientSystem.sectionCohomologyMap_def]

/-- A change of coefficients on the source followed by the pullback along a flat section is the
pullback along the section precomposed with the pulled-back change of coefficients. -/
@[reassoc]
lemma directCohomologyCoefficientMap_comp_sectionCohomologyMap
    {K' : LocalCoefficientSystem.{u, u, u} R Q.fst} (η : K' ⟶ K) (n : ℕ) :
    Q.directCohomologyCoefficientMap η n ≫ sectionCohomologyMap f K s n =
      sectionCohomologyMap f K' ((pullback (Hom.fst f).hom).map η ≫ s) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, directCohomologyMap_naturality_assoc,
    directCohomologyCoefficientMap_comp_assoc]

/-- The restriction of a cosection `s` of `f*K` with values in `M`, over `P`, to the subspace of
`P`: a cosection, with values in `M`, of the pullback along the map of subspaces of the restriction
of `K` to the subspace of `Q`. -/
def subspaceCosection :
    (pullback (Hom.snd f).hom).obj (Q.subspaceSystem K) ⟶ (constantFunctor P.snd).obj M :=
  (subspaceSystemPullbackIso f K).inv ≫ (pullback P.map.hom).map s ≫
    (pullbackConstantIso P.map.hom M).hom

/-- The restriction of a cosection to the subspace takes at a point of the subspace the value of
the cosection at its image, read in the restricted system. -/
@[simp]
lemma subspaceCosection_app (x : FundamentalGroupoid P.snd) :
    (subspaceCosection f K s).app x =
      (subspaceSystemPullbackIso f K).inv.app x ≫
        s.app ((FundamentalGroupoid.map P.map.hom).obj x) := by
  simp only [subspaceCosection, NatTrans.comp_app, LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackConstantIso_hom_app]
  -- What remains composes with the identity of the constant module, written through the
  -- pullback of the constant system, which the simp set cannot rewrite.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **The pullback along a flat section commutes with the connecting morphisms of pairs**, the
section being restricted to the subspaces (`TopPair.subspaceCosection`). -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    LocalCoefficientSystem.sectionCohomologyMap (Hom.snd f) (Q.subspaceSystem K)
          (subspaceCosection f K s) n ≫
        P.singularCohomologyδ (ModuleCat.of R R) R M n m h =
      Q.directCohomologyδ K n m h ≫ sectionCohomologyMap f K s m := by
  rw [sectionCohomologyMap_def, directCohomologyδ_naturality_assoc f K n m h,
    P.directCohomologyδ_naturality_coefficient_assoc s n m h,
    P.directCohomologyδ_comp_directCohomologyConstantIso_hom M n m h,
    LocalCoefficientSystem.sectionCohomologyMap_def, subspaceCosection]
  simp only [cohomologyCoefficientMap_comp, Category.assoc]

end TopPair

namespace TauCeti.TopTriple

open LocalCoefficientSystem

variable {R : Type u} [CommRing R] {T T' : TopTriple.{u}} (φ : T ⟶ T')
  (K : LocalCoefficientSystem.{u, u, u} R T'.fst) {M : ModuleCat.{u} R}
  (s : (pullback (homFst φ).hom).obj K ⟶ (constantFunctor T.fst).obj M)

/-- **The pullback along a flat section commutes with the connecting morphisms of triples.** For a
map of triples `φ : (X, A, B) ⟶ (X', A', B')`, a local system `K` on `X'` and a flat section `s`
of `Hom(φ*K, M)` over `X`, the pullback along the restriction of `s` to `A` followed by the
connecting morphism `Hⁿ(A, B; R, M) ⟶ Hᵐ(X, A; R, M)` is the connecting morphism
`Hⁿ(A', B'; K) ⟶ Hᵐ(X', A'; K)` followed by the pullback along `s`. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    TopPair.sectionCohomologyMap (innerPair.map φ) ((outerPair.obj T').subspaceSystem K)
          (TopPair.subspaceCosection (outerPair.map φ) K s) n ≫
        T.singularCohomologyδ (ModuleCat.of R R) R M n m h =
      T'.directCohomologyδ K n m h ≫ TopPair.sectionCohomologyMap (outerPair.map φ) K s m := by
  -- Both connecting morphisms factor through the maps to the absolute cohomology of the inner pairs
  -- and the connecting morphisms of the outer pairs.
  rw [T.singularCohomologyδ_eq_singularCohomologyπ_comp (ModuleCat.of R R) R M n m h,
    T'.directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ K n m h]
  exact ((Category.assoc _ _ _).symm.trans
    (TopPair.sectionCohomologyMap_comp_singularCohomologyπ _ _ _ n =≫ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (TopPair.sectionCohomologyMap_comp_singularCohomologyδ (outerPair.map φ) K s n m h)))

end TauCeti.TopTriple
