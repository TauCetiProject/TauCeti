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
(`TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap`). Both forms are natural in the
target (`TopPair.directCohomologyMap_comp_sectionCohomologyMap`), and in the source, the cosection
being pulled back (`TopPair.sectionCohomologyMap_comp_singularCohomologyMap`), and similarly for
the absolute form. Followed by the map induced by a section `g` of the map of pairs, it is a change
of values of ordinary relative cohomology when the cosection, read along `g` and precomposed with a
morphism from a constant system to `K`, is constant
(`TopPair.sectionCohomologyMap_comp_singularCohomologyMap_of_comp_eq_id`).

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
* `TopPair.pullbackCosection`, `TauCeti.LocalCoefficientSystem.pullbackCosection`: the pullback
  of a cosection along a map of pairs, or a continuous map.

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

/-- **Pulling back along a flat section is natural in the target space.** For continuous maps
`f : X ⟶ Y` and `g : Y ⟶ Z`, a local system `K` on `Z` and a cosection `s` of `f*(g*K)` over `X`,
the pullback along `g` followed by the pullback along `s` is the pullback, along the composite, of
`s` read as a cosection of `(f ≫ g)*K`. -/
@[reassoc]
lemma cohomologyPullback_comp_sectionCohomologyMap {Z : TopCat.{u}} (g : Y ⟶ Z)
    (K : LocalCoefficientSystem.{u, u, u} R Z)
    (s : (pullback f.hom).obj ((pullback g.hom).obj K) ⟶ (constantFunctor X).obj M) (n : ℕ) :
    cohomologyPullback g K n ≫ sectionCohomologyMap f ((pullback g.hom).obj K) s n =
      sectionCohomologyMap (f ≫ g) K ((pullbackCompIso f.hom g.hom).hom.app K ≫ s) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, cohomologyCoefficientMap_comp,
    Category.assoc, cohomologyPullback_comp_assoc]

section Pullback

variable {W : TopCat.{u}} (g : W ⟶ X)

/-- The pullback of a cosection `s` of `f*K` over `X` along a continuous map `g : W ⟶ X`: a
cosection of `(g ≫ f)*K` over `W`, taking at `w` the value of `s` at `g w`. -/
def pullbackCosection : (pullback (g ≫ f).hom).obj K ⟶ (constantFunctor W).obj M :=
  (pullbackCompIso g.hom f.hom).hom.app K ≫ (pullback g.hom).map s ≫
    (pullbackConstantIso g.hom M).hom

/-- The pullback of a cosection along a continuous map takes at a point the value of the
cosection at its image. -/
@[simp]
lemma pullbackCosection_app (x : FundamentalGroupoid W) :
    (pullbackCosection f K s g).app x = s.app ((FundamentalGroupoid.map g.hom).obj x) := by
  simp only [pullbackCosection, NatTrans.comp_app, pullbackCompIso_hom_app_app, pullback_map_app,
    pullbackConstantIso_hom_app]
  -- What remains composes with the identities of the fibre of `K` and of the constant module,
  -- written through definitionally equal pullbacks, which the simp set cannot rewrite.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **Pulling back along a flat section is natural in the source space.** For a continuous map
`g : W ⟶ X`, the pullback along a cosection `s` over `X` followed by the map induced by `g` on
singular cohomology is the pullback, along the composite, of the pullback of `s` to `W`. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyMap (n : ℕ) :
    sectionCohomologyMap f K s n ≫ TopCat.singularCohomologyMap g n =
      sectionCohomologyMap (g ≫ f) K (pullbackCosection f K s g) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, Category.assoc, Category.assoc,
    ← cohomologyConstantIso_hom_space_naturality, cohomologyPullback_coefficient_naturality_assoc,
    pullbackCosection, cohomologyCoefficientMap_comp, cohomologyCoefficientMap_comp,
    ← cohomologyPullback_comp_assoc, Category.assoc, Category.assoc]

end Pullback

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

variable {f} in
/-- Two maps of pairs with the same ambient component have the same pullback along a flat section,
after the canonical identification of the pulled-back coefficient systems. -/
lemma sectionCohomologyMap_congr {f' : P ⟶ Q} (h : Hom.fst f = Hom.fst f') (n : ℕ) :
    sectionCohomologyMap f K s n =
      sectionCohomologyMap f' K (eqToHom (congrArg (fun g : P.fst ⟶ Q.fst ↦
        (pullback g.hom).obj K) h).symm ≫ s) n := by
  obtain rfl : f = f' := hom_ext_of_fst f h
  rw [eqToHom_refl, Category.id_comp]

/-- **Pulling back along a flat section is natural in the target pair.** For maps of pairs
`f : P ⟶ Q` and `g : Q ⟶ S`, a local system `K` on `S` and a cosection `s` of `f*(g*K)` over `P`,
the map induced by `g` followed by the pullback along `s` is the pullback, along the composite map
of pairs, of `s` read as a cosection of `(f ≫ g)*K`. -/
@[reassoc]
lemma directCohomologyMap_comp_sectionCohomologyMap {S : TopPair.{u}} (g : Q ⟶ S)
    (K : LocalCoefficientSystem.{u, u, u} R S.fst)
    (s : (pullback (Hom.fst f).hom).obj ((pullback (Hom.fst g).hom).obj K) ⟶
      (constantFunctor P.fst).obj M) (n : ℕ) :
    directCohomologyMap g K n ≫ sectionCohomologyMap f ((pullback (Hom.fst g).hom).obj K) s n =
      sectionCohomologyMap (f ≫ g) K ((fstPullbackCompIso f g K).hom ≫ s) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, directCohomologyMap_comp]
  simp only [Category.assoc, ← directCohomologyCoefficientMap_comp_assoc, Iso.inv_hom_id_assoc]

section Pullback

variable {P' : TopPair.{u}} (g : P' ⟶ P)

/-- The pullback of a cosection `s` of `f*K` over `P` along a map of pairs `g : P' ⟶ P`: a
cosection of `(g ≫ f)*K` over `P'`, taking at `x` the value of `s` at `g x`. -/
def pullbackCosection :
    (pullback (Hom.fst (g ≫ f)).hom).obj K ⟶ (constantFunctor P'.fst).obj M :=
  (fstPullbackCompIso g f K).hom ≫ (pullback (Hom.fst g).hom).map s ≫
    (pullbackConstantIso (Hom.fst g).hom M).hom

/-- The pullback of a cosection along a map of pairs takes at a point the value of the cosection
at its image. -/
@[simp]
lemma pullbackCosection_app (x : FundamentalGroupoid P'.fst) :
    (pullbackCosection f K s g).app x =
      s.app ((FundamentalGroupoid.map (Hom.fst g).hom).obj x) := by
  simp only [pullbackCosection, NatTrans.comp_app, fstPullbackCompIso_hom_app,
    LocalCoefficientSystem.pullbackConstantIso_hom_app, LocalCoefficientSystem.pullback_map_app]
  -- As in the absolute case, the remaining identities are written through definitionally equal
  -- pullbacks.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **Pulling back along a flat section is natural in the source pair.** For a map of pairs
`g : P' ⟶ P`, the pullback along a cosection `s` over `P` followed by the map induced by `g` on
relative singular cohomology is the pullback, along the composite map of pairs, of the pullback of
`s` to `P'`. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyMap (n : ℕ) :
    sectionCohomologyMap f K s n ≫ TopPair.singularCohomologyMap g n =
      sectionCohomologyMap (g ≫ f) K (pullbackCosection f K s g) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, Category.assoc, Category.assoc,
    ← directCohomologyConstantIso_hom_pair_naturality, directCohomologyMap_naturality_assoc,
    directCohomologyMap_comp, pullbackCosection, directCohomologyCoefficientMap_comp,
    directCohomologyCoefficientMap_comp]
  simp only [Category.assoc, ← directCohomologyCoefficientMap_comp_assoc, Iso.inv_hom_id_assoc]

end Pullback

/-- **Pulling back along a flat section, then along a section of the map of pairs.** Let
`g : Q ⟶ P` satisfy `g ≫ f = 𝟙 Q`, and let `ι` be a morphism to `K` from the constant system `N`
on `Q`. If `ι` followed by the cosection `s`, at the image under `g` of a point `x` of `Q`, is the
same map `c : N ⟶ M` at every `x`, then the change of coefficients along `ι`, followed by the
pullback along `s` and the map induced by `g`, is the change of values of ordinary relative
cohomology along `c`. -/
lemma sectionCohomologyMap_comp_singularCohomologyMap_of_comp_eq_id (g : Q ⟶ P)
    (hgf : g ≫ f = 𝟙 Q) {N : ModuleCat.{u} R} (ι : (constantFunctor Q.fst).obj N ⟶ K)
    (c : N ⟶ M)
    (hc : ∀ x, ι.app ((FundamentalGroupoid.map (Hom.fst f).hom).obj
        ((FundamentalGroupoid.map (Hom.fst g).hom).obj x)) ≫
      s.app ((FundamentalGroupoid.map (Hom.fst g).hom).obj x) = c) (n : ℕ) :
    (Q.directCohomologyConstantIso N n).inv ≫ Q.directCohomologyCoefficientMap ι n ≫
        sectionCohomologyMap f K s n ≫ TopPair.singularCohomologyMap g n =
      HomologicalComplex.homologyMap
        ((Q.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap R c) n := by
  have hid : TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := N) (g ≫ f) n =
      𝟙 _ := by
    rw [hgf]
    exact singularCohomologyMap_id _ _
  -- The coefficient maps compose to the pullback of the constant system followed by `c`.
  have hs : (pullback (Hom.fst (g ≫ f)).hom).map ι ≫ pullbackCosection f K s g =
      (pullbackConstantIso (Hom.fst (g ≫ f)).hom N).hom ≫ (constantFunctor Q.fst).map c := by
    refine NatTrans.ext (funext fun x ↦ ?_)
    simp only [NatTrans.comp_app, pullbackCosection_app, LocalCoefficientSystem.pullback_map_app,
      LocalCoefficientSystem.pullbackConstantIso_hom_app]
    exact (hc x).trans (Category.id_comp _).symm
  rw [sectionCohomologyMap_comp_singularCohomologyMap, sectionCohomologyMap_def,
    directCohomologyMap_naturality_assoc, ← directCohomologyCoefficientMap_comp_assoc, hs,
    directCohomologyCoefficientMap_comp_assoc,
    directCohomologyConstantIso_hom_coefficient_naturality,
    directCohomologyConstantIso_hom_pair_naturality_assoc, Iso.inv_hom_id_assoc, hid,
    Category.id_comp]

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
