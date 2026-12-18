/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Coordinates
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology

/-!
# The singular homology of a classifying space is group homology

For every group `G`, every commutative ring `k` and every `k`-module `V`, the singular homology of
Milnor's classifying space `classifyingSpace G` with coefficients in `V` is Mathlib's group
homology of `G` with coefficients in the trivial representation `V`, in every degree
(`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`):

`Hₙ(BG; V) ≅ Hₙ(G, V)`.

For `V = k` this is `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`:
`Hₙ(BG; k) ≅ Hₙ(G, k)`, which agrees with
`IsQuotientCoveringMap.singularHomologyIsoGroupHomology` for the orbit map of `universalGSpace G`
(`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology`).

The identification is assembled from the local-coefficient comparison. Singular homology with
coefficients in `V` is twisted homology with coefficients in the constant system `V`
(`TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso`); the constant system is the local
system associated to the trivial representation on `V` by the orbit map of the countable join
(`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`); and the homology of `BG` with local
coefficients is group homology (`TauCeti.classifyingSpaceTwistedHomologyIsoGroupHomology`), since
the countable join `universalGSpace G` is contractible and its orbit map is the quotient covering
map of a free action. No hypothesis on `G` is needed.

The identification is natural in the group: for every `φ : G →* H`, the map
`Hₙ(BG; V) ⟶ Hₙ(BH; V)` induced by the strictly functorial map `MonoidHom.classifyingSpaceMap φ` is
Mathlib's change-of-group map `groupHomology.map φ`
(`MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality`). No hypothesis
on `φ` is needed. `TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Functor` packages this as
a natural isomorphism of functors on `GrpCat`.

## Main definitions

* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`: the isomorphism
  `Hₙ(BG; V) ≅ Hₙ(G, V)`.
* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`: its case `V = k`,
  `Hₙ(BG; k) ≅ Hₙ(G, k)`.

## Main results

* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_def`: the composite
  defining the general comparison.
* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology_def`: the case `V = k`.
* `TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology`:
  agreement of the `V = k` comparison with
  `IsQuotientCoveringMap.singularHomologyIsoGroupHomology` for the orbit map.
* `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality`,
  `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_inv_naturality`,
  `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality`,
  `MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomology_inv_naturality`: the isomorphisms
  are natural in the group.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section II.4 and Section III.8.
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. 63 (1956), 430--436.
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti

variable (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]

/-- **The singular homology of the classifying space with coefficients in a module is group
homology**: for a commutative ring `k`, a `k`-module `V` and a group `G`, the singular homology
`Hₙ(BG; V)` of Milnor's classifying space is Mathlib's group homology `Hₙ(G, V)` with `G` acting
trivially on `V`. It identifies singular homology with twisted homology for the constant system
`V`, that system with the local system of the trivial representation on `V`, and the twisted
homology of `BG` with group homology. -/
def classifyingSpaceSingularHomologyIsoGroupHomologyTrivial (G : Type u) [Group G] (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj
        (TopCat.of (classifyingSpace G)) ≅
      groupHomology (Rep.trivial k G V) n :=
  (twistedHomologyConstantIso.{u, u, u} (TopCat.of (classifyingSpace G)) (ModuleCat.of k V)
      n).symm ≪≫
    twistedHomologyCoefficientIso
      ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemTrivialIso k V).symm n ≪≫
    classifyingSpaceTwistedHomologyIsoGroupHomology k (Rep.trivial k G V) n

/-- `classifyingSpaceSingularHomologyIsoGroupHomologyTrivial` is the composite of the
constant-system comparison, the identification of the local system of the trivial representation
with the constant system, and the local-coefficient comparison with group homology. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_def (G : Type u) [Group G]
    (n : ℕ) :
    classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n =
      (twistedHomologyConstantIso.{u, u, u} (TopCat.of (classifyingSpace G)) (ModuleCat.of k V)
          n).symm ≪≫
        twistedHomologyCoefficientIso
          ((isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemTrivialIso k
            V).symm n ≪≫
        classifyingSpaceTwistedHomologyIsoGroupHomology k (Rep.trivial k G V) n :=
  (rfl)

/-- **The singular homology of the classifying space is group homology**: for every group `G`,
the singular homology `Hₙ(BG; k)` of Milnor's classifying space with coefficients in a
commutative ring `k` is Mathlib's group homology `Hₙ(G, k)` of the trivial representation. It is
the case `V = k` of `classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`. -/
def classifyingSpaceSingularHomologyIsoGroupHomology (G : Type u) [Group G] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n ≅
      groupHomology (Rep.trivial k G k) n :=
  classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k k G n

/-- `classifyingSpaceSingularHomologyIsoGroupHomology` is
`classifyingSpaceSingularHomologyIsoGroupHomologyTrivial` with coefficients `V = k`. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomology_def (G : Type u) [Group G] (n : ℕ) :
    classifyingSpaceSingularHomologyIsoGroupHomology k G n =
      classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k k G n :=
  (rfl)

private theorem singularChainsRepCoinvariantsTensorIso_classifyingSpaceProj_hom
    (G : Type u) [Group G] :
    let p : TopCat.of (universalGSpace G) ⟶ TopCat.of (classifyingSpace G) :=
      TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
    let hG : IsQuotientCoveringMap p G := isQuotientCoveringMap_classifyingSpaceProj G
    (hG.singularChainsRepCoinvariantsTensorIso k).hom =
      (hG.coinvariantsTensorSingularChainsRepIsoTwisted k (Rep.trivial k G k)).hom ≫
        twistedChainComplexCoefficientMap.{u, u, u}
          (hG.associatedLocalSystemTrivialIso k k).hom ≫
        (twistedChainComplexConstantIso.{u, u, u} (TopCat.of (classifyingSpace G))
          (ModuleCat.of k k)).hom := by
  intro p hG
  have := hG.toContinuousConstSMul
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    Rep.coinvariantsTensor_hom_ext (LinearMap.ext fun (a : k) ↦
      singularChains_linearMap_ext fun τ ↦ ?_)
  -- `singularChains_linearMap_ext` identifies the carrier of `(singularChainsRep k _ G).X n` with
  -- `((singularChains k).obj _).X n` up to unfolding `singularChainsRep`, leaving the `compr₂` goal
  -- ill-typed at implicit transparency for `rw`/`simp`; unfold `compr₂`, composition, and
  -- `(singularChainsRep k _ G).X n` here in one elementwise `change`.
  change ((hG.singularChainsRepCoinvariantsTensorIso k).hom.f n).hom
      (Rep.coinvariantsTensorMk (Rep.trivial k G k)
        (Rep.of (singularChainsRepresentation k (TopCat.of (universalGSpace G)) G n)) a
        (simplexChain τ 1)) =
    ((twistedChainComplexConstantIso.{u, u, u} (TopCat.of (classifyingSpace G))
        (ModuleCat.of k k)).hom.f n).hom
      (((twistedChainComplexCoefficientMap.{u, u, u}
        (hG.associatedLocalSystemTrivialIso k k).hom).f n).hom
        (((hG.coinvariantsTensorSingularChainsRepIsoTwisted k
          (Rep.trivial k G k)).hom.f n).hom
          (Rep.coinvariantsTensorMk (Rep.trivial k G k)
            (Rep.of (singularChainsRepresentation k (TopCat.of (universalGSpace G)) G n)) a
            (simplexChain τ 1))))
  rw [hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk k n a
    (simplexChain τ 1), singularChains_map_f_simplexChain, ← simplexChain_eq_smul]
  -- `rw` and `simp` cannot cross the unexposed `singularChainsRepresentation` carrier inside the
  -- domain of `coinvariantsTensorSingularChainsRepIsoTwisted` (implicit-transparency mismatch), so
  -- apply the remaining evaluation lemmas step by step with `congrArg` and `Eq.trans`.
  refine Eq.symm ?_
  let f₂ := ((twistedChainComplexCoefficientMap.{u, u, u}
    (hG.associatedLocalSystemTrivialIso k k).hom).f n).hom
  let f₃ := ((twistedChainComplexConstantIso.{u, u, u} (TopCat.of (classifyingSpace G))
    (ModuleCat.of k k)).hom.f n).hom
  have h₁ := hG.coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk k (A := Rep.trivial k G k)
    n a τ
  have h₂ := twistedChainComplexCoefficientMap_f_ι_apply.{u, u, u}
    (hG.associatedLocalSystemTrivialIso k k).hom n ((TopCat.toSSet.map p).app _ τ)
  have h₃ := (hG.associatedLocalSystemTrivialIso_hom_app_coinvariantsTensorMk k k
    (initialSheet τ) a 1).trans (one_smul k a)
  refine (congrArg (fun v ↦ f₃ (f₂ v)) h₁).trans ((congrArg f₃ (h₂ _)).trans ?_)
  refine (congrArg (fun v ↦ f₃ ((ιTwistedChainComplex _ n _).hom v)) h₃).trans ?_
  refine (ModuleCat.comp_apply
    (ιTwistedChainComplex ((constantFunctor _).obj (ModuleCat.of k k)) n _)
    ((twistedChainComplexConstantIso.{u, u, u} (TopCat.of (classifyingSpace G))
      (ModuleCat.of k k)).hom.f n) a).symm.trans ?_
  rw [ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f]
  -- `simplexChain σ a` unfolds via `SSet.ιChainComplex` to `(Sigma.ι _ σ).hom a`.
  rfl

/-- `classifyingSpaceSingularHomologyIsoGroupHomology` agrees with
`IsQuotientCoveringMap.singularHomologyIsoGroupHomology` for the orbit map of
`universalGSpace G`. -/
theorem classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology
    (G : Type u) [Group G] (n : ℕ) :
    classifyingSpaceSingularHomologyIsoGroupHomology k G n =
      IsQuotientCoveringMap.singularHomologyIsoGroupHomology
        (E := TopCat.of (universalGSpace G))
        (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
        (isQuotientCoveringMap_classifyingSpaceProj G) k n := by
  let p : TopCat.of (universalGSpace G) ⟶ TopCat.of (classifyingSpace G) :=
    TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  let hG : IsQuotientCoveringMap p G := isQuotientCoveringMap_classifyingSpaceProj G
  have := hG.toContinuousConstSMul
  have := hG.isCancelSMul
  let := Classical.decEq G
  have hinv :
      (twistedChainComplexConstantIso.{u, u, u} (TopCat.of (classifyingSpace G))
          (ModuleCat.of k k)).inv ≫
        twistedChainComplexCoefficientMap.{u, u, u}
          (hG.associatedLocalSystemTrivialIso k k).inv ≫
        (hG.coinvariantsTensorSingularChainsRepIsoTwisted k (Rep.trivial k G k)).inv =
      (hG.singularChainsRepCoinvariantsTensorIso k).inv := by
    refine (Iso.inv_ext ?_).symm
    rw [singularChainsRepCoinvariantsTensorIso_classifyingSpaceProj_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← twistedChainComplexCoefficientMap_comp_assoc,
      Iso.hom_inv_id, twistedChainComplexCoefficientMap_id, Category.id_comp, Iso.hom_inv_id]
  refine Iso.ext ?_
  rw [classifyingSpaceSingularHomologyIsoGroupHomology_def,
    classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_def,
    Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, twistedHomologyCoefficientIso_hom, Iso.symm_hom,
    classifyingSpaceTwistedHomologyIsoGroupHomology_def,
    IsQuotientCoveringMap.twistedHomologyIsoGroupHomology_hom_eq,
    IsQuotientCoveringMap.singularHomologyIsoGroupHomology_hom_eq]
  -- `twistedHomologyConstantIso` and `singularChainsResolution` are unexposed outside their
  -- modules, so `homologyMap_comp_assoc` is applied in term mode where definitional equalities
  -- hold.
  exact (congrArg (· ≫ _) (twistedHomologyConstantIso_inv.{u, u, u}
      (TopCat.of (classifyingSpace G)) (ModuleCat.of k k) n)).trans
    ((congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp_assoc
      (twistedChainComplexCoefficientMap.{u, u, u} (hG.associatedLocalSystemTrivialIso k k).inv)
      (hG.coinvariantsTensorSingularChainsRepIsoTwisted k (Rep.trivial k G k)).inv n _).symm).trans
      ((HomologicalComplex.homologyMap_comp_assoc
        (twistedChainComplexConstantIso.{u, u, u} (TopCat.of (classifyingSpace G))
          (ModuleCat.of k k)).inv
        (twistedChainComplexCoefficientMap.{u, u, u}
          (hG.associatedLocalSystemTrivialIso k k).inv ≫
          (hG.coinvariantsTensorSingularChainsRepIsoTwisted k
            (Rep.trivial k G k)).inv) n _).symm.trans
        (congrArg (fun f ↦ HomologicalComplex.homologyMap f n ≫ _) hinv)))

end TauCeti

namespace MonoidHom

open TauCeti

variable {G H : Type u} [Group G] [Group H] (φ : G →* H)

section Trivial

variable (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]

/-- **The singular homology of the classifying space is naturally group homology.** For every
group homomorphism `φ : G →* H`, the identifications `Hₙ(BG; V) ≅ Hₙ(G, V)` and
`Hₙ(BH; V) ≅ Hₙ(H, V)` carry the map induced by `MonoidHom.classifyingSpaceMap φ` to Mathlib's
change-of-group map `groupHomology.map φ`, with the identity on the trivial coefficients `V`. -/
@[reassoc]
theorem classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
        (TopCat.ofHom φ.classifyingSpaceMap) ≫
        (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V H n).hom =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G V) (B := Rep.trivial k H V) (𝟙 _) n := by
  simp only [classifyingSpaceSingularHomologyIsoGroupHomologyTrivial, Iso.trans_hom, Iso.symm_hom,
    twistedHomologyCoefficientIso_hom, Category.assoc]
  -- Singular homology is twisted homology with constant coefficients, naturally in the space; the
  -- constant system is the local system of the trivial representation, naturally along `φ`.
  rw [twistedHomologyConstantIso_inv_space_naturality_assoc.{u, u, u},
    reassoc_of% (twistedHomologyMap_naturality.{u, u, u} (TopCat.ofHom φ.classifyingSpaceMap)
      ((isQuotientCoveringMap_classifyingSpaceProj H).associatedLocalSystemTrivialIso k V).inv n),
    φ.classifyingSpaceTwistedHomologyIsoGroupHomology_hom_pullback k (Rep.trivial k H V) n,
    ← twistedHomologyCoefficientMap_comp_assoc, ← twistedHomologyCoefficientMap_comp_assoc,
    Category.assoc, classifyingSpaceLocalSystemPullbackIso_def,
    IsQuotientCoveringMap.associatedLocalSystemTrivialIso_inv_naturality_over]
  -- What remains differs only by `Rep.res φ (Rep.trivial k H V) = Rep.trivial k G V`, which holds
  -- by definition of the restriction; the existing statements use the same identification.
  rfl

/-- The inverse identification of group homology with the singular homology of the classifying
space with coefficients in `V` is natural in the group. -/
@[reassoc]
theorem classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_inv_naturality (n : ℕ) :
    groupHomology.map φ (A := Rep.trivial k G V) (B := Rep.trivial k H V) (𝟙 _) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V H n).inv =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).inv ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k V)).map (TopCat.ofHom φ.classifyingSpaceMap) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    φ.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality k V n,
    Iso.inv_hom_id_assoc]

end Trivial

/-- **The singular homology of the classifying space is naturally group homology.** For every
group homomorphism `φ : G →* H`, the identifications `Hₙ(BG; k) ≅ Hₙ(G, k)` and
`Hₙ(BH; k) ≅ Hₙ(H, k)` carry the map induced by `MonoidHom.classifyingSpaceMap φ` to Mathlib's
change-of-group map `groupHomology.map φ`, with the identity on the trivial coefficients `k`. -/
@[reassoc]
theorem classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality
    (k : Type u) [CommRing k] (n : ℕ) :
    HomologicalComplex.homologyMap
        ((singularChains k).map (TopCat.ofHom φ.classifyingSpaceMap)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k H n).hom =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom ≫
        groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k G k)) n :=
  -- Singular homology with coefficients in `k` is by definition the homology of `singularChains k`.
  φ.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality k k n

/-- The inverse identification of group homology with the singular homology of the classifying
space is natural in the group. -/
@[reassoc]
theorem classifyingSpaceSingularHomologyIsoGroupHomology_inv_naturality
    (k : Type u) [CommRing k] (n : ℕ) :
    groupHomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k G k)) n ≫ (classifyingSpaceSingularHomologyIsoGroupHomology k H n).inv =
      (classifyingSpaceSingularHomologyIsoGroupHomology k G n).inv ≫
        HomologicalComplex.homologyMap
          ((singularChains k).map (TopCat.ofHom φ.classifyingSpaceMap)) n :=
  φ.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_inv_naturality k k n

end MonoidHom
