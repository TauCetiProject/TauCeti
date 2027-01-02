/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Singular.Fibration.PullbackHomotopic
import TauCeti.AlgebraicTopology.Homotopy.CellularWhitehead
import TauCeti.AlgebraicTopology.Singular.Fibration.BaseChange

/-!
# Maps over different bases and independence of the CW approximation

The Serre spectral sequence of a Serre fibration `p : E ⟶ B` over an arbitrary base is that of the
pullback of `p` along a CW approximation `γ : X ⟶ B`. This file compares the spectral sequences
obtained from different approximations, and more generally those of two fibrations over different
arbitrary bases.

Let `f : E ⟶ E'` be a map from `p` to a Serre fibration `p' : E' ⟶ B'` over a map `g : B ⟶ B'`, and
let `γ : X ⟶ B` and `γ' : Y ⟶ B'` be maps from CW complexes. A cellular map `ψ : X ⟶ Y` together
with a homotopy `K` from `γ ≫ g` to `ψ ≫ γ'` gives a morphism from the spectral object of the
pullback of `p` along `γ` to that of the pullback of `p'` along `γ'`
(`TauCeti.TopCat.serreSpectralObjectMapOfHomotopy`). It is the composite of

* the map `X ×_B E ⟶ X ×_{B'} E'` over `X` induced by `f`,
* the isomorphism between the pullbacks of `p'` along the homotopic maps `γ ≫ g` and `ψ ≫ γ'`
  (`TauCeti.TopCat.pullbackSpectralObjectIsoOfHomotopy`), and
* the base change of the pullback of `p'` along `γ'` to `X` along `ψ`.

If `γ` and `γ'` are weak homotopy equivalences, then on the abutments this morphism is the map
`Hₙ(f) : Hₙ(E; R) ⟶ Hₙ(E'; R)`
(`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIso_hom_naturality_of_homotopy`). If `ψ` is a
weak homotopy equivalence and `f` is a homology isomorphism on fibres, it is an isomorphism on the
pages `r ≥ 3`, that is from the classical second page on
(`TauCeti.TopCat.isIso_spectralSequenceMap_serreSpectralObjectMapOfHomotopy_hom`).

Such `ψ` and `K` exist when `γ'` is a weak homotopy equivalence. This gives

* **maps of Serre fibrations over different arbitrary bases** (existence): for every map `f` of
  Serre fibrations over a map `g` of bases there is a morphism of the spectral objects which is
  `Hₙ(f)` on the abutments, and an isomorphism from the classical second page on when `g` is a weak
  homotopy equivalence and `f` is a homology isomorphism on fibres
  (`TauCeti.TopCat.exists_arbitraryBaseSerreSpectralObject_hom`);
* **independence of the CW approximation**: the spectral sequences obtained from any two CW
  approximations of `B` are isomorphic from the classical second page on, compatibly with the
  identifications of their abutments with `Hₙ(E; R)`
  (`TauCeti.TopCat.exists_serreSpectralObject_pullback_hom_isIso_spectralSequenceMap_hom`).

The first pages depend on the cells of the approximation, so the pages `r ≥ 3` are the best possible
range. The statements do not say that the morphism on the pages `r ≥ 3` is independent of the
choices of `ψ` and `K`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2 and Section 5.1 (the Leray–Serre spectral sequence and its naturality).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.18 and Corollary 4.19 (uniqueness of CW approximations).
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex AlgebraicTopology
open Abelian.SpectralObject (coreE₂Cohomological spectralSequenceMap)

universe u

namespace TauCeti.TopCat

variable {E E' B B' X Y : _root_.TopCat.{u}} [T2Space X] [T2Space Y] [CWComplex (univ : Set X)]
  [CWComplex (univ : Set Y)] {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'} {γ : X ⟶ B}
  {γ' : Y ⟶ B'} {ψ : X ⟶ Y}

/-- The map `X ×_B E ⟶ X ×_{B'} E'` over `X` carries the skeletal filtration into the filtration by
the preimages of the skeleta of `X`. -/
theorem _root_.CategoryTheory.CommSq.mapsTo_pullbackMapOfCompEq_preimage_skeletonLT
    (sq : CommSq f p p' g) (γ : X ⟶ B) (q : ℤ) :
    MapsTo (sq.pullbackMapOfCompEq (h := γ) (h' := γ ≫ g) (𝟙 X) (Category.id_comp _))
      (preimageSkeleton (univ : Set X) (_root_.TopCat.pullbackFst γ p) q)
      (_root_.TopCat.pullbackFst (γ ≫ g) p' ⁻¹'
        skeletonLT (univ : Set X) ((q + 1).toNat : ℕ∞)) := by
  rw [preimageSkeleton_def]
  exact TopCat.Hom.mapsTo_preimage_of_comp_eq_comp _
    (sq.pullbackMapOfCompEq_comp_pullbackFst _ _) fun _ hx ↦ hx

/-- For a cellular map `ψ : X ⟶ Y` and a space `p : E ⟶ Y` over `Y`, the projection
`X ×_Y E ⟶ E` carries the filtration by the preimages of the skeleta of `X` into the skeletal
filtration. -/
theorem mapsTo_pullbackSnd_preimageSkeleton (p : E ⟶ Y)
    (hψ : ∀ n : ℕ, MapsTo ψ (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n)) (q : ℤ) :
    MapsTo (_root_.TopCat.pullbackSnd ψ p)
      (_root_.TopCat.pullbackFst ψ p ⁻¹' skeletonLT (univ : Set X) ((q + 1).toNat : ℕ∞))
      (preimageSkeleton (univ : Set Y) p q) := by
  rw [preimageSkeleton_def]
  exact TopCat.Hom.mapsTo_preimage_of_comp_eq_comp _
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst ψ p).w (hψ _)

variable (R : Type u) [Ring R] (hp : serreFibrations p) (hp' : serreFibrations p')
  (sq : CommSq f p p' g)
  (hψ : ∀ n : ℕ, MapsTo ψ (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n))
  (K : _root_.TopCat.Homotopy (γ ≫ g) (ψ ≫ γ'))

/-- **The morphism of Serre spectral objects of a map of fibrations over a homotopy commutative
square of CW complexes.** Let `f` be a map from `p` to a Serre fibration `p'` over `g : B ⟶ B'`, and
let `γ : X ⟶ B` and `γ' : Y ⟶ B'` be maps from CW complexes. A cellular map `ψ : X ⟶ Y` and a
homotopy `K` from `γ ≫ g` to `ψ ≫ γ'` induce this morphism from the spectral object of the pullback
of `p` along `γ` to that of the pullback of `p'` along `γ'`, both filtered by the preimages of the
skeleta. When `γ` and `γ'` are weak homotopy equivalences, the map on abutments is the map in
homology induced by `f`
(`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIso_hom_naturality_of_homotopy`). -/
def serreSpectralObjectMapOfHomotopy :
    serreSpectralObject (univ : Set X) (_root_.TopCat.pullbackFst γ p) (ModuleCat.of R R) ⟶
      serreSpectralObject (univ : Set Y) (_root_.TopCat.pullbackFst γ' p') (ModuleCat.of R R) :=
  CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _) (monotone_preimageSkeleton _)
      (Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X)))
      (sq.pullbackMapOfCompEq (𝟙 X) (Category.id_comp _))
      (sq.mapsTo_pullbackMapOfCompEq_preimage_skeletonLT γ)) ≫
    (pullbackSpectralObjectIsoOfHomotopy (ModuleCat.of R R) K
      (monotone_skeletonLT_toNat (univ : Set X)) hp'
      (_root_.TopCat.isPullback_pullbackSnd_pullbackFst (γ ≫ g) p')
      ((_root_.TopCat.isPullback_pullbackSnd_pullbackFst ψ _).paste_horiz
        (_root_.TopCat.isPullback_pullbackSnd_pullbackFst γ' p'))).hom ≫
      CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _)
        (Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X)))
        (monotone_preimageSkeleton _)
        (_root_.TopCat.pullbackSnd ψ (_root_.TopCat.pullbackFst γ' p'))
        (mapsTo_pullbackSnd_preimageSkeleton _ hψ))

/-- The morphism `TauCeti.TopCat.serreSpectralObjectMapOfHomotopy` is the composite of the map over
`X` induced by `f`, of the isomorphism between the pullbacks of `p'` along the homotopic maps
`γ ≫ g` and `ψ ≫ γ'`, and of the base change along `ψ`. -/
lemma serreSpectralObjectMapOfHomotopy_def : serreSpectralObjectMapOfHomotopy R hp' sq hψ K =
    CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _) (monotone_preimageSkeleton _)
        (Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X)))
        (sq.pullbackMapOfCompEq (𝟙 X) (Category.id_comp _))
        (sq.mapsTo_pullbackMapOfCompEq_preimage_skeletonLT γ)) ≫
      (pullbackSpectralObjectIsoOfHomotopy (ModuleCat.of R R) K
        (monotone_skeletonLT_toNat (univ : Set X)) hp'
        (_root_.TopCat.isPullback_pullbackSnd_pullbackFst (γ ≫ g) p')
        ((_root_.TopCat.isPullback_pullbackSnd_pullbackFst ψ _).paste_horiz
          (_root_.TopCat.isPullback_pullbackSnd_pullbackFst γ' p'))).hom ≫
        CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _)
          (Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X)))
          (monotone_preimageSkeleton _)
          (_root_.TopCat.pullbackSnd ψ (_root_.TopCat.pullbackFst γ' p'))
          (mapsTo_pullbackSnd_preimageSkeleton _ hψ)) :=
  (rfl)

/-- **The morphism of a homotopy commutative square on the abutments.** Under the identifications
`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIso` of the abutments in degree `-n` with
`Hₙ(E; R)` and `Hₙ(E'; R)`, for weak homotopy equivalences `γ` and `γ'`, the morphism
`TauCeti.TopCat.serreSpectralObjectMapOfHomotopy` is the map `Hₙ(f)`. -/
@[reassoc]
theorem serreSpectralObjectPullbackAbutmentIso_hom_naturality_of_homotopy
    (hγ : γ.hom.IsWeakHomotopyEquivalence) (hγ' : γ'.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    ((serreSpectralObjectMapOfHomotopy R hp' sq hψ K).hom (-n)).app
          (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (serreSpectralObjectPullbackAbutmentIso hp' (ModuleCat.of R R) (univ : Set Y) hγ' n).hom =
      (serreSpectralObjectPullbackAbutmentIso hp (ModuleCat.of R R) (univ : Set X) hγ n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f := by
  let F := singularChains R
  let Hn {U V : _root_.TopCat.{u}} (a : U ⟶ V) := HomologicalComplex.homologyMap (F.map a) n
  have hHn {U V W : _root_.TopCat.{u}} (a : U ⟶ V) (b : V ⟶ W) : Hn a ≫ Hn b = Hn (a ≫ b) := by
    rw [← HomologicalComplex.homologyMap_comp, ← F.map_comp]
  -- The first and the third factor on the abutments.
  have e₁ := chainFiltrationAbutmentIso_hom_naturality (𝟙 F) (monotone_preimageSkeleton _)
    (Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X))) _
    (sq.mapsTo_pullbackMapOfCompEq_preimage_skeletonLT γ) n
  have e₃ := chainFiltrationAbutmentIso_hom_naturality (𝟙 F)
    (Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X)))
    (monotone_preimageSkeleton _) _
    (mapsTo_pullbackSnd_preimageSkeleton (_root_.TopCat.pullbackFst γ' p') hψ) n
  rw [NatTrans.id_app, Category.comp_id] at e₁ e₃
  have h : ((serreSpectralObjectMapOfHomotopy R hp' sq hψ K).hom (-n)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (chainFiltrationAbutmentIso F (monotone_preimageSkeleton _) n).hom ≫
          Hn (_root_.TopCat.pullbackSnd γ' p') =
      (chainFiltrationAbutmentIso F (monotone_preimageSkeleton _) n).hom ≫
        Hn (_root_.TopCat.pullbackSnd γ p) ≫ Hn f := by
    rw [serreSpectralObjectMapOfHomotopy_def, Abelian.SpectralObject.comp_hom,
      Abelian.SpectralObject.comp_hom, NatTrans.comp_app, NatTrans.comp_app, Category.assoc,
      Category.assoc, reassoc_of% e₃, hHn,
      chainFiltrationAbutmentIso_hom_naturality_of_homotopy,
      reassoc_of% e₁, hHn, CommSq.pullbackMapOfCompEq_comp_pullbackSnd, hHn]
  rw [serreSpectralObjectPullbackAbutmentIso_hom, serreSpectralObjectPullbackAbutmentIso_hom]
  -- The homology of the singular chains and singular homology agree only up to unfolding, so the
  -- last reassociation is a term.
  exact h.trans (Category.assoc _ _ _).symm

include hp in
/-- **The comparison theorem for homotopy commutative squares.** If `ψ` is a weak homotopy
equivalence and `f` induces isomorphisms on the homology `Hq(-; R)` of the fibres over the images
under `γ` of the centres of the cells of `X`, then `TauCeti.TopCat.serreSpectralObjectMapOfHomotopy`
induces isomorphisms of Serre spectral sequences on every page `r ≥ 3`, that is from the classical
second page on. -/
theorem isIso_spectralSequenceMap_serreSpectralObjectMapOfHomotopy_hom
    (hψw : ψ.hom.IsWeakHomotopyEquivalence)
    (hfib : ∀ k (j : cell (univ : Set X) k) (q : ℕ), IsIso (((singularHomologyFunctor
      (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map (sq.fiberMap (γ (map k j 0)))))
    (r : ℤ) (hr : 3 ≤ r) :
    IsIso ((spectralSequenceMap coreE₂Cohomological
      (serreSpectralObjectMapOfHomotopy R hp' sq hψ K)).hom r (by lia)) := by
  have hr₂ : 2 ≤ r := by lia
  have hl : sq.pullbackMapOfCompEq (h := γ) (h' := γ ≫ g) (𝟙 X) (Category.id_comp _) ≫
      _root_.TopCat.pullbackFst (γ ≫ g) p' = _root_.TopCat.pullbackFst γ p := by
    rw [CommSq.pullbackMapOfCompEq_comp_pullbackFst, Category.comp_id]
  -- The map over `X` is an isomorphism on fibres, hence on spectral sequences.
  have h₁ : IsIso (serreSpectralSequenceMapOver (univ : Set X) (ModuleCat.of R R) hl) := by
    refine isIso_serreSpectralSequenceMapOver (mem_serreFibrations_pullbackFst hp _)
      (mem_serreFibrations_pullbackFst hp' _) (ModuleCat.of R R) hl fun k j q ↦ ?_
    have := hfib k j q
    rw [CommSq.preimageMap_pullbackMapOfCompEq_id, Functor.map_comp, Functor.map_comp]
    infer_instance
  have h₁₂ : IsIso ((serreSpectralSequenceMapOver (univ : Set X)
      (ModuleCat.of R R) hl).hom r hr₂) := inferInstance
  have h₁' := isIso_filteredSpaceSpectralSequenceMap_hom_congr
    (hX₁ := monotone_preimageSkeleton _)
    (hX₁' := Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X)))
    (hg₁ := sq.mapsTo_pullbackMapOfCompEq_preimage_skeletonLT γ) rfl
    (funext fun q ↦ preimageSkeleton_def _ q) r hr₂ h₁₂
  -- The base change along `ψ` is an isomorphism from the second page on.
  have h₃ := isIso_filteredSpaceSpectralSequenceMap_hom_congr
    (hX₁ := Set.monotone_preimage.comp (monotone_skeletonLT_toNat (univ : Set X)))
    (hX₁' := monotone_preimageSkeleton _) (hg₁ := mapsTo_pullbackSnd_preimageSkeleton _ hψ)
    (funext fun q ↦ preimageSkeleton_def _ q) rfl r hr₂
    (isIso_serreSpectralSequenceMap_hom_of_isPullback (mem_serreFibrations_pullbackFst hp' γ')
      (_root_.TopCat.isPullback_pullbackSnd_pullbackFst ψ _) hψw hψ (ModuleCat.of R R) r hr)
  rw [filteredSpaceSpectralSequenceMap_def] at h₁' h₃
  rw [serreSpectralObjectMapOfHomotopy_def, Abelian.SpectralObject.spectralSequenceMap_comp,
    Abelian.SpectralObject.spectralSequenceMap_comp, SpectralSequence.comp_hom,
    SpectralSequence.comp_hom]
  infer_instance

/-- **Maps of Serre fibrations over different bases induce morphisms of spectral objects
(existence), for arbitrary CW approximations.** Let `f` be a map of Serre fibrations from
`p : E ⟶ B` to `p' : E' ⟶ B'` over `g : B ⟶ B'`, and let `γ : X ⟶ B` and `γ' : Y ⟶ B'` be CW
approximations. There is a morphism between the spectral objects
of the pullbacks of `p` along `γ` and of `p'` along `γ'` which is the map `Hₙ(f)` on the abutments.
If moreover `g` is a weak homotopy equivalence and `f` is a homology isomorphism on fibres, it is an
isomorphism of spectral sequences on every page `r ≥ 3`, that is from the classical second page
on. -/
theorem exists_serreSpectralObject_pullback_hom
    (hγ : γ.hom.IsWeakHomotopyEquivalence) (hγ' : γ'.hom.IsWeakHomotopyEquivalence) :
    ∃ φ : serreSpectralObject (univ : Set X) (_root_.TopCat.pullbackFst γ p) (ModuleCat.of R R) ⟶
        serreSpectralObject (univ : Set Y) (_root_.TopCat.pullbackFst γ' p') (ModuleCat.of R R),
      (∀ n : ℕ, (φ.hom (-n)).app (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
          (serreSpectralObjectPullbackAbutmentIso hp' (ModuleCat.of R R) (univ : Set Y) hγ' n).hom =
        (serreSpectralObjectPullbackAbutmentIso hp (ModuleCat.of R R) (univ : Set X) hγ n).hom ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f) ∧
      (g.hom.IsWeakHomotopyEquivalence →
        (∀ (b : B) (q : ℕ), IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).map (sq.fiberMap b))) →
        ∀ (r : ℤ) (hr : 3 ≤ r),
          IsIso ((spectralSequenceMap coreE₂Cohomological φ).hom r (by lia))) := by
  obtain ⟨ψ, h, hψ⟩ := hγ'.exists_comp_homotopic_mapsTo_skeletonLT (γ ≫ g).hom
  let K : _root_.TopCat.Homotopy (γ ≫ g) (_root_.TopCat.ofHom ψ ≫ γ') := h.some.symm
  refine ⟨serreSpectralObjectMapOfHomotopy R hp' sq (ψ := _root_.TopCat.ofHom ψ) hψ K,
    serreSpectralObjectPullbackAbutmentIso_hom_naturality_of_homotopy R hp hp' sq hψ K hγ hγ',
    fun hg hfib r hr ↦ ?_⟩
  exact isIso_spectralSequenceMap_serreSpectralObjectMapOfHomotopy_hom R hp hp' sq hψ K
    (hγ'.of_postcomp ((hg.comp hγ).of_homotopic h.symm)) (fun k j q ↦ hfib _ q) r hr

/-- **Maps of Serre fibrations over different arbitrary bases induce morphisms of spectral objects
(existence).** Let `f` be a map of Serre fibrations from `p : E ⟶ B` to `p' : E' ⟶ B'` over
`g : B ⟶ B'`, with no hypothesis on the bases.
There is a morphism between the spectral objects of the Serre spectral sequences of `p` and `p'`
over arbitrary bases which is the map `Hₙ(f)` on the abutments. If moreover `g` is a weak homotopy
equivalence and `f` is a homology isomorphism on fibres, it is an isomorphism of spectral sequences
on every page `r ≥ 3`, that is from the classical second page on. -/
theorem exists_arbitraryBaseSerreSpectralObject_hom :
    ∃ φ : p.arbitraryBaseSerreSpectralObject (ModuleCat.of R R)
        ⟶ p'.arbitraryBaseSerreSpectralObject (ModuleCat.of R R),
      (∀ n : ℕ, (φ.hom (-n)).app (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
          (arbitraryBaseSerreAbutmentIso hp' (ModuleCat.of R R) n).hom =
        (arbitraryBaseSerreAbutmentIso hp (ModuleCat.of R R) n).hom ≫
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f) ∧
      (g.hom.IsWeakHomotopyEquivalence →
        (∀ (b : B) (q : ℕ), IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).map (sq.fiberMap b))) →
        ∀ (r : ℤ) (hr : 3 ≤ r),
          IsIso ((spectralSequenceMap coreE₂Cohomological φ).hom r (by lia))) := by
  obtain ⟨φ, h, h'⟩ := exists_serreSpectralObject_pullback_hom R hp hp' sq
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap B)
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap B')
  refine ⟨φ, fun n ↦ ?_, h'⟩
  have hn := h n
  rw [serreSpectralObjectPullbackAbutmentIso_hom, serreSpectralObjectPullbackAbutmentIso_hom] at hn
  rw [arbitraryBaseSerreAbutmentIso_hom, arbitraryBaseSerreAbutmentIso_hom]
  exact hn

/-- **The Serre spectral sequence is independent of the CW approximation of the base.** Let
`p : E ⟶ B` be a Serre fibration over an arbitrary base, and let `γ : X ⟶ B` and `δ : Y ⟶ B` be weak
homotopy equivalences from CW complexes. There is a morphism between the spectral objects of the
pullbacks of `p` along `γ` and `δ` which commutes with the identifications of the abutments with
`Hₙ(E; R)` and is an isomorphism of Serre spectral sequences on every page `r ≥ 3`, that is from the
classical second page on. -/
theorem exists_serreSpectralObject_pullback_hom_isIso_spectralSequenceMap_hom {δ : Y ⟶ B}
    (hγ : γ.hom.IsWeakHomotopyEquivalence) (hδ : δ.hom.IsWeakHomotopyEquivalence) :
    ∃ φ : serreSpectralObject (univ : Set X) (_root_.TopCat.pullbackFst γ p) (ModuleCat.of R R) ⟶
        serreSpectralObject (univ : Set Y) (_root_.TopCat.pullbackFst δ p) (ModuleCat.of R R),
      (∀ n : ℕ, (φ.hom (-n)).app (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
          (serreSpectralObjectPullbackAbutmentIso hp (ModuleCat.of R R) (univ : Set Y) hδ n).hom =
        (serreSpectralObjectPullbackAbutmentIso hp (ModuleCat.of R R) (univ : Set X) hγ n).hom) ∧
      ∀ (r : ℤ) (hr : 3 ≤ r),
        IsIso ((spectralSequenceMap coreE₂Cohomological φ).hom r (by lia)) := by
  have sq : CommSq (𝟙 E) p p (𝟙 B) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  obtain ⟨φ, h, h'⟩ := exists_serreSpectralObject_pullback_hom R hp hp sq hγ hδ
  refine ⟨φ, fun n ↦ ?_, h' .id fun b q ↦ ?_⟩
  · rw [h n, CategoryTheory.Functor.map_id, Category.comp_id]
  · have : IsIso (sq.fiberMap b) := (sq.fiberMap_id b).symm ▸ IsIso.id (p.fiber b)
    infer_instance

end TauCeti.TopCat
