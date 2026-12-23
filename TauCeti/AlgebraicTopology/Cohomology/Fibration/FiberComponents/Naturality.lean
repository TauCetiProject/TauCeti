/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains.Map
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents.SecondPage
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Naturality.SkeletonPair

/-!
# Naturality of the row `t = 0` of the cohomological Serre spectral sequence

Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW complex with skeleta `Xⁿ`, and `M` a
module over a commutative ring `R`. The object `E₂^{n,0}` of the cohomological Serre spectral
sequence is the cohomology in degree `n` of the cellular cochain complex of `C` with values in the
local system `H⁰(F; M) : b ↦ H⁰(p⁻¹(b); M)`
(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology`), for fibres
that need not be path connected. This file shows that the identification is natural in the
fibration, in the base and in the coefficients.

* A map of Serre fibrations `f : E ⟶ E'` over `g : B ⟶ B'`, where `g` restricts to a cellular map
  `C ⟶ C'`, acts on `E₂^{n,0}` as the pullback of cellular cochains along `g`
  (`TauCeti.directCellularCochainComplexMap`) followed by the morphism `g^* H⁰(F'; M) ⟶ H⁰(F; M)`
  of local systems induced by the maps of fibres `p⁻¹(b) ⟶ p'⁻¹(g b)`
  (`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemOnMap`).
* A map over `B` acts through the morphism `H⁰(F'; M) ⟶ H⁰(F; M)` of local systems.
* A linear map `ψ : M ⟶ M'` acts through the change of values `H⁰(F; M) ⟶ H⁰(F; M')`.

The identification is induced by the fibre-evaluation maps
`Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F; M)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)` (`TauCeti.TopCat.serreFiberEvaluationMap`),
the pullbacks along the flat sections which evaluate, at a point `x` of `p⁻¹(Xⁿ)`, the classes of
`H⁰` of the fibre through `x`. The value at `x` of the restriction of a class to the fibre through
`x` is its value at `f x`, so these maps are natural, first on the relative cohomology of the pairs
of preimages of skeleta, then on the first page, and on the second page by passing to cohomology.

## Main results

In the namespace `TauCeti.TopCat`:

* `serreFiberEvaluationMap_naturality`, `serreFiberEvaluationMap_coefficient_naturality`: the
  fibre-evaluation maps are natural in maps of fibrations and in the coefficients.
* `serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_hom_naturality`: the row
  `t = 0` of the second page is natural in maps of fibrations covering a cellular map.
* `serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_hom_naturality_over`: it is
  natural in maps over the base.
* `serreFiberEvaluationFirstPageXIso_inv_naturality`,
  `serreFiberEvaluationFirstPageXIso_inv_coefficient_naturality`: the row `t = 0` of the first page
  is natural in maps of fibrations and in the coefficients.

The naturality of the row `t = 0` of the second page in the coefficients is the theorem
`serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_hom_coefficient_naturality`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence, with local coefficients).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti TauCeti.TopCat

universe u

namespace TauCeti.TopCat

/-! ### Morphisms on the second page from morphisms on the first page -/

/-- A square `Φ ≫ α.hom = α'.hom ≫ φ`, in which the targets of the isomorphisms `α` and `α'` are
replaced by equal objects, read through the inverses of `α` and `α'`. -/
private lemma eqToHom_comp_inv_comp_eq {𝒞 : Type*} [Category 𝒞] {X X' A A' B B' : 𝒞} (α : X ≅ A)
    (α' : X' ≅ A') (h : A = B) (h' : A' = B') {Φ : X' ⟶ X} {φ : B' ⟶ B}
    (H : Φ ≫ α.hom ≫ eqToHom h = α'.hom ≫ eqToHom h' ≫ φ) :
    eqToHom h'.symm ≫ α'.inv ≫ Φ = φ ≫ eqToHom h.symm ≫ α.inv := by
  subst h h'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at H ⊢
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, H]

section SecondPage

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {C : Set B} {C' : Set B'} {D : Set B} {D' : Set B'} [RelCWComplex C D] [RelCWComplex C' D']
  {hp : serreFibrations p} {hp' : serreFibrations p'} {R : Type u} [CommRing R]
  {M M' : ModuleCat.{u} R}

/-- **Morphisms on the row `t = 0` of the second page are determined on the first page.** Let `Φ` be
a morphism of cohomological Serre spectral sequences and `ψ` a morphism of cellular cochain
complexes with values in `H⁰(F)`. If they correspond in degree `n` under the identifications of
`E₁^{n,0}`, then they correspond on cohomology under those of `E₂^{n,0}`. -/
private lemma secondPageXIso_hom_naturality_of_firstPage
    (Φ : serreCohomologySpectralSequence C' p' R R M' ⟶ serreCohomologySpectralSequence C p R R M)
    (ψ : directCellularCochainComplex C' (serreFiberCohomologyLocalSystemOn C' R hp' M' 0) ⟶
      directCellularCochainComplex C (serreFiberCohomologyLocalSystemOn C R hp M 0))
    (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0)
    (h : eqToHom (directCellularCochainComplex_X C' _ n) ≫
        (serreFiberEvaluationFirstPageXIso C' hp' M' n st hs ht).inv ≫ (Φ.hom 1).f st =
      ψ.f n ≫ eqToHom (directCellularCochainComplex_X C _ n) ≫
        (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).inv) :
    (Φ.hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs
          ht).hom =
      (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C' hp' M' n st hs
        ht).hom ≫ HomologicalComplex.homologyMap ψ n := by
  -- Both sides are compared on the classes of cellular cocycles.
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    ← cancel_epi (HomologicalComplex.homologyπ _ n),
    HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_inv_assoc,
    homologyπ_comp_serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_inv,
    ← Φ.comm 1 2 st rfl le_rfl, HomologicalComplex.homologyπ_naturality_assoc]
  simp only [← Category.assoc]
  congr 2
  -- On cocycles, this is the hypothesis on the first page.
  rw [← cancel_mono (HomologicalComplex.iCycles _ st)]
  simp [h]

end SecondPage

/-! ### Maps of fibrations -/

section Map

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {f : E ⟶ E'} {g : B ⟶ B'} (C : Set B) (C' : Set B') {D : Set B} {D' : Set B'}
  [RelCWComplex C D] [RelCWComplex C' D'] {gC : _root_.TopCat.of C ⟶ _root_.TopCat.of C'}
  (hp : serreFibrations p) (hp' : serreFibrations p') {R : Type u} [CommRing R]
  (M : ModuleCat.{u} R)

/-- The projection of the pair `(p'⁻¹(X'ⁿ), p'⁻¹(X'ⁿ⁻¹))` to the skeletal pair, precomposed with the
map of pairs induced by `f`, is the projection of `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` followed by the restriction
of the map of the bases. -/
private lemma preimageSkeletonPairMap_comp_preimageSkeletonPairProj_fst (sq : CommSq f p p' g)
    (hgC : ∀ x : C, (gC x : B') = g x) (hcell : IsCellular C C' gC) (n : ℕ) :
    TopPair.Hom.fst (preimageSkeletonPairMap C C' sq.w
        (hcell.mapsTo_skeletonLT hgC) n ≫ preimageSkeletonPairProj p' C' n) =
      TopPair.Hom.fst (preimageSkeletonPairProj p C n ≫ skeletonPairMap C C' hcell n) := by
  ext x
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, skeletonPairMap_fst]
  have h₁ := (congrArg p' (coe_preimageSkeletonPairMap_fst_apply sq.w
    (hcell.mapsTo_skeletonLT hgC) n x)).trans
      (ConcreteCategory.congr_hom sq.w x.val)
  have h₂ := hgC ⟨p x.val, (skeletonLT C _).subset_complex x.property⟩
  have h₃ := congrArg Subtype.val (skeletonMap_apply C C' hcell (n + 1) ⟨p x.val, x.property⟩)
  exact h₁.trans (h₂.symm.trans h₃.symm)

omit [T2Space B] [T2Space B'] in
/-- Restricting a class of `H⁰` of the fibre of `p'` over `g (p x)` to the fibre of `p` over `p x`
and evaluating it at `x` is evaluating it at `f x`. The base points and the point `f x` are written
through arbitrary equal representatives. -/
private lemma eqToHom_comp_evalHom_eq (sq : CommSq f p p' g) (x : E) {b₀ b₁ b₂ : B'}
    (y : p'.fiber b₂) (hy : (y : E') = f x)
    (hL₂ : (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M 0).obj ⟨b₀⟩ =
      (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M 0).obj ⟨b₂⟩)
    (hL₀ : (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M 0).obj ⟨b₀⟩ =
      (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M 0).obj ⟨b₁⟩)
    (hL₁ : (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M 0).obj ⟨b₁⟩ =
      (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) R M 0).obj ⟨g (p x)⟩) :
    eqToHom hL₂ ≫ (serreFiberCohomologyLocalSystemObjIso hp' (ModuleCat.of R R) R M 0 ⟨b₂⟩).hom ≫
        singularCohomologyZeroEvalHom M y =
      (eqToHom hL₀ ≫ eqToHom hL₁ ≫
        (serreFiberCohomologyLocalSystemObjIso hp' (ModuleCat.of R R) R M 0 ⟨g (p x)⟩).hom ≫
          _root_.TopCat.singularCohomologyMap (sq.fiberMap (p x)) 0 ≫
            (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨p x⟩).inv) ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨p x⟩).hom ≫
          singularCohomologyZeroEvalHom M (⟨x, rfl⟩ : p.fiber (p x)) := by
  obtain rfl : b₂ = g (p x) := by
    rw [← ConcreteCategory.comp_apply, ← sq.w, ConcreteCategory.comp_apply, ← hy]
    exact (p'.apply_coe_fiber b₂ y).symm
  obtain rfl : y = sq.fiberMap (p x) ⟨x, rfl⟩ :=
    Subtype.ext (hy.trans (sq.fiberMap_apply_coe (p x) ⟨x, rfl⟩).symm)
  simp only [eqToHom_trans_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact _ ≫= _ ≫= (singularCohomologyMap_comp_singularCohomologyZeroEvalHom M _ _).symm

/-- **The fibre-evaluation maps are natural in maps of fibrations.** Let `f` be a map of Serre
fibrations over `g`, where `g` restricts to a cellular map `gC : C ⟶ C'`. The fibre-evaluation maps
`Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F; M)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)` (`TauCeti.TopCat.serreFiberEvaluationMap`)
carry the pullback of cellular cochains along `gC`, followed by the morphism
`g^* H⁰(F'; M) ⟶ H⁰(F; M)` of local systems induced by the maps of fibres, to the map induced by `f`
on the pairs of preimages of consecutive skeleta. -/
@[reassoc]
theorem serreFiberEvaluationMap_naturality (sq : CommSq f p p' g)
    (hgC : ∀ x : C, (gC x : B') = g x) (hcell : IsCellular C C' gC) (n : ℕ) :
    serreFiberEvaluationMap p' hp' M C' n ≫
        TopPair.singularCohomologyMap (preimageSkeletonPairMap C C' sq.w
          (hcell.mapsTo_skeletonLT hgC) n) n =
      directCellularCochainGroupMap C C' hcell (serreFiberCohomologyLocalSystemOn C' R hp' M 0) n ≫
        directCellularCochainGroupCoefficientMap C
          (sq.serreFiberCohomologyLocalSystemOnMap hp hp' hgC M 0) n ≫
        serreFiberEvaluationMap p hp M C n := by
  rw [serreFiberEvaluationMap_def, serreFiberEvaluationMap_def, directCellularCochainGroupMap_def,
    directCellularCochainGroupCoefficientMap_def, Category.assoc,
    ← TopPair.directCohomologyCoefficientMap_comp_assoc]
  -- Both composites are pullbacks along a flat section, over maps of pairs with the same ambient
  -- component. The skeletal systems live on `skeletonObj C (n + 1)`, the ambient space of the
  -- skeletal pair only up to unfolding, so the lemmas are applied as terms.
  refine (TopPair.sectionCohomologyMap_comp_singularCohomologyMap _ _ _ _ n).trans <|
    (TopPair.sectionCohomologyMap_congr _ _
      (preimageSkeletonPairMap_comp_preimageSkeletonPairProj_fst C C' sq hgC hcell n) n).trans <|
    Eq.trans ?_ (_ ≫=
      TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap _ _ _ _ n).symm
  refine Eq.trans ?_ (TopPair.directCohomologyMap_comp_sectionCohomologyMap _ _ _ _ n).symm
  refine congrArg (TopPair.sectionCohomologyMap _ _ · n) (NatTrans.ext (funext fun x ↦ ?_))
  -- `erw` throughout: the composites pass through the skeletal systems on `skeletonObj C (n + 1)`,
  -- which `rw` cannot match against the pulled-back systems.
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, TopPair.pullbackCosection_app,
    eqToHom_app, TopPair.fstPullbackCompIso_hom_app, LocalCoefficientSystem.pullback_map_app,
    NatTrans.comp_app, eqToHom_app, LocalCoefficientSystem.pullback_map_app,
    CommSq.serreFiberCohomologyLocalSystemOnMap_app _ _ _ hgC, serreSkeletonFiberEvaluation_app,
    serreSkeletonFiberEvaluation_app, Category.id_comp]
  -- Both sides evaluate a class of the fibre of `p'` at `f x`.
  have hx := coe_preimageSkeletonPairMap_fst_apply sq.w
    (hcell.mapsTo_skeletonLT hgC) n x.as
  exact eqToHom_comp_evalHom_eq hp hp' M sq x.as.val ⟨_, rfl⟩ hx _ _ _

/-- **The row `t = 0` of the first page is natural in maps of fibrations.** Let `f` be a map of
Serre fibrations over `g`, where `g` restricts to a cellular map `gC : C ⟶ C'`. The identifications
`Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F; M)) ≅ E₁^{n,0}` inverse to
`TauCeti.TopCat.serreFiberEvaluationFirstPageXIso` carry the pullback of cellular cochains along
`gC`, followed by the morphism `g^* H⁰(F'; M) ⟶ H⁰(F; M)` of local systems induced by the maps of
fibres, to the morphism of cohomological Serre spectral sequences induced by `f`. -/
@[reassoc]
theorem serreFiberEvaluationFirstPageXIso_inv_naturality (sq : CommSq f p p' g)
    (hgC : ∀ x : C, (gC x : B') = g x) (hcell : IsCellular C C' gC) (n : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (ht : st.2 = 0) :
    (serreFiberEvaluationFirstPageXIso C' hp' M n st hs ht).inv ≫
        ((serreCohomologySpectralSequenceMap C C' R R M sq.w
          (hcell.mapsTo_skeletonLT hgC)).hom 1).f st =
      directCellularCochainGroupMap C C' hcell (serreFiberCohomologyLocalSystemOn C' R hp' M 0) n ≫
        directCellularCochainGroupCoefficientMap C
          (sq.serreFiberCohomologyLocalSystemOnMap hp hp' hgC M 0) n ≫
        (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).inv := by
  rw [serreFiberEvaluationFirstPageXIso_inv, serreFiberEvaluationFirstPageXIso_inv,
    ← serreFiberEvaluationMap_naturality_assoc C C' hp hp' M sq hgC hcell n]
  simp only [Category.assoc]
  exact _ ≫= eqToHom_comp_inv_comp_eq _ _ _ _
    (serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXIso_hom R R M sq.w
      (hcell.mapsTo_skeletonLT hgC) n n st.1 st.2 (st.1 - 1) (by lia)
      (sub_add_cancel _ 1) (by rw [hs, ht, add_zero]))

/-- **The row `t = 0` of the second page is natural in maps of fibrations.** Let `f` be a map from a
Serre fibration `p` to a Serre fibration `p'` over `g : B ⟶ B'`, where `g` restricts to a cellular
map `gC : C ⟶ C'` of relative CW complexes. The identifications of `E₂^{n,0}` with the cohomology of
the cellular cochains with values in `H⁰(F; M)`
(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology`) carry the
morphism of cohomological Serre spectral sequences induced by `f` to the pullback of cellular
cochains along `gC`, followed by the morphism `g^* H⁰(F'; M) ⟶ H⁰(F; M)` of local systems induced by
the maps `p⁻¹(b) ⟶ p'⁻¹(g b)` of the fibres. -/
@[reassoc]
theorem serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_hom_naturality
    (sq : CommSq f p p' g) (hgC : ∀ x : C, (gC x : B') = g x) (hcell : IsCellular C C' gC) (n : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequenceMap C C' R R M sq.w
        (hcell.mapsTo_skeletonLT hgC)).hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs
          ht).hom =
      (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C' hp' M n st hs
          ht).hom ≫
        HomologicalComplex.homologyMap (directCellularCochainComplexMap C C' hcell
          (serreFiberCohomologyLocalSystemOn C' R hp' M 0)) n ≫
        HomologicalComplex.homologyMap (directCellularCochainComplexCoefficientMap C
          (sq.serreFiberCohomologyLocalSystemOnMap hp hp' hgC M 0)) n := by
  rw [← HomologicalComplex.homologyMap_comp]
  refine secondPageXIso_hom_naturality_of_firstPage _ _ n st hs ht ?_
  rw [serreFiberEvaluationFirstPageXIso_inv_naturality C C' hp hp' M sq hgC hcell n st hs ht]
  simp

end Map

/-! ### Maps over the base -/

section OverBase

variable {E E' B : _root_.TopCat.{u}} [T2Space B] {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}
  (C : Set B) {D : Set B} [RelCWComplex C D] (hp : serreFibrations p) (hp' : serreFibrations p')
  {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- **The row `t = 0` of the second page is natural in maps over the base.** For a map `f` over `B`
between Serre fibrations `p` and `p'` and a relative CW complex `C ⊆ B`, the identifications of
`E₂^{n,0}` with the cohomology of the cellular cochains of `C` with values in `H⁰(F; M)` carry the
morphism of cohomological Serre spectral sequences induced by `f` to the change of values along the
restriction to `C` of the morphism `H⁰(F'; M) ⟶ H⁰(F; M)` of local systems on `B` that acts on the
fibre over `b` by the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f`. That morphism is
`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap` for the square of `f` over the identity
of `B`, read through the identification of the pullback along the identity. -/
@[reassoc]
theorem serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_hom_naturality_over
    (hf : f ≫ p' = p) (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequenceMapOver C R R M hf).hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs
          ht).hom =
      (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp' M n st hs
          ht).hom ≫
        HomologicalComplex.homologyMap (directCellularCochainComplexCoefficientMap C
          ((LocalCoefficientSystem.pullback (X := _root_.TopCat.of C)
            ⟨Subtype.val, continuous_subtypeVal⟩).map
              ((LocalCoefficientSystem.pullbackIdIso B).inv.app _ ≫
                (CommSq.mk (hf.trans (Category.comp_id p).symm)).serreFiberCohomologyLocalSystemMap
                  hp hp' (ModuleCat.of R R) R M 0))) n := by
  have sq := CommSq.mk (hf.trans (Category.comp_id p).symm)
  have h := serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_hom_naturality C C
    hp hp' M sq (gC := 𝟙 _) (fun _ ↦ rfl) (isCellular_id C) n st hs ht
  rw [directCellularCochainComplexMap_id, ← HomologicalComplex.homologyMap_comp,
    ← directCellularCochainComplexCoefficientMap_comp] at h
  refine h.trans (_ ≫= congrArg (fun η ↦ HomologicalComplex.homologyMap
    (directCellularCochainComplexCoefficientMap C η) n) ?_)
  ext x : 2
  -- Both sides act on the fibre over `x` by restriction along the map of fibres of `f`; the fibres
  -- of the iterated pullbacks agree only up to unfolding, hence `erw`.
  erw [NatTrans.comp_app, CommSq.serreFiberCohomologyLocalSystemOnMap_app,
    LocalCoefficientSystem.pullbackIdIso_inv_app_app, LocalCoefficientSystem.pullback_map_app,
    NatTrans.comp_app, LocalCoefficientSystem.pullbackIdIso_inv_app_app,
    CommSq.serreFiberCohomologyLocalSystemMap_app, eqToHom_refl, Category.id_comp]

end OverBase

/-! ### Changes of coefficients -/

section Coefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] {p : E ⟶ B} (C : Set B) {D : Set B}
  [RelCWComplex C D] (hp : serreFibrations p) {R : Type u} [CommRing R] {M M' : ModuleCat.{u} R}

/-- **The fibre-evaluation maps are natural in the coefficients.** For a linear map `ψ : M ⟶ M'`,
the fibre-evaluation maps `Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F; M)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)` carry the change of
values along the morphism `H⁰(F; M) ⟶ H⁰(F; M')` of local systems induced by `ψ` to the change of
values of relative singular cohomology along `ψ`. -/
@[reassoc]
theorem serreFiberEvaluationMap_coefficient_naturality (ψ : M ⟶ M') (n : ℕ) :
    serreFiberEvaluationMap p hp M C n ≫
        HomologicalComplex.homologyMap (((preimageSkeletonPair p C n).singularChainComplex
          (ModuleCat.of R R)).linearYonedaObjMap R ψ) n =
      directCellularCochainGroupCoefficientMap C
          ((LocalCoefficientSystem.pullback (X := _root_.TopCat.of C)
            ⟨Subtype.val, continuous_subtypeVal⟩).map
              (serreFiberCohomologyLocalSystemMapCoeff hp (ModuleCat.of R R) R M 0 ψ)) n ≫
        serreFiberEvaluationMap p hp M' C n := by
  rw [serreFiberEvaluationMap_def, serreFiberEvaluationMap_def,
    directCellularCochainGroupCoefficientMap_def]
  refine Eq.trans ?_
    (TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap _ _ _ _ n).symm
  rw [TopPair.sectionCohomologyMap_def, TopPair.sectionCohomologyMap_def, Category.assoc,
    Category.assoc, ← TopPair.directCohomologyConstantIso_hom_coefficient_naturality,
    ← TopPair.directCohomologyCoefficientMap_comp_assoc]
  refine _ ≫= congrArg (fun η ↦ TopPair.directCohomologyCoefficientMap _ η n ≫ _)
    (NatTrans.ext (funext fun x ↦ ?_))
  -- The composites pass through the skeletal systems on `skeletonObj C (n + 1)`, which `rw` cannot
  -- match against the pulled-back systems, hence `erw`.
  erw [NatTrans.comp_app, NatTrans.comp_app, serreSkeletonFiberEvaluation_app,
    serreSkeletonFiberEvaluation_app, LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullback_map_app, LocalCoefficientSystem.pullback_map_app,
    serreFiberCohomologyLocalSystemMapCoeff_app]
  -- Changing the values of a class of `H⁰` of the fibre over `p x` changes its value at `x`.
  have h : ((serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0
        ⟨p x.as.val⟩).hom ≫ singularCohomologyZeroEvalHom M
          (⟨x.as.val, rfl⟩ : p.fiber (p x.as.val))) ≫ ψ =
      ((serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨p x.as.val⟩).hom ≫
        (p.fiber (p x.as.val)).singularCohomologyValueMap (R := ModuleCat.of R R) R ψ 0 ≫
          (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M' 0 ⟨p x.as.val⟩).inv) ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M' 0 ⟨p x.as.val⟩).hom ≫
          singularCohomologyZeroEvalHom M' (⟨x.as.val, rfl⟩ : p.fiber (p x.as.val)) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact _ ≫= (singularCohomologyValueMap_comp_singularCohomologyZeroEvalHom ψ _).symm
  exact h

/-- **The row `t = 0` of the first page is natural in the coefficients.** For a linear map
`ψ : M ⟶ M'`, the identifications `Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F; M)) ≅ E₁^{n,0}` inverse to
`TauCeti.TopCat.serreFiberEvaluationFirstPageXIso` carry the change of values along the morphism
`H⁰(F; M) ⟶ H⁰(F; M')` of local systems induced by `ψ` to the morphism of cohomological Serre
spectral sequences induced by `ψ`. -/
@[reassoc]
theorem serreFiberEvaluationFirstPageXIso_inv_coefficient_naturality (ψ : M ⟶ M') (n : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    (serreFiberEvaluationFirstPageXIso C hp M n st hs ht).inv ≫
        ((serreCohomologySpectralSequenceCoefficientMap C p R R ψ).hom 1).f st =
      directCellularCochainGroupCoefficientMap C
          ((LocalCoefficientSystem.pullback (X := _root_.TopCat.of C)
            ⟨Subtype.val, continuous_subtypeVal⟩).map
              (serreFiberCohomologyLocalSystemMapCoeff hp (ModuleCat.of R R) R M 0 ψ)) n ≫
        (serreFiberEvaluationFirstPageXIso C hp M' n st hs ht).inv := by
  rw [serreFiberEvaluationFirstPageXIso_inv, serreFiberEvaluationFirstPageXIso_inv,
    ← serreFiberEvaluationMap_coefficient_naturality_assoc C hp ψ n]
  simp only [Category.assoc]
  exact _ ≫= eqToHom_comp_inv_comp_eq _ _ _ _
    (serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXIso_hom
      (C := C) (p := p) R R ψ n n st.1 st.2 (st.1 - 1) (by lia) (sub_add_cancel _ 1)
      (by rw [hs, ht, add_zero]))

/-- **The row `t = 0` of the second page is natural in the coefficients.** For a Serre fibration
`p`, a relative CW complex `C ⊆ B` and a linear map `ψ : M ⟶ M'`, the identifications of `E₂^{n,0}`
with the cohomology of the cellular cochains of `C` with values in `H⁰(F; M)` carry the morphism of
cohomological Serre spectral sequences induced by `ψ` to the change of values along the morphism
`H⁰(F; M) ⟶ H⁰(F; M')` of local systems which is the change of values along `ψ` on every fibre. -/
@[reassoc]
theorem
    serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology_hom_coefficient_naturality
    (ψ : M ⟶ M') (n : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (ht : st.2 = 0) :
    ((serreCohomologySpectralSequenceCoefficientMap C p R R ψ).hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M' n st hs
          ht).hom =
      (serreCohomologySpectralSequenceSecondPageXIsoDirectCellularCohomology C hp M n st hs
          ht).hom ≫
        HomologicalComplex.homologyMap (directCellularCochainComplexCoefficientMap C
          ((LocalCoefficientSystem.pullback (X := _root_.TopCat.of C)
            ⟨Subtype.val, continuous_subtypeVal⟩).map
              (serreFiberCohomologyLocalSystemMapCoeff hp (ModuleCat.of R R) R M 0 ψ))) n := by
  refine secondPageXIso_hom_naturality_of_firstPage _ _ n st hs ht ?_
  rw [serreFiberEvaluationFirstPageXIso_inv_coefficient_naturality C hp ψ n st hs ht]
  simp

end Coefficients

end TauCeti.TopCat
