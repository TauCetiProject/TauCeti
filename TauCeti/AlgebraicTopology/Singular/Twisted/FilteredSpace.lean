/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.TopColumn
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Homology.Embedding.ExtendSubobject
import TauCeti.Algebra.Homology.Subobject
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# The filtration of twisted chains by subspaces

Let `L` be a local coefficient system on a space `Y` and `X : ℤ → Set Y` an increasing family of
subsets. The singular chains of the `X q` with coefficients in the restrictions of `L` form an
increasing filtration of the singular chains of `Y` with coefficients in `L`
(`TauCeti.LocalCoefficientSystem.twistedChainFiltration`), with chains in degree `n` placed in
cohomological degree `-n`, as for the untwisted filtration `TauCeti.chainFiltration`. Its spectral
sequence is the spectral sequence of a filtered space with local coefficients; for the preimages of
the skeleta of the base of a fibration and a local system on the total space, it is the Serre
spectral sequence with local coefficients. Its abutment in degree `-n` is the twisted homology
`Hₙ(Y; L)` (`TauCeti.LocalCoefficientSystem.twistedChainFiltrationAbutmentIso`).

When `X (q + 1)` is all of `Y`, the twisted homology `Hₙ(Y; L)` projects onto the limit object `E∞`
at `q` in degree `-n`, the top column of the limit page when `q + 1` is the largest index
(`TauCeti.LocalCoefficientSystem.twistedChainFiltrationToTopColumnEInfty`). The projection vanishes
exactly on the image of the twisted homology of `X q`, with coefficients in the restriction of `L`
(`TauCeti.LocalCoefficientSystem.twistedChainFiltrationToTopColumnEInfty_eq_zero_iff`).

The cubical counterpart, and the comparison identifying the two spectral sequences, are in
`TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.FilteredSpace`.

## Main definitions

* `TauCeti.LocalCoefficientSystem.twistedChainFiltration L X`: the filtration of the twisted chains
  of `Y` by those of the `X q`.
* `TauCeti.LocalCoefficientSystem.twistedChainFiltrationAbutmentIso`: its abutment is the twisted
  homology of `Y`.
* `TauCeti.LocalCoefficientSystem.twistedChainFiltrationToTopColumnEInfty`: the projection of
  `Hₙ(Y; L)` onto the limit object `E∞` at `q` when `X (q + 1)` is all of `Y`.

## Main results

* `LocalCoefficientSystem.range_abutmentFiltrationι_comp_twistedChainFiltrationAbutmentIso_hom`:
  the filtration of the abutment is the image filtration by the twisted homology of the `X q`.
* `TauCeti.LocalCoefficientSystem.twistedChainFiltrationToTopColumnEInfty_fac`: on the piece
  `F_{q+1}` of the filtration of the abutment, the projection is the quotient map onto the cokernel
  of `F_q ⟶ F_{q+1}`, identified with `E∞`.
* `TauCeti.LocalCoefficientSystem.twistedChainFiltrationToTopColumnEInfty_eq_zero_iff`: the kernel
  of the projection is the image of the twisted homology of `X q`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2, and Chapter 5, the Serre spectral sequence with local coefficients.
* A. Hatcher, *Algebraic Topology*, Section 3.H, singular chains with local coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v w

namespace TauCeti

namespace LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R Y)
  (X : ℤ → Set Y)

/-- The inclusion of the twisted chains of `X q`, with coefficients in the restriction of `L`, into
the twisted chains of `Y`, with both chain complexes reindexed as cochain complexes in nonpositive
degrees along `n ↦ -n`. -/
def twistedChainFiltrationι (q : ℤ) :
    (twistedChainComplex ((pullback (X := TopCat.of ↥(X q)) (ContinuousMap.subtypeVal (X q))).obj
        L)).extend ComplexShape.embeddingDownNat ⟶
      (twistedChainComplex L).extend ComplexShape.embeddingDownNat :=
  extendMap (twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal (X q))) L) _

/-- The inclusion of the twisted chains of `X q` is induced by the inclusion of the subspace
`X q`. -/
lemma twistedChainFiltrationι_def (q : ℤ) :
    twistedChainFiltrationι L X q =
      extendMap (twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal (X q))) L)
        ComplexShape.embeddingDownNat :=
  (rfl)

/-- The twisted chains of `X q` form a subcomplex of those of `Y`, also after reindexing. -/
instance (q : ℤ) : Mono (twistedChainFiltrationι L X q) := by
  rw [twistedChainFiltrationι]
  exact mono_extendMap _ _

/-- **The filtration of twisted chains by subspaces.** The twisted chains of `Y` are filtered by
the twisted chains of the subsets `X q`, with the coefficients restricted, and with the chain
complexes reindexed as cochain complexes in nonpositive degrees along `n ↦ -n`. -/
def twistedChainFiltration (q : ℤ) :
    Subobject ((twistedChainComplex L).extend ComplexShape.embeddingDownNat) :=
  Subobject.mk (twistedChainFiltrationι L X q)

/-- The `q`-th stage of the filtration is the subobject given by the inclusion of the twisted
chains of `X q`. -/
lemma twistedChainFiltration_def (q : ℤ) :
    twistedChainFiltration L X q = Subobject.mk (twistedChainFiltrationι L X q) :=
  (rfl)

variable {X}

/-- For `X a ⊆ X b`, the inclusion of the twisted chains of `X a` into those of `Y` factors
through the twisted chains of `X b`. -/
@[reassoc (attr := simp)]
lemma extendMap_subsetTwistedChainComplexMap_comp_twistedChainFiltrationι {a b : ℤ}
    (hab : X a ⊆ X b) :
    extendMap (subsetTwistedChainComplexMap L hab) ComplexShape.embeddingDownNat ≫
        twistedChainFiltrationι L X b =
      twistedChainFiltrationι L X a :=
  (extendMap_comp _ _ _).symm.trans <|
    congrArg (extendMap · _) (subsetTwistedChainComplexMap_twistedChainComplexMap L hab)

/-- The filtration of twisted chains is monotone in the subsets. -/
lemma twistedChainFiltration_mono {a b : ℤ} (hab : X a ⊆ X b) :
    twistedChainFiltration L X a ≤ twistedChainFiltration L X b :=
  Subobject.mk_le_mk_of_comm _
    (extendMap_subsetTwistedChainComplexMap_comp_twistedChainFiltrationι L hab)

/-- An increasing family of subsets gives an increasing filtration of twisted chains. -/
lemma monotone_twistedChainFiltration (hX : Monotone X) :
    Monotone (twistedChainFiltration L X) :=
  fun _ _ h ↦ twistedChainFiltration_mono L (hX h)

/-- The stage of the filtration of twisted chains at an empty subset is zero. -/
@[simp]
lemma twistedChainFiltration_eq_bot {a : ℤ} (ha : X a = ∅) : twistedChainFiltration L X a = ⊥ := by
  have : IsEmpty (X a) := by rw [ha]; exact Set.isEmpty_coe_sort.2 rfl
  -- An empty space has no singular simplices, so its twisted chains vanish in every degree.
  have hZ : IsZero (twistedChainComplex
      ((pullback (X := TopCat.of ↥(X a)) (ContinuousMap.subtypeVal (X a))).obj L)) :=
    (IsZero.iff_id_eq_zero _).2 <| HomologicalComplex.hom_ext _ _ fun _ ↦
      twistedChainComplex_hom_ext _ fun σ ↦ isEmptyElim (initialVertex σ).as
  exact Subobject.mk_eq_bot_iff_zero.2
    (((ComplexShape.embeddingDownNat.extendFunctor _).map_isZero hZ).eq_of_src _ _)

/-- The stage of the filtration of twisted chains at the whole space is everything. -/
@[simp]
lemma twistedChainFiltration_eq_top {b : ℤ} (hb : X b = Set.univ) :
    twistedChainFiltration L X b = ⊤ := by
  let s : Y ⟶ TopCat.of ↥(X b) :=
    TopCat.ofHom ⟨fun y ↦ ⟨y, Set.eq_univ_iff_forall.1 hb y⟩, by fun_prop⟩
  have hs : s ≫ TopCat.ofHom (ContinuousMap.subtypeVal (X b)) = 𝟙 Y := rfl
  -- Every singular simplex of `Y` lies in `X b`, so the inclusion of the twisted chains of `X b`
  -- is onto in every degree.
  have (k : ℕ) :
      Epi ((twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal (X b))) L).f k) := by
    refine ⟨fun g h hgh ↦ twistedChainComplex_hom_ext _ fun τ ↦ ?_⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (X b)))).app _ σ = τ :=
      ⟨(TopCat.toSSet.map s).app _ τ, by rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, NatTrans.id_app,
        ConcreteCategory.id_apply]⟩
    exact (ιTwistedChainComplex_twistedChainComplexMap_f_assoc _ L k σ g).symm.trans <|
      (congrArg (_ ≫ ·) hgh).trans (ιTwistedChainComplex_twistedChainComplexMap_f_assoc _ L k σ h)
  have (k : ℕ) :
      IsIso ((twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal (X b))) L).f k) :=
    isIso_of_mono_of_epi _
  have := HomologicalComplex.Hom.isIso_of_components
    (twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal (X b))) L)
  have : IsIso (twistedChainFiltrationι L X b) := by
    rw [twistedChainFiltrationι]
    infer_instance
  exact Subobject.mk_eq_top_of_isIso _

/-- **The abutment of the spectral sequence of a filtered space with local coefficients** in
degree `-n` is the twisted homology `Hₙ(Y; L)`. -/
def twistedChainFiltrationAbutmentIso (hX : Monotone X) (n : ℕ) :
    (CochainComplex.spectralObject
        (CochainComplex.filtrationFunctor _ (monotone_twistedChainFiltration L hX))).abutment
        (-n) ≅
      (twistedChainComplex L).homology n :=
  CochainComplex.filtrationAbutmentIso _ _ _ ≪≫
    extendHomologyIso _ ComplexShape.embeddingDownNat rfl

/-- The identification of the abutment is the identification
`CochainComplex.filtrationAbutmentIso` of the abutment of a filtered complex with its cohomology,
followed by the identification of the cohomology of the reindexed complex. -/
lemma twistedChainFiltrationAbutmentIso_eq (hX : Monotone X) (n : ℕ) :
    twistedChainFiltrationAbutmentIso L hX n =
      CochainComplex.filtrationAbutmentIso _ _ _ ≪≫
        extendHomologyIso _ ComplexShape.embeddingDownNat rfl :=
  (rfl)

/-- The inclusion of a piece of the filtration of the abutment in degree `-n`, followed by the
identification `twistedChainFiltrationAbutmentIso` with `Hₙ(Y; L)`, is the inclusion followed by
`CochainComplex.filtrationAbutmentIso` and the identification of the cohomology of the reindexed
complex in degree `-n`. -/
lemma abutmentFiltrationι_comp_twistedChainFiltrationAbutmentIso_hom (hX : Monotone X) (q : ℤ)
    (n : ℕ) :
    (CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
      (monotone_twistedChainFiltration L hX))).abutmentFiltrationι q (-n) ≫
        (twistedChainFiltrationAbutmentIso L hX n).hom =
      ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        (monotone_twistedChainFiltration L hX))).abutmentFiltrationι q (-n) ≫
          (CochainComplex.filtrationAbutmentIso _ (monotone_twistedChainFiltration L hX)
            (-n)).hom) ≫
        (extendHomologyIso (twistedChainComplex L) ComplexShape.embeddingDownNat
          (j := n) (j' := -n) rfl).hom := by
  -- `twistedChainFiltrationAbutmentIso` indexes the abutment by
  -- `ComplexShape.embeddingDownNat.f n`, which is `-n` only up to unfolding, so the composites
  -- agree up to that unfolding.
  rw [twistedChainFiltrationAbutmentIso_eq, Iso.trans_hom]
  exact (Category.assoc _ _ _).symm

/-- **The filtration of the abutment of a filtered space with local coefficients is the image
filtration.** Under the identification `twistedChainFiltrationAbutmentIso` of the abutment in degree
`-n` with `Hₙ(Y; L)`, the `q`th piece of its filtration is the image of the map
`Hₙ(X q; L) ⟶ Hₙ(Y; L)` induced by the inclusion of `X q`, with coefficients in the restriction of
`L`. -/
theorem range_abutmentFiltrationι_comp_twistedChainFiltrationAbutmentIso_hom (hX : Monotone X)
    (q : ℤ) (n : ℕ) :
    LinearMap.range ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
        (monotone_twistedChainFiltration L hX))).abutmentFiltrationι q (-n) ≫
        (twistedChainFiltrationAbutmentIso L hX n).hom).hom =
      LinearMap.range
        (twistedHomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (X q))) L n).hom := by
  let φ := twistedChainComplexMap (TopCat.ofHom (ContinuousMap.subtypeVal (X q))) L
  let eY := extendHomologyIso (twistedChainComplex L) ComplexShape.embeddingDownNat
    (j := n) (j' := -n) rfl
  let eX := extendHomologyIso (twistedChainComplex
    ((pullback (X := TopCat.of ↥(X q)) (ContinuousMap.subtypeVal (X q))).obj L))
    ComplexShape.embeddingDownNat (j := n) (j' := -n) rfl
  -- The inclusion `twistedChainFiltrationι` is `extendMap φ`, whose map in cohomology is
  -- `homologyMap φ` in homology.
  have hφ : homologyMap (twistedChainFiltrationι L X q) (-n) ≫ eY.hom =
      eX.hom ≫ homologyMap φ n := by
    rw [twistedChainFiltrationι_def]
    exact extendHomologyIso_hom_naturality φ ComplexShape.embeddingDownNat rfl
  rw [abutmentFiltrationι_comp_twistedChainFiltrationAbutmentIso_hom, ModuleCat.hom_comp,
    LinearMap.range_comp,
    CochainComplex.range_abutmentFiltrationι_comp_filtrationAbutmentIso_hom,
    twistedChainFiltration_def, Subobject.range_homologyMap_mk_arrow_hom, ← LinearMap.range_comp,
    ← ModuleCat.hom_comp, hφ, ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _ ((ModuleCat.epi_iff_range_eq_top _).1 inferInstance),
    twistedHomologyMap]

/-! ### The top column -/

section TopColumn

variable (hX : Monotone X) {q : ℤ} (hq : X (q + 1) = Set.univ)

/-- **The projection onto the top column of the spectral sequence of a filtered space with local
coefficients.** If `X (q + 1)` is all of `Y`, then `Hₙ(Y; L)` is the piece `F_{q+1}` of the
filtration of the abutment in degree `-n`, and this is its projection onto the graded piece
`F_{q+1} / F_q`, the limit object `E∞` at `q` in degree `-n`. It is
`CochainComplex.filtrationToTopColumnEInfty` for the filtration of twisted chains, after
identifying `Hₙ(Y; L)` with the cohomology of the reindexed complex. -/
def twistedChainFiltrationToTopColumnEInfty (n : ℕ) :
    L.twistedHomology n ⟶ (CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
      (monotone_twistedChainFiltration L hX))).EInfty q (-n) :=
  (extendHomologyIso _ ComplexShape.embeddingDownNat rfl).inv ≫
    CochainComplex.filtrationToTopColumnEInfty _ _ (twistedChainFiltration_eq_top L hq) (-n)

/-- The projection onto the top column is the identification of `Hₙ(Y; L)` with the cohomology of
the reindexed twisted chains, followed by `CochainComplex.filtrationToTopColumnEInfty`. -/
lemma twistedChainFiltrationToTopColumnEInfty_def (n : ℕ) :
    twistedChainFiltrationToTopColumnEInfty L hX hq n =
      (extendHomologyIso _ ComplexShape.embeddingDownNat rfl).inv ≫
        CochainComplex.filtrationToTopColumnEInfty _ _ (twistedChainFiltration_eq_top L hq) (-n) :=
  (rfl)

open CochainComplex in
/-- **The defining property of the projection onto the top column.** On the piece `F_{q+1}` of the
filtration of the abutment, identified with `Hₙ(Y; L)`, the projection is the quotient map onto the
cokernel of `F_q ⟶ F_{q+1}`, identified with `E∞`. -/
-- The name of the constant-coefficient analogue, built from the composite, would exceed the
-- line-length limit here.
@[reassoc]
lemma twistedChainFiltrationToTopColumnEInfty_fac (n : ℕ) :
    (spectralObject (filtrationFunctor _
        (monotone_twistedChainFiltration L hX))).abutmentFiltrationι (q + 1) (-n) ≫
        (twistedChainFiltrationAbutmentIso L hX n).hom ≫
          twistedChainFiltrationToTopColumnEInfty L hX hq n =
      cokernel.π ((spectralObject (filtrationFunctor _
          (monotone_twistedChainFiltration L hX))).abutmentFiltrationMap q (-n)) ≫
        ((spectralObject (filtrationFunctor _
          (monotone_twistedChainFiltration L hX))).EInftyIsoCokernel q (-n)).inv := by
  rw [twistedChainFiltrationAbutmentIso_eq, twistedChainFiltrationToTopColumnEInfty_def,
    Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact abutmentFiltrationι_comp_filtrationAbutmentIso_hom_comp_filtrationToTopColumnEInfty _ _ _ _

instance (n : ℕ) : Epi (twistedChainFiltrationToTopColumnEInfty L hX hq n) := by
  rw [twistedChainFiltrationToTopColumnEInfty_def]
  infer_instance

/-- **The kernel of the projection onto the top column.** If `X (q + 1)` is all of `Y`, the
projection of `Hₙ(Y; L)` onto the limit object `E∞` at `q` vanishes on a class `α` exactly when `α`
comes from the twisted homology of `X q`, with coefficients in the restriction of `L`. -/
theorem twistedChainFiltrationToTopColumnEInfty_eq_zero_iff {n : ℕ} (α : L.twistedHomology n) :
    (twistedChainFiltrationToTopColumnEInfty L hX hq n).hom α = 0 ↔
      α ∈ LinearMap.range
        (twistedHomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (X q))) L n).hom := by
  -- By the generic statement, the projection vanishes exactly on the image filtration of the
  -- reindexed complex, which the identification of the abutment carries to that of `Hₙ(Y; L)`.
  rw [twistedChainFiltrationToTopColumnEInfty_def, ModuleCat.hom_comp, LinearMap.comp_apply,
    CochainComplex.filtrationToTopColumnEInfty_eq_zero_iff,
    ← CochainComplex.range_abutmentFiltrationι_comp_filtrationAbutmentIso_hom _
      (monotone_twistedChainFiltration L hX),
    ← ModuleCat.mem_range_comp_iso_hom _ (extendHomologyIso (twistedChainComplex L)
      ComplexShape.embeddingDownNat (j := n) (j' := -n) rfl),
    ← abutmentFiltrationι_comp_twistedChainFiltrationAbutmentIso_hom]
  exact SetLike.ext_iff.1
    (range_abutmentFiltrationι_comp_twistedChainFiltrationAbutmentIso_hom L hX q n) α

end TopColumn

end LocalCoefficientSystem

end TauCeti
