/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cohomology.Zero
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ZeroColumn.LocalCoefficients

/-!
# Naturality of the column `s = 0` of the cohomological Serre spectral sequence

Let `p : E ⟶ B` be a Serre fibration over a CW complex `B` and `M` a module over a ring `R`. The
object `E₂^{0,q}` of the cohomological Serre spectral sequence of `p` is the zeroth cohomology of
`B` with values in the local system of fibre cohomology, `E₂^{0,q} ≅ H⁰(B; Hq(F; M))`
(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`). This file shows that
the identification is natural in the fibration, in the base and in the coefficients.

* A map of Serre fibrations `f : E ⟶ E'` over a cellular map `g : B ⟶ B'` acts on `E₂^{0,q}` as the
  pullback of flat sections along `g` followed by the morphism `g^* Hq(F'; M) ⟶ Hq(F; M)` of local
  systems induced by the maps of fibres `p⁻¹(b) ⟶ p'⁻¹(g b)`
  (`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap`).
* A map over `B` acts through the morphism `Hq(F'; M) ⟶ Hq(F; M)` of local systems on `B`.
* A linear map `ψ : M ⟶ M'` acts through the change of values `Hq(F; M) ⟶ Hq(F; M')`
  (`TauCeti.TopCat.serreFiberCohomologyLocalSystemMapCoeff`).

Every point of `B` is joined by a path to a point of the `0`-skeleton, so a flat section is
determined by its values there
(`TauCeti.LocalCoefficientSystem.cohomology₀_hom_ext_of_mem_skeletonLT`). The value at a point `b`
of the `0`-skeleton of the flat section of a class of `E₂^{0,q}` is the restriction to the fibre
over `b` of a class of `E₁^{0,q} = Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` representing it, and this restriction
is natural.

## Main results

In the namespace `TauCeti.TopCat`:

* `serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_naturality`: the column `s = 0`
  of the second page is natural in maps of fibrations covering a cellular map.
* `serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_naturality_over`: it is natural
  in maps over the base.
* `serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_coefficient_naturality`: it is
  natural in the coefficients.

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

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

/-! ### Restriction to the fibres over the `0`-skeleton -/

section FirstPageMap

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {C D : Set B}
  [RelCWComplex C D] {C' D' : Set B'} [RelCWComplex C' D'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {f : E ⟶ E'} {g : B ⟶ B'} (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- **Restriction to the fibres over the `0`-skeleton is natural in maps of fibrations.** For a map
`f` over a cellular map `g` and a point `b` of the `0`-skeleton, pulling a class of
`E₁^{0,q} = Hq(p'⁻¹(X'⁰), p'⁻¹(X'⁻¹); M)` back along `f` and restricting it to the fibre of `p` over
`b` is restricting it to the fibre of `p'` over `g b` and pulling back along `p⁻¹(b) ⟶ p'⁻¹(g b)`.
-/
@[reassoc]
lemma serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXZeroIso_hom_comp_toFiber
    (sq : CommSq f p p' g) (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) (q : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) {b : B}
    (hb : b ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    ((serreCohomologySpectralSequenceMap C C' R k M sq.w hg).hom 1 le_rfl).f st ≫
        (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M q st hs ht).hom ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M q hb =
      (serreCohomologySpectralSequenceFirstPageXZeroIso C' R k M q st hs ht).hom ≫
        preimageSkeletonZeroCohomologyToFiber p' C' R k M q (hg (0 + 1) hb) ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b) q := by
  have hι : fiberToPreimageSkeletonZero p C hb ≫
      TopPair.Hom.fst (preimageSkeletonPairMap C C' sq.w hg 0) =
        sq.fiberMap b ≫ fiberToPreimageSkeletonZero p' C' (hg (0 + 1) hb) := by
    ext e
    refine Subtype.ext ((coe_preimageSkeletonPairMap_fst_apply sq.w hg 0 _).trans ?_)
    exact (congrArg f (coe_fiberToPreimageSkeletonZero_apply hb e)).trans
      ((coe_fiberToPreimageSkeletonZero_apply (hg (0 + 1) hb) _).trans
        (sq.fiberMap_apply_coe b e)).symm
  have h := serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXIso_hom_assoc
    R k M sq.w hg 0 q st.1 st.2 (0 - 1) (by lia) (by lia) (by lia)
    (preimageSkeletonZeroCohomologyToFiber p C R k M q hb)
  rw [serreCohomologySpectralSequenceFirstPageXZeroIso_hom,
    serreCohomologySpectralSequenceFirstPageXZeroIso_hom]
  simp only [Category.assoc]
  refine h.trans ?_
  -- The relative-to-absolute maps are natural in the pair. The two sides are then the same up to
  -- the index `0 - 1 + 1` of the filtration, which is `0` by evaluation, whence the closing `rfl`.
  rw [preimageSkeletonZeroCohomologyToFiber_def, preimageSkeletonZeroCohomologyToFiber_def,
    ← TopPair.singularCohomologyπ_naturality_assoc, ← _root_.TopCat.singularCohomologyMap_comp, hι,
    _root_.TopCat.singularCohomologyMap_comp, Category.assoc]
  rfl

end FirstPageMap

section FirstPageCoefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]

/-- **Restriction to the fibres over the `0`-skeleton is natural in the coefficients.** Changing the
values of a class of `E₁^{0,q} = Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` along `ψ : M ⟶ M'` and restricting it to
the fibre over a point `b` of the `0`-skeleton is restricting it and changing its values. -/
@[reassoc]
lemma serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXZeroIso_hom_comp_toFiber
    {M M' : ModuleCat.{u} R} (ψ : M ⟶ M') (q : ℕ) (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q)
    {b : B} (hb : b ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    ((serreCohomologySpectralSequenceCoefficientMap C p R k ψ).hom 1 le_rfl).f st ≫
        (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M' q st hs ht).hom ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M' q hb =
      (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M q st hs ht).hom ≫
        preimageSkeletonZeroCohomologyToFiber p C R k M q hb ≫
        (p.fiber b).singularCohomologyValueMap k ψ q := by
  have h := serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXIso_hom_assoc
    (C := C) (p := p) R k ψ 0 q st.1 st.2 (0 - 1) (by lia) (by lia) (by lia)
    (preimageSkeletonZeroCohomologyToFiber p C R k M' q hb)
  rw [serreCohomologySpectralSequenceFirstPageXZeroIso_hom,
    serreCohomologySpectralSequenceFirstPageXZeroIso_hom]
  simp only [Category.assoc]
  refine h.trans ?_
  -- The relative-to-absolute maps are natural in the values; the closing `rfl` evaluates the index
  -- `0 - 1 + 1` of the filtration, as above.
  rw [preimageSkeletonZeroCohomologyToFiber_def, preimageSkeletonZeroCohomologyToFiber_def,
    Category.assoc, _root_.TopCat.singularCohomologyValueMap_naturality,
    TopPair.singularCohomologyπ_comp_homologyMap_linearYonedaObjMap_assoc]
  rfl

end FirstPageCoefficients

/-! ### The column `s = 0` of the second page -/

/-- To compare a second-page morphism with a map of flat sections, it suffices to
compare their evaluations at the vertices on classes of first-page cycles. -/
private lemma secondPageZero_of_fiber_evaluation
    {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] [CWComplex (univ : Set B)]
    [CWComplex (univ : Set B')] {p : E ⟶ B} {p' : E' ⟶ B'}
    (hp : serreFibrations p) (hp' : serreFibrations p') (R : Type u) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M M' : ModuleCat.{u} R)
    (q : ℕ) (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q)
    (Φ : serreCohomologySpectralSequence univ p' R k M' ⟶
      serreCohomologySpectralSequence univ p R k M)
    (ψ : (serreFiberCohomologyLocalSystem hp' (ModuleCat.of R R) k M' q).cohomology 0 ⟶
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) k M q).cohomology 0)
    (h : ∀ b : B, ∀ hb : b ∈ (skeletonLT (univ : Set B) ((0 + 1 : ℕ) : ℕ∞) : Set B),
      ((serreCohomologySpectralSequence univ p' R k M').page 1 le_rfl).iCycles st ≫
          (Φ.hom 1).f st ≫
          (serreCohomologySpectralSequenceFirstPageXZeroIso univ R k M q st hs ht).hom ≫
          preimageSkeletonZeroCohomologyToFiber p univ R k M q hb =
        ((serreCohomologySpectralSequence univ p' R k M').page 1 le_rfl).homologyπ st ≫
          ((serreCohomologySpectralSequence univ p' R k M').iso 1 2 st rfl le_rfl).hom ≫
          (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M' hp' q st hs ht).hom ≫
          ψ ≫ LocalCoefficientSystem.cohomology₀Eval _ b ≫
          (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q (.mk b)).hom) :
    (Φ.hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M hp q st hs ht).hom =
      (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M' hp' q st hs ht).hom ≫
        ψ := by
  refine LocalCoefficientSystem.cohomology₀_hom_ext_of_mem_skeletonLT fun b hb ↦ ?_
  rw [← cancel_epi (((serreCohomologySpectralSequence univ p' R k M').page 1 le_rfl).homologyπ st ≫
      ((serreCohomologySpectralSequence univ p' R k M').iso 1 2 st rfl le_rfl).hom),
    ← cancel_mono (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q (.mk b)).hom]
  simp only [Category.assoc]
  rw [← Φ.comm_assoc 1 2 st rfl le_rfl, HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom R k M hp q st hs
      ht hb, HomologicalComplex.cyclesMap_i_assoc]
  exact h b hb

section Map

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] [CWComplex (univ : Set B)]
  [CWComplex (univ : Set B')] {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}
  (hp : serreFibrations p) (hp' : serreFibrations p') (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

omit [T2Space B] [T2Space B'] [CWComplex (univ : Set B)] [CWComplex (univ : Set B')] in
/-- The flat section of `Hq(F; M)` induced by a flat section of `Hq(F'; M)` takes at `b` the
pullback to the fibre of `p` over `b` of the value at `g b`. -/
@[reassoc]
private lemma cohomologyPullback_comp_coefficientMap_comp_cohomology₀Eval (sq : CommSq f p p' g)
    (q : ℕ) (b : B) :
    LocalCoefficientSystem.cohomologyPullback g _ 0 ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          (sq.serreFiberCohomologyLocalSystemMap hp hp' (ModuleCat.of R R) k M q) 0 ≫
        LocalCoefficientSystem.cohomology₀Eval _ b ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) k M q (.mk b)).hom =
      LocalCoefficientSystem.cohomology₀Eval _ (g b) ≫
        (serreFiberCohomologyLocalSystemObjIso hp' (ModuleCat.of R R) k M q (.mk (g b))).hom ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b) q := by
  rw [LocalCoefficientSystem.cohomologyCoefficientMap_cohomology₀Eval_assoc,
    LocalCoefficientSystem.cohomologyPullback_cohomology₀Eval_assoc,
    CommSq.serreFiberCohomologyLocalSystemMap_app]
  -- The fibre at `b` of the pullback of the system of `p'` is its fibre at `g b` only up to
  -- unfolding the pullback, so the two inverse identifications are cancelled as a term.
  exact _ ≫= (Iso.eq_comp_inv _).1 (Category.assoc _ _ _).symm

/-- **The column `s = 0` of the second page is natural in maps of fibrations.** Let `f` be a map
from a Serre fibration `p` to a Serre fibration `p'` over a cellular map `g : B ⟶ B'` of CW
complexes. The identifications `E₂^{0,q} ≅ H⁰(B; Hq(F; M))` of
`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology` carry the morphism of
cohomological Serre spectral sequences induced by `f` to the pullback of flat sections along `g`,
followed by the morphism `g^* Hq(F'; M) ⟶ Hq(F; M)` of local systems induced by the restrictions
`p⁻¹(b) ⟶ p'⁻¹(g b)` of `f` to the fibres. -/
@[reassoc]
theorem serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_naturality
    (sq : CommSq f p p' g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT (univ : Set B) n) (skeletonLT (univ : Set B') n)) (q : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) :
    ((serreCohomologySpectralSequenceMap univ univ R k M sq.w hg).hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M hp q st hs ht).hom =
      (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M hp' q st hs ht).hom ≫
        LocalCoefficientSystem.cohomologyPullback g _ 0 ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          (sq.serreFiberCohomologyLocalSystemMap hp hp' (ModuleCat.of R R) k M q) 0 := by
  refine secondPageZero_of_fiber_evaluation hp hp' R k M M q st hs ht
    (serreCohomologySpectralSequenceMap univ univ R k M sq.w hg) _ fun b hb ↦ ?_
  simp only [Category.assoc]
  rw [serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXZeroIso_hom_comp_toFiber R k M sq hg q
      st hs ht hb,
    ← homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_assoc R k M hp'
      q st hs ht (hg (0 + 1) hb),
    cohomologyPullback_comp_coefficientMap_comp_cohomology₀Eval hp hp' R k M sq q b]

end Map

section OverBase

variable {E E' B : _root_.TopCat.{u}} [T2Space B] [CWComplex (univ : Set B)] {p : E ⟶ B}
  {p' : E' ⟶ B} {f : E ⟶ E'} (hp : serreFibrations p) (hp' : serreFibrations p') (R : Type u)
  [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- **The column `s = 0` of the second page is natural in maps over the base.** For a map `f` over a
CW complex `B` between Serre fibrations `p` and `p'`, the identifications
`E₂^{0,q} ≅ H⁰(B; Hq(F; M))` carry the morphism of cohomological Serre spectral sequences induced by
`f` to the map induced on `H⁰(B; -)` by the morphism `Hq(F'; M) ⟶ Hq(F; M)` of local systems on `B`
that acts on the fibre over `b` by the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f`. That morphism is
`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap` for the square of `f` over the identity
of `B`, read through the identification of the pullback along the identity. -/
@[reassoc]
theorem serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_naturality_over
    (hf : f ≫ p' = p) (q : ℕ) (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) :
    ((serreCohomologySpectralSequenceMapOver univ R k M hf).hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M hp q st hs ht).hom =
      (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M hp' q st hs ht).hom ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          ((LocalCoefficientSystem.pullbackIdIso B).inv.app _ ≫
            (CommSq.mk (hf.trans (Category.comp_id p).symm)).serreFiberCohomologyLocalSystemMap hp
              hp' (ModuleCat.of R R) k M q) 0 := by
  rw [LocalCoefficientSystem.cohomologyCoefficientMap_comp,
    ← LocalCoefficientSystem.cohomologyPullback_id]
  exact serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_naturality hp hp' R k M
    (CommSq.mk (hf.trans (Category.comp_id p).symm)) _ q st hs ht

end OverBase

section Coefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] [CWComplex (univ : Set B)] {p : E ⟶ B}
  (hp : serreFibrations p) (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] {M M' : ModuleCat.{u} R}

/-- **The column `s = 0` of the second page is natural in the coefficients.** For a Serre fibration
`p` over a CW complex `B` and a linear map `ψ : M ⟶ M'`, the identifications
`E₂^{0,q} ≅ H⁰(B; Hq(F; M))` of
`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology` carry the morphism of
cohomological Serre spectral sequences induced by `ψ` to the map induced on `H⁰(B; -)` by the
morphism `Hq(F; M) ⟶ Hq(F; M')` of local systems which is the change of values along `ψ` on every
fibre. -/
@[reassoc]
theorem serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_coefficient_naturality
    (ψ : M ⟶ M') (q : ℕ) (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) :
    ((serreCohomologySpectralSequenceCoefficientMap univ p R k ψ).hom 2).f st ≫
        (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M' hp q st hs ht).hom =
      (serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology R k M hp q st hs ht).hom ≫
        LocalCoefficientSystem.cohomologyCoefficientMap
          (serreFiberCohomologyLocalSystemMapCoeff hp (ModuleCat.of R R) k M q ψ) 0 := by
  refine secondPageZero_of_fiber_evaluation hp hp R k M' M q st hs ht
    (serreCohomologySpectralSequenceCoefficientMap univ p R k ψ) _ fun b hb ↦ ?_
  simp only
  rw [serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXZeroIso_hom_comp_toFiber R
      k ψ q st hs ht hb,
    ← homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology_hom_assoc R k M hp
      q st hs ht hb,
    LocalCoefficientSystem.cohomologyCoefficientMap_cohomology₀Eval_assoc,
    serreFiberCohomologyLocalSystemMapCoeff_app]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Coefficients

end TopCat

end TauCeti
