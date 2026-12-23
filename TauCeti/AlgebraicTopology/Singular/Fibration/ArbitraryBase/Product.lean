/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.AlgebraicTopology.Singular.Fibration.Product

/-!
# The Serre spectral sequence of a product over an arbitrary base

Let `B` and `F` be topological spaces, with no hypothesis on `B`. The Serre spectral sequence of the
first projection `B × F ⟶ B` over an arbitrary base
(`TopCat.Hom.arbitraryBaseSerreSpectralSequence`) is the one of its base change to the CW
approximation `ΓB` of `B`. The base change is the product `ΓB × F`, so the results over a CW complex
in `TauCeti.AlgebraicTopology.Singular.Fibration.Product` and
`TauCeti.AlgebraicTopology.Singular.Fibration.Product.Collapse` carry over; the homology of `ΓB` is
that of `B`.

## Main definitions

* `TauCeti.TopCat.serreSpectralSequencePullbackFstIso`: the Serre spectral sequence of a base change
  `B' ×_B (B × F) ⟶ B'` of a product is that of `B' × F ⟶ B'`.
* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor`:
  `E²_{k,q} ≅ H_k(B; R) ⊗ H_q(F; R)`, for a commutative ring `R` with `H_q(F; R)` flat.
* `TauCeti.TopCat.cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso`: under the
  same hypothesis, the graded piece `F_k / F_{k-1}` of `H_{k+q}(B × F; R)` is
  `H_k(B; R) ⊗ H_q(F; R)`.

## Main results

* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequence_fst_degeneratesAt`: the spectral sequence
  degenerates at the second page, for every ring of coefficients.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex MonoidalCategory
  CartesianMonoidalCategory AlgebraicTopology

namespace TauCeti.TopCat

section BaseChange

variable {B B' : _root_.TopCat.{u}} (g : B' ⟶ B) (F : _root_.TopCat.{u})

/-- The base change `B' ×_B (B × F)` of the first projection `B × F ⟶ B` along `g : B' ⟶ B` is
`B' × F`, by `(b', (b, y)) ↦ (b', y)`. -/
private def pullbackFstProductIso :
    _root_.TopCat.of { x : B' × ↑(B ⊗ F) // g x.1 = fst B F x.2 } ≅ B' ⊗ F where
  hom := lift (_root_.TopCat.pullbackFst g (fst B F))
    (_root_.TopCat.pullbackSnd g (fst B F) ≫ snd B F)
  inv := _root_.TopCat.ofHom ⟨fun x ↦ ⟨(fst B' F x, (g ▷ F) x),
    (ConcreteCategory.congr_hom (whiskerRight_fst g F) x).symm⟩,
    ((fst B' F).hom.continuous.prodMk (g ▷ F).hom.continuous).subtype_mk
      fun x ↦ (ConcreteCategory.congr_hom (whiskerRight_fst g F) x).symm⟩
  hom_inv_id := by
    ext x
    · rfl
    · exact Prod.ext x.property rfl
  inv_hom_id := rfl

variable [T2Space B'] (C : Set B') {D : Set B'} [RelCWComplex C D] (R : Type u) [Ring R]

/-- **The Serre spectral sequence of a base change of a product.** For a map `g : B' ⟶ B` and a
relative CW complex `C ⊆ B'`, the Serre spectral sequence of the base change of the first projection
`B × F ⟶ B` along `g` is that of the first projection `B' × F ⟶ B'`, by the homeomorphism
`B' ×_B (B × F) ≅ B' × F` over `B'`. -/
def serreSpectralSequencePullbackFstIso :
    serreSpectralSequence C (_root_.TopCat.pullbackFst g (fst B F)) R ≅
      serreSpectralSequence C (fst B' F) R :=
  filteredSpaceSpectralSequenceIso _ _ _ (pullbackFstProductIso g F)
    (mapsTo_preimageSkeleton (C := C) _ fun _ ↦ rfl)
    (mapsTo_preimageSkeleton (C := C) _ fun _ ↦ rfl)

/-- The identification of the Serre spectral sequences of `B' ×_B (B × F)` and of `B' × F` is the
morphism induced by the map `(b', (b, y)) ↦ (b', y)` over `B'`. -/
@[simp]
lemma serreSpectralSequencePullbackFstIso_hom :
    (serreSpectralSequencePullbackFstIso g F C R).hom =
      serreSpectralSequenceMapOver C R (lift_fst (_root_.TopCat.pullbackFst g (fst B F))
        (_root_.TopCat.pullbackSnd g (fst B F) ≫ snd B F)) :=
  filteredSpaceSpectralSequenceIso_hom ..

end BaseChange

variable (B F : _root_.TopCat.{u})

/-- **The Serre spectral sequence of a product over an arbitrary base degenerates at the second
page**, the page numbered `3`: for the first projection `B × F ⟶ B`, all spaces `B` and `F` and
every ring `R` of coefficients. -/
theorem arbitraryBaseSerreSpectralSequence_fst_degeneratesAt (R : Type u) [Ring R] :
    ((fst B F).arbitraryBaseSerreSpectralSequence R).DegeneratesAt 3 :=
  (SpectralSequence.degeneratesAt_iff_of_iso
    (serreSpectralSequencePullbackFstIso (sigmaCWApproximationMap B) F univ R) 3).2
    (serreSpectralSequence_fst_degeneratesAt univ F R)

variable (R : Type u) [CommRing R]

/-- **The second page of the Serre spectral sequence of a product over an arbitrary base.** For the
first projection `B × F ⟶ B`, any spaces `B` and `F` and a commutative ring `R`, if `H_q(F; R)` is
flat, the object at `pq = (a, b)`, with `b = k - 1` and `a + b = -(q + k)`, of the second page
(numbered `3`) is `H_k(B; R) ⊗ H_q(F; R)`. In the classical indexing this is
`E²_{k,q} ≅ H_k(B; R) ⊗ H_q(F; R)`. -/
def arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor (k q : ℕ)
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj F)]
    (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    (((fst B F).arbitraryBaseSerreSpectralSequence R).page 3).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj B ⊗
        ((singularHomologyFunctor _ q).obj (ModuleCat.of R R)).obj F :=
  haveI := (isWeakHomotopyEquivalence_sigmaCWApproximationMap B).isIso_singularHomologyMap
    (ModuleCat.of R R) k
  (HomologicalComplex.eval _ _ pq).mapIso ((SpectralSequence.pageFunctor _ _ _ 3).mapIso
      (serreSpectralSequencePullbackFstIso (sigmaCWApproximationMap B) F univ R)) ≪≫
    serreSpectralSequenceFstSecondPageXIsoTensor (sigmaCWApproximation B) F R k q pq hb ha ≪≫
    whiskerRightIso (asIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).map (sigmaCWApproximationMap B))) _

/-- The identification of the second page of a product over `B` is that of the product over the CW
approximation `ΓB`, followed by the map induced by `ΓB ⟶ B` on the homology of the base. -/
lemma arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor_hom (k q : ℕ)
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj F)]
    (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    (arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor B F R k q pq hb ha).hom =
      ((serreSpectralSequencePullbackFstIso (sigmaCWApproximationMap B) F univ R).hom.hom 3).f pq ≫
        (serreSpectralSequenceFstSecondPageXIsoTensor (sigmaCWApproximation B) F R k q pq hb
          ha).hom ≫
        (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
          (sigmaCWApproximationMap B) ▷ _) :=
  (rfl)

/-- **The graded pieces of the homology of a product over an arbitrary base.** For any spaces `B`
and `F` and a commutative ring `R`, if `H_q(F; R)` is flat, the graded piece `F_k / F_{k-1}` of
`H_{k+q}(B × F; R)`, for the filtration of the Serre spectral sequence of the first projection, is
`H_k(B; R) ⊗ H_q(F; R)`. The filtration is the abutment filtration of
`TopCat.Hom.arbitraryBaseSerreSpectralObject` in degree `m = -(q + k)`, at `b = k - 1`, and the
identification is `E²_{k,q} = E^∞_{k,q}`. -/
def cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso (k q : ℕ)
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj F)]
    (b m : ℤ) (hb : b = k - 1) (hm : m = -(q + k : ℕ)) :
    cokernel (((fst B F).arbitraryBaseSerreSpectralObject R).abutmentFiltrationMap b m) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj B ⊗
        ((singularHomologyFunctor _ q).obj (ModuleCat.of R R)).obj F :=
  eqToIso (by dsimp only; rw [sub_add_cancel]) ≪≫
    (arbitraryBaseSerreSpectralSequencePageXIsoGraded mem_serreFibrations_fst R (k + q + 3)
      (by lia) (m - b, b) (by dsimp only; lia) (by dsimp only; lia)).symm ≪≫
    (((fst B F).arbitraryBaseSerreSpectralSequence R).pageXIsoOfStabilises (m - b, b) 3
      (by norm_num) ((arbitraryBaseSerreSpectralSequence_fst_degeneratesAt B F R).stabilisesAt
        (m - b, b)) (k + q + 3) (by lia)).symm ≪≫
    arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor B F R k q (m - b, b) hb
      (by dsimp only; lia)

/-- The identification of the graded pieces of the homology of a product is the identification of
the limit page with the graded pieces, followed by the identification of the limit page with the
second page and that of the second page with `H_k(B; R) ⊗ H_q(F; R)`. -/
lemma cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso_hom (k q : ℕ)
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj F)]
    (b m : ℤ) (hb : b = k - 1) (hm : m = -(q + k : ℕ)) :
    (cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso B F R k q b m hb hm).hom =
      eqToHom (by dsimp only; rw [sub_add_cancel]) ≫
        (arbitraryBaseSerreSpectralSequencePageXIsoGraded mem_serreFibrations_fst R (k + q + 3)
          (by lia) (m - b, b) (by dsimp only; lia) (by dsimp only; lia)).inv ≫
        (((fst B F).arbitraryBaseSerreSpectralSequence R).pageXIsoOfStabilises (m - b, b) 3
          (by norm_num) ((arbitraryBaseSerreSpectralSequence_fst_degeneratesAt B F R).stabilisesAt
            (m - b, b)) (k + q + 3) (by lia)).inv ≫
        (arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor B F R k q (m - b, b) hb
          (by dsimp only; lia)).hom :=
  (rfl)

end TauCeti.TopCat
