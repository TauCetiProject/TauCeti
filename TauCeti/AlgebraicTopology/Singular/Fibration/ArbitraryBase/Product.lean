/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Finrank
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

* `TopCat.Hom.serreSpectralSequencePullbackFstIso`: the Serre spectral sequence of a base change
  `B' ×_B (B × F) ⟶ B'` of a product is that of `B' × F ⟶ B'`.
* `TopCat.arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor`:
  `E²_{k,q} ≅ H_k(B; R) ⊗ H_q(F; R)`, for a commutative ring `R` with `H_q(F; R)` flat.
* `TopCat.cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso`: under the
  same hypothesis, the graded piece `F_k / F_{k-1}` of `H_{k+q}(B × F; R)` is
  `H_k(B; R) ⊗ H_q(F; R)`.

## Main results

* `TopCat.arbitraryBaseSerreSpectralSequence_fst_degeneratesAt`: the spectral sequence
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

open TauCeti TauCeti.TopCat

namespace TopCat

open Hom

variable (B F : _root_.TopCat.{u})

/-- **The Serre spectral sequence of a product over an arbitrary base degenerates at the second
page**, the page numbered `3`: for the first projection `B × F ⟶ B`, all spaces `B` and `F` and
every ring `R` of coefficients. -/
theorem arbitraryBaseSerreSpectralSequence_fst_degeneratesAt (R : Type u) [Ring R] :
    ((fst B F).arbitraryBaseSerreSpectralSequence R).DegeneratesAt 3 :=
  (SpectralSequence.degeneratesAt_iff_of_iso
    (serreSpectralSequencePullbackFstIso (sigmaCWApproximationMap B) F univ R) 3).2
    (serreSpectralSequence_fst_degeneratesAt F univ R)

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
  serreGradedIsoOfStabilises
    (mem_serreFibrations_pullbackFst mem_serreFibrations_fst (sigmaCWApproximationMap B)) R
    (subset_univ _) 3 b m (by norm_num)
    ((arbitraryBaseSerreSpectralSequence_fst_degeneratesAt B F R).stabilisesAt _) ≪≫
    arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor B F R k q (m - b, b) hb
      (by dsimp only; lia)

/-- The identification of the graded pieces of the homology of a product is the identification of
the limit page with the graded pieces, followed by the identification of the limit page with the
second page and that of the second page with `H_k(B; R) ⊗ H_q(F; R)`. -/
lemma cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso_hom (k q : ℕ)
    [Module.Flat R (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj F)]
    (b m : ℤ) (hb : b = k - 1) (hm : m = -(q + k : ℕ)) :
    (cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso B F R k q b m hb hm).hom =
      (serreGradedIsoOfStabilises
        (mem_serreFibrations_pullbackFst mem_serreFibrations_fst (sigmaCWApproximationMap B)) R
        (subset_univ _) 3 b m (by norm_num)
        ((arbitraryBaseSerreSpectralSequence_fst_degeneratesAt B F R).stabilisesAt _)).hom ≫
        (arbitraryBaseSerreSpectralSequenceFstSecondPageXIsoTensor B F R k q (m - b, b) hb
          (by dsimp only; lia)).hom :=
  (rfl)

/-- The Serre filtration gives the Künneth rank formula for any two spaces over a field,
without any finiteness assumptions on their homology. -/
theorem rank_singularHomology_tensor_of_serreSpectralSequence (K : Type u) [Field K] (n : ℕ) :
    Module.rank K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
      (B ⊗ F)) =
      ∑ x ∈ Finset.antidiagonal n,
        Module.rank K (((singularHomologyFunctor (ModuleCat.{u} K) x.1).obj
          (ModuleCat.of K K)).obj B) *
        Module.rank K (((singularHomologyFunctor (ModuleCat.{u} K) x.2).obj
          (ModuleCat.of K K)).obj F) := by
  -- `Hₙ(B × F; K)` is the abutment of the Serre spectral object in degree `-n`.
  refine (arbitraryBaseSerreAbutmentIso (p := fst B F) mem_serreFibrations_fst K n
    ).toLinearEquiv.rank_eq.symm.trans ?_
  rw [((fst B F).arbitraryBaseSerreSpectralObject K).rank_abutment_eq_sum
      (a := -1) (b := n) (by lia)
      (isZero_arbitraryBaseSerreSpectralObject_abutmentFiltration (fst B F) K (by lia) _)
      (isIso_arbitraryBaseSerreSpectralObject_abutmentFiltrationι
        mem_serreFibrations_fst K n le_rfl),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- The graded piece `F_a / F_{a-1}`, the cokernel at `a - 1 ∈ [-1, n)`, is `H_a(B) ⊗ H_{n-a}(F)`.
  refine Finset.sum_nbij' (fun j ↦ (j + 1).toNat) (fun a ↦ (a : ℤ) - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
    lia
  · intro a ha
    simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢
    lia
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    lia
  · intro a _
    lia
  intro j hj
  simp only [Finset.mem_Ico] at hj
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, j = a - 1 := ⟨(j + 1).toNat, by lia⟩
  rw [(cokernelArbitraryBaseSerreSpectralObjectFstAbutmentFiltrationMapIso B F K a (n - a) _ _ rfl
      (by lia)).toLinearEquiv.rank_eq, show ((a : ℤ) - 1 + 1).toNat = a by lia]
  exact rank_tensorProduct'

end TopCat
