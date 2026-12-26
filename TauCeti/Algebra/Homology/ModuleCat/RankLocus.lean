/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.Fiber
public import TauCeti.Algebra.Homology.ModuleCat.FiberVanishing
public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Algebra.Homology.Split

/-!
# Single-degree homology rank loci

The rank locus of a complex of modules consists of primes where its fibre homology has
prescribed rank in one degree and vanishes in the others. If every maximal ideal lies in
the locus, the homology of a complex of finite projectives is finite projective of the
prescribed rank in the chosen degree and vanishes in the other degrees. The canonical
comparison in the chosen degree is bijective under arbitrary scalar extension, including
over nonreduced rings.

Conversely, the rank locus is the whole spectrum for a complex homotopy equivalent to its
homology complex with finite flat homology of the prescribed rank in one degree and zero
homology elsewhere. In particular, a bounded above cochain complex of projectives satisfies
the same conclusion if its homology is finite projective of the prescribed rank in one degree
and vanishes elsewhere.

## Main results

* `HomologicalComplex.singleDegreeHomologyRankLocus`: the locus defined by the fibre ranks.
* `CochainComplex.isOpen_singleDegreeHomologyRankLocus`: openness for bounded complexes of
  finite projectives.
* `HomologicalComplex.isOpen_setOf_fiberHomologyRank_eq_and_adjacent_eq_zero`: openness of the
  prescribed middle fibre rank with both adjacent ranks zero.
* `HomologicalComplex.finite_projective_homology_and_rankAtStalk_eq_of_adjacent_fiber_rank`:
  finite projectivity and stalk rank from the three neighbouring maximal-fibre ranks.
* `CochainComplex.finite_projective_homology_of_forall_mem_singleDegreeHomologyRankLocus`:
  finite projectivity, vanishing in other degrees, and base change when all maximal ideals
  lie in the locus.
* `HomologicalComplex.singleDegreeHomologyRankLocus_eq_univ_of_homotopyEquiv_homologyComplex`:
  the rank locus is the whole spectrum for a complex homotopy equivalent to its homology
  complex, with finite flat homology of constant rank `r` in degree `j` and zero elsewhere.
* `CochainComplex.singleDegreeHomologyRankLocus_eq_univ_of_finite_projective_homology`:
  the rank locus is the whole spectrum for a bounded above cochain complex with projective
  terms, finite projective homology of constant rank `r` in degree `j`, and zero homology
  elsewhere.

## References

* D. Mumford, *Abelian Varieties*, §5.
* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.8.
* Stacks Project, Lemma 36.31.3, Tag 0BDK, for the scheme-theoretic rank locus.
-/

public section

open CategoryTheory Module Set

namespace HomologicalComplex

universe u

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

private theorem finrank_fiber_homology_eq_of_fiberHomologyRank_eq
    {i : ι} {p : PrimeSpectrum R} {n : ℕ} (h : K.fiberHomologyRank i p = (n : Cardinal)) :
    finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i) = n :=
  Module.finrank_eq_of_rank_eq ((K.fiberHomologyRank_def i p).symm.trans h)

variable [DecidableEq ι]

/-- The locus where fibre homology has rank `r` in degree `j` and vanishes in all other
degrees. Membership uses cardinal rank, so it excludes infinite-dimensional fibre homology. -/
def singleDegreeHomologyRankLocus (j : ι) (r : ℕ) : Set (PrimeSpectrum R) :=
  {p | ∀ i, K.fiberHomologyRank i p = if i = j then (r : Cardinal) else 0}

/-- Write the single-degree locus as the set of points satisfying the degreewise rank test. -/
theorem singleDegreeHomologyRankLocus_def (j : ι) (r : ℕ) :
    K.singleDegreeHomologyRankLocus j r =
      {p | ∀ i, K.fiberHomologyRank i p = if i = j then (r : Cardinal) else 0} := by
  rw [singleDegreeHomologyRankLocus]

/-- Membership is given by the cardinal ranks in all degrees. -/
@[simp]
theorem mem_singleDegreeHomologyRankLocus_iff (j : ι) (r : ℕ) (p : PrimeSpectrum R) :
    p ∈ K.singleDegreeHomologyRankLocus j r ↔
      ∀ i, K.fiberHomologyRank i p = if i = j then (r : Cardinal) else 0 := by
  rw [K.singleDegreeHomologyRankLocus_def]
  rfl

/-- One-degree fibre rank is determined by the Euler characteristic and vanishing in
the other degrees, provided the homology in the chosen degree is finite dimensional. -/
theorem mem_singleDegreeHomologyRankLocus_iff_fiberHomologyRank_zero_off_and_homologyEulerChar_eq
    [c.EulerCharSigns] (j : ι) (r : ℕ) (p : PrimeSpectrum R)
    [Module.Finite p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology j)] :
    p ∈ K.singleDegreeHomologyRankLocus j r ↔
      (∀ i, i ≠ j → K.fiberHomologyRank i p = 0) ∧
      (((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homologyEulerChar = (c.χ j : ℤ) * r := by
  let L := ((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
    c).obj K
  have hEuler (hz : ∀ i, i ≠ j → K.fiberHomologyRank i p = 0) :
      L.homologyEulerChar = (c.χ j : ℤ) * finrank p.asIdeal.ResidueField (L.homology j) := by
    have hfin (i : ι) (hi : i ≠ j) : finrank p.asIdeal.ResidueField (L.homology i) = 0 :=
      K.finrank_fiber_homology_eq_of_fiberHomologyRank_eq
        (by simpa only [Nat.cast_zero] using hz i hi)
    exact L.homologyEulerChar_eq_of_finrank_eq_zero j hfin
  rw [K.mem_singleDegreeHomologyRankLocus_iff]
  constructor
  · intro h
    have hz : ∀ i, i ≠ j → K.fiberHomologyRank i p = 0 :=
      fun i hi ↦ (h i).trans (ite_eq_right hi)
    refine ⟨hz, (hEuler hz).trans ?_⟩
    rw [K.finrank_fiber_homology_eq_of_fiberHomologyRank_eq
      ((h j).trans (ite_eq_left rfl))]
  · rintro ⟨hz, he⟩ i
    by_cases hi : i = j
    · subst i
      rw [ite_eq_left rfl]
      have heq := (hEuler hz).symm.trans he
      have hdim : finrank p.asIdeal.ResidueField (L.homology j) = r := by
        exact_mod_cast mul_left_cancel₀ (Units.ne_zero (c.χ j)) heq
      rw [fiberHomologyRank_def, ← Module.finrank_eq_rank]
      exact congrArg Nat.cast hdim
    · rw [ite_eq_right hi]
      exact hz i hi

/-- The rank locus commutes with any scalar extension as inverse image on prime spectra. -/
@[simp]
theorem singleDegreeHomologyRankLocus_extendScalars {S : Type u} [CommRing S]
    (f : R →+* S) (j : ι) (r : ℕ) :
    singleDegreeHomologyRankLocus (((ModuleCat.extendScalars f).mapHomologicalComplex c).obj
      K) j r = PrimeSpectrum.comap f ⁻¹' K.singleDegreeHomologyRankLocus j r := by
  ext p
  simp only [mem_preimage, mem_singleDegreeHomologyRankLocus_iff, K.fiberHomologyRank_extendScalars]

/-- Membership in the rank locus is detected by the homology of any field-valued
pullback at the point. -/
theorem mem_singleDegreeHomologyRankLocus_iff_rank_extendScalars {F : Type u} [Field F]
    (f : R →+* F) {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f) (j : ι) (r : ℕ) :
    p ∈ K.singleDegreeHomologyRankLocus j r ↔
      ∀ i, Module.rank F
        ((((ModuleCat.extendScalars f).mapHomologicalComplex c).obj
          K).homology i) = if i = j then (r : Cardinal) else 0 := by
  simp only [K.mem_singleDegreeHomologyRankLocus_iff,
    K.rank_homology_extendScalars_eq_fiberHomologyRank f hp]

end HomologicalComplex

namespace CochainComplex

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- For a strictly bounded complex of finite projective modules, vanishing outside a
chosen degree with prescribed rank in that degree defines an open subset of the spectrum. -/
theorem isOpen_singleDegreeHomologyRankLocus (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite R (K.X i))
    (hproj : ∀ i, Module.Projective R (K.X i)) (j : ℤ) (r : ℕ) :
    IsOpen (K.singleDegreeHomologyRankLocus j r) := by
  let vanishing (i : ℤ) : Set (PrimeSpectrum R) := {p | K.fiberHomologyRank i p = 0}
  have hopen (i : ℤ) : IsOpen (vanishing i) := by
    have := hfin i
    have := hproj ((ComplexShape.up ℤ).next i)
    convert (K.upperSemicontinuous_finrank_homology_extendScalars
      (j := i) (hk := rfl)).isOpen_preimage 1 using 1
    ext p
    simp only [vanishing, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, Nat.lt_one_iff,
      K.fiberHomologyRank_eq_finrank, Nat.cast_eq_zero]
  let eu : PrimeSpectrum R → ℤ := fun p ↦
    (((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).homologyEulerChar
  have heu : IsOpen {p | eu p = (j.negOnePow : ℤ) * r} :=
    (K.isLocallyConstant_homologyEulerChar_fiber hfin a b hproj).isOpen_fiber _
  have hvanish : IsOpen (⋂ i ∈ (Finset.Icc a b).erase j, vanishing i) :=
    isOpen_biInter_finset fun i _ ↦ hopen i
  convert hvanish.inter heu using 1
  ext p
  have := hfin j
  have := K.finite_homology_extendScalars (algebraMap R p.asIdeal.ResidueField) j
  rw [K.mem_singleDegreeHomologyRankLocus_iff_fiberHomologyRank_zero_off_and_homologyEulerChar_eq,
    Set.mem_inter_iff]
  simp only [ComplexShape.eulerCharSignsUpInt_χ, Set.mem_iInter, vanishing, Set.mem_ofPred_eq,
    Finset.mem_erase, eu]
  refine and_congr_left' ⟨fun h i hi ↦ h i hi.1, fun h i hi ↦ ?_⟩
  by_cases hI : i ∈ Finset.Icc a b
  · exact h i ⟨hi, hI⟩
  · rw [K.fiberHomologyRank_eq_zero_iff]
    exact ModuleCat.subsingleton_of_isZero (CochainComplex.isZero_homology_of_notMem_Icc _ a b hI)

end CochainComplex

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

/-- The locus where the middle fibre homology has rank `r` and both adjacent ranks are zero is
open. The terms in degrees `i, j, k` are finite and those in `j, k, k'` are projective, where
`k'` is the degree after `k`. -/
theorem isOpen_setOf_fiberHomologyRank_eq_and_adjacent_eq_zero {i j k k' : ι}
    (hij : c.next i = j) (hi : c.prev j = i) (hk : c.next j = k)
    (hjk : c.prev k = j) (hk' : c.next k = k') (r : ℕ)
    [Module.Finite R (K.X i)] [Module.Finite R (K.X j)] [Module.Finite R (K.X k)]
    [Module.Projective R (K.X j)]
    [Module.Projective R (K.X k)] [Module.Projective R (K.X k')] :
    IsOpen {p | K.fiberHomologyRank i p = 0 ∧ K.fiberHomologyRank j p = r ∧
      K.fiberHomologyRank k p = 0} := by
  let dim (a : ι) (p : PrimeSpectrum R) := finrank p.asIdeal.ResidueField
    ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
      c).obj K).homology a)
  let cokerDim (a b : ι) (p : PrimeSpectrum R) := finrank p.asIdeal.ResidueField
    (p.asIdeal.Fiber (K.X b ⧸ LinearMap.range (K.d a b).hom))
  have hsum (p : PrimeSpectrum R) :
      dim j p + rankAtStalk (K.X k) p = cokerDim i j p + cokerDim j k p := by
    have hdim : dim j p = _ := K.finrank_homology_extendScalars_eq hi hk p
    rw [rankAtStalk_eq, hdim]
    exact LinearMap.finrank_fiber_homology_add_finrank_fiber _ _ (K.hom_d_comp_hom_d) p
  have heq : {p | K.fiberHomologyRank i p = 0 ∧ K.fiberHomologyRank j p = r ∧
      K.fiberHomologyRank k p = 0} = {p | dim i p = 0 ∧ dim j p = r ∧ dim k p = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, K.fiberHomologyRank_eq_finrank,
      Nat.cast_eq_zero, Nat.cast_inj, dim]
  rw [heq, isOpen_iff_mem_nhds]
  rintro p ⟨hpi, hpj, hpk⟩
  have := Module.finitePresentation_of_projective R (K.X k)
  have hl := LinearMap.eventually_finrank_fiber_homology_eq_zero_and_finrank_fiber_quotient_range_eq
    (K.hom_d_comp_hom_d (i := c.prev i) (j := i) (k := j)) p
    ((K.finrank_homology_extendScalars_eq rfl hij p).symm.trans hpi)
  have hu :=
    LinearMap.eventually_finrank_fiber_homology_eq_zero_and_finrank_fiber_quotient_range_left_eq
      (K.hom_d_comp_hom_d (i := j) (j := k) (k := k')) p
      ((K.finrank_homology_extendScalars_eq hjk hk' p).symm.trans hpk)
  filter_upwards [hl, hu, (isLocallyConstant_rankAtStalk (R := R) (M := K.X k)).eventually_eq p]
    with q hqi hqk hr
  have hcij : cokerDim i j q = cokerDim i j p := hqi.2.2
  have hcjk : cokerDim j k q = cokerDim j k p := hqk.2
  refine ⟨(K.finrank_homology_extendScalars_eq rfl hij q).trans hqi.1, ?_,
    (K.finrank_homology_extendScalars_eq hjk hk' q).trans hqk.1⟩
  have := hsum p
  have := hsum q
  omega

/-- For a nonnegative cochain complex whose terms in degrees `0, 1` are finite projective
and whose degree-`2` term is projective, the primes where first fibre homology vanishes and
degree-zero fibre homology has rank `r` form an open set. -/
theorem
    _root_.CochainComplex.isOpen_setOf_fiberHomologyRank_one_eq_zero_and_fiberHomologyRank_zero_eq
    (L : CochainComplex (ModuleCat.{u} R) ℤ) [L.IsStrictlyGE 0]
    [Module.Finite R (L.X 0)] [Module.Finite R (L.X 1)]
    [Module.Projective R (L.X 0)] [Module.Projective R (L.X 1)] [Module.Projective R (L.X 2)]
    (r : ℕ) : IsOpen {p | L.fiberHomologyRank 1 p = 0 ∧ L.fiberHomologyRank 0 p = r} := by
  have : Module.Finite R (L.X (-1)) :=
    ModuleCat.finite_of_isZero (L.isZero_of_isStrictlyGE 0 (-1) (by simp))
  have hz (p : PrimeSpectrum R) : L.fiberHomologyRank (-1) p = 0 :=
    (L.fiberHomologyRank_eq_zero_iff (-1) p).mpr
      (ModuleCat.subsingleton_of_isZero (CochainComplex.isZero_of_isGE _ 0 (-1) (by simp)))
  simpa only [hz, true_and, and_comm] using
    L.isOpen_setOf_fiberHomologyRank_eq_and_adjacent_eq_zero (i := -1) (j := 0) (k := 1) (k' := 2)
      (by simp) (by simp) (by simp) (by simp) (by simp) r


/-- Vanishing in the two adjacent maximal fibres and rank `r` in the middle maximal fibre
give finite projective homology of rank `r` at every prime. The terms in degrees
`i, j, k` are finite and those in degrees `j, k, k'` are projective. -/
theorem finite_projective_homology_and_rankAtStalk_eq_of_adjacent_fiber_rank {i j k k' : ι}
    (hij : c.next i = j) (hi : c.prev j = i) (hk : c.next j = k)
    (hjk : c.prev k = j) (hk' : c.next k = k') (r : ℕ)
    [Module.Finite R (K.X i)] [Module.Finite R (K.X j)] [Module.Finite R (K.X k)]
    [Module.Projective R (K.X j)] [Module.Projective R (K.X k)] [Module.Projective R (K.X k')]
    (hl : ∀ (I : Ideal R) [I.IsMaximal], K.fiberHomologyRank i ⟨I, inferInstance⟩ = 0)
    (hm : ∀ (I : Ideal R) [I.IsMaximal], K.fiberHomologyRank j ⟨I, inferInstance⟩ = (r : Cardinal))
    (hr : ∀ (I : Ideal R) [I.IsMaximal], K.fiberHomologyRank k ⟨I, inferInstance⟩ = 0) :
    Module.Finite R (K.homology j) ∧ Module.Projective R (K.homology j) ∧
      ∀ p : PrimeSpectrum R, rankAtStalk (K.homology j) p = r := by
  have hright (I : Ideal R) [I.IsMaximal] :=
    (K.fiberHomologyRank_eq_zero_iff k ⟨I, inferInstance⟩).1 (hr I)
  obtain ⟨hf, hp⟩ := K.finite_projective_homology_of_adjacent_subsingleton hij hi hk hjk hk'
    (fun I _ ↦ (K.fiberHomologyRank_eq_zero_iff i ⟨I, inferInstance⟩).1 (hl I)) hright
  refine ⟨hf, hp, fun p ↦ ?_⟩
  obtain ⟨m, hmax, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  rw [Module.rankAtStalk_eq_of_le_of_finite_of_flat (K.homology j)
    (q := ⟨m, hmax.isPrime⟩) hpm]
  let e := LinearEquiv.ofBijective _
    (K.homologyBaseChange_bijective_prev_of_forall_subsingleton
      hjk hk' hright hi hk m.ResidueField)
  rw [Module.rankAtStalk_eq, e.finrank_eq]
  exact K.finrank_fiber_homology_eq_of_fiberHomologyRank_eq
    (i := j) (p := ⟨m, hmax.isPrime⟩) (hm m)

/-- A complex homotopy equivalent to its homology complex, with finite flat homology of rank
`r` in degree `j` and zero homology elsewhere, has this rank and vanishing in every fibre. -/
theorem singleDegreeHomologyRankLocus_eq_univ_of_homotopyEquiv_homologyComplex [DecidableEq ι]
    (he : Nonempty (HomotopyEquiv K K.homologyComplex)) (j : ι) (r : ℕ)
    [Module.Finite R (K.homology j)] [Module.Flat R (K.homology j)]
    (hz : ∀ i, i ≠ j → Subsingleton (K.homology i))
    (hr : ∀ p : PrimeSpectrum R, rankAtStalk (K.homology j) p = r) :
    K.singleDegreeHomologyRankLocus j r = Set.univ := by
  obtain ⟨e⟩ := he
  refine Set.eq_univ_of_forall fun p ↦ (K.mem_singleDegreeHomologyRankLocus_iff j r p).2 fun i ↦ ?_
  let F := ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)
  let L := (F.mapHomologicalComplex c).obj K.homologyComplex
  have hL (i j : ι) : L.d i j = 0 := F.map_zero _ _
  let homologyIso := (F.mapHomotopyEquiv e).toHomologyIso i
  rw [K.fiberHomologyRank_def, homologyIso.toLinearEquiv.rank_eq,
    ← (L.XIsoHomologyOfDEqZero i (hL _ _) (hL _ _)).toLinearEquiv.rank_eq]
  dsimp only [L, Functor.mapHomologicalComplex_obj_X, HomologicalComplex.homologyComplex,
    HomologicalComplex.graded_X]
  by_cases hi : i = j
  · subst i
    rw [ite_eq_left rfl, (ModuleCat.extendScalarsAlgebraMapIso
      (S := p.asIdeal.ResidueField) (K.homology j)).toLinearEquiv.rank_eq,
      ← Module.finrank_eq_rank, ← Module.rankAtStalk_eq, hr p]
  · have := hz i hi
    have := ModuleCat.subsingleton_of_isZero (F.map_isZero (ModuleCat.isZero_of_subsingleton
      (K.homology i)))
    rw [ite_eq_right hi, rank_zero_iff.mpr inferInstance]

end HomologicalComplex

namespace CochainComplex

variable {R S : Type u} [CommRing R] [CommRing S] (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- If all maximal ideals lie in the single-degree rank locus, a complex of finite projectives
has finite projective homology of rank `r` in degree `j`, with vanishing in other degrees
and bijective degree-`j` base-change comparison. -/
theorem finite_projective_homology_of_forall_mem_singleDegreeHomologyRankLocus
    (hfin : ∀ i, Module.Finite R (K.X i)) (hproj : ∀ i, Module.Projective R (K.X i))
    (j : ℤ) (r : ℕ) (h : ∀ (I : Ideal R) [I.IsMaximal],
      ⟨I, inferInstance⟩ ∈ K.singleDegreeHomologyRankLocus j r) :
    (∀ i, i ≠ j → Subsingleton (K.homology i)) ∧
      Module.Finite R (K.homology j) ∧ Module.Projective R (K.homology j) ∧
      (∀ p : PrimeSpectrum R, rankAtStalk (K.homology j) p = r) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T],
        Function.Bijective (K.homologyBaseChange (CochainComplex.prev ℤ j)
          (CochainComplex.next ℤ j) T) := by
  have hrank (I : Ideal R) [I.IsMaximal] (i : ℤ) :=
    (K.mem_singleDegreeHomologyRankLocus_iff j r _).1 (h I) i
  have hzero (i : ℤ) (hi : i ≠ j) (I : Ideal R) [I.IsMaximal] :=
    (K.fiberHomologyRank_eq_zero_iff i ⟨I, inferInstance⟩).1
      ((hrank I i).trans (ite_eq_right hi))
  have := hfin (j - 1)
  have := hfin j
  have := hfin (j + 1)
  have := hproj j
  have := hproj (j + 1)
  have := hproj (j + 2)
  have hnext : (ComplexShape.up ℤ).next (j + 1) = j + 2 := by
    simp only [CochainComplex.next]
    omega
  obtain ⟨hfH, hpH, hrH⟩ := K.finite_projective_homology_and_rankAtStalk_eq_of_adjacent_fiber_rank
    (i := j - 1) (k := j + 1) (k' := j + 2) (by simp) (by simp) (by simp)
    (by simp) hnext r
    (fun I _ ↦ (hrank I (j - 1)).trans (ite_eq_right (by omega)))
    (fun I _ ↦ (hrank I j).trans (ite_eq_left rfl))
    (fun I _ ↦ (hrank I (j + 1)).trans (ite_eq_right (by omega)))
  refine ⟨?_, hfH, hpH, hrH, fun T _ _ ↦
    K.homologyBaseChange_bijective_prev_of_forall_subsingleton
      (i := j) (j := j + 1) (k := j + 2) (by simp) hnext
      (hzero (j + 1) (by omega)) (CochainComplex.prev ℤ j) (CochainComplex.next ℤ j) T⟩
  intro i hi
  have := hfin i
  have := hproj (i + 1)
  exact K.subsingleton_homology_of_forall_subsingleton
    (CochainComplex.prev ℤ i) (CochainComplex.next ℤ i) (hzero i hi)

/-- If the maximal ideals of `S` map into the rank locus of `K`, the scalar extension of `K`
has finite projective `S`-homology of rank `r` at every prime in degree `j`. Its other homology
groups vanish, and its degree-`j` comparison is bijective under further scalar extension. -/
theorem finite_projective_homology_extendScalars_of_forall_comap_mem_singleDegreeHomologyRankLocus
    (hfin : ∀ i, Module.Finite R (K.X i)) (hproj : ∀ i, Module.Projective R (K.X i))
    (f : R →+* S) (j : ℤ) (r : ℕ)
    (h : ∀ (I : Ideal S) [I.IsMaximal],
      PrimeSpectrum.comap f ⟨I, inferInstance⟩ ∈ K.singleDegreeHomologyRankLocus j r) :
    let L := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    (∀ i, i ≠ j → Subsingleton (L.homology i)) ∧
      Module.Finite S (L.homology j) ∧ Module.Projective S (L.homology j) ∧
      (∀ p : PrimeSpectrum S, rankAtStalk (L.homology j) p = r) ∧
      ∀ (T : Type u) [CommRing T] [Algebra S T],
        Function.Bijective (L.homologyBaseChange (CochainComplex.prev ℤ j)
          (CochainComplex.next ℤ j) T) := by
  refine finite_projective_homology_of_forall_mem_singleDegreeHomologyRankLocus _
    (fun i ↦ have := hfin i; ModuleCat.finite_extendScalars_obj f (K.X i))
    (fun i ↦ have := hproj i; ModuleCat.projective_extendScalars_obj f (K.X i)) j r ?_
  intro I _
  rw [HomologicalComplex.singleDegreeHomologyRankLocus_extendScalars, Set.mem_preimage]
  exact h I

/-- A bounded above complex of projectives whose homology is finite projective of rank `r`
in degree `j` and vanishes elsewhere has this rank and vanishing in every fibre. -/
theorem singleDegreeHomologyRankLocus_eq_univ_of_finite_projective_homology
    (b : ℤ) [K.IsStrictlyLE b] (hproj : ∀ i, Module.Projective R (K.X i)) (j : ℤ) (r : ℕ)
    [Module.Finite R (K.homology j)] [Module.Projective R (K.homology j)]
    (hz : ∀ i, i ≠ j → Subsingleton (K.homology i))
    (hr : ∀ p : PrimeSpectrum R, rankAtStalk (K.homology j) p = r) :
    K.singleDegreeHomologyRankLocus j r = Set.univ := by
  have (i : ℤ) : CategoryTheory.Projective (K.X i) :=
    have := hproj i
    inferInstance
  have (i : ℤ) : CategoryTheory.Projective (K.homology i) := by
    by_cases hi : i = j
    · subst i
      infer_instance
    · have := hz i hi
      exact (ModuleCat.isZero_of_subsingleton _).projective
  exact K.singleDegreeHomologyRankLocus_eq_univ_of_homotopyEquiv_homologyComplex
    (K.nonempty_homotopyEquiv_homologyComplex_of_projective b) j r hz hr

end CochainComplex
