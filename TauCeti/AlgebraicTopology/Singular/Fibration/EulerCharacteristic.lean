/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.ModuleCat
public import TauCeti.Algebra.Homology.SpectralSequence.EulerCharacteristic.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Algebra.Homology.SpectralObject.Finrank
import TauCeti.Algebra.Homology.SpectralSequence.ModuleCat
import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
import TauCeti.Topology.CWComplex.Comparison

/-!
# Homology finiteness and Euler characteristic of Serre fibrations

Let `p : E ⟶ B` be a Serre fibration over a space `B` of finite CW type. Pulling `p` back along a
homotopy equivalence `g : Z ⟶ B` from a finite CW complex `Z` yields a Serre spectral sequence
`TauCeti.TopCat.serreSpectralSequence` whose abutment is `H_*(E; R)`
(`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIso`) and whose first page (numbered `2`) has
objects `⨁_{j ∈ cell Z k} H_q(p⁻¹(g(χⱼ(0))); R)`
(`TauCeti.TopCat.serreSpectralSequencePullbackFirstPageXIsoSigma`).

Combining this spectral sequence with Euler characteristic invariance across pages
(`CategoryTheory.SpectralSequence.eulerChar_page_eq_eulerChar_page_of_le_of_rank_lt_aleph0`) and
additivity of rank across the
abutment filtration (`CategoryTheory.Abelian.SpectralObject.finrank_abutment_eq_sum_Ico`) yields
Serre's homological finiteness and Euler characteristic multiplicativity theorems (Serre (1951),
Chapter II, Section 4, Proposition 3; see also Klein--Malkiewich--Ramzi, Introduction, pp. 1--2):

* **Invariance of the fibre Euler characteristic along paths.** By path transport on fibre
  singular homology (`TauCeti.TopCat.fiberHomologyTransport`), fibres over points in the
  same path component have the same Euler characteristic whenever both have finite CW type
  (`TauCeti.TopCat.eulerChar_fiber_eq_of_joined`).
* **Vanishing in large degrees and finite generation.** If `B` has a CW model with cells only
  in dimensions `< K` whose fibre singular homologies over cell centres vanish in degrees `≥ Q`,
  then `H_n(E; R)` vanishes for `n ≥ K + Q` over any ring `R`
  (`isZero_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence_of_le`),
  and in particular over a base `B` of finite CW type, if the singular homology of each fibre
  vanishes in large degrees, then so does `H_*(E; R)`
  (`eventually_isZero_singularHomology_of_mem_serreFibrations_of_forall_eventually_isZero`);
  over a Noetherian ring `R`, if `B` has a CW model with finitely many `k`-cells for every
  `k ≤ n` and `H_q(p⁻¹(g(χⱼ(0))); R)` is finitely generated for every `k`-cell `j` with `k + q = n`
  (or in particular if `B` has finite CW type and `H_q(p⁻¹(b); R)` is finitely generated for every
  `b` and every `q ≤ n`, with no boundedness assumption on fibre homology), then `H_n(E; R)` is
  finitely generated
  (`TauCeti.TopCat.finite_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence`,
  `TauCeti.TopCat.finite_singularHomology_of_mem_serreFibrations_of_forall_finite`). When all
  fibres have singular homology isomorphic to a fixed graded module `M`
  (`TauCeti.TopCat.eventually_isZero_singularHomology_of_mem_serreFibrations_of_iso`,
  `TauCeti.TopCat.finite_singularHomology_of_mem_serreFibrations_of_iso`), or in particular over a
  path-connected base `B`, hypotheses on a single fibre `p.fiber b` suffice
  (the `_of_pathConnectedSpace_of_eventually_isZero` counterpart and
  `TauCeti.TopCat.finite_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finite`).
* **Multiplicativity of the Euler characteristic.** Over any ring `R` satisfying rank--nullity
  (`[HasRankNullity.{u} R]`, covering division rings and commutative domains such as `ℤ`), if each
  fibre has singular homology of finite rank (`Module.rank R _ < Cardinal.aleph0`) in each degree
  vanishing in large degrees with alternating finrank sum `d`, then
  `∑ᶠ n, (-1)ⁿ finrank R H_n(E; R) = χ(B) · d`
  (`finsum_finrank_singularHomology_of_mem_serreFibrations_of_forall_rank_lt_aleph0`
  and `TauCeti.TopCat.finsum_finrank_singularHomology_of_mem_serreFibrations_of_iso` when all
  fibres' homologies are isomorphic to a fixed graded module). Over a ring satisfying both the
  strong rank condition and rank--nullity (`[StrongRankCondition R] [HasRankNullity.{u} R]`), this
  applies in particular when every fibre has finite CW type with common Euler characteristic `d`
  (`TauCeti.TopCat.finsum_finrank_singularHomology_of_mem_serreFibrations`). Over a path-connected
  base `B` (in `TauCeti.TopCat`), hypotheses on a single fibre `p.fiber b` suffice, either under
  finite-rank fibre homology
  (`finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_rank_lt_aleph0`)
  or for a fibre of finite CW type
  (`finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finiteCWType`).
  When the total space `E` also has finite CW type, this gives multiplicativity of `eulerChar`
  (`TauCeti.TopCat.eulerChar_eq_mul_of_mem_serreFibrations_of_pathConnectedSpace_of_finiteCWType`,
  `TauCeti.TopCat.eulerChar_eq_mul_of_mem_serreFibrations`).

## References

* Jean-Pierre Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54
  (1951), 425--505, Chapter II, Section 4, Proposition 3.
* John R. Klein, Cary Malkiewich, and Maxime Ramzi, *On the multiplicativity of the Euler
  characteristic*, arXiv:2211.04992, Introduction, pp. 1--2.
* Allen Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Module Set Topology Topology.RelCWComplex AlgebraicTopology
open scoped Topology.Homotopy

namespace TauCeti.TopCat

section PathTransport

/-- Fibres of a Serre fibration over points in the same path component have the same Euler
characteristic whenever both fibres have finite CW type. -/
theorem eulerChar_fiber_eq_of_joined {E B : _root_.TopCat.{u}} {p : E ⟶ B}
    (hp : serreFibrations p) {b₀ b₁ : B} (h : Joined b₀ b₁)
    [FiniteCWType (p.fiber b₀)] [FiniteCWType (p.fiber b₁)] :
    eulerChar (p.fiber b₀) = eulerChar (p.fiber b₁) := by
  rw [eulerChar_eq_finsum_finrank_singularHomology (p.fiber b₀) (ULift.{u} ℚ),
    eulerChar_eq_finsum_finrank_singularHomology (p.fiber b₁) (ULift.{u} ℚ)]
  exact finsum_congr fun i ↦ by
    rw [(asIso (fiberHomologyTransport hp (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i
      h.somePath)).toLinearEquiv.finrank_eq]

end PathTransport

section PageTwo

/-- The position `(1 - q - 2k, k - 1)` on the first page (numbered `2`) of `serreSpectralSequence`
corresponding to classical base degree `k` and fibre degree `q`. -/
private def serreFirstPagePos (k q : ℕ) : ℤ × ℤ :=
  (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1)

private lemma serreFirstPagePos_snd (k q : ℕ) : (serreFirstPagePos k q).2 = (k : ℤ) - 1 := rfl

private lemma serreFirstPagePos_add (k q : ℕ) :
    (serreFirstPagePos k q).1 + (serreFirstPagePos k q).2 = -((q + k : ℕ) : ℤ) := by
  dsimp [serreFirstPagePos]
  lia

private lemma serreFirstPagePos_injective :
    Function.Injective (fun kq : ℕ × ℕ ↦ serreFirstPagePos kq.1 kq.2) := by
  rintro ⟨k, q⟩ ⟨k', q'⟩ h
  simp only [serreFirstPagePos, Prod.mk.injEq] at h
  ext <;> lia

/-- The position `(-n - b, b)` on a page of `serreSpectralSequence` corresponding to total degree
`-n` and filtration level `b`. -/
private def serrePagePos (n : ℕ) (b : ℤ) : ℤ × ℤ :=
  (-(n : ℤ) - b, b)

private lemma serrePagePos_snd (n : ℕ) (b : ℤ) : (serrePagePos n b).2 = b := rfl

private lemma serrePagePos_add (n : ℕ) (b : ℤ) :
    (serrePagePos n b).1 + (serrePagePos n b).2 = -(n : ℤ) :=
  sub_add_cancel (-(n : ℤ)) b

private lemma serrePagePos_injective :
    Function.Injective (fun nb : ℕ × ℤ ↦ serrePagePos nb.1 nb.2) := by
  rintro ⟨n, b⟩ ⟨n', b'⟩ h
  simp only [serrePagePos, Prod.mk.injEq] at h
  ext <;> lia

private lemma serrePagePos_eq_serreFirstPagePos_iff {n k q : ℕ} {b : ℤ} :
    serrePagePos n b = serreFirstPagePos k q ↔ n = q + k ∧ b = (k : ℤ) - 1 := by
  simp only [serrePagePos, serreFirstPagePos, Prod.mk.injEq]
  lia

variable {E B B' : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
  [T2Space B'] (C : Set B') [CWComplex C] (g : B' ⟶ B) (R : Type u) [Ring R]
include hp

/-- Every position `pq` on page `2` of the pullback Serre spectral sequence either vanishes (when
`pq.2 < -1` or `0 ≤ pq.1 + 2 * pq.2`) or has the form `serreFirstPagePos k q`. -/
private lemma isZero_or_eq_serreFirstPagePos (pq : ℤ × ℤ) :
    IsZero (((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X pq) ∨
      ∃ k q : ℕ, pq = serreFirstPagePos k q := by
  by_cases h1 : pq.2 < -1
  · exact Or.inl (isZero_serreSpectralSequence_page_two_X_of_snd_le_neg_two R C pq (by lia))
  · by_cases h2 : 0 ≤ pq.1 + 2 * pq.2
    · exact Or.inl (isZero_serreSpectralSequence_page_two_X
        (mem_serreFibrations_pullbackFst hp g) R C pq h2)
    · refine Or.inr ⟨(pq.2 + 1).toNat, (-1 - pq.1 - 2 * pq.2).toNat, ?_⟩
      ext <;> dsimp [serreFirstPagePos] <;> lia

/-- The object at position `serreFirstPagePos k q` on page `2` of the pullback Serre spectral
sequence is isomorphic to the coproduct of the degree-`q` singular homologies of the fibres over
the `k`-cell centres of `C`. -/
private def serreFirstPageXIsoSigma (k q : ℕ) :
    ((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X
        (serreFirstPagePos k q) ≅
      ∐ (fun j : cell C k ↦
        ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber (g (map k j 0)))) :=
  serreSpectralSequencePullbackFirstPageXIsoSigma hp R C g k q (serreFirstPagePos k q)
    (serreFirstPagePos_snd k q) (serreFirstPagePos_add k q)

/-- Position `serreFirstPagePos k q` on page `2` of the pullback Serre spectral sequence vanishes
whenever the degree-`q` singular homology of every fibre over a `k`-cell centre vanishes. -/
private lemma isZero_serreFirstPagePos {k q : ℕ}
    (hzero : ∀ j : cell C k,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map k j 0))))) :
    IsZero (((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X
      (serreFirstPagePos k q)) :=
  ((colimit.isColimit _).isZero_pt (Functor.isZero _ fun ⟨j⟩ ↦ hzero j)).of_iso
    (serreFirstPageXIsoSigma hp C g R k q)

/-- Over a CW complex `C` with finitely many cells in dimension `k` when
`pq = serreFirstPagePos k q`, the object at position `pq` on page `2` of the pullback Serre
spectral sequence is finitely generated whenever the fibres over the cell centres of `C` in
dimension `k` have finitely generated singular homology in degree `q`. -/
private lemma finite_serreSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h : ∀ (k q : ℕ), pq = serreFirstPagePos k q → _root_.Finite (cell C k) ∧
      ∀ j : cell C k, Module.Finite R
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber (g (map k j 0))))) :
    Module.Finite R
      (((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X pq) := by
  classical
  rcases isZero_or_eq_serreFirstPagePos hp C g R pq with hz | ⟨k, q, hpq⟩
  · have := ModuleCat.subsingleton_of_isZero hz
    infer_instance
  · subst hpq
    obtain ⟨hcell, hfin⟩ := h k q rfl
    exact Module.Finite.equiv
      ((serreFirstPageXIsoSigma hp C g R k q ≪≫
        ModuleCat.coprodIsoDirectSum _).toLinearEquiv).symm

/-- Over a CW complex `C` with finitely many cells in dimension `k` when
`pq = serreFirstPagePos k q` and a ring `R` satisfying `[HasRankNullity.{u} R]`, the object at
position `pq` on page `2` of the pullback Serre spectral sequence has finite rank whenever the
fibres over the cell centres of `C` in dimension `k` have singular homology of finite rank in
degree `q`. -/
private lemma rank_serreSpectralSequence_page_two_X_lt_aleph0 [HasRankNullity.{u} R] (pq : ℤ × ℤ)
    (h : ∀ (k q : ℕ), pq = serreFirstPagePos k q → _root_.Finite (cell C k) ∧
      ∀ j : cell C k, Module.rank R
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber (g (map k j 0)))) < Cardinal.aleph0) :
    Module.rank R
      (((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X pq) <
      Cardinal.aleph0 := by
  classical
  rcases isZero_or_eq_serreFirstPagePos hp C g R pq with hz | ⟨k, q, hpq⟩
  · have := ModuleCat.subsingleton_of_isZero hz
    rw [rank_subsingleton']
    exact Cardinal.aleph0_pos
  · subst hpq
    obtain ⟨hcell, hrank⟩ := h k q rfl
    let _ : Fintype (cell C k) := Fintype.ofFinite (cell C k)
    rw [(serreFirstPageXIsoSigma hp C g R k q).toLinearEquiv.rank_eq]
    exact ModuleCat.rank_sigma_lt_aleph0 _ hrank

/-- The finite rectangle of page-2 positions `serreFirstPagePos k q` with `k < K` and `q < Q`. -/
private def serreFirstPageRect (K Q : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range K ×ˢ Finset.range Q).image (fun kq : ℕ × ℕ ↦ serreFirstPagePos kq.1 kq.2)

/-- If `C` has no cells in dimensions `≥ K` and the fibres over the cell centres of `C` have
vanishing homology in degrees `≥ Q`, then page `2` of the pullback Serre spectral sequence vanishes
outside `serreFirstPageRect K Q`. -/
private lemma isZero_serreSpectralSequence_page_two_X_of_notMem {K Q : ℕ}
    (hK : ∀ k, K ≤ k → IsEmpty (cell C k))
    (hQ : ∀ k < K, ∀ (j : cell C k), ∀ q, Q ≤ q →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map k j 0)))))
    {pq : ℤ × ℤ} (hpq : pq ∉ serreFirstPageRect K Q) :
    IsZero (((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X pq) := by
  rcases isZero_or_eq_serreFirstPagePos hp C g R pq with hz | ⟨k, q, rfl⟩
  · exact hz
  · refine isZero_serreFirstPagePos hp C g R fun j ↦ ?_
    by_cases hk : k < K
    · refine hQ k hk j q ?_
      by_contra hq
      exact hpq (Finset.mem_image.2
        ⟨(k, q), Finset.mem_product.2 ⟨Finset.mem_range.2 hk, Finset.mem_range.2 (by lia)⟩, rfl⟩)
    · exact ((hK k (by lia)).false j).elim

/-- If `C` has no cells in dimensions `≥ K` and the fibres over the cell centres of `C` have
vanishing homology in degrees `≥ Q`, then page `2` of the pullback Serre spectral sequence has
finitely many nonzero objects. -/
private lemma finite_not_isZero_serreSpectralSequence_page_two_X {K Q : ℕ}
    (hK : ∀ k, K ≤ k → IsEmpty (cell C k))
    (hQ : ∀ k < K, ∀ (j : cell C k), ∀ q, Q ≤ q →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map k j 0))))) :
    {pq : ℤ × ℤ |
      ¬ IsZero (((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X
        pq)}.Finite :=
  (serreFirstPageRect K Q).finite_toSet.subset fun _ hpq ↦ by
    by_contra hnot
    exact hpq (isZero_serreSpectralSequence_page_two_X_of_notMem hp C g R hK hQ
      (Finset.mem_coe.not.1 hnot))

omit hp [T2Space B'] in
/-- Over a finite CW complex `C`, if the homology of every fibre over `B` vanishes in all large
degrees, there exist bounds `K` and `Q` such that `C` has no cells in dimensions `≥ K` and every
cell centre in dimension `< K` has vanishing fibre homology in degrees `≥ Q`. -/
private lemma exists_cell_and_fiber_bounds [RelCWComplex.Finite C]
    (hvanish : ∀ b : B, ∀ᶠ q in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber b))) :
    ∃ K Q : ℕ, (∀ k, K ≤ k → IsEmpty (cell C k)) ∧
      ∀ k < K, ∀ (j : cell C k), ∀ q, Q ≤ q →
        IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber (g (map k j 0)))) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  have (i : Fin K) : _root_.Finite (cell C i.val) := FiniteType.finite_cell i.val
  have hsigma : ∀ᶠ q in Filter.atTop, ∀ x : Σ i : Fin K, cell C i.val,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map x.fst.val x.snd 0)))) :=
    Filter.eventually_all.2 fun x ↦ hvanish (g (map x.fst.val x.snd 0))
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.1 hsigma
  exact ⟨K, Q, hK, fun k hk j q hq ↦ hQ q hq ⟨⟨k, hk⟩, j⟩⟩

/-- Over a ring `R` satisfying `[HasRankNullity.{u} R]`, computing `(S.page 2).eulerChar` over a
finite CW complex `C`: when every fibre has singular homology of finite rank in every degree
(`hrank`), `C` has no cells in dimensions `≥ K` (`hK`), the fibres over cell centres in dimensions
`< K` have vanishing homology in degrees `≥ Q` (`hQ`), and every fibre has alternating homology
finrank sum `d` (`hd`), `(S.page 2).eulerChar` equals `cwEulerChar C * d`. -/
private lemma eulerChar_serreSpectralSequence_page_two [RelCWComplex.Finite C]
    [HasRankNullity.{u} R] {K Q : ℕ} {d : ℤ}
    (hrank : ∀ (b : B) (q : ℕ), Module.rank R
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b)) <
        Cardinal.aleph0)
    (hK : ∀ m, K ≤ m → IsEmpty (cell C m))
    (hQ : ∀ m < K, ∀ (j : cell C m), ∀ q, Q ≤ q →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map m j 0)))))
    (hd : ∀ b : B,
      (∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank R
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b))) = d) :
    ((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).eulerChar =
      cwEulerChar C * d := by
  classical
  let S := serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R
  rw [S.page 2 |>.eulerChar_eq_sum_finSet_of_finrankSupport_subset (serreFirstPageRect K Q)
    ((GradedObject.finrankSupport_subset_iff _ _).2 fun pq hpq ↦
      ModuleCat.finrank_eq_zero_of_isZero
        (isZero_serreSpectralSequence_page_two_X_of_notMem hp C g R hK hQ hpq)),
    serreFirstPageRect, Finset.sum_image serreFirstPagePos_injective.injOn, Finset.sum_product,
    cwEulerChar_eq_sum_range C hK, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmK : m < K := Finset.mem_range.1 hm
  have : _root_.Finite (cell C m) := FiniteType.finite_cell m
  let _ : Fintype (cell C m) := Fintype.ofFinite (cell C m)
  have hterm (q : ℕ) :
      ((ComplexShape.up' ((2 : ℤ), 1 - (2 : ℤ))).χ (serreFirstPagePos m q) : ℤ) *
          finrank R ((S.page 2).X (serreFirstPagePos m q)) =
        ∑ j : cell C m, (-1 : ℤ) ^ m * ((-1 : ℤ) ^ q * finrank R
          (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
            (p.fiber (g (map m j 0))))) := by
    rw [ComplexShape.eulerCharSignsUp'Cohomological_χ, serreFirstPagePos_add m q,
      Int.negOnePow_neg, Int.coe_negOnePow_natCast,
      (serreFirstPageXIsoSigma hp C g R m q).toLinearEquiv.finrank_eq,
      ModuleCat.finrank_sigma _ fun _ ↦ hrank _ q]
    push_cast
    simp [Finset.mul_sum, pow_add, mul_left_comm, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcell (j : cell C m) :
      ∑ q ∈ Finset.range Q, (-1 : ℤ) ^ m * ((-1 : ℤ) ^ q * finrank R
          (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
            (p.fiber (g (map m j 0))))) = (-1 : ℤ) ^ m * d := by
    rw [← Finset.mul_sum, ← ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range (hQ m hmK j), hd]
  simp_rw [hcell]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  ring

/-- For `n ≤ N` and `b ∈ Finset.Ico (-1 : ℤ) (N : ℤ)`, position `serrePagePos n b = (-n - b, b)`
on page `N + 3` of the pullback Serre spectral sequence is isomorphic to the `b`-th graded piece of
the abutment filtration in degree `-n`. -/
private def serreSpectralSequencePageXIsoCokernel
    (hC : range (_root_.TopCat.pullbackFst g p) ⊆ C) {N n : ℕ} (hn : n ≤ N) {b : ℤ}
    (hb : b ∈ Finset.Ico (-1 : ℤ) (N : ℤ)) :
    ((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page ((N : ℤ) + 3)
        (by lia)).X (serrePagePos n b) ≅
      cokernel ((serreSpectralObject C (_root_.TopCat.pullbackFst g p) R).abutmentFiltrationMap
        b (-n)) :=
  have hb' := Finset.mem_Ico.1 hb
  (serreSpectralSequencePageXIsoGraded (mem_serreFibrations_pullbackFst hp g) R hC ((N : ℤ) + 3)
    (by lia) (serrePagePos n b) (by dsimp [serrePagePos]; lia) (by dsimp [serrePagePos]; lia)).trans
    (eqToIso (congrArg₂
      (fun q m ↦ cokernel
        ((serreSpectralObject C (_root_.TopCat.pullbackFst g p) R).abutmentFiltrationMap q m))
      (serrePagePos_snd n b) (serrePagePos_add n b)))

end PageTwo

/-- **Degreewise vanishing of singular homology for a Serre fibration over a CW model.** Let
`p : E ⟶ B` be a Serre fibration, let `g : B' ⟶ B` be a weak homotopy equivalence from a space with
a CW complex `C ⊆ B'` covering the projection of the base change `B' ×_B E` (for instance
`C = univ`), and let `R` be any ring. If `H_q(p⁻¹(g(χⱼ(0))); R)` vanishes for every `k, q` with
`k + q = n` and every `k`-cell `j` of `C`, then `H_n(E; R)` vanishes. -/
theorem isZero_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence
    {E B B' : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
    [T2Space B'] (C : Set B') [CWComplex C] (g : B' ⟶ B) (hg : g.hom.IsWeakHomotopyEquivalence)
    (hC : range (_root_.TopCat.pullbackFst g p) ⊆ C)
    (R : Type u) [Ring R] (n : ℕ)
    (hzero : ∀ k q : ℕ, k + q = n → ∀ j : cell C k,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map k j 0))))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) := by
  let p' := _root_.TopCat.pullbackFst g p
  have hp' : serreFibrations p' := mem_serreFibrations_pullbackFst hp g
  let S := serreSpectralSequence C p' R
  let O := serreSpectralObject C p' R
  have : IsIso (O.abutmentFiltrationι (n : ℤ) (-n)) :=
    isIso_serreSpectralObject_abutmentFiltrationι hp' R C hC n le_rfl
  refine (O.isZero_abutment_of_isZero_cokernel (b := (n : ℤ))
    (isZero_serreSpectralObject_abutmentFiltration p' R C (by lia : (-1 : ℤ) < 0) (-n))
    fun b hb ↦ ?_).of_iso (serreSpectralObjectPullbackAbutmentIso hp R C hg n).symm
  have hzero2 : IsZero ((S.page 2).X (serrePagePos n b)) := by
    rcases isZero_or_eq_serreFirstPagePos hp C g R (serrePagePos n b) with hz | ⟨k, q, hpq⟩
    · exact hz
    · have hkq := serrePagePos_eq_serreFirstPagePos_iff.1 hpq
      rw [hpq]
      exact isZero_serreFirstPagePos hp C g R (hzero k q (by lia))
  exact (S.isZero_page_X_of_le (le_rfl : (2 : ℤ) ≤ 2) hzero2 ((n : ℤ) + 3) (by lia)).of_iso
    (serreSpectralSequencePageXIsoCokernel hp C g R hC le_rfl hb).symm

/-- **Vanishing of singular homology in large degrees for a Serre fibration over a CW model.** If
`C` has no cells in dimensions `≥ K` and the fibres of `p` over the images under `g` of the cell
centres of `C` in dimensions `< K` have vanishing singular homology in degrees `≥ Q`, then
`H_n(E; R)` vanishes for all `n ≥ K + Q`. -/
theorem isZero_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence_of_le
    {E B B' : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
    [T2Space B'] (C : Set B') [CWComplex C] (g : B' ⟶ B) (hg : g.hom.IsWeakHomotopyEquivalence)
    (hC : range (_root_.TopCat.pullbackFst g p) ⊆ C)
    (R : Type u) [Ring R] {K Q : ℕ}
    (hK : ∀ m, K ≤ m → IsEmpty (cell C m))
    (hQ : ∀ m < K, ∀ (j : cell C m), ∀ q, Q ≤ q →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map m j 0)))))
    {n : ℕ} (hn : K + Q ≤ n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  isZero_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence
    hp C g hg hC R n fun k q hkq j ↦
      if hk : k < K then hQ k hk j q (by lia) else ((hK k (by lia)).false j).elim

/-- **Finite generation of singular homology for a Serre fibration over a CW model.** Let
`p : E ⟶ B` be a Serre fibration, let `g : B' ⟶ B` be a weak homotopy equivalence from a space
with a CW complex `C ⊆ B'` covering the projection of the base change `B' ×_B E` (for instance
`C = univ`), and let `R` be a Noetherian ring. If `C` has finitely many `k`-cells for every
`k ≤ n` and `H_q(p⁻¹(g(χⱼ(0))); R)` is finitely generated for every `k, q` with `k + q = n` and
every `k`-cell `j` of `C`, then `H_n(E; R)` is finitely generated. -/
theorem finite_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence
    {E B B' : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
    [T2Space B'] (C : Set B') [CWComplex C] (g : B' ⟶ B) (hg : g.hom.IsWeakHomotopyEquivalence)
    (hC : range (_root_.TopCat.pullbackFst g p) ⊆ C)
    (R : Type u) [Ring R] [IsNoetherianRing R] (n : ℕ)
    (hcell : ∀ k ≤ n, _root_.Finite (cell C k))
    (hfin : ∀ k q : ℕ, k + q = n → ∀ j : cell C k, Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map k j 0))))) :
    Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) := by
  let p' := _root_.TopCat.pullbackFst g p
  let S := serreSpectralSequence C p' R
  let O := serreSpectralObject C p' R
  have : IsIso (O.abutmentFiltrationι (n : ℤ) (-n)) :=
    isIso_serreSpectralObject_abutmentFiltrationι
      (mem_serreFibrations_pullbackFst hp g) R C hC n le_rfl
  have hcok (b : ℤ) (hb : b ∈ Finset.Ico (-1 : ℤ) (n : ℤ)) :
      Module.Finite R ↑(cokernel (O.abutmentFiltrationMap b (-n))) := by
    have : Module.Finite R ((S.page 2).X (serrePagePos n b)) :=
      finite_serreSpectralSequence_page_two_X hp C g R _ fun k q hpq ↦ by
        rw [serrePagePos_eq_serreFirstPagePos_iff] at hpq
        exact ⟨hcell k (by lia), fun j ↦ hfin k q (by lia) j⟩
    have : Module.Finite R ((S.page ((n : ℤ) + 3) (by lia)).X (serrePagePos n b)) :=
      S.finite_page_X_of_le (le_rfl : (2 : ℤ) ≤ 2) ‹_› ((n : ℤ) + 3) (by lia)
    exact Module.Finite.equiv
      (serreSpectralSequencePageXIsoCokernel hp C g R hC le_rfl hb).toLinearEquiv
  have := O.finite_abutment_of_finite_cokernel
    (isZero_serreSpectralObject_abutmentFiltration p' R C (by lia : (-1 : ℤ) < 0) (-n)) hcok
  exact Module.Finite.equiv
    (serreSpectralObjectPullbackAbutmentIso hp R C hg n).toLinearEquiv

/-- Over a ring `R` satisfying `[HasRankNullity.{u} R]` and an exhaustive CW complex `C` of finite
type (`[FiniteType C]`), when every fibre of `p` has singular homology of finite rank in every
degree (`hrank`), `C` has no cells in dimensions `≥ K` (`hK`), the fibres over cell centres in
dimensions `< K` have vanishing homology in degrees `≥ Q` (`hQ`), `g : B' ⟶ B` is a weak homotopy
equivalence (`hg`), and `range (pullbackFst g p) ⊆ C` (`hC`), `(S.page (K + Q + 3)).eulerChar`
equals the alternating `finsum` of the homology finranks of `E`. -/
private lemma eulerChar_serreSpectralSequence_page_top
    {E B B' : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
    [T2Space B'] (C : Set B') [CWComplex C] (g : B' ⟶ B) (R : Type u) [Ring R] [FiniteType C]
    [HasRankNullity.{u} R] {K Q : ℕ} (hg : g.hom.IsWeakHomotopyEquivalence)
    (hC : range (_root_.TopCat.pullbackFst g p) ⊆ C)
    (hrank : ∀ (b : B) (q : ℕ), Module.rank R
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b)) <
        Cardinal.aleph0)
    (hK : ∀ m, K ≤ m → IsEmpty (cell C m))
    (hQ : ∀ m < K, ∀ (j : cell C m), ∀ q, Q ≤ q →
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber (g (map m j 0))))) :
    ((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page
        (((K + Q : ℕ) : ℤ) + 3) (by lia)).eulerChar =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank R
        (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) := by
  classical
  let N := K + Q
  let r : ℤ := (N : ℤ) + 3
  have hr : (2 : ℤ) ≤ r := by lia
  let p' := _root_.TopCat.pullbackFst g p
  let S := serreSpectralSequence C p' R
  let O := serreSpectralObject C p' R
  let s_rect := (Finset.range N ×ˢ Finset.Ico (-1 : ℤ) (N : ℤ)).image
    (fun nb : ℕ × ℤ ↦ serrePagePos nb.1 nb.2)
  have hzero_out (pq : ℤ × ℤ) (hpq : pq ∉ s_rect) : IsZero ((S.page r hr).X pq) := by
    refine S.isZero_page_X_of_le (le_rfl : (2 : ℤ) ≤ 2)
      (isZero_serreSpectralSequence_page_two_X_of_notMem hp C g R hK hQ fun hmem ↦ hpq ?_) r hr
    rcases Finset.mem_image.1 hmem with ⟨⟨m, q⟩, hmq, rfl⟩
    rcases Finset.mem_product.1 hmq with ⟨hm, hq⟩
    have hm' := Finset.mem_range.1 hm; have hq' := Finset.mem_range.1 hq
    exact Finset.mem_image.2 ⟨(q + m, (m : ℤ) - 1),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (by lia), Finset.mem_Ico.2 ⟨by lia, by lia⟩⟩,
      serrePagePos_eq_serreFirstPagePos_iff.2 ⟨rfl, rfl⟩⟩
  have hrank2 (pq : ℤ × ℤ) : Module.rank R ((S.page 2).X pq) < Cardinal.aleph0 :=
    rank_serreSpectralSequence_page_two_X_lt_aleph0 hp C g R pq fun k q _ ↦
      ⟨FiniteType.finite_cell k, fun _ ↦ hrank _ q⟩
  have hrankr (pq : ℤ × ℤ) : Module.rank R ((S.page r hr).X pq) < Cardinal.aleph0 :=
    S.rank_page_X_lt_aleph0_of_le (le_rfl : (2 : ℤ) ≤ 2) (hrank2 pq) r hr
  rw [(S.page r hr).eulerChar_eq_sum_finSet_of_finrankSupport_subset s_rect
      ((GradedObject.finrankSupport_subset_iff _ _).2 fun pq hpq ↦
        ModuleCat.finrank_eq_zero_of_isZero (hzero_out pq hpq)),
    Finset.sum_image serrePagePos_injective.injOn, Finset.sum_product,
    ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range fun n hn ↦
      isZero_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence_of_le
        hp C g hg hC R hK hQ hn]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnN : n < N := Finset.mem_range.1 hn
  have : IsIso (O.abutmentFiltrationι (N : ℤ) (-n)) :=
    isIso_serreSpectralObject_abutmentFiltrationι
      (mem_serreFibrations_pullbackFst hp g) R C hC n (by lia)
  have hcok_iso (b : ℤ) (hb : b ∈ Finset.Ico (-1 : ℤ) (N : ℤ)) :=
    serreSpectralSequencePageXIsoCokernel hp C g R hC hnN.le hb
  rw [← (serreSpectralObjectPullbackAbutmentIso hp R C hg n).toLinearEquiv.finrank_eq,
    O.finrank_abutment_eq_sum_Ico
      (isZero_serreSpectralObject_abutmentFiltration p' R C (by lia : (-1 : ℤ) < 0) (-n))
      fun b hb ↦ by
        rw [← (hcok_iso b hb).toLinearEquiv.rank_eq]
        exact hrankr (serrePagePos n b)]
  simp only [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [ComplexShape.eulerCharSignsUp'Cohomological_χ, serrePagePos_add n b,
    Int.negOnePow_neg, Int.coe_negOnePow_natCast,
    (hcok_iso b hb).toLinearEquiv.finrank_eq]

section Main

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) [FiniteCWType B]
include hp

/-- **Vanishing of singular homology in large degrees for a Serre fibration.** Let `p : E ⟶ B` be
a Serre fibration over a space `B` of finite CW type. Over any ring `R`, if the singular homology of
every fibre `p.fiber b` vanishes in all large degrees, then `H_n(E; R)` vanishes in all large
degrees. -/
theorem eventually_isZero_singularHomology_of_mem_serreFibrations_of_forall_eventually_isZero
    (R : Type u) [Ring R]
    (hvanish : ∀ b : B, ∀ᶠ q in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber b))) :
    ∀ᶠ n in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) := by
  obtain ⟨Z, _, _, _, _, ⟨e⟩⟩ := FiniteCWType.exists_homotopyEquiv_univ B
  let g : _root_.TopCat.of Z ⟶ B := _root_.TopCat.ofHom e.symm.toFun
  obtain ⟨K, Q, hK, hQ⟩ := exists_cell_and_fiber_bounds (univ : Set Z) g R hvanish
  exact Filter.eventually_atTop.2 ⟨K + Q, fun n hn ↦
    isZero_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence_of_le
      hp univ g e.symm.isWeakHomotopyEquivalence (subset_univ _) R hK hQ hn⟩

/-- **Finite generation of singular homology for a Serre fibration.** Let `p : E ⟶ B` be a Serre
fibration over a space `B` of finite CW type, and let `R` be a Noetherian ring. If `H_q(p⁻¹(b); R)`
is finitely generated for every `b : B` and every `q ≤ n` (with no boundedness assumption on fibre
homology), then `H_n(E; R)` is finitely generated. -/
theorem finite_singularHomology_of_mem_serreFibrations_of_forall_finite
    (R : Type u) [Ring R] [IsNoetherianRing R] (n : ℕ)
    (hfin : ∀ b : B, ∀ q ≤ n, Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b))) :
    Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) := by
  obtain ⟨Z, _, _, _, _, ⟨e⟩⟩ := FiniteCWType.exists_homotopyEquiv_univ B
  exact finite_singularHomology_of_mem_serreFibrations_of_isWeakHomotopyEquivalence hp univ
    (_root_.TopCat.ofHom e.symm.toFun) e.symm.isWeakHomotopyEquivalence (subset_univ _) R n
    (fun k _ ↦ FiniteType.finite_cell k) fun _ q hq _ ↦ hfin _ q (by lia)

/-- **Euler characteristic of a Serre fibration with finite-rank fibre homology.** Let
`p : E ⟶ B` be a Serre fibration over a space `B` of finite CW type, and let `R` be a ring
satisfying rank--nullity (such as a division ring or a commutative domain). If every fibre
`p.fiber b` has singular homology of finite rank (`Module.rank R _ < Cardinal.aleph0`) in each
degree, vanishing singular homology in large degrees, and alternating homology finrank sum `d`, then
`∑ᶠ n, (-1)ⁿ finrank R H_n(E; R) = χ(B) · d`. -/
theorem finsum_finrank_singularHomology_of_mem_serreFibrations_of_forall_rank_lt_aleph0
    (R : Type u) [Ring R] [HasRankNullity.{u} R] {d : ℤ}
    (hrank : ∀ (b : B) (q : ℕ), Module.rank R
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b)) <
        Cardinal.aleph0)
    (hvanish : ∀ b : B, ∀ᶠ q in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber b)))
    (hd : ∀ b : B,
      (∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank R
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b))) = d) :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) =
      eulerChar B * d := by
  obtain ⟨Z, _, _, _, _, ⟨e⟩⟩ := FiniteCWType.exists_homotopyEquiv_univ B
  let g : _root_.TopCat.of Z ⟶ B := _root_.TopCat.ofHom e.symm.toFun
  obtain ⟨K, Q, hK, hQ⟩ := exists_cell_and_fiber_bounds (univ : Set Z) g R hvanish
  let S := serreSpectralSequence (univ : Set Z) (_root_.TopCat.pullbackFst g p) R
  have hrank2 (pq : ℤ × ℤ) : Module.rank R ((S.page 2).X pq) < Cardinal.aleph0 :=
    rank_serreSpectralSequence_page_two_X_lt_aleph0 hp univ g R pq fun k q _ ↦
      ⟨FiniteType.finite_cell k, fun _ ↦ hrank _ q⟩
  have hsupp : {pq : ℤ × ℤ | ¬ IsZero ((S.page 2).X pq)}.Finite :=
    finite_not_isZero_serreSpectralSequence_page_two_X hp univ g R hK hQ
  have hB : eulerChar B = cwEulerChar (univ : Set Z) :=
    eulerChar_eq_cwEulerChar (e.trans (Homeomorph.Set.univ Z).symm.toHomotopyEquiv)
  rw [← eulerChar_serreSpectralSequence_page_top hp univ g R e.symm.isWeakHomotopyEquivalence
      (subset_univ _) hrank hK hQ,
    ← S.eulerChar_page_eq_eulerChar_page_of_le_of_rank_lt_aleph0 (le_rfl : (2 : ℤ) ≤ 2) hrank2
      hsupp (((K + Q : ℕ) : ℤ) + 3) (by lia),
    eulerChar_serreSpectralSequence_page_two hp univ g R hrank hK hQ hd, hB]

/-! ### Specializations to isomorphic fibres, path-connected bases, and fibres of finite CW type -/

/-- Over a base `B` of finite CW type, if the singular homology of every fibre `p.fiber b` of a
Serre fibration `p : E ⟶ B` is eventually isomorphic to a fixed graded module `M` that vanishes in
all large degrees over a ring `R`, then `H_n(E; R)` vanishes in all large degrees. -/
theorem eventually_isZero_singularHomology_of_mem_serreFibrations_of_iso
    (R : Type u) [Ring R] {M : ℕ → ModuleCat.{u} R}
    (e : ∀ b : B, ∀ᶠ q in Filter.atTop, Nonempty
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b) ≅
        M q))
    (hvanish : ∀ᶠ q in Filter.atTop, IsZero (M q)) :
    ∀ᶠ n in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  eventually_isZero_singularHomology_of_mem_serreFibrations_of_forall_eventually_isZero hp R
    fun b ↦ ((e b).and hvanish).mono fun _ ⟨⟨iso⟩, hq⟩ ↦ hq.of_iso iso

/-- Over a base `B` of finite CW type and a Noetherian ring `R`, if the singular homology of every
fibre `p.fiber b` of a Serre fibration `p : E ⟶ B` in degrees `q ≤ n` is isomorphic to a finitely
generated module `M q`, then `H_n(E; R)` is finitely generated. -/
theorem finite_singularHomology_of_mem_serreFibrations_of_iso
    (R : Type u) [Ring R] [IsNoetherianRing R] (n : ℕ) {M : ℕ → ModuleCat.{u} R}
    (e : ∀ (b : B), ∀ q ≤ n,
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b) ≅ M q)
    (hfin : ∀ q ≤ n, Module.Finite R (M q)) :
    Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  finite_singularHomology_of_mem_serreFibrations_of_forall_finite hp R n fun b q hq ↦
    have := hfin q hq
    Module.Finite.equiv (e b q hq).symm.toLinearEquiv

/-- Over a base `B` of finite CW type and a ring `R` satisfying rank--nullity, if the singular
homology of every fibre `p.fiber b` of a Serre fibration `p : E ⟶ B` is isomorphic to a fixed
graded module `M` of finite rank (`Module.rank R (M q) < Cardinal.aleph0`) in every degree that
vanishes in all large degrees, then
`∑ᶠ n, (-1)ⁿ finrank R H_n(E; R) = χ(B) · ∑ᶠ q, (-1)ᵠ finrank R (M q)`. -/
theorem finsum_finrank_singularHomology_of_mem_serreFibrations_of_iso
    (R : Type u) [Ring R] [HasRankNullity.{u} R] {M : ℕ → ModuleCat.{u} R}
    (e : ∀ (b : B) (q : ℕ),
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b) ≅ M q)
    (hrank : ∀ q : ℕ, Module.rank R (M q) < Cardinal.aleph0)
    (hvanish : ∀ᶠ q in Filter.atTop, IsZero (M q)) :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) =
      eulerChar B * ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank R (M q) :=
  finsum_finrank_singularHomology_of_mem_serreFibrations_of_forall_rank_lt_aleph0 hp R
    (fun b q ↦ by rw [(e b q).toLinearEquiv.rank_eq]; exact hrank q)
    (fun b ↦ hvanish.mono fun q hq ↦ hq.of_iso (e b q))
    (fun b ↦ finsum_congr fun q ↦ by rw [(e b q).toLinearEquiv.finrank_eq])

/-- Over a path-connected base `B` of finite CW type, if a single fibre `p.fiber b` of a Serre
fibration `p : E ⟶ B` has singular homology vanishing in all large degrees over a ring `R`, then
`H_n(E; R)` vanishes in all large degrees. -/
theorem
eventually_isZero_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_eventually_isZero
    [PathConnectedSpace B] (b : B) (R : Type u) [Ring R]
    (hvanish : ∀ᶠ q in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber b))) :
    ∀ᶠ n in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  eventually_isZero_singularHomology_of_mem_serreFibrations_of_iso hp R
    (fun b' ↦ Filter.Eventually.of_forall fun q ↦
      ⟨(asIso (fiberHomologyTransport hp (ModuleCat.of R R) q
        (PathConnectedSpace.somePath b b'))).symm⟩)
    hvanish

/-- Over a path-connected base `B` of finite CW type and a Noetherian ring `R`, if a single fibre
`p.fiber b` of a Serre fibration `p : E ⟶ B` has finitely generated singular homology in all
degrees `q ≤ n`, then `H_n(E; R)` is finitely generated. -/
theorem finite_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finite
    [PathConnectedSpace B] (b : B) (R : Type u) [Ring R] [IsNoetherianRing R] (n : ℕ)
    (hfin : ∀ q ≤ n, Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b))) :
    Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  finite_singularHomology_of_mem_serreFibrations_of_iso hp R n
    (fun b' q _ ↦
      (asIso (fiberHomologyTransport hp (ModuleCat.of R R) q
        (PathConnectedSpace.somePath b b'))).symm)
    hfin

/-- **Multiplicativity of the Euler characteristic in a Serre fibration with finite-rank fibre
homology** (Serre (1951), Chapter II, Section 4, Proposition 3): for a Serre fibration `p : E ⟶ B`
over a path-connected space `B` of finite CW type, if a single fibre `p.fiber b` has singular
homology of finite rank (`Module.rank R _ < Cardinal.aleph0`) in every degree and vanishing
homology in all large degrees over a ring `R` satisfying rank--nullity, then the homological Euler
characteristic of `E` is `χ(B)` times that of `p.fiber b`. -/
theorem
finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_rank_lt_aleph0
    [PathConnectedSpace B] (b : B) (R : Type u) [Ring R] [HasRankNullity.{u} R]
    (hrank : ∀ q : ℕ, Module.rank R
      (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b)) <
        Cardinal.aleph0)
    (hvanish : ∀ᶠ q in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (p.fiber b))) :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) =
      eulerChar B * ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * finrank R
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj (p.fiber b)) :=
  finsum_finrank_singularHomology_of_mem_serreFibrations_of_iso hp R
    (fun b' q ↦
      (asIso (fiberHomologyTransport hp (ModuleCat.of R R) q
        (PathConnectedSpace.somePath b b'))).symm)
    hrank hvanish

/-- Over a path-connected base `B` of finite CW type, if a single fibre `p.fiber b` of a Serre
fibration `p : E ⟶ B` has finite CW type, then `H_n(E; R)` vanishes in all large degrees over any
ring `R`. -/
theorem
eventually_isZero_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finiteCWType
    [PathConnectedSpace B] (b : B) [FiniteCWType (p.fiber b)] (R : Type u) [Ring R] :
    ∀ᶠ n in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) := (
eventually_isZero_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_eventually_isZero
    hp b R (eventually_isZero_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of R R)))

/-- Over a path-connected base `B` of finite CW type, if a single fibre `p.fiber b` of a Serre
fibration `p : E ⟶ B` has finite CW type, then `H_n(E; R)` is finitely generated in every degree
over any Noetherian ring `R`. -/
theorem finite_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finiteCWType
    [PathConnectedSpace B] (b : B) [FiniteCWType (p.fiber b)]
    (R : Type u) [Ring R] [IsNoetherianRing R] (n : ℕ) :
    Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  finite_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finite hp b R n
    fun q _ ↦ finite_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of R R) q

/-- **Multiplicativity of the Euler characteristic in a Serre fibration** over a path-connected base
`B` of finite CW type: if a single fibre `p.fiber b` has finite CW type, then for any ring `R`
satisfying the strong rank condition and rank--nullity,
`∑ᶠ n, (-1)ⁿ finrank R H_n(E; R) = χ(B) · χ(p⁻¹(b))`. -/
theorem finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finiteCWType
    [PathConnectedSpace B] (b : B) [FiniteCWType (p.fiber b)]
    (R : Type u) [Ring R] [StrongRankCondition R] [HasRankNullity.{u} R] :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) =
      eulerChar B * eulerChar (p.fiber b) := by
  rw [finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_rank_lt_aleph0
      hp b R
      (fun q ↦ rank_singularHomology_of_finiteCWType_lt_aleph0 (p.fiber b) (ModuleCat.of R R) q)
      (eventually_isZero_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of R R)),
    ← eulerChar_eq_finsum_finrank_singularHomology (p.fiber b) R]

/-- **Multiplicativity of `eulerChar` in a Serre fibration** over a path-connected base `B` of
finite CW type when both `E` and `p.fiber b` have finite CW type: `χ(E) = χ(B) · χ(p⁻¹(b))`. -/
theorem eulerChar_eq_mul_of_mem_serreFibrations_of_pathConnectedSpace_of_finiteCWType
    [PathConnectedSpace B] (b : B) [FiniteCWType (p.fiber b)] [FiniteCWType E] :
    eulerChar E = eulerChar B * eulerChar (p.fiber b) := by
  rw [eulerChar_eq_finsum_finrank_singularHomology E (ULift.{u} ℚ),
    finsum_finrank_singularHomology_of_mem_serreFibrations_of_pathConnectedSpace_of_finiteCWType
      hp b (ULift.{u} ℚ)]

/-- For a Serre fibration `p : E ⟶ B` over a (possibly disconnected) space `B` of finite CW type
whose fibres all have finite CW type, `H_n(E; R)` vanishes in all large degrees over any ring
`R`. -/
theorem eventually_isZero_singularHomology_of_mem_serreFibrations
    [∀ b, FiniteCWType (p.fiber b)] (R : Type u) [Ring R] :
    ∀ᶠ n in Filter.atTop,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  eventually_isZero_singularHomology_of_mem_serreFibrations_of_forall_eventually_isZero hp R fun b ↦
    eventually_isZero_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of R R)

/-- For a Serre fibration `p : E ⟶ B` over a (possibly disconnected) space `B` of finite CW type
whose fibres all have finite CW type, `H_n(E; R)` is finitely generated in every degree over any
Noetherian ring `R`. -/
theorem finite_singularHomology_of_mem_serreFibrations
    [∀ b, FiniteCWType (p.fiber b)] (R : Type u) [Ring R] [IsNoetherianRing R] (n : ℕ) :
    Module.Finite R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) :=
  finite_singularHomology_of_mem_serreFibrations_of_forall_finite hp R n
    fun b q _ ↦ finite_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of R R) q

/-- **Multiplicativity of the Euler characteristic in a Serre fibration** over a (possibly
disconnected) base `B` of finite CW type: if every fibre `p.fiber b` has finite CW type and Euler
characteristic `d`, then `∑ᶠ n, (-1)ⁿ finrank R H_n(E; R) = χ(B) · d` over any ring `R`
satisfying the strong rank condition and rank--nullity. -/
theorem finsum_finrank_singularHomology_of_mem_serreFibrations
    [∀ b, FiniteCWType (p.fiber b)] {d : ℤ} (hd : ∀ b, eulerChar (p.fiber b) = d)
    (R : Type u) [Ring R] [StrongRankCondition R] [HasRankNullity.{u} R] :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank R
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) =
      eulerChar B * d :=
  finsum_finrank_singularHomology_of_mem_serreFibrations_of_forall_rank_lt_aleph0 hp R
    (fun b q ↦ rank_singularHomology_of_finiteCWType_lt_aleph0 (p.fiber b) (ModuleCat.of R R) q)
    (fun b ↦ eventually_isZero_singularHomology_of_finiteCWType (p.fiber b) (ModuleCat.of R R))
    (fun b ↦ (eulerChar_eq_finsum_finrank_singularHomology (p.fiber b) R).symm.trans (hd b))

/-- **Multiplicativity of `eulerChar` in a Serre fibration** over a (possibly disconnected) base
`B` of finite CW type when `E` and every fibre `p.fiber b` have finite CW type and every fibre has
Euler characteristic `d`: `χ(E) = χ(B) · d`. -/
theorem eulerChar_eq_mul_of_mem_serreFibrations
    [∀ b, FiniteCWType (p.fiber b)] [FiniteCWType E] {d : ℤ}
    (hd : ∀ b, eulerChar (p.fiber b) = d) :
    eulerChar E = eulerChar B * d := by
  rw [eulerChar_eq_finsum_finrank_singularHomology E (ULift.{u} ℚ),
    finsum_finrank_singularHomology_of_mem_serreFibrations hp hd (ULift.{u} ℚ)]

end Main

end TauCeti.TopCat
