/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Int.Interval
public import TauCeti.Geometry.Manifold.Morse.Bott.FirstDifferential

/-!
# The index filtration of the Bott complex

Suppose that every nonzero pushforward of Bott chain data strictly lowers the negative-normal rank,
`λ_C ≤ λ_D → P_CD = 0`: every nonconstant trajectory between distinct critical components lowers
the Morse index along the critical set. Then the Bott complex is filtered by the negative-normal
rank: the `q`th stage consists of the chains on the components with `λ_C ≤ q`. This is the
critical-value filtration of `TauCeti.BottChainData.filtration` for the value `v C = λ_C` and the
integer cut values `q ↦ q` (`TauCeti.BottChainData.indexSpectralSequence`).

Its bands contain the components of a single rank, so there are no trajectories inside a band. The
first page therefore has at `(p, q)`, with `p + q = -n`, the direct sum `⊕ H_(n - λ_C)(C)` of the
homology of the chains on the components `C` with `λ_C = q + 1`
(`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIso`). In the homological indexing of a
filtered complex this is `E¹_(λ, m) = ⊕_(λ_C = λ) H_m(C)`, in total degree `λ + m`. Two adjacent
bands differ in rank by one, so the correspondences between them preserve the chain degree
(`TauCeti.bottDegreeShift_eq_zero_of_eq_add_one`), and by
`TauCeti.BottChainData.spectralSequence_first_page_d_homologyπ` the first differential is induced
by these correspondences `F_CD` with `λ_C - λ_D = 1`
(`TauCeti.BottChainData.indexSpectralSequence_first_page_d_homologyπ`).

## Main definitions

* `TauCeti.BottChainData.indexSpectralSequence`: the spectral sequence of the index filtration.
* `TauCeti.BottChainData.indexSpectralSequenceFirstPageXIso`: its first page.
* `TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX`: its first page for Bott data with
  zero boundary, the chains of the bands.

## Main results

* `TauCeti.BottChainData.indexSpectralSequence_first_page_d_homologyπ`: the first differential
  sends the class of a cycle on the components of rank `q + 2` to the class of its correspondences
  to the components of rank `q + 1`.
* `TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX_hom_page_two_d`: for Bott data with
  zero boundary, the first differential sends a chain on the components of rank `q + 2` to the part
  of its Bott differential on the components of rank `q + 1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
-/

public section

open CategoryTheory Limits Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type*} {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [Fintype ι] (B : BottChainData R ι M)
  {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hrank : ∀ C D, B.rank C ≤ B.rank D → B.pushforward C D = 0)

include hrank in
/-- If every nonzero pushforward strictly lowers the negative-normal rank, it strictly lowers the
rank as a real value. -/
theorem pushforward_eq_zero_of_natCast_rank_le (C D : ι) (h : (B.rank C : ℝ) ≤ B.rank D) :
    B.pushforward C D = 0 :=
  hrank C D (by exact_mod_cast h)

/-- **The index spectral sequence of the Bott complex.** If every nonzero pushforward strictly
lowers the negative-normal rank, the spectral sequence of the filtration of the Bott complex by
the components of rank at most `q`, in the cohomological indexing of
`CochainComplex.spectralSequence`: chains of total degree `n` sit in degree `-n`. -/
noncomputable abbrev indexSpectralSequence :=
  B.spectralSequence (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
    hboundary hpushforward (a := fun q : ℤ ↦ (q : ℝ)) Int.cast_mono

/-- A component lies in the band `Ioc q (q + 1)` of the index filtration exactly when its
negative-normal rank is `q + 1`. -/
theorem natCast_rank_mem_indexBand_iff (C : ι) (q : ℤ) :
    (B.rank C : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ) ↔ (B.rank C : ℤ) = q + 1 :=
  natCast_mem_Ioc_intCast_iff _ _

/-- Two components in the same band `Ioc q (q + 1)` of the index filtration have the same
negative-normal rank. -/
theorem natCast_rank_eq_of_mem_indexBand (q : ℤ) (C D : ι)
    (hC : (B.rank C : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ))
    (hD : (B.rank D : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ)) :
    (B.rank C : ℝ) = B.rank D := by
  rw [natCast_rank_mem_indexBand_iff] at hC hD
  exact_mod_cast hC.trans hD.symm

/-- **The first page of the index spectral sequence.** The object at `(p, q)` on the first page
(numbered `2`, as in `CochainComplex.spectralSequence`), with `p + q = -n`, is the direct sum
`⊕ H_(n - λ_C)(C)` over the components `C` of negative-normal rank `λ_C = q + 1` of the homology
of the chains on `C` (`TauCeti.BottChainData.componentChains`), lifted to the universe of the Bott
complex. -/
noncomputable def indexSpectralSequenceFirstPageXIso [DecidableEq ι] (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) :
    ((B.indexSpectralSequence hboundary hpushforward hrank).page 2).X pq ≅
      ⨁ fun C : {C // (B.rank C : ℤ) = pq.2 + 1} ↦ (ModuleCat.uliftFunctor R).obj
        ((B.componentChains hboundary C.val).homology (n - B.rank C.val)) :=
  B.spectralSequenceFirstPageXIsoBiproduct _ _ hboundary hpushforward Int.cast_mono pq n hn
      (B.natCast_rank_eq_of_mem_indexBand pq.2) ≪≫
    biproduct.whiskerEquiv
      (g := fun C : {C // (B.rank C : ℤ) = pq.2 + 1} ↦ (ModuleCat.uliftFunctor R).obj
        ((B.componentChains hboundary C.val).homology (n - B.rank C.val)))
      (Equiv.subtypeEquivRight fun C ↦ B.natCast_rank_mem_indexBand_iff C pq.2)
      fun _ ↦ Iso.refl _

/-- The identification of the first page of the index spectral sequence is that of the
critical-value spectral sequence for a single value per band
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoBiproduct`), followed by the reindexing of
the components of rank `q + 1` as those with value in `Ioc q (q + 1)`. -/
theorem indexSpectralSequenceFirstPageXIso_def [DecidableEq ι] (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) :
    B.indexSpectralSequenceFirstPageXIso hboundary hpushforward hrank pq n hn =
      B.spectralSequenceFirstPageXIsoBiproduct _ _ hboundary hpushforward Int.cast_mono pq n hn
          (B.natCast_rank_eq_of_mem_indexBand pq.2) ≪≫
        biproduct.whiskerEquiv
          (g := fun C : {C // (B.rank C : ℤ) = pq.2 + 1} ↦ (ModuleCat.uliftFunctor R).obj
            ((B.componentChains hboundary C.val).homology (n - B.rank C.val)))
          (Equiv.subtypeEquivRight fun C ↦ B.natCast_rank_mem_indexBand_iff C pq.2)
          fun _ ↦ Iso.refl _ :=
  (rfl)

/-- **The first differential of the index spectral sequence.** The differential of the first page
from `(p, q + 1)` to `(p + 2, q)`, where `p + q + 1 = -(k + 1)`, sends the class of a cycle `x` on
the components of rank `q + 2`, in total degree `k + 1`, to the class of the part of its Bott
differential on the components of rank `q + 1`, that is of the chain `∑_C F_CD (x C)` over the
components `C` with `λ_C = q + 2` and `D` with `λ_D = q + 1`. The bands are those of the integer cut
values, `Ioc q (q + 1)` and `Ioc (q + 1) (q + 2)`, and the first page is identified with their
homology by `TauCeti.BottChainData.spectralSequenceFirstPageXIso`. This is
`TauCeti.BottChainData.spectralSequence_first_page_d_homologyπ` for the index filtration. -/
theorem indexSpectralSequence_first_page_d_homologyπ (p q k : ℤ) (hn : p + (q + 1) = -(k + 1))
    (z : (B.complexOn (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
      hboundary hpushforward (Ioc ((q + 1 : ℤ) : ℝ) ((q + 1 + 1 : ℤ) : ℝ))).cycles (k + 1))
    (z' : (B.complexOn (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
      hboundary hpushforward (Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ))).cycles k)
    (hz' : (((B.complexOn (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
        hboundary hpushforward (Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ))).iCycles k).hom z' :
        (B.restrict (fun C ↦ (B.rank C : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ))
          (B.pushforward_comp_pushforward_eq_zero_of_ordConnected (fun C ↦ (B.rank C : ℝ))
            (B.pushforward_eq_zero_of_natCast_rank_le hrank) _)).totalDegree
            (restrictGrading (fun C ↦ (B.rank C : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ)) S) k).val =
      restrictProj R (fun C ↦ (B.rank C : ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ)) (B.differential
        (((B.complexOn (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
          hboundary hpushforward (Ioc ((q + 1 : ℤ) : ℝ) ((q + 1 + 1 : ℤ) : ℝ))).iCycles
            (k + 1)).hom z :
            (B.restrict (fun C ↦ (B.rank C : ℝ) ∈ Ioc ((q + 1 : ℤ) : ℝ) ((q + 1 + 1 : ℤ) : ℝ))
              (B.pushforward_comp_pushforward_eq_zero_of_ordConnected (fun C ↦ (B.rank C : ℝ))
                (B.pushforward_eq_zero_of_natCast_rank_le hrank) _)).totalDegree
                (restrictGrading
                  (fun C ↦ (B.rank C : ℝ) ∈ Ioc ((q + 1 : ℤ) : ℝ) ((q + 1 + 1 : ℤ) : ℝ)) S)
                (k + 1)).val)) :
    (B.spectralSequenceFirstPageXIso (fun C ↦ (B.rank C : ℝ))
        (B.pushforward_eq_zero_of_natCast_rank_le hrank) hboundary hpushforward Int.cast_mono
        (p + 2, q) k (by dsimp; lia)).hom.hom
      ((((B.indexSpectralSequence hboundary hpushforward hrank).page 2).d (p, q + 1)
        (p + 2, q)).hom
        ((B.spectralSequenceFirstPageXIso (fun C ↦ (B.rank C : ℝ))
          (B.pushforward_eq_zero_of_natCast_rank_le hrank) hboundary hpushforward Int.cast_mono
          (p, q + 1) (k + 1) hn).inv.hom
          (((B.complexOn (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
            hboundary hpushforward (Ioc ((q + 1 : ℤ) : ℝ) ((q + 1 + 1 : ℤ) : ℝ))).homologyπ
              (k + 1)).hom z))) =
      ((B.complexOn (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
        hboundary hpushforward (Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ))).homologyπ k).hom z' :=
  B.spectralSequence_first_page_d_homologyπ _ _ hboundary hpushforward Int.cast_mono p q k hn z z'
    hz'

/-! ### Bott data with zero boundary -/

section ZeroBoundary

variable (hB : ∀ C, B.boundary C = 0)

include hB in
/-- **The first page of the index spectral sequence of Bott data with zero boundary.** The object
at `(p, q)` on the first page, with `p + q = -n`, is the module of chains of total degree `n` on the
components of negative-normal rank `q + 1`. This is
`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX` for the index filtration. -/
noncomputable def indexSpectralSequenceFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) :
    ((B.indexSpectralSequence hboundary hpushforward hrank).page 2).X pq ≅
      (B.complexOn (fun C ↦ (B.rank C : ℝ)) (B.pushforward_eq_zero_of_natCast_rank_le hrank)
        hboundary hpushforward (Ioc (pq.2 : ℝ) ((pq.2 + 1 : ℤ) : ℝ))).X n :=
  B.spectralSequenceFirstPageXIsoX _ _ hboundary hpushforward Int.cast_mono hB pq n hn
    (B.natCast_rank_eq_of_mem_indexBand pq.2)

/-- The identification of the first page of the index spectral sequence of Bott data with zero
boundary with the chains of the bands is that of the critical-value spectral sequence for a single
value per band (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`). -/
theorem indexSpectralSequenceFirstPageXIsoX_def (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n) :
    B.indexSpectralSequenceFirstPageXIsoX hboundary hpushforward hrank hB pq n hn =
      B.spectralSequenceFirstPageXIsoX _ _ hboundary hpushforward Int.cast_mono hB pq n hn
        (B.natCast_rank_eq_of_mem_indexBand pq.2) :=
  (rfl)

/-- **The first differential of the index spectral sequence of Bott data with zero boundary.**
Under the identifications of the first page with the chains of the bands
(`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX`), the differential from `pq` to
`pq' = pq + (2, -1)` sends the class of a chain on the components of rank `pq.2 + 1` to the part of
its Bott differential on the components of rank `pq'.2 + 1 = pq.2`. This is
`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_page_two_d` for the index filtration. -/
theorem indexSpectralSequenceFirstPageXIsoX_hom_page_two_d {pq pq' : ℤ × ℤ} {n n' : ℤ}
    (hp : pq'.1 = pq.1 + 2) (hq : pq.2 = pq'.2 + 1) (hn : pq.1 + pq.2 = -n)
    (hn' : pq'.1 + pq'.2 = -n')
    (x : ((B.indexSpectralSequence hboundary hpushforward hrank).page 2).X pq) :
    ((B.indexSpectralSequenceFirstPageXIsoX hboundary hpushforward hrank hB pq' n' hn').hom.hom
        (((B.indexSpectralSequence hboundary hpushforward hrank).page 2).d pq pq' x)).val =
      restrictProj R (fun C ↦ (B.rank C : ℝ) ∈ Ioc (pq'.2 : ℝ) ((pq'.2 + 1 : ℤ) : ℝ))
        (B.differential
          ((B.indexSpectralSequenceFirstPageXIsoX hboundary hpushforward hrank hB pq n hn).hom.hom
            x).val) :=
  B.spectralSequenceFirstPageXIsoX_hom_page_two_d _ _ hboundary hpushforward Int.cast_mono hB hp hq
    hn hn' (B.natCast_rank_eq_of_mem_indexBand pq.2) (B.natCast_rank_eq_of_mem_indexBand pq'.2) x

end ZeroBoundary

end BottChainData

end TauCeti
