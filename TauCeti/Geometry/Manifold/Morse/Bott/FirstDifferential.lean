/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Component
public import TauCeti.Algebra.Homology.Embedding.Restriction.Sequence
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.FirstPage
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

/-!
# The first differential of the critical-value spectral sequence of the Bott complex

Let `B` be Bott chain data whose pushforwards strictly lower a value `v` of the critical components
(`TauCeti.BottChainData.filtration`). For cut values `b₀ ≤ b₁ ≤ b₂`, the components with value in
`Ioc b₀ b₁` form a lower part of those with value in `Ioc b₀ b₂`, with complement the components
with value in `Ioc b₁ b₂`, which gives the short exact sequence of two adjacent bands
`C(Ioc b₀ b₁) → C(Ioc b₀ b₂) → C(Ioc b₁ b₂)` (`TauCeti.BottChainData.adjacentBandSequence`). Its
connecting map sends the class of a cycle `x` of the upper band to the class of the part of its Bott
differential on the lower band, the sum of the trajectory correspondences `F_CD (x C)` from the
components `C` of the upper band to the components `D` of the lower one
(`TauCeti.BottChainData.chainComplexOnShortComplex_δ_homologyπ`).

For monotone cut values `a`, let `G_i` be the stage of the components with value at most `a i`.
For `i ≤ j ≤ k` the quotients `G_j/G_i` and `G_k/G_j` are the Bott complexes of the bands
`Ioc (a i) (a j)` and `Ioc (a j) (a k)` (`TauCeti.BottChainData.filtrationCokernelIsoOfLE`), and the
connecting map of the short exact sequence `G_j/G_i → G_k/G_i → G_k/G_j` is the connecting map of
these two adjacent bands
(`TauCeti.BottChainData.cokernelCompSequence_δ_comp_homologyMap_filtrationCokernelIsoOfLE_hom`).

The first page of the critical-value spectral sequence has at `(p, q)` the homology of the band
`Ioc (a q) (a (q + 1))`
(`TauCeti.BottChainData.spectralSequenceFirstPageXIso`). This file shows that, under these
identifications, the differential of the first page from `(p, q + 1)` to `(p + 2, q)` is the
connecting map of the two adjacent bands `Ioc (a q) (a (q + 1))` and `Ioc (a (q + 1)) (a (q + 2))`
(`TauCeti.BottChainData.spectralSequence_first_page_d_eq_δ`). Hence it sends the class of a cycle
of the upper band to the class of the correspondences from that band to the lower one
(`TauCeti.BottChainData.spectralSequence_first_page_d_homologyπ`): the first differential counts
the trajectories between the components of adjacent bands. When the bands are the levels of the
negative-normal rank, so that adjacent bands differ in rank by one, these are the correspondences
`F_CD` with `λ_C - λ_D = 1`, which preserve the chain degree.

**A single component.** If a band contains a single component `C`, the direct sum of homologies of
components describing the first page there
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoBiproduct`) has the single summand `C`, so the
first page is the shifted homology `H_(n - λ_C)(C)` of the chains on `C`
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoComponent`).

**Zero boundary.** In the finite Bott models whose chains on a component are its homology, the
internal boundaries vanish. A band of a single value then has zero differential
(`TauCeti.BottChainData.complexOn_d_eq_zero`), so its homology is its module of chains
(`HomologicalComplex.XIsoHomologyOfDEqZero`), and so is the first page
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`). Under these identifications the first
differential sends a chain of the upper band to the part of its Bott differential on the lower band
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_page_two_d`).

## Main results

* `TauCeti.BottChainData.cokernelCompSequence_δ_comp_homologyMap_filtrationCokernelIsoOfLE_hom`:
  the connecting maps of three stages are those of two adjacent bands.
* `TauCeti.BottChainData.spectralSequence_first_page_d_eq_δ`: the first differential of the
  critical-value spectral sequence is the connecting map of adjacent bands.
* `TauCeti.BottChainData.spectralSequence_first_page_d_homologyπ`: the first differential sends the
  class of a cycle of a band to the class of its correspondences to the band below.
* `TauCeti.BottChainData.spectralSequence_page_two_d_eq_zero`: the first differential vanishes
  when the correspondences of every cycle of a band are boundaries in the band below.
* `TauCeti.BottChainData.spectralSequenceFirstPageXIsoComponent`: at a band of a single component,
  the first page is the shifted homology of the chains on that component.
* `TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`,
  `TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_page_two_d`: for zero boundary, the
  first page is the module of chains of the bands, and the first differential is the part of the
  Bott differential between adjacent bands.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the first differential of the spectral sequence of a filtered complex).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type*} {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)] [Fintype ι] (B : BottChainData R ι M)
  (v : ι → ℝ) (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
  {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))

variable {a : ℤ → ℝ} (ha : Monotone a)

/-! ### The connecting maps of three stages -/

/-- The stage `a i` restricts to zero on the bands above `a i`. -/
private theorem filtrationFunctor_map_comp_map_comp_stageIso_hom_comp_eq_zero {i j k : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (CochainComplex.filtrationFunctor _ (B.monotone_filtration v hv hboundary hpushforward ha)).map
        (eIntHomOfLE hij) ≫
      (CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hjk) ≫
      (B.stageIso v hv hboundary hpushforward ha k).hom ≫
        restrictionMap (B.bandSequence v hv hboundary hpushforward (ha (hij.trans hjk))).g
          ComplexShape.embeddingUpIntDownInt = 0 := by
  rw [B.filtrationFunctor_map_comp_stageIso_hom_assoc v hv hboundary hpushforward ha,
    B.filtrationFunctor_map_comp_stageIso_hom_assoc v hv hboundary hpushforward ha,
    ← restrictionMap_comp, ← restrictionMap_comp,
    B.sublevelInclusion_comp_bandSequence_g_eq_zero v hv hboundary hpushforward (ha hij) (ha hjk)]
  simp [← ComplexShape.Embedding.restrictionFunctor_map]

/-- The first square of the comparison of the sequence of quotients of three stages with the
sequence of two adjacent bands. -/
private theorem π_filtrationCokernelIsoOfLE_hom_comp_adjacentBandSequence_f {i j k : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    cokernel.π ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij)) ≫
      (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hij).hom ≫
        restrictionMap (B.adjacentBandSequence v hv hboundary hpushforward (ha hij) (ha hjk)).f
          ComplexShape.embeddingUpIntDownInt =
    (CochainComplex.filtrationFunctor _ (B.monotone_filtration v hv hboundary hpushforward ha)).map
        (eIntHomOfLE hjk) ≫
      (B.stageIso v hv hboundary hpushforward ha k).hom ≫
        restrictionMap (B.bandSequence v hv hboundary hpushforward (ha (hij.trans hjk))).g
          ComplexShape.embeddingUpIntDownInt := by
  simp only [π_filtrationCokernelIsoOfLE_hom_assoc, ← restrictionMap_comp,
    B.filtrationFunctor_map_comp_stageIso_hom_assoc v hv hboundary hpushforward ha]
  rw [B.bandSequence_g_comp_adjacentBandSequence_f v hv hboundary hpushforward (ha hij) (ha hjk)]

/-- The second square of the comparison of the sequence of quotients of three stages with the
sequence of two adjacent bands. -/
private theorem stageIso_hom_comp_adjacentBandSequence_g {i j k : ℤ} (hij : i ≤ j)
    (hjk : j ≤ k) :
    (B.stageIso v hv hboundary hpushforward ha k).hom ≫
        restrictionMap (B.bandSequence v hv hboundary hpushforward (ha (hij.trans hjk))).g
          ComplexShape.embeddingUpIntDownInt ≫
        restrictionMap (B.adjacentBandSequence v hv hboundary hpushforward (ha hij) (ha hjk)).g
          ComplexShape.embeddingUpIntDownInt =
    cokernel.π ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hjk)) ≫
      (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hjk).hom := by
  simp only [π_filtrationCokernelIsoOfLE_hom, ← restrictionMap_comp]
  rw [B.bandSequence_g_comp_adjacentBandSequence_g v hv hboundary hpushforward (ha hij) (ha hjk)]

/-- **The connecting maps of three stages are those of two adjacent bands.** For `i ≤ j ≤ k`,
under the identifications of the quotients of stages with band complexes
(`TauCeti.BottChainData.filtrationCokernelIsoOfLE`), the connecting map of the short exact
sequence `G_j/G_i → G_k/G_i → G_k/G_j` of quotients of stages is the connecting map of the
sequence of the two adjacent bands `Ioc (a i) (a j)` and `Ioc (a j) (a k)`
(`TauCeti.BottChainData.adjacentBandSequence`), regraded along `n ↦ -n`. -/
theorem cokernelCompSequence_δ_comp_homologyMap_filtrationCokernelIsoOfLE_hom {i j k : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) (m m' : ℤ) (hm : m + 1 = m') :
    (cokernelCompSequence_shortExact
        ((CochainComplex.filtrationFunctor _
          (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij))
        ((CochainComplex.filtrationFunctor _
          (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hjk))).δ
          m m' hm ≫
        homologyMap (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hij).hom m' =
      homologyMap (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hjk).hom m ≫
        ((B.adjacentBandSequence_shortExact v hv hboundary hpushforward (ha hij)
          (ha hjk)).restriction ComplexShape.embeddingUpIntDownInt).δ m m' hm :=
  HomologicalComplex.HomologySequence.δ_naturality
    (S₁ := cokernelCompSequence
      ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij))
      ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hjk)))
    (S₂ := (B.adjacentBandSequence v hv hboundary hpushforward (ha hij) (ha hjk)).map
      (ComplexShape.embeddingUpIntDownInt.restrictionFunctor (ModuleCat R)))
    { τ₁ := (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hij).hom
      τ₂ := cokernel.desc _ ((B.stageIso v hv hboundary hpushforward ha k).hom ≫
        restrictionMap (B.bandSequence v hv hboundary hpushforward (ha (hij.trans hjk))).g
          ComplexShape.embeddingUpIntDownInt)
        ((Category.assoc _ _ _).trans
          (B.filtrationFunctor_map_comp_map_comp_stageIso_hom_comp_eq_zero v hv hboundary
            hpushforward ha hij hjk))
      τ₃ := (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hjk).hom
      comm₁₂ := by
        apply coequalizer.hom_ext
        simp only [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, ShortComplex.map_f,
          ComplexShape.Embedding.restrictionFunctor_map]
        exact B.π_filtrationCokernelIsoOfLE_hom_comp_adjacentBandSequence_f v hv hboundary
          hpushforward ha hij hjk
      comm₂₃ := by
        apply coequalizer.hom_ext
        simp only [cokernel.π_desc_assoc, Category.assoc, Category.id_comp, ShortComplex.map_g,
          ComplexShape.Embedding.restrictionFunctor_map]
        exact B.stageIso_hom_comp_adjacentBandSequence_g v hv hboundary hpushforward ha hij hjk }
    (cokernelCompSequence_shortExact _ _)
    ((B.adjacentBandSequence_shortExact v hv hboundary hpushforward _ _).restriction _)
    m m' hm

/-! ### The first differential -/

/-- **The first differential of the critical-value spectral sequence is the connecting map of
adjacent bands.** Under the identifications of the first page with the homology of the bands
(`TauCeti.BottChainData.spectralSequenceFirstPageXIso`), the differential of the first page from
`(p, q + 1)` to `(p + 2, q)`, where `p + q + 1 = -(k + 1)`, is the connecting map
`H_(k+1)(C(Ioc (a (q + 1)) (a (q + 2)))) → H_k(C(Ioc (a q) (a (q + 1))))` of the sequence of the
two adjacent bands (`TauCeti.BottChainData.adjacentBandSequence`). -/
theorem spectralSequence_first_page_d_eq_δ (p q k : ℤ) (hn : p + (q + 1) = -(k + 1)) :
    (B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha (p, q + 1) (k + 1) hn).inv ≫
        ((B.spectralSequence v hv hboundary hpushforward ha).page 2).d (p, q + 1) (p + 2, q) ≫
        (B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha (p + 2, q) k
          (by dsimp; lia)).hom =
      (B.adjacentBandSequence_shortExact v hv hboundary hpushforward
        (ha.imp (Int.le_add_one le_rfl)) (ha.imp (Int.le_add_one le_rfl))).δ (k + 1) k
          (by simp) := by
  have hd := CochainComplex.spectralSequence_first_page_d_eq_of_eq
    (CochainComplex.filtrationFunctor _ (B.monotone_filtration v hv hboundary hpushforward ha))
    (p, q + 1) (p + 2, q) (by simp) q (q + 1) (q + 1 + 1) rfl rfl rfl (p + (q + 1)) (p + 2 + q) rfl
    (by lia)
  -- the comparison of the sequence of graded pieces with the regraded sequence of adjacent bands
  have hnat := B.cokernelCompSequence_δ_comp_homologyMap_filtrationCokernelIsoOfLE_hom v hv
    hboundary hpushforward ha (show q ≤ q + 1 by lia) (show q + 1 ≤ q + 1 + 1 by lia)
    (p + (q + 1)) (p + 2 + q) (by lia)
  rw [spectralSequenceFirstPageXIso_def, spectralSequenceFirstPageXIso_def]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, Functor.mapIso_inv, Functor.mapIso_hom]
  rw [hd]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, homologyFunctor_map]
  rw [reassoc_of% hnat, ← homologyMap_comp_assoc, Iso.inv_hom_id, homologyMap_id,
    Category.id_comp]
  exact (Iso.inv_comp_eq _).2 ((B.adjacentBandSequence_shortExact v hv hboundary hpushforward _ _
    ).restriction_δ_comp_restrictionHomologyIso_hom ComplexShape.embeddingUpIntDownInt ..)

/-- **The first differential of the critical-value spectral sequence on classes.** The
differential of the first page from `(p, q + 1)` to `(p + 2, q)`, where `p + q + 1 = -(k + 1)`,
sends the class of a cycle `x` of the band `Ioc (a (q + 1)) (a (q + 2))` in total degree `k + 1`
to the class of the part of its Bott differential on the band `Ioc (a q) (a (q + 1))` below, that is
of the chain `∑_C F_CD (x C)` on the components `D` of the lower band, summed over the components
`C` of the upper band. The cycle `z'` of the lower band is given with this chain as underlying
chain. -/
theorem spectralSequence_first_page_d_homologyπ (p q k : ℤ) (hn : p + (q + 1) = -(k + 1))
    (z : (B.complexOn v hv hboundary hpushforward (Ioc (a (q + 1)) (a (q + 1 + 1)))).cycles (k + 1))
    (z' : (B.complexOn v hv hboundary hpushforward (Ioc (a q) (a (q + 1)))).cycles k)
    (hz' : (((B.complexOn v hv hboundary hpushforward (Ioc (a q) (a (q + 1)))).iCycles k).hom z' :
        (B.restrict (fun C ↦ v C ∈ Ioc (a q) (a (q + 1)))
          (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
            (restrictGrading (fun C ↦ v C ∈ Ioc (a q) (a (q + 1))) S) k).val =
      restrictProj R (fun C ↦ v C ∈ Ioc (a q) (a (q + 1))) (B.differential
        (((B.complexOn v hv hboundary hpushforward
          (Ioc (a (q + 1)) (a (q + 1 + 1)))).iCycles (k + 1)).hom z :
            (B.restrict (fun C ↦ v C ∈ Ioc (a (q + 1)) (a (q + 1 + 1)))
              (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
                (restrictGrading (fun C ↦ v C ∈ Ioc (a (q + 1)) (a (q + 1 + 1))) S) (k + 1)).val)) :
    (B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha (p + 2, q) k
        (by dsimp; lia)).hom.hom
      ((((B.spectralSequence v hv hboundary hpushforward ha).page 2).d (p, q + 1) (p + 2, q)).hom
        ((B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha (p, q + 1) (k + 1)
          hn).inv.hom (((B.complexOn v hv hboundary hpushforward
            (Ioc (a (q + 1)) (a (q + 1 + 1)))).homologyπ (k + 1)).hom z))) =
      ((B.complexOn v hv hboundary hpushforward (Ioc (a q) (a (q + 1)))).homologyπ k).hom z' := by
  have h := congrArg (fun φ ↦ φ.hom (((B.complexOn v hv hboundary hpushforward
    (Ioc (a (q + 1)) (a (q + 1 + 1)))).homologyπ (k + 1)).hom z))
    (B.spectralSequence_first_page_d_eq_δ v hv hboundary hpushforward ha p q k hn)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h]
  exact B.chainComplexOnShortComplex_δ_homologyπ _ _ _ _ _ _ _ _ _ _ k z z' hz'

/-- **The first differential vanishes when the correspondences of every cycle are boundaries.**
The differential of the first page from `(p, q + 1)` to `(p + 2, q)`, where
`p + q + 1 = -(k + 1)`, vanishes if, for every cycle `z` of the band `Ioc (a (q + 1)) (a (q + 2))`
in total degree `k + 1`, the part of its Bott differential on the band `Ioc (a q) (a (q + 1))` below
is the underlying chain of a cycle `z'` of that band whose class vanishes
(`TauCeti.BottChainData.spectralSequence_first_page_d_homologyπ`). -/
theorem spectralSequence_page_two_d_eq_zero (p q k : ℤ) (hn : p + (q + 1) = -(k + 1))
    (h : ∀ z : (B.complexOn v hv hboundary hpushforward
        (Ioc (a (q + 1)) (a (q + 1 + 1)))).cycles (k + 1),
      ∃ z' : (B.complexOn v hv hboundary hpushforward (Ioc (a q) (a (q + 1)))).cycles k,
        (((B.complexOn v hv hboundary hpushforward (Ioc (a q) (a (q + 1)))).iCycles k).hom z' :
          (B.restrict (fun C ↦ v C ∈ Ioc (a q) (a (q + 1)))
            (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
              (restrictGrading (fun C ↦ v C ∈ Ioc (a q) (a (q + 1))) S) k).val =
          restrictProj R (fun C ↦ v C ∈ Ioc (a q) (a (q + 1))) (B.differential
            (((B.complexOn v hv hboundary hpushforward
              (Ioc (a (q + 1)) (a (q + 1 + 1)))).iCycles (k + 1)).hom z :
                (B.restrict (fun C ↦ v C ∈ Ioc (a (q + 1)) (a (q + 1 + 1)))
                  (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
                    (restrictGrading (fun C ↦ v C ∈ Ioc (a (q + 1)) (a (q + 1 + 1))) S)
                      (k + 1)).val) ∧
          ((B.complexOn v hv hboundary hpushforward (Ioc (a q) (a (q + 1)))).homologyπ k).hom z' =
            0) :
    ((B.spectralSequence v hv hboundary hpushforward ha).page 2).d (p, q + 1) (p + 2, q) = 0 := by
  set e := B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha (p, q + 1) (k + 1) hn
  set e' := B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha (p + 2, q) k
    (by dsimp; lia)
  ext x
  -- write `x` as the class of a cycle `z` of the upper band
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((B.complexOn v hv hboundary hpushforward
    (Ioc (a (q + 1)) (a (q + 1 + 1)))).homologyπ (k + 1))).1 inferInstance (e.hom.hom x)
  have hx : x = e.inv.hom (((B.complexOn v hv hboundary hpushforward
      (Ioc (a (q + 1)) (a (q + 1 + 1)))).homologyπ (k + 1)).hom z) := by
    rw [hz, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  obtain ⟨z', hz', h0⟩ := h z
  have hd := B.spectralSequence_first_page_d_homologyπ v hv hboundary hpushforward ha p q k hn z z'
    hz'
  rw [h0] at hd
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  refine (ModuleCat.mono_iff_injective e'.hom).1 inferInstance ?_
  rw [map_zero, hx]
  exact hd

include hboundary hpushforward in
/-- The part on a band `t` of the Bott differential of a chain of total degree `k + 1` is a chain
of total degree `k` on the band. -/
theorem restrictProj_differential_mem_totalDegree (t : Set ℝ) [t.OrdConnected]
    [DecidablePred (· ∈ t)] {k : ℤ} {x : ∀ C, M C} (hx : x ∈ B.totalDegree S (k + 1)) :
    restrictProj R (fun C ↦ v C ∈ t) (B.differential x) ∈
      (B.restrict (fun C ↦ v C ∈ t)
        (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv t)).totalDegree
          (restrictGrading (fun C ↦ v C ∈ t) S) k := by
  have hdx := B.differential_mem_totalDegree hboundary hpushforward hx
  refine (mem_totalDegree_iff _ _).2 fun C ↦ restrictProj_apply_mem_restrictGrading
    (q := fun _ ↦ True) _ ?_ fun _ _ ↦ trivial
  rw [restrictGrading_of_pos (p := fun _ ↦ True) _ trivial]
  simpa using (mem_totalDegree_iff _ _).1 hdx C

/-! ### Bands of a single component -/

/-- **The first page at a band of a single component.** If `C` is the only component with value in
the band `Ioc (a q) (a (q + 1))`, the object at `(p, q)` on the first page, with `p + q = -n`, is
the homology `H_(n - λ_C)(C)` of the chains on `C` (`TauCeti.BottChainData.componentChains`), lifted
to the universe of the Bott complex: the direct sum of
`TauCeti.BottChainData.spectralSequenceFirstPageXIsoBiproduct` has the single summand `C`. -/
noncomputable def spectralSequenceFirstPageXIsoComponent [DecidableEq ι] (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) (C : ι) (hC : ∀ D, v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) ↔ D = C) :
    ((B.spectralSequence v hv hboundary hpushforward ha).page 2).X pq ≅
      (ModuleCat.uliftFunctor R).obj ((B.componentChains hboundary C).homology (n - B.rank C)) :=
  B.spectralSequenceFirstPageXIsoBiproduct v hv hboundary hpushforward ha pq n hn
      (fun D E hD hE ↦ by rw [(hC D).1 hD, (hC E).1 hE]) ≪≫
    biproduct.whiskerEquiv
      (g := fun D : {D // D = C} ↦ (ModuleCat.uliftFunctor R).obj
        ((B.componentChains hboundary D.val).homology (n - B.rank D.val)))
      (Equiv.subtypeEquivRight hC) (fun _ ↦ Iso.refl _) ≪≫
    biproductUniqueIso _

/-- The identification of the first page at a band of a single component `C` is the identification
with a direct sum of homologies of components
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoBiproduct`), reindexed by the components equal
to `C`, followed by the identification of a direct sum of a single summand with that summand. -/
theorem spectralSequenceFirstPageXIsoComponent_def [DecidableEq ι] (pq : ℤ × ℤ) (n : ℤ)
    (hn : pq.1 + pq.2 = -n) (C : ι) (hC : ∀ D, v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) ↔ D = C) :
    B.spectralSequenceFirstPageXIsoComponent v hv hboundary hpushforward ha pq n hn C hC =
      B.spectralSequenceFirstPageXIsoBiproduct v hv hboundary hpushforward ha pq n hn
          (fun D E hD hE ↦ by rw [(hC D).1 hD, (hC E).1 hE]) ≪≫
        biproduct.whiskerEquiv
          (g := fun D : {D // D = C} ↦ (ModuleCat.uliftFunctor R).obj
            ((B.componentChains hboundary D.val).homology (n - B.rank D.val)))
          (Equiv.subtypeEquivRight hC) (fun _ ↦ Iso.refl _) ≪≫
        biproductUniqueIso _ :=
  (rfl)

/-! ### Bott data with zero boundary -/

section ZeroBoundary

variable (hB : ∀ C, B.boundary C = 0)

include hB in
/-- **A band of a single value of Bott data with zero boundary has zero differential.** There are
no trajectories between components of the same value, and the internal boundaries vanish. -/
theorem complexOn_d_eq_zero (s : Set ℝ) [s.OrdConnected] [DecidablePred (· ∈ s)]
    (hs : ∀ C D, v C ∈ s → v D ∈ s → v C = v D) (i j : ℤ) :
    (B.complexOn v hv hboundary hpushforward s).d i j = 0 := by
  by_cases hij : (ComplexShape.down ℤ).Rel i j
  · obtain rfl : i = j + 1 := hij.symm
    ext x : 2
    refine Subtype.ext ((B.chainComplexOn_d_apply _ _ hboundary hpushforward j x).trans
      (funext fun D ↦ ?_))
    rw [B.restrict_differential_apply_of_value_eq v hv s hs, hB, LinearMap.zero_apply, smul_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply]
    -- the right side is the value at `D` of the zero element of the total-degree submodule
    exact congrFun (ZeroMemClass.coe_zero ((B.restrict (fun C ↦ v C ∈ s) _).totalDegree
      (restrictGrading (fun C ↦ v C ∈ s) S) j)).symm D
  · exact (B.complexOn v hv hboundary hpushforward s).shape i j hij

/-- **The first page of the critical-value spectral sequence of Bott data with zero boundary.** If
the band `Ioc (a q) (a (q + 1))` contains a single critical value, the object at `(p, q)` on the
first page, with `p + q = -n`, is the module of chains of total degree `n` on the components of the
band. -/
noncomputable def spectralSequenceFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n)
    (hband : ∀ C D, v C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v C = v D) :
    ((B.spectralSequence v hv hboundary hpushforward ha).page 2).X pq ≅
      (B.complexOn v hv hboundary hpushforward (Ioc (a pq.2) (a (pq.2 + 1)))).X n :=
  B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha pq n hn ≪≫
    ((B.complexOn v hv hboundary hpushforward _).XIsoHomologyOfDEqZero n
      (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _)
      (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _)).symm

/-- The identification of the first page with the chains of a band is the identification with the
homology of the band (`TauCeti.BottChainData.spectralSequenceFirstPageXIso`), followed by the
identification of the homology of a complex with zero differential with its chains. -/
theorem spectralSequenceFirstPageXIsoX_def (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n)
    (hband : ∀ C D, v C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v C = v D) :
    B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB pq n hn hband =
      B.spectralSequenceFirstPageXIso v hv hboundary hpushforward ha pq n hn ≪≫
        ((B.complexOn v hv hboundary hpushforward _).XIsoHomologyOfDEqZero n
          (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _)
          (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _)).symm :=
  (rfl)

/-- The first differential of Bott data with zero boundary, between the positions `(p, q + 1)` and
`(p + 2, q)`. -/
private theorem spectralSequenceFirstPageXIsoX_hom_page_two_d_aux (p q k : ℤ)
    (hn : p + (q + 1) = -(k + 1))
    (hband₀ : ∀ C D, v C ∈ Ioc (a q) (a (q + 1)) → v D ∈ Ioc (a q) (a (q + 1)) → v C = v D)
    (hband₁ : ∀ C D, v C ∈ Ioc (a (q + 1)) (a (q + 1 + 1)) →
      v D ∈ Ioc (a (q + 1)) (a (q + 1 + 1)) → v C = v D)
    (x : (B.complexOn v hv hboundary hpushforward (Ioc (a (q + 1)) (a (q + 1 + 1)))).X (k + 1)) :
    ((B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB (p + 2, q) k
        (by dsimp; lia) hband₀).hom.hom
      (((B.spectralSequence v hv hboundary hpushforward ha).page 2).d (p, q + 1) (p + 2, q)
        ((B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB (p, q + 1) (k + 1)
          hn hband₁).inv.hom x)) :
        (B.restrict (fun C ↦ v C ∈ Ioc (a q) (a (q + 1)))
          (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
            (restrictGrading (fun C ↦ v C ∈ Ioc (a q) (a (q + 1))) S) k).val =
      restrictProj R (fun C ↦ v C ∈ Ioc (a q) (a (q + 1))) (B.differential x.val) := by
  -- the cycle `z` of the upper band with underlying chain `x`
  set z := ((B.complexOn v hv hboundary hpushforward
    (Ioc (a (q + 1)) (a (q + 1 + 1)))).iCyclesIso (k + 1) _ rfl
      (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband₁ _ _)).inv.hom x
  have hz : ((B.complexOn v hv hboundary hpushforward
      (Ioc (a (q + 1)) (a (q + 1 + 1)))).iCycles (k + 1)).hom z = x := by
    simp only [z, ← ModuleCat.comp_apply, iCyclesIso_inv_hom_id, ModuleCat.id_apply]
  -- the part of the Bott differential of `x` on the lower band, as a chain of the lower band
  obtain ⟨y, hy⟩ : ∃ y : (B.complexOn v hv hboundary hpushforward (Ioc (a q) (a (q + 1)))).X k,
      y.val =
      restrictProj R (fun C ↦ v C ∈ Ioc (a q) (a (q + 1))) (B.differential x.val) :=
    ⟨⟨_, B.restrictProj_differential_mem_totalDegree v hv hboundary hpushforward
      (Ioc (a q) (a (q + 1))) (B.restrict_totalDegree_le_totalDegree _ _ (k + 1) x.property)⟩, rfl⟩
  -- the cycle `z'` of the lower band with underlying chain `y`
  set z' := ((B.complexOn v hv hboundary hpushforward
    (Ioc (a q) (a (q + 1)))).iCyclesIso k _ rfl
      (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband₀ _ _)).inv.hom y
  have hz' : ((B.complexOn v hv hboundary hpushforward
      (Ioc (a q) (a (q + 1)))).iCycles k).hom z' = y := by
    simp only [z', ← ModuleCat.comp_apply, iCyclesIso_inv_hom_id, ModuleCat.id_apply]
  have hd := B.spectralSequence_first_page_d_homologyπ v hv hboundary hpushforward ha p q k hn z z'
    (by rw [hz', hz, hy])
  -- under the identifications of the first page with the chains, `x` is the class of `z`, and the
  -- class of `z'` is its underlying chain `y`
  simp only [spectralSequenceFirstPageXIsoX, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, XIsoHomologyOfDEqZero_hom, XIsoHomologyOfDEqZero_inv, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [hd, ← ModuleCat.comp_apply _ (Iso.inv _), isoHomologyπ_hom_inv_id, ModuleCat.id_apply, hz',
    hy]

/-- **The first differential of the critical-value spectral sequence of Bott data with zero
boundary.** If the bands `Ioc (a q) (a (q + 1))` and `Ioc (a (q + 1)) (a (q + 2))` each contain a
single critical value, then under the identifications of the first page with the chains of the bands
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`), the differential from `(p, q + 1)` to
`(p + 2, q)` sends the class of a chain `x` of the upper band to the part on the lower band of its
Bott differential, the chain `∑_C F_CD (x C)` on the components `D` of the lower band. -/
theorem spectralSequenceFirstPageXIsoX_hom_page_two_d {pq pq' : ℤ × ℤ} {n n' : ℤ}
    (hp : pq'.1 = pq.1 + 2) (hq : pq.2 = pq'.2 + 1) (hn : pq.1 + pq.2 = -n)
    (hn' : pq'.1 + pq'.2 = -n')
    (hband : ∀ C D, v C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v C = v D)
    (hband' : ∀ C D, v C ∈ Ioc (a pq'.2) (a (pq'.2 + 1)) → v D ∈ Ioc (a pq'.2) (a (pq'.2 + 1)) →
      v C = v D)
    (x : ((B.spectralSequence v hv hboundary hpushforward ha).page 2).X pq) :
    ((B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB pq' n' hn'
        hband').hom.hom
      (((B.spectralSequence v hv hboundary hpushforward ha).page 2).d pq pq' x) :
        (B.restrict (fun C ↦ v C ∈ Ioc (a pq'.2) (a (pq'.2 + 1)))
          (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
            (restrictGrading (fun C ↦ v C ∈ Ioc (a pq'.2) (a (pq'.2 + 1))) S) n').val =
      restrictProj R (fun C ↦ v C ∈ Ioc (a pq'.2) (a (pq'.2 + 1)))
        (B.differential ((B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB pq n
          hn hband).hom.hom x :
            (B.restrict (fun C ↦ v C ∈ Ioc (a pq.2) (a (pq.2 + 1)))
              (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
                (restrictGrading (fun C ↦ v C ∈ Ioc (a pq.2) (a (pq.2 + 1))) S) n).val) := by
  obtain ⟨p, q⟩ := pq'
  obtain ⟨p₀, q₀⟩ := pq
  dsimp only at hp hq hn hn' hband hband' x ⊢
  subst hp hq
  obtain rfl : n = n' + 1 := by lia
  -- write `x` as the class of the chain `y` of the upper band
  set e := B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB (p₀, q + 1)
    (n' + 1) hn hband
  obtain ⟨y, rfl⟩ : ∃ y, e.inv.hom y = x :=
    ⟨_, by rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]⟩
  have hy : e.hom.hom (e.inv.hom y) = y := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [hy]
  exact B.spectralSequenceFirstPageXIsoX_hom_page_two_d_aux v hv hboundary hpushforward ha hB
    p₀ q n' hn hband' hband y

end ZeroBoundary

end BottChainData

end TauCeti
