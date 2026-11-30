/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page
public import TauCeti.Algebra.Homology.Embedding.Restriction.Sequence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Higher differentials of the critical-value spectral sequence of the Bott complex

Let `B` be Bott chain data whose pushforwards strictly lower a value `v` of the critical components,
filtered by the stages `G_i`, the Bott complexes of the components with value at most `a i`, for
monotone cut values `a` (`TauCeti.BottChainData.filtration`). The first page of its spectral
sequence is the homology of the bands, and its first differential counts the trajectories between
adjacent bands (`TauCeti.Geometry.Manifold.Morse.Bott.FirstDifferential`). This file describes every
later page and differential on representatives in the Bott complex.

* **Quotients of stages.** For `i ≤ j` the quotient `G_j/G_i` is the Bott complex of the band
  `Ioc (a i) (a j)`, by restricting chains to the band
  (`TauCeti.BottChainData.filtrationCokernelIsoOfLE`). For `i ≤ j ≤ k`, the connecting map of the
  short exact sequence `G_j/G_i → G_k/G_i → G_k/G_j` is the connecting map of the two adjacent bands
  `Ioc (a i) (a j)` and `Ioc (a j) (a k)`
  (`TauCeti.BottChainData.cokernelCompSequence_δ_comp_homologyMap_filtrationCokernelIsoOfLE_hom`).
* **Representatives.** On page `r ≥ 2`, the object at `(p, q)` is a quotient of the homology of the
  band `Ioc (a (q - r + 2)) (a (q + 1))` (`TauCeti.BottChainData.toSpectralSequencePageX`, through
  `CochainComplex.toSpectralSequencePageX`). A cycle of this band is a chain on its components whose
  Bott differential lies in the stage `a (q - r + 2)`: a leading term together with its corrections
  in the stages in between, in the classical description of the pages. If no component has value in
  `Ioc (a (q - r + 2)) (a q)` nor in `Ioc (a (q + 1)) (a (q + r - 1))`, the representatives are
  faithful and the page object is the homology of the band
  (`TauCeti.BottChainData.isIso_toSpectralSequencePageX`); on the first page this always holds.
* **Differentials.** The differential `d_r` from `(p, q)` to `(p + r, q - r + 1)` sends the class
  represented by a cycle of the band `Ioc (a (q - r + 2)) (a (q + 1))` to the class represented by
  the part of its Bott differential on the band `Ioc (a (q - 2r + 3)) (a (q - r + 2))` below
  (`TauCeti.BottChainData.page_d_toSpectralSequencePageX_homologyπ`, and in terms of the connecting
  map of the two bands `TauCeti.BottChainData.toSpectralSequencePageX_comp_page_d`): the
  differential reads off the boundary of a representative.

For instance, when a band of the index filtration is empty, two components whose ranks differ by
two are joined by a second differential computed from the correspondences between them.

## Main definitions

* `TauCeti.BottChainData.filtrationCokernelIsoOfLE`: the quotient of two stages as a band complex.
* `TauCeti.BottChainData.toSpectralSequencePageX`: the representatives of the pages by the
  homology of bands.

## Main results

* `TauCeti.BottChainData.cokernelCompSequence_δ_comp_homologyMap_filtrationCokernelIsoOfLE_hom`:
  the connecting maps of three stages are those of two adjacent bands.
* `TauCeti.BottChainData.isIso_toSpectralSequencePageX`: a criterion for faithful representatives.
* `TauCeti.BottChainData.toSpectralSequencePageX_comp_page_d`,
  `TauCeti.BottChainData.page_d_toSpectralSequencePageX_homologyπ`: the differentials on
  representatives.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  §2.2, proof of Theorem 2.6 (the pages of a filtered complex through representatives).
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

/-! ### The quotients of two stages -/

/-- The stage `m` of the critical-value filtration, as an object of the functor of the filtration,
is the regraded Bott complex of the components with value at most `a m`. -/
private noncomputable abbrev stageIso (m : ℤ) :=
  CochainComplex.filtrationFunctorObjIsoOfEqMk _
    (B.monotone_filtration v hv hboundary hpushforward ha)
    (B.filtrationι v hv hboundary hpushforward (a m))
    (B.filtration_eq_mk v hv hboundary hpushforward a m)

/-- Under `stageIso`, the transition maps of the functor of the filtration are the inclusions of
sublevel complexes. -/
@[reassoc]
private theorem filtrationFunctor_map_comp_stageIso_hom {i j : ℤ} (hij : i ≤ j) :
    (CochainComplex.filtrationFunctor _ (B.monotone_filtration v hv hboundary hpushforward ha)).map
        (eIntHomOfLE hij) ≫ (B.stageIso v hv hboundary hpushforward ha j).hom =
      (B.stageIso v hv hboundary hpushforward ha i).hom ≫
        restrictionMap (B.sublevelInclusion v hv hboundary hpushforward (ha hij))
          ComplexShape.embeddingUpIntDownInt := by
  rw [← cancel_mono (B.filtrationι v hv hboundary hpushforward (a j))]
  simp only [Category.assoc, CochainComplex.filtrationFunctorObjIsoOfEqMk_hom_comp,
    restrictionMap_sublevelInclusion_comp_filtrationι,
    CochainComplex.filtrationFunctor_map_comp_arrow]

/-- **The quotient of two stages of the critical-value filtration is a band complex.** For `i ≤ j`,
the quotient of the stage `a j` of the filtration by the stage `a i`, as the cokernel of a
transition map of the functor `CochainComplex.filtrationFunctor` of the filtration, is the
regraded Bott complex of the components with value in `Ioc (a i) (a j)`. The isomorphism is
induced by restricting chains to the band. -/
noncomputable def filtrationCokernelIsoOfLE {i j : ℤ} (hij : i ≤ j) :
    cokernel ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij)) ≅
      (B.complexOn v hv hboundary hpushforward (Ioc (a i) (a j))).restriction
        ComplexShape.embeddingUpIntDownInt :=
  cokernel.mapIso _ _ (B.stageIso v hv hboundary hpushforward ha i)
      (B.stageIso v hv hboundary hpushforward ha j)
      (B.filtrationFunctor_map_comp_stageIso_hom v hv hboundary hpushforward ha hij) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso
      ((B.bandSequence_shortExact v hv hboundary hpushforward (ha hij)).restriction
        ComplexShape.embeddingUpIntDownInt).gIsCokernel

/-- The identification of the quotient of two stages with the band complex restricts chains to the
band: under the identification of the stage `a j` with the sublevel chains, the cokernel projection
is the restriction to the band `Ioc (a i) (a j)`. -/
@[reassoc (attr := simp)]
theorem π_filtrationCokernelIsoOfLE_hom {i j : ℤ} (hij : i ≤ j) :
    cokernel.π _ ≫ (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hij).hom =
      (CochainComplex.filtrationFunctorObjIsoOfEqMk _
          (B.monotone_filtration v hv hboundary hpushforward ha)
          (B.filtrationι v hv hboundary hpushforward (a j))
          (B.filtration_eq_mk v hv hboundary hpushforward a j)).hom ≫
        restrictionMap (B.bandSequence v hv hboundary hpushforward (ha hij)).g
          ComplexShape.embeddingUpIntDownInt := by
  rw [filtrationCokernelIsoOfLE, Iso.trans_hom, ← Category.assoc, cokernel.mapIso_hom,
    cokernel.π_desc, Category.assoc]
  congr 1
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) _
    WalkingParallelPair.one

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
    (hij : i ≤ j) (hjk : j ≤ k) (m : ℤ) :
    (cokernelCompSequence_shortExact
        ((CochainComplex.filtrationFunctor _
          (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij))
        ((CochainComplex.filtrationFunctor _
          (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hjk))).δ
          m (m + 1) rfl ≫
        homologyMap (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hij).hom (m + 1) =
      homologyMap (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha hjk).hom m ≫
        ((B.adjacentBandSequence_shortExact v hv hboundary hpushforward (ha hij)
          (ha hjk)).restriction ComplexShape.embeddingUpIntDownInt).δ m (m + 1) (by simp) :=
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
    m (m + 1) rfl

/-! ### Stages with the same components -/

/-- **Two stages with the same components agree.** If no critical component has value in
`Ioc (a i) (a j)`, the stages `a i ≤ a j` of the critical-value filtration are equal. -/
theorem filtration_eq_of_forall_notMem_Ioc {i j : ℤ} (hij : a i ≤ a j)
    (h : ∀ C, v C ∉ Ioc (a i) (a j)) :
    B.filtration v hv hboundary hpushforward a i = B.filtration v hv hboundary hpushforward a j :=
  le_antisymm (B.filtration_mono v hv hboundary hpushforward hij) <| by
    rw [filtration_eq_mk, filtration_eq_mk]
    refine Subobject.mk_le_mk_of_comm (restrictionMap (B.chainComplexOnInclusion _
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic (a j))) hboundary
      hpushforward (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv (Iic (a i)))
      (fun C hC ↦ not_lt.1 fun h' ↦ h C ⟨h', hC⟩)
      (fun _ _ _ hD hD' ↦ absurd (le_trans (mem_Iic.1 hD) hij) hD'))
      ComplexShape.embeddingUpIntDownInt) ?_
    rw [filtrationι_def, filtrationι_def, ← restrictionMap_comp,
      chainComplexOnInclusion_comp_chainComplexOnι]

/-- If no critical component has value in `Ioc (a i) (a j)`, the transition map from the stage
`a i` to the stage `a j` of the functor of the filtration is an isomorphism. -/
theorem isIso_filtrationFunctor_map {i j : ℤ} (hij : i ≤ j)
    (h : ∀ C, v C ∉ Ioc (a i) (a j)) :
    IsIso ((CochainComplex.filtrationFunctor _
      (B.monotone_filtration v hv hboundary hpushforward ha)).map (eIntHomOfLE hij)) := by
  have hmap := CochainComplex.filtrationFunctor_map_comp_objIso_hom _
    (B.monotone_filtration v hv hboundary hpushforward ha) (eIntHomOfLE hij)
  rw [← Iso.eq_comp_inv] at hmap
  rw [hmap]
  have : IsIso (Subobject.ofLE _ _ (CochainComplex.monotone_filtrationEInt _
      (B.monotone_filtration v hv hboundary hpushforward ha) (leOfHom (eIntHomOfLE hij)))) :=
    (Subobject.isoOfEq _ _ (by
      rw [CochainComplex.filtrationEInt_coe, CochainComplex.filtrationEInt_coe]
      exact B.filtration_eq_of_forall_notMem_Ioc v hv hboundary hpushforward (ha hij) h)).isIso_hom
  infer_instance

/-! ### The pages through representatives -/

/-- **Representatives of the pages of the critical-value spectral sequence.** On page `r ≥ 2`,
the epimorphism onto the object at `(p, q)` from the homology in total degree `n` of the Bott
complex of the band `Ioc (a i₀) (a i₂)`, where `i₀ = q - r + 2`, `i₂ = q + 1` and the degree
`m = p + q` of the spectral sequence is `-n`. It is `CochainComplex.toSpectralSequencePageX` read
through the identification of the quotient of stages `G_{i₂}/G_{i₀}` with the band complex
(`TauCeti.BottChainData.filtrationCokernelIsoOfLE`) and the regrading along `n ↦ -n`. So the
elements of the page are represented by the cycles of that band, which are the chains on its
components whose Bott differential lies in the stage `a i₀`. -/
noncomputable def toSpectralSequencePageX (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (i₀ i₂ : ℤ)
    (h₀ : i₀ = pq.2 - r + 2) (h₂ : i₂ = pq.2 + 1) (m : ℤ) (hm : m = pq.1 + pq.2) (n : ℤ)
    (hn : m = -n) :
    (B.complexOn v hv hboundary hpushforward (Ioc (a i₀) (a i₂))).homology n ⟶
      ((B.spectralSequence v hv hboundary hpushforward ha).page r).X pq :=
  (HomologicalComplex.restrictionHomologyIso _ _ (m - 1) m (m + 1) (by simp) (by simp)
      (i' := n + 1) (k' := n - 1) (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
      (by simp)).inv ≫
    ((homologyFunctor _ _ m).mapIso
      (B.filtrationCokernelIsoOfLE v hv hboundary hpushforward ha (show i₀ ≤ i₂ by lia))).inv ≫
    CochainComplex.toSpectralSequencePageX _ r hr pq i₀ i₂ h₀ h₂ m hm

instance (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (i₀ i₂ : ℤ) (h₀ : i₀ = pq.2 - r + 2)
    (h₂ : i₂ = pq.2 + 1) (m : ℤ) (hm : m = pq.1 + pq.2) (n : ℤ) (hn : m = -n) :
    Epi (B.toSpectralSequencePageX v hv hboundary hpushforward ha r hr pq i₀ i₂ h₀ h₂ m hm n
      hn) := by
  rw [toSpectralSequencePageX]
  infer_instance

/-- **The differentials of the critical-value spectral sequence on representatives.** On page
`r ≥ 2`, the differential from `(p, q)` to `(p', q') = (p + r, q - r + 1)` sends the element
represented by a class of the band `Ioc (a i₁) (a i₂)` in total degree `n₁ = n + 1`, where
`p + q = -n₁`, to the element represented by its image under the connecting map of the two adjacent
bands `Ioc (a i₀) (a i₁)` and `Ioc (a i₁) (a i₂)`, where `i₀ = q - 2r + 3`, `i₁ = q - r + 2` and
`i₂ = q + 1`. -/
theorem toSpectralSequencePageX_comp_page_d (r : ℤ) (hr : 2 ≤ r) (p q p' q' i₀ i₁ i₂ : ℤ)
    (hp' : p' = p + r) (hq' : q' = q - r + 1) (h₀ : i₀ = q - 2 * r + 3) (h₁ : i₁ = q - r + 2)
    (h₂ : i₂ = q + 1) (m m' : ℤ) (hm : m = p + q) (hm' : m' = m + 1) (n₁ n : ℤ)
    (hn₁ : n₁ = n + 1) (hn : m = -n₁) :
    B.toSpectralSequencePageX v hv hboundary hpushforward ha r hr (p, q) i₁ i₂ h₁ h₂ m hm n₁ hn ≫
        ((B.spectralSequence v hv hboundary hpushforward ha).page r).d (p, q) (p', q') =
      (B.adjacentBandSequence_shortExact v hv hboundary hpushforward
          (ha (show i₀ ≤ i₁ by lia)) (ha (show i₁ ≤ i₂ by lia))).δ n₁ n (by simp; lia) ≫
        B.toSpectralSequencePageX v hv hboundary hpushforward ha r hr (p', q') i₀ i₁
          (by dsimp; lia) (by dsimp; lia) m' (by dsimp; lia) n (by lia) := by
  subst hp' hq' hm' hn₁ hm
  have hd := CochainComplex.toSpectralSequencePageX_d (CochainComplex.filtrationFunctor _
    (B.monotone_filtration v hv hboundary hpushforward ha)) r hr p q i₀ i₁ i₂ h₀ h₁ h₂ (p + q) rfl
  have hδ := B.cokernelCompSequence_δ_comp_homologyMap_filtrationCokernelIsoOfLE_hom v hv hboundary
    hpushforward ha (show i₀ ≤ i₁ by lia) (show i₁ ≤ i₂ by lia) (p + q)
  have hres := ShortComplex.ShortExact.restriction_δ_comp_restrictionHomologyIso_hom
      (B.adjacentBandSequence_shortExact v hv hboundary hpushforward (ha (show i₀ ≤ i₁ by lia))
        (ha (show i₁ ≤ i₂ by lia))) ComplexShape.embeddingUpIntDownInt (p + q - 1) (p + q)
      (p + q + 1) (p + q + 1 - 1) (p + q + 1) (p + q + 1 + 1) rfl (by simp) (by simp) (by simp)
      (by simp)
      (i₀' := n + 1 + 1) (i' := n + 1) (j₃' := n + 1 - 1) (i₁' := n + 1) (j' := n) (k' := n - 1)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp) (by simp) (by simp) (by simp)
  -- move the identifications of the band complexes across the two connecting maps
  rw [← homologyFunctor_map, ← homologyFunctor_map, ← Functor.mapIso_hom, ← Functor.mapIso_hom,
    ← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hδ
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hres
  rw [toSpectralSequencePageX, toSpectralSequencePageX]
  simp only [Category.assoc]
  rw [hd, reassoc_of% hδ, reassoc_of% hres]

/-- **Faithful representatives.** If no critical component has value in `Ioc (a i₀) (a q)` nor in
`Ioc (a i₂) (a (q + r - 1))`, where `i₀ = q - r + 2` and `i₂ = q + 1`, the representatives of the
object at `(p, q)` on page `r` (`TauCeti.BottChainData.toSpectralSequencePageX`) form an
isomorphism: the object is the homology of the band `Ioc (a i₀) (a i₂)`. For `r = 2` both
intervals are empty. -/
theorem isIso_toSpectralSequencePageX (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (i₀ i₂ : ℤ)
    (h₀ : i₀ = pq.2 - r + 2) (h₂ : i₂ = pq.2 + 1) (m : ℤ) (hm : m = pq.1 + pq.2) (n : ℤ)
    (hn : m = -n) (h₁ : ∀ C, v C ∉ Ioc (a i₀) (a pq.2))
    (h₃ : ∀ C, v C ∉ Ioc (a i₂) (a (pq.2 + r - 1))) :
    IsIso (B.toSpectralSequencePageX v hv hboundary hpushforward ha r hr pq i₀ i₂ h₀ h₂ m hm n
      hn) := by
  have := B.isIso_filtrationFunctor_map v hv hboundary hpushforward ha (show i₀ ≤ pq.2 by lia) h₁
  have := B.isIso_filtrationFunctor_map v hv hboundary hpushforward ha
    (show i₂ ≤ pq.2 + r - 1 by lia) h₃
  -- the composite of the representatives with the inclusion of the page object is induced by the
  -- isomorphism of quotients `G_{i₂}/G_{i₀} ⟶ G_{q+r-1}/G_q`
  have hmono : Mono (CochainComplex.toSpectralSequencePageX _ r hr pq i₀ i₂ h₀ h₂ m hm ≫
      CochainComplex.fromSpectralSequencePageX (CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)) r hr pq pq.2 (pq.2 + r - 1) rfl rfl
          m hm) := by
    rw [CochainComplex.toSpectralSequencePageX_fromSpectralSequencePageX]
    have := isIso_cokernel_map_of_isPushout (IsPushout.of_vert_isIso ⟨by
      simp only [← Functor.map_comp]
      rfl⟩ : IsPushout ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map
          (eIntHomOfLE (show i₀ ≤ i₂ by lia)))
      ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map
          (eIntHomOfLE (show i₀ ≤ pq.2 by lia)))
      ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map
          (eIntHomOfLE (show i₂ ≤ pq.2 + r - 1 by lia)))
      ((CochainComplex.filtrationFunctor _
        (B.monotone_filtration v hv hboundary hpushforward ha)).map
          (eIntHomOfLE (show pq.2 ≤ pq.2 + r - 1 by lia))))
    infer_instance
  have : Mono (CochainComplex.toSpectralSequencePageX _ r hr pq i₀ i₂ h₀ h₂ m hm) :=
    mono_of_mono _ (CochainComplex.fromSpectralSequencePageX (CochainComplex.filtrationFunctor _
      (B.monotone_filtration v hv hboundary hpushforward ha)) r hr pq pq.2 (pq.2 + r - 1) rfl rfl
        m hm)
  rw [toSpectralSequencePageX]
  exact isIso_of_mono_of_epi _

/-- **The differentials of the critical-value spectral sequence on cycles.** On page `r ≥ 2`, the
differential from `(p, q)` to `(p', q') = (p + r, q - r + 1)` sends the element represented by the
class of a cycle `z` of the band `Ioc (a i₁) (a i₂)` in total degree `n₁ = n + 1`, where
`p + q = -n₁`, to the element represented by the class of the part of its Bott differential on the
band `Ioc (a i₀) (a i₁)` below, that is of the chain `∑_C F_CD (z C)` over the components `C` of
the upper band and `D` of the lower one; here `i₀ = q - 2r + 3`, `i₁ = q - r + 2` and `i₂ = q + 1`.
The cycle `z'` of the lower band is given with this chain as underlying chain. -/
theorem page_d_toSpectralSequencePageX_homologyπ (r : ℤ) (hr : 2 ≤ r) (p q p' q' i₀ i₁ i₂ : ℤ)
    (hp' : p' = p + r) (hq' : q' = q - r + 1) (h₀ : i₀ = q - 2 * r + 3) (h₁ : i₁ = q - r + 2)
    (h₂ : i₂ = q + 1) (m m' : ℤ) (hm : m = p + q) (hm' : m' = m + 1) (n₁ n : ℤ)
    (hn₁ : n₁ = n + 1) (hn : m = -n₁)
    (z : (B.complexOn v hv hboundary hpushforward (Ioc (a i₁) (a i₂))).cycles n₁)
    (z' : (B.complexOn v hv hboundary hpushforward (Ioc (a i₀) (a i₁))).cycles n)
    (hz' : (((B.complexOn v hv hboundary hpushforward (Ioc (a i₀) (a i₁))).iCycles n).hom z' :
        (B.restrict (fun C ↦ v C ∈ Ioc (a i₀) (a i₁))
          (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
            (restrictGrading (fun C ↦ v C ∈ Ioc (a i₀) (a i₁)) S) n).val =
      restrictProj R (fun C ↦ v C ∈ Ioc (a i₀) (a i₁)) (B.differential
        (((B.complexOn v hv hboundary hpushforward (Ioc (a i₁) (a i₂))).iCycles n₁).hom z :
          (B.restrict (fun C ↦ v C ∈ Ioc (a i₁) (a i₂))
            (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
              (restrictGrading (fun C ↦ v C ∈ Ioc (a i₁) (a i₂)) S) n₁).val)) :
    (((B.spectralSequence v hv hboundary hpushforward ha).page r).d (p, q) (p', q')).hom
      ((B.toSpectralSequencePageX v hv hboundary hpushforward ha r hr (p, q) i₁ i₂ h₁ h₂ m hm n₁
        hn).hom
          (((B.complexOn v hv hboundary hpushforward (Ioc (a i₁) (a i₂))).homologyπ n₁).hom z)) =
      (B.toSpectralSequencePageX v hv hboundary hpushforward ha r hr (p', q') i₀ i₁
          (by dsimp; lia) (by dsimp; lia) m' (by dsimp; lia) n (by lia)).hom
        (((B.complexOn v hv hboundary hpushforward (Ioc (a i₀) (a i₁))).homologyπ n).hom z') := by
  subst hn₁
  have h := congrArg (fun φ ↦ φ.hom (((B.complexOn v hv hboundary hpushforward
    (Ioc (a i₁) (a i₂))).homologyπ (n + 1)).hom z))
    (B.toSpectralSequencePageX_comp_page_d v hv hboundary hpushforward ha r hr p q p' q' i₀ i₁ i₂
      hp' hq' h₀ h₁ h₂ m m' hm hm' (n + 1) n rfl hn)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h]
  exact congrArg _ (B.chainComplexOnShortComplex_δ_homologyπ _ _ _ _ _ _ _ _ _ _ n z z' hz')

end BottChainData

end TauCeti
