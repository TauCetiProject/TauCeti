/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Subcomplex

/-!
# Brown's theorem relative to a base

Let `C ⊆ B` be a CW complex relative to a base `D`, and `p : E → B` a continuous map, with
Moore-path replacement `E' → B` and fibre `F'_b` over `b`. Let `M` be a Brown model at `b`
(`TauCeti.BrownModel`) on base generators `P` together with the cells of `C`, the cell `⟨n, j⟩`
having index `n`, built relative to `D` as by `TauCeti.exists_relSemifreeModel_pathFromChain`:

* the rows of the base generators involve base generators only, and their images lie over `D`, so
  the base generators span a twisted submodule `K₀ ⊆ K_m` modelling the chains on the paths from
  `b` ending in `D`;
* the image of the cell `⟨n, j⟩` agrees with the chain of the cell `TauCeti.cellPathChain τ n j`
  modulo the chains over the `(n - 1)`-skeleton, and its row involves base generators and cells of
  dimension `< n` only.

The fibration comparison (`TauCeti.BrownModel.fibrationComparison`)

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,  `σ ⊗ x ↦ append_*(σ × g(x))`,

then carries the coefficient vectors on the base generators to the chains of `E'` over `D`. This
file proves **Brown's theorem relative to the base**: `Ψ` induces a quasi-isomorphism

`C_*(F'_b) ⊗ (K_m / K₀) → C_*(E') / C_*(E'|_D)`

from the twisted complex of the quotient by the base generators, which is free on the cells of `C`
not in `D`, to the chains of the total space relative to the part over `D`
(`TauCeti.BrownModel.exists_coefficientDifferential_sub_mem_and_fibrationComparison_add_sub_mem`).
It is stated on elements, as Brown's theorem
(`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq`) is: every
relative cycle `(u, w)` modulo the base generators and the chains over `D` is a relative boundary
modulo them. When `D` is a subcomplex of a CW complex `C` and `M` is the Brown model of `C`
extending that of `D` (`TauCeti.exists_brownModel_subcomplex`), this computes the homology of the
pair `(E'|_C, E'|_D)` from the cells of `C` not in `D`, twisted by the DG local system `C_*(F'_b)`
of `p` (`TauCeti.exists_brownModel_subcomplex_forall_exists_coefficientDifferential_sub_mem`).

Nothing is asked of the base model beyond the position of its rows and images: the proof does not
use Brown's theorem over `D`. Both sides are filtered, starting from the stage `-1` given by the
base, the twisted complex by the base generators together with the cells of dimension at most `q`,
and the chains of `E'` by the chains over the preimages of the skeleta of `C` relative to `D`. The
comparison theorem for filtered complexes relative to the stage `-1`
(`TauCeti.exists_differential_sub_mem_and_add_sub_mem_of_iSup_eq_top`) reduces the statement to
the graded pieces, where the twisted complex is free on the cells of one dimension and the
comparison is the pairing with the chains of the cells. This is a quasi-isomorphism by the
cell-by-cell computation for relative CW complexes
(`TauCeti.exists_mapRange_eq_and_coefficientPairing_cellPathChain_add_differential_sub_mem`),
whose zero-cells are computed modulo the chains over `D`.

## Main results

* `TauCeti.BrownModel.exists_coefficientDifferential_sub_mem_and_fibrationComparison_add_sub_mem`:
  Brown's theorem relative to the base, for a Brown model built on a CW complex relative to a base.
* `TauCeti.exists_brownModel_subcomplex_forall_exists_coefficientDifferential_sub_mem`: Brown's
  theorem for a fibration over a CW pair, for the Brown model of a CW complex extending that of a
  subcomplex.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1).
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex Finsupp

namespace TauCeti

open MooreReplacement

namespace BrownModel

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B}
  {C D : Set B} [RelCWComplex C D] {H : Type*} {R : Type} [CommRing R] {P : Type*}
  {indP : P → ℤ}

/-- The index of the relative cell filtration: `-1` on the base generators, and the dimension on
the cells. -/
private abbrev relCellIndex : P ⊕ (Σ n, cell C n) → ℤ :=
  Sum.elim (fun _ ↦ -1) fun x ↦ (x.1 : ℤ)

omit [T2Space B] in
/-- The stage `-1` of the relative cell filtration is the vectors carried by the base
generators. -/
private theorem relCellIndex_filtration_neg_one {A : Type*} [AddCommMonoid A] [Module R A] :
    rowFiniteIndexFiltration (R := R) (A := A) (relCellIndex (P := P) (C := C)) (-1) =
      supported A R (range Sum.inl) := by
  rw [rowFiniteIndexFiltration_eq_supported]
  congr 1
  ext x
  cases x with
  | inl i => simp
  | inr x =>
    simp only [mem_ofPred_eq, Sum.elim_inr, mem_range, reduceCtorEq, exists_false, iff_false,
      not_le]
    omega

variable (M : BrownModel B b H R (P ⊕ Σ n, cell C n) (Sum.elim indP fun x ↦ (x.1 : ℤ)))
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (p : C(E, B))

/-- Under the hypotheses of the relative theorem, the image of every generator lies over the
skeleton of its relative cell index: the base generators over `D`, and the cells over the skeleton
of their dimension. -/
private theorem comparison_mem_pathFromChainSkeleton_relCellIndex
    (hbaseD : ∀ i, M.comparison (.inl i) ∈ pathFromChainSkeleton b C H R (-1))
    (hcell : ∀ x, M.comparison (.inr x) - cellPathChain H R τ x.1 x.2 ∈
      pathFromChainSkeleton b C H R ((x.1 : ℤ) - 1))
    (x : P ⊕ Σ n, cell C n) :
    M.comparison x ∈ pathFromChainSkeleton b C H R (relCellIndex x) := by
  cases x with
  | inl i => exact hbaseD i
  | inr x =>
    simpa using add_mem (monotone_pathFromChainSkeleton b C H R (by omega) (hcell x))
      (cellPathChain_mem_pathFromChainSkeleton τ x.1 x.2)

variable {M}

omit [T2Space B] in
/-- On a single cell `x`, the twisting part of the coefficient differential is carried by the base
generators and the cells of dimension less than that of `x`. -/
private theorem coefficientDifferential_single_inr_sub_mem
    (hrow : ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1) (x : Σ n, cell C n)
    (α : cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
          (single (.inr x) α) -
      single (.inr x) (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R α) ∈
      rowFiniteIndexFiltration (R := R) relCellIndex ((x.1 : ℤ) - 1) := by
  refine (mem_rowFiniteIndexFiltration_iff _).2 fun z hz ↦
    M.cocycle.coefficientDifferential_single_sub_apply_of_m_eq_zero _ _ _ ?_
  cases z with
  | inl i =>
    simp at hz
    omega
  | inr y =>
    by_contra h
    have := hrow x y (mem_support_iff.2 h)
    simp at hz
    omega

omit [T2Space B] in
/-- On coefficients carried by the cells of dimension `n`, the coefficient differential is the
differential of the coefficients, modulo the base generators and the cells of dimension less than
`n`. -/
private theorem coefficientDifferential_mapDomain_sub_mem
    (hrow : ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1) (n : ℕ)
    (c : cell C n →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    M.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
          (mapDomain (fun j ↦ (.inr ⟨n, j⟩ : P ⊕ Σ n, cell C n)) c) -
        mapDomain (fun j ↦ (.inr ⟨n, j⟩ : P ⊕ Σ n, cell C n))
          (mapRange.linearMap (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R)
            c) ∈
      rowFiniteIndexFiltration (R := R) relCellIndex ((n : ℤ) - 1) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    rw [map_add, mapDomain_add, map_add, mapDomain_add, add_sub_add_comm]
    exact add_mem h₁ h₂
  | single j σ =>
    rw [mapDomain_single, mapRange.linearMap_apply, mapRange_single, mapDomain_single]
    exact coefficientDifferential_single_inr_sub_mem p hrow ⟨n, j⟩ σ

omit [T2Space B] in
/-- At a cell of the top dimension `n` of a vector carried by the base generators and the cells of
dimension at most `n`, the coefficient differential is the differential of the coefficient. -/
private theorem coefficientDifferential_apply_inr_of_mem
    (hbase : ∀ i y, M.cocycle.m (.inl i) (.inr y) = 0)
    (hrow : ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1) {n : ℕ}
    {u : (P ⊕ Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) relCellIndex n) (j : cell C n) :
    M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u (.inr ⟨n, j⟩) =
      cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R (u (.inr ⟨n, j⟩)) := by
  refine M.cocycle.coefficientDifferential_apply_of_forall_m_eq_zero _ fun y hy ↦ ?_
  cases y with
  | inl i => exact hbase i ⟨n, j⟩
  | inr x =>
    -- A cell carrying a coefficient has dimension at most `n`, so `⟨n, j⟩` is not in its row.
    have hx : x.1 ≤ n := by
      by_contra h
      exact hy ((mem_rowFiniteIndexFiltration_iff _).1 hu _ (by simp; omega))
    by_contra h
    have : n < x.1 := hrow x ⟨n, j⟩ (mem_support_iff.2 h)
    omega

variable (M) in
include τ in
/-- **The graded pieces of the relative filtrations.** For a Brown model built on a CW complex
relative to a base, the fibration comparison is a quasi-isomorphism from the coefficients carried
by the base generators and the cells of dimension at most `n` to the chains over the `n`-skeleton,
modulo the base generators with the cells of dimension at most `n - 1` and the chains over the
`(n - 1)`-skeleton. -/
private theorem exists_of_mem_relCellIndex_filtration
    (hbase : ∀ i y, M.cocycle.m (.inl i) (.inr y) = 0)
    (hbaseD : ∀ i, M.comparison (.inl i) ∈ pathFromChainSkeleton b C H R (-1))
    (hcell : ∀ x, M.comparison (.inr x) - cellPathChain H R τ x.1 x.2 ∈
      pathFromChainSkeleton b C H R ((x.1 : ℤ) - 1))
    (hrow : ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1) (n : ℕ)
    {u : (P ⊕ Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) relCellIndex n)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n))
    (hDu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u ∈
        rowFiniteIndexFiltration (R := R) relCellIndex ((n : ℤ) - 1))
    (huw : M.fibrationComparison p u - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1))) :
    ∃ u' ∈ rowFiniteIndexFiltration (R := R) relCellIndex n,
      ∃ w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n),
        M.cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' - u ∈
          rowFiniteIndexFiltration (R := R) relCellIndex ((n : ℤ) - 1) ∧
        M.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R w' -
            w ∈
          cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  classical
  set ι : cell C n → P ⊕ Σ n, cell C n := fun j ↦ .inr ⟨n, j⟩
  have hι : Function.Injective ι := fun _ _ h ↦ sigma_mk_injective (Sum.inr_injective h)
  have hMF := comparison_mem_pathFromChainSkeleton_relCellIndex M τ hbaseD hcell
  -- The coefficients `c` of `u` on the cells of dimension `n`.
  set c := comapDomain ι u hι.injOn
  have hu' := sub_mapDomain_comapDomain_mem_rowFiniteIndexFiltration _ hι (fun x hx ↦ by
    rcases x with i | ⟨k, j⟩
    · simp at hx
    · obtain rfl : k = n := by simpa using hx
      exact ⟨j, rfl⟩) hu
  -- They are cycles, since the differential of `u` vanishes on the cells of dimension `n`.
  have hc : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c = 0 := by
    refine Finsupp.ext fun j ↦ ?_
    rw [mapRange.linearMap_apply, mapRange_apply, comapDomain_apply,
      ← coefficientDifferential_apply_inr_of_mem p hbase hrow hu j, Finsupp.coe_zero,
      Pi.zero_apply]
    exact (mem_rowFiniteIndexFiltration_iff _).1 hDu (ι j) (by simp [ι])
  -- Read on coefficients on the cells of dimension `n`, the comparison is the pairing with the
  -- chains of the cells.
  have hΨ := M.fibrationComparison_mapDomain_sub_coefficientPairing_mem τ p (ι := ι)
    fun j ↦ hcell ⟨n, j⟩
  have hlow : M.fibrationComparison p (u - mapDomain ι c) ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) :=
    M.fibrationComparison_mem_cubicalChainModuleSupportedIn p hMF hu'
  obtain ⟨c', w', hw', hc', hcw'⟩ :=
    exists_mapRange_eq_and_coefficientPairing_cellPathChain_add_differential_sub_mem τ p n c w hc
      hw (by
        convert sub_mem (sub_mem huw hlow) (hΨ c) using 1
        rw [map_sub]
        abel)
  refine ⟨mapDomain ι c',
    mapDomain_mem_rowFiniteIndexFiltration _ (ι := ι) (p := n) (fun _ ↦ le_rfl) c', w', hw', ?_, ?_⟩
  · -- `D u' ≡ d u' = mapDomain (d c') = mapDomain c ≡ u`.
    have h₁ := coefficientDifferential_mapDomain_sub_mem p hrow n c'
    rw [hc'] at h₁
    convert add_mem h₁ (neg_mem hu') using 1
    abel
  · convert add_mem hcw' (hΨ c') using 1
    abel

variable (M) in
include τ in
/-- **Brown's theorem relative to the base.** Let `C ⊆ B` be a CW complex relative to a base `D`,
with Moore paths `τ` from `b` to the centres of its cells, and `M` a Brown model at `b` on base
generators `P` together with the cells of `C`, the cell `⟨n, j⟩` having index `n`, such that

* the rows of the base generators involve base generators only, and their images lie over `D`;
* the image of the cell `⟨n, j⟩` agrees with the chain of the cell `TauCeti.cellPathChain τ n j`
  modulo the chains over the `(n - 1)`-skeleton, and its row involves the base generators and the
  cells of dimension `< n` only,

as for the model built relative to `D` by `TauCeti.exists_relSemifreeModel_pathFromChain`. Let
`p : E → B` be a map whose Moore-path replacement has its end points in `C`. Then the fibration
comparison of `M` is a quasi-isomorphism from the twisted complex of `M` with coefficients in the
DG local system `C_*(F'_b)` of `p`, modulo the coefficient vectors carried by the base generators,
to the chains of the total space `E'` modulo those over `D`: every relative cycle `(u, w)` modulo
them, with `D u` carried by the base generators and `Ψ u - ∂ w` over `D`, is a relative boundary
`(D u', Ψ u' + ∂ w')` modulo them. -/
theorem exists_coefficientDifferential_sub_mem_and_fibrationComparison_add_sub_mem
    (hbase : ∀ i y, M.cocycle.m (.inl i) (.inr y) = 0)
    (hbaseD : ∀ i, M.comparison (.inl i) ∈ pathFromChainSkeleton b C H R (-1))
    (hcell : ∀ x, M.comparison (.inr x) - cellPathChain H R τ x.1 x.2 ∈
      pathFromChainSkeleton b C H R ((x.1 : ℤ) - 1))
    (hrow : ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1)
    (hpC : range (endpoint p) ⊆ C)
    {u : (P ⊕ Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u ∈
        supported (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) R (range Sum.inl))
    (hw : M.fibrationComparison p u - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' D)) :
    ∃ u' w', M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' - u ∈
          supported (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) R (range Sum.inl) ∧
      M.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R w' -
        w ∈ cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' D) := by
  -- Both filtrations start at the stage `-1`, given by the base.
  have hF := relCellIndex_filtration_neg_one (P := P) (C := C) (R := R)
    (A := cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
  have hG : preimageSkeleton C (endpoint p) (-1) = endpoint p ⁻¹' D :=
    preimageSkeleton_of_neg _ (by norm_num)
  rw [← hF] at hu ⊢
  rw [← hG] at hw ⊢
  exact exists_differential_sub_mem_and_add_sub_mem_of_iSup_eq_top
    (fun f ↦ M.fibrationComparison_coefficientDifferential p f)
    (M.cocycle.coefficientDifferential_sq_zero _)
    cubicalChainModuleDifferential_cubicalChainModuleDifferential
    (rowFiniteIndexFiltration_mono _)
    (fun _ _ h ↦ cubicalChainModuleSupportedIn_mono (monotone_preimageSkeleton _ h))
    (iSup_rowFiniteIndexFiltration_eq_top _)
    (iSup_cubicalChainModuleSupportedIn_eq_top fun _ hK ↦
      exists_subset_preimageSkeleton_of_isCompact (endpoint p).continuous hpC hK)
    (fun q hq u hu w hw hDu huw ↦ by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = (n : ℤ) - 1 := ⟨(q + 1).toNat, by omega⟩
      rw [sub_add_cancel] at hu hw ⊢
      exact exists_of_mem_relCellIndex_filtration M τ p hbase hbaseD hcell hrow n hu hw hDu huw)
    hu hw

end BrownModel

section Subcomplex

variable {B : Type} [TopologicalSpace B] [T2Space B] {b : B} {H : Type*} {R : Type} [CommRing R]
  {C : Set B} [CWComplex C]

/-- **Brown's theorem for a fibration over a CW pair.** Let `C` be a CW complex in `B` containing
the path component of `b` and `E` a subcomplex of `C`, with Moore paths `τE` from `b` to the centres
of the cells of `E` and `τ` to the centres of the cells of `C` not in `E`. There is a Brown model
`M` of `C_*(P_b B; R)` on the cells of `E` together with the cells of `C` not in `E`
(`TauCeti.exists_brownModel_subcomplex`) such that

* the cells of `E` span a twisted submodule `K₀`: their rows involve cells of `E` only, and their
  images lie over `E`;
* for every map `p : X → B` whose Moore-path replacement has its end points in `C`, the fibration
  comparison of `M` is a quasi-isomorphism from the twisted complex with coefficients in the DG
  local system `C_*(F'_b)` of `p` modulo the coefficient vectors carried by the cells of `E`, which
  is `C_*(F'_b) ⊗ (K_m / K₀)`, to the chains of the total space `X'` of the Moore-path replacement
  modulo those over `E`.

So the homology of the pair `(C, E)` with coefficients in `C_*(F'_b)`, computed by the cells of
`C` not in `E`, is the homology of `X'` relative to its part over `E`. -/
theorem exists_brownModel_subcomplex_forall_exists_coefficientDifferential_sub_mem
    (hC : pathComponent b ⊆ C) (E : Subcomplex C)
    (τE : ∀ (n : ℕ) (j : cell (E : Set B) n), MoorePathBetween B b (map n j 0))
    (τ : ∀ (n : ℕ) (j : @cell B _ C E E.relCWComplex n),
      MoorePathBetween B b (@map B _ C E E.relCWComplex n j 0)) :
    ∃ M : BrownModel B b H R ((Σ n, cell (E : Set B) n) ⊕ Σ n, @cell B _ C E E.relCWComplex n)
        (Sum.elim (fun x ↦ (x.1 : ℤ)) fun x ↦ (x.1 : ℤ)),
      (∀ x y, M.cocycle.m (.inl x) (.inr y) = 0) ∧
      (∀ x, M.comparison (.inl x) ∈
        cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' E)) ∧
      ∀ (X : Type) [TopologicalSpace X] (p : C(X, B)), range (endpoint p) ⊆ C →
        ∀ (u : ((Σ n, cell (E : Set B) n) ⊕ Σ n, @cell B _ C E E.relCWComplex n) →₀
            cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
          (w : cubicalChainModule (MooreReplacement p) H R),
          M.cocycle.coefficientDifferential
              (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u ∈
            supported (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) R
              (range Sum.inl) →
          M.fibrationComparison p u - cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
            cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' E) →
          ∃ u' w', M.cocycle.coefficientDifferential
              (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' - u ∈
                supported (cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) R
                  (range Sum.inl) ∧
            M.fibrationComparison p u' +
                cubicalChainModuleDifferential (MooreReplacement p) H R w' - w ∈
              cubicalChainModuleSupportedIn H R (endpoint p ⁻¹' E) := by
  obtain ⟨m₀, g, M, -, hgF, -, -, -, -, hMm, hMc, -, hMc', hlt, -⟩ :=
    exists_brownModel_subcomplex (H := H) (R := R) hC E τE τ
  -- The rows of the cells of `E` are those of the model `m₀` of `E`, and their images those of `g`.
  have hbase (x : Σ n, cell (E : Set B) n) (y : Σ n, @cell B _ C E E.relCWComplex n) :
      M.cocycle.m (.inl x) (.inr y) = 0 := by
    rw [hMm x, mapDomain_of_notMem_range]
    simp
  have hbaseE (x : Σ n, cell (E : Set B) n) : M.comparison (.inl x) ∈
      cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' E) := by
    rw [hMc x]
    exact mem_cubicalChainModuleSupportedIn_endpoint_preimage_of_mem_pathFromChainSkeleton (hgF x)
  refine ⟨M, hbase, hbaseE, fun X _ p hpC u w hu hw ↦ ?_⟩
  -- Relative to `E`, the stage `-1` of the skeletal filtration is the chains over `E`.
  exact @BrownModel.exists_coefficientDifferential_sub_mem_and_fibrationComparison_add_sub_mem X B
    _ _ _ b C E E.relCWComplex H R _ _ _ M τ p hbase
    (fun x ↦ (@mem_pathFromChainSkeleton_of_neg B _ _ b C E E.relCWComplex H R _ (-1)
      (by norm_num) _).2 (hbaseE x)) hMc' hlt hpC u w hu hw

end Subcomplex

end TauCeti
