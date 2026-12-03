/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.PositiveCell
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Skeleton
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ZeroCell
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.SemifreeModel

/-!
# Brown's theorem for the Brown model of a CW complex

Let `C ⊆ B` be a CW complex containing the path component of `b`, `M` Brown's model of the chains
`C_*(P_b B)` on the Moore paths from `b` over the chains `C_*(Ω_b B)` on the Moore loops at `b`,
built on the cells of `C` (`TauCeti.brownModel`), and `p : E → B` a continuous map. The fibration
comparison of `M` (`TauCeti.BrownModel.fibrationComparison`)

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,  `σ ⊗ x ↦ append_*(σ × g(x))`,

goes from the twisted complex of `M` with coefficients in the DG local system `C_*(F'_b)` of `p`,
which computes the homology of `B` with coefficients in `C_*(F'_b)`, to the chains on the total
space `E'` of the Moore-path replacement of `p`, which is homotopy equivalent to `E`. This file
proves Brown's theorem, the form of the fibration theorem of Barraud, Damian, Humilière and Oancea
for Brown's model: `Ψ` is a quasi-isomorphism whenever the end points of `E'` lie in `C`
(`TauCeti.exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq`), for
instance for every map when `C = B` is path connected. No fibration hypothesis on `p` is needed.

The comparison preserves the filtrations of both sides by the skeleta of `C`, and
`BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_forall_exists` (in
the namespace `TauCeti`) reduces the theorem to the graded pieces. On the coefficients carried by
the cells of dimension `n`, the twisting part of the differential of the twisted complex drops to
lower cells, since the rows of `M` only involve cells of smaller dimension, and the image `g(x)` of
the generator of a cell is the chain `TauCeti.cellPathChain` of the cell modulo the lower skeleta.
So the graded piece of `Ψ` is the pairing of coefficients with the chains of the cells, which is a
quasi-isomorphism by the cell-by-cell computations of
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ZeroCell` and
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.PositiveCell`.

## Main results

* `TauCeti.brownModel_cocycle_m_eq_zero`: Brown's model is one-sided.
* `TauCeti.exists_mem_rowFiniteIndexFiltration_and_brownModel_fibrationComparison_add_eq`: the
  fibration comparison is a quasi-isomorphism from the coefficients on the cells of dimension at
  most `q` to the chains over the preimage of the `q`-skeleton, for every `q`.
* `TauCeti.exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq`: the
  fibration comparison of Brown's model of a CW complex is a quasi-isomorphism.
* `exists_sub_coefficientDifferential_mem_iff_exists_sub_brownModel_fibrationComparison_mem`:
  a cycle of the twisted complex is homologous to one carried by the cells of dimension at most
  `q` exactly when its image is homologous to a chain over the preimage of the `q`-skeleton.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and §7.2 (Theorem 7.2.1).
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex Finsupp

namespace TauCeti

open MooreReplacement

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)

/-- **Brown's model is one-sided**: the row of a cell only involves cells of strictly smaller
dimension, so its entry at a cell of dimension at least that of the first vanishes. -/
theorem brownModel_cocycle_m_eq_zero {x y : Σ n, cell C n} (h : (x.1 : ℤ) ≤ y.1) :
    (brownModel H R τ hC).cocycle.m x y = 0 :=
  Finsupp.notMem_support_iff.1 fun hy ↦ by
    have := (Finsupp.mem_supported _ _).1 (brownModel_cocycle_m_mem_supported τ hC x) hy
    simp only [mem_ofPred_eq] at this
    omega

variable {p : C(E, B)}

/-- On the coefficients carried by the cells of dimension `n`, the fibration comparison of Brown's
model is the pairing with the chains `TauCeti.cellPathChain` of the cells, modulo the chains over
the `(n - 1)`-skeleton. -/
private theorem brownModel_fibrationComparison_mapDomain_sub_mem (n : ℕ)
    (c : cell C n →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    (brownModel H R τ hC).fibrationComparison p (mapDomain (Sigma.mk n) c) -
        coefficientPairing (cellPathChain H R τ n) (Fiber.appendFromMap p b) c ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [mapDomain_add, map_add, map_add, add_sub_add_comm]
    exact add_mem hc hc'
  | single j σ =>
    rw [mapDomain_single, BrownModel.fibrationComparison_single, coefficientPairing_single,
      ← map_sub]
    refine cubicalChainPairing_mem_cubicalChainModuleSupportedIn (fun x δ hδ ↦ ?_) _
      (mem_pathFromChainSkeleton.1
        (brownModel_comparison_sub_cellPathChain_mem_pathFromChainSkeleton τ hC ⟨n, j⟩))
    simpa [mem_preimageSkeleton_iff, MoorePathFrom.endpoint_apply] using hδ

omit [T2Space B] in
/-- A coefficient vector carried by the cells of dimension at most `n` agrees with its part on the
cells of dimension `n`, modulo the cells of dimension at most `n - 1`. -/
private theorem sub_mapDomain_comapDomain_mem_rowFiniteIndexFiltration (n : ℕ)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) n) :
    u - mapDomain (Sigma.mk n) (comapDomain (Sigma.mk n) u sigma_mk_injective.injOn) ∈
      rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) ((n : ℤ) - 1) := by
  rw [mem_rowFiniteIndexFiltration_iff] at hu ⊢
  rintro ⟨k, j⟩ hk
  rw [Finsupp.sub_apply, sub_eq_zero]
  rcases eq_or_lt_of_le (show n ≤ k by simp only at hk; omega) with rfl | hnk
  · rw [mapDomain_apply_of_injective sigma_mk_injective, comapDomain_apply]
  · rw [hu _ (by simpa using hnk), mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    exact hnk.ne (congrArg Sigma.fst hi)

omit [T2Space B] in
/-- Coefficients carried by the cells of dimension `n` lie in the `n`-th stage of the cell
filtration. -/
private theorem mapDomain_sigmaMk_mem_rowFiniteIndexFiltration (n : ℕ)
    (c : cell C n →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    mapDomain (Sigma.mk n) c ∈
      rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) n := by
  rw [mem_rowFiniteIndexFiltration_iff]
  intro x hx
  rw [mapDomain_of_notMem_range]
  rintro ⟨j, rfl⟩
  simp at hx

/-- The part on the cells of dimension `n` of a coefficient vector carried by the cells of
dimension at most `n` is a cycle when the twisted differential of the vector is carried by the
cells of dimension at most `n - 1`. -/
private theorem mapRange_comapDomain_eq_zero (n : ℕ)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) n)
    (hDu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u ∈
        rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) ((n : ℤ) - 1)) :
    mapRange.linearMap (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R)
      (comapDomain (Sigma.mk n) u sigma_mk_injective.injOn) = 0 := by
  refine Finsupp.ext fun j ↦ ?_
  rw [mapRange.linearMap_apply, mapRange_apply, comapDomain_apply,
    ← (brownModel H R τ hC).cocycle.coefficientDifferential_apply_of_eq
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
      (fun _ _ h ↦ brownModel_cocycle_m_eq_zero τ hC h) hu rfl, Finsupp.coe_zero, Pi.zero_apply]
  exact (mem_rowFiniteIndexFiltration_iff _).1 hDu ⟨n, j⟩ (by simp)

variable (p) in
/-- **The cells of one dimension.** For the cells of dimension `n` of `C`, every relative cycle
`(c, w)` of the pairing of coefficients with the chains of the cells, with `w` over the
`n`-skeleton, is a relative boundary modulo the `(n - 1)`-skeleton: the zero-cells and the cells
of positive dimension, treated separately. -/
private theorem exists_mapRange_eq_and_coefficientPairing_cellPathChain_add_differential_sub_mem
    (n : ℕ) (c : cell C n →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (w : cubicalChainModule (MooreReplacement p) H R)
    (hc : mapRange.linearMap
      (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c = 0)
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n))
    (hcw : coefficientPairing (cellPathChain H R τ n) (Fiber.appendFromMap p b) c -
        cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1))) :
    ∃ (c' : cell C n →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
      (w' : cubicalChainModule (MooreReplacement p) H R),
      w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n) ∧
        mapRange.linearMap
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) c' = c ∧
          coefficientPairing (cellPathChain H R τ n) (Fiber.appendFromMap p b) c' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' - w ∈
          cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  cases n with
  | zero =>
    rw [funext (cellPathChain_zero_eq τ), Nat.cast_zero, zero_sub] at hcw ⊢
    exact exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_zero
      (zeroCellPath τ) c w hc (by simpa using hw) hcw
  | succ m =>
    rw [funext (cellPathChain_succ (H := H) (R := R) τ m)] at hcw ⊢
    exact exists_mapRange_eq_and_coefficientPairing_add_differential_sub_mem_preimageSkeleton_succ
      (τ (m + 1)) c w hc hw hcw

variable (p) in
/-- **The graded pieces of the skeletal filtrations.** For Brown's model of a CW complex, the
fibration comparison is a quasi-isomorphism from the coefficients carried by the cells of dimension
at most `n` to the chains over the `n`-skeleton, modulo the cells of dimension at most `n - 1` and
the chains over the `(n - 1)`-skeleton. -/
private theorem brownModel_exists_of_mem_rowFiniteIndexFiltration (n : ℕ)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) n)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n))
    (hDu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u ∈
        rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) ((n : ℤ) - 1))
    (huw : (brownModel H R τ hC).fibrationComparison p u -
        cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1))) :
    ∃ u' ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) n,
      ∃ w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n),
        (brownModel H R τ hC).cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' - u ∈
          rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) ((n : ℤ) - 1) ∧
        (brownModel H R τ hC).fibrationComparison p u' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' - w ∈
          cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  classical
  set hM := cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R
  have hm : ∀ x y : Σ n, cell C n, (x.1 : ℤ) ≤ y.1 → (brownModel H R τ hC).cocycle.m x y = 0 :=
    fun _ _ h ↦ brownModel_cocycle_m_eq_zero τ hC h
  -- The coefficients `c` of `u` on the cells of dimension `n`.
  set c := comapDomain (Sigma.mk n) u sigma_mk_injective.injOn
  have hu' := sub_mapDomain_comapDomain_mem_rowFiniteIndexFiltration n hu
  -- They are cycles, since the differential of `u` vanishes on the cells of dimension `n`.
  have hc := mapRange_comapDomain_eq_zero τ hC n hu hDu
  -- Read on `c`, the comparison is the pairing with the chains of the cells.
  have hΨ (c : cell C n →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :=
    brownModel_fibrationComparison_mapDomain_sub_mem (p := p) (H := H) τ hC n c
  have hlow : (brownModel H R τ hC).fibrationComparison p (u - mapDomain (Sigma.mk n) c) ∈
      cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) :=
    (brownModel H R τ hC).fibrationComparison_mem_cubicalChainModuleSupportedIn p
      (fun x ↦ brownModel_comparison_mem_pathFromChainSkeleton τ hC x) hu'
  obtain ⟨c', w', hw', hc', hcw'⟩ :=
    exists_mapRange_eq_and_coefficientPairing_cellPathChain_add_differential_sub_mem τ p n c w hc
      hw (by
        convert sub_mem (sub_mem huw hlow) (hΨ c) using 1
        rw [map_sub]
        abel)
  refine ⟨mapDomain (Sigma.mk n) c', mapDomain_sigmaMk_mem_rowFiniteIndexFiltration n c', w', hw',
    ?_, ?_⟩
  · -- `D u' ≡ d u' = mapDomain (d c') = mapDomain c ≡ u`.
    have h₁ :=
      (brownModel H R τ hC).cocycle.coefficientDifferential_sub_mem_rowFiniteIndexFiltration hM hm
      (mapDomain_sigmaMk_mem_rowFiniteIndexFiltration n c')
    have h₂ : mapRange.linearMap (cubicalChainModuleDifferential (Fiber p b)
        (MooreLoopSpace B b) R) (mapDomain (Sigma.mk n) c') = mapDomain (Sigma.mk n) c := by
      rw [← hc', mapRange.linearMap_apply, mapRange.linearMap_apply,
        mapDomain_mapRange _ _ _ _ (map_add _)]
    rw [h₂] at h₁
    have := add_mem h₁ (neg_mem hu')
    convert this using 1
    abel
  · have h := add_mem hcw' (hΨ c')
    convert h using 1
    abel

variable (p) in
/-- **Brown's theorem on the stages of the skeletal filtrations, below the stage `0`.** At and
below the stage `-1` both stages vanish, so every relative cycle of them is a relative boundary. -/
private theorem brownModel_exists_of_le_neg_one {k : ℤ} (hk : k ≤ -1)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) k)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) k)) :
    ∃ u' ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) k,
      ∃ w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) k),
        (brownModel H R τ hC).cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
          (brownModel H R τ hC).fibrationComparison p u' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' = w := by
  rw [rowFiniteIndexFiltration_eq_bot _ fun x ↦ by omega, Submodule.mem_bot] at hu
  rw [preimageSkeleton_eq_empty _ (by omega), cubicalChainModuleSupportedIn_empty,
    Submodule.mem_bot] at hw
  exact ⟨0, zero_mem _, 0, zero_mem _, by simp [hu], by simp [hw]⟩

variable (p) in
/-- **Brown's theorem on the stages of the skeletal filtrations.** For Brown's model of a CW
complex `C`, a map `p : E → B` and every `q`, the fibration comparison is a quasi-isomorphism from
the coefficients carried by the cells of dimension at most `q` to the chains over the preimage of
the `q`-skeleton of `C` under the end point map of the Moore-path replacement of `p`: every
relative cycle `(u, w)` of these stages, with `D u = 0` and `Ψ u = ∂ w`, is a relative boundary
`(D u', Ψ u' + ∂ w')` with `u'` and `w'` in the same stages. -/
theorem exists_mem_rowFiniteIndexFiltration_and_brownModel_fibrationComparison_add_eq (q : ℤ)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : u ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) q)
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hw : w ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) q))
    (hdu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (huw : (brownModel H R τ hC).fibrationComparison p u =
      cubicalChainModuleDifferential (MooreReplacement p) H R w) :
    ∃ u' ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) q,
      ∃ w' ∈ cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) q),
        (brownModel H R τ hC).cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
          (brownModel H R τ hC).fibrationComparison p u' +
            cubicalChainModuleDifferential (MooreReplacement p) H R w' = w := by
  rcases lt_or_ge q (-1) with hq | hq
  · exact brownModel_exists_of_le_neg_one τ hC p hq.le hu hw
  · exact exists_differential_eq_and_add_eq_of_monotone
      (fun f ↦ (brownModel H R τ hC).fibrationComparison_coefficientDifferential p f)
      ((brownModel H R τ hC).cocycle.coefficientDifferential_sq_zero _)
      cubicalChainModuleDifferential_cubicalChainModuleDifferential
      (rowFiniteIndexFiltration_mono _)
      (fun _ _ h ↦ cubicalChainModuleSupportedIn_mono (monotone_preimageSkeleton _ h))
      (fun _ hu _ hw _ _ ↦ brownModel_exists_of_le_neg_one τ hC p le_rfl hu hw)
      (fun k hk u hu w hw hDu huw ↦ by
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) - 1 := ⟨(k + 1).toNat, by omega⟩
        rw [sub_add_cancel] at hu hw ⊢
        exact brownModel_exists_of_mem_rowFiniteIndexFiltration τ hC p n hu hw hDu huw)
      hq u hu w hw hdu huw

/-- **Brown's theorem for the Brown model of a CW complex.** Let `C` be a CW complex in `B`
containing the path component of `b`, `M` Brown's model of the chains on the Moore paths from `b`
built on the cells of `C` (`TauCeti.brownModel`), and `p : E → B` a map whose Moore-path
replacement `E' → B` has its end points in `C`, for instance any map when `C = B` is path
connected. Then the fibration comparison of `M`
(`TauCeti.BrownModel.fibrationComparison`), from the twisted complex
`C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m` of `M` with coefficients in the DG local system `C_*(F'_b)` of `p`
to the chains on the total space `E'`, is a quasi-isomorphism: every relative cycle `(u, w)`, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. So the homology of `B`
with coefficients in `C_*(F'_b)` is the homology of `E'`, which is homotopy equivalent to `E`
(`TauCeti.MooreReplacement.homotopyEquiv`). -/
theorem exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq
    (p : C(E, B)) (hpC : range (endpoint p) ⊆ C)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    {w : cubicalChainModule (MooreReplacement p) H R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (hw : (brownModel H R τ hC).fibrationComparison p u =
      cubicalChainModuleDifferential (MooreReplacement p) H R w) :
    ∃ u' w', (brownModel H R τ hC).cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
      (brownModel H R τ hC).fibrationComparison p u' +
        cubicalChainModuleDifferential (MooreReplacement p) H R w' = w :=
  BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_forall_exists
    (brownModel H R τ hC) p (fun _ ↦ Int.natCast_nonneg _) hpC
    (fun q hq u hu w hw hDu huw ↦ by
      lift q to ℕ using hq
      exact brownModel_exists_of_mem_rowFiniteIndexFiltration τ hC p q hu hw hDu huw)
    hu hw

/-- **Brown's comparison detects the classes coming from a skeleton.** For Brown's model of a CW
complex `C` and a map `p` whose Moore-path replacement has its end points in `C`, a cycle `u` of
the twisted complex with coefficients in the chains on the fibre is homologous to a vector carried
by the cells of dimension at most `q` exactly when its image `Ψ u` under the fibration comparison
is homologous to a chain over the preimage of the `q`-skeleton of `C` under the end point map. -/
theorem exists_sub_coefficientDifferential_mem_iff_exists_sub_brownModel_fibrationComparison_mem
    (hpC : range (endpoint p) ⊆ C) (q : ℤ)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) :
    (∃ v, u - (brownModel H R τ hC).cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) v ∈
          rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) q) ↔
      ∃ w, (brownModel H R τ hC).fibrationComparison p u -
          cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
        cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) q) :=
  exists_sub_differential_mem_iff
    (fun f ↦ (brownModel H R τ hC).fibrationComparison_coefficientDifferential p f)
    cubicalChainModuleDifferential_cubicalChainModuleDifferential
    (fun _ hf ↦ (brownModel H R τ hC).fibrationComparison_mem_cubicalChainModuleSupportedIn p
      (brownModel_comparison_mem_pathFromChainSkeleton τ hC) hf)
    (fun _ hw hdw ↦ by
      -- A cycle `w` of the stage forms a relative cycle `(0, w)` of the stage.
      obtain ⟨u₁, hu₁, w₁, -, hdu₁, hw₁⟩ :=
        exists_mem_rowFiniteIndexFiltration_and_brownModel_fibrationComparison_add_eq τ hC p q
          (zero_mem _) hw (map_zero _) (by rw [map_zero, hdw])
      exact ⟨u₁, hu₁, w₁, hdu₁, hw₁⟩)
    (fun _ _ hdu huw ↦
      let ⟨u', _, hu', _⟩ :=
        exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq τ hC p hpC hdu
          huw
      ⟨u', hu'⟩)
    hu

end TauCeti
