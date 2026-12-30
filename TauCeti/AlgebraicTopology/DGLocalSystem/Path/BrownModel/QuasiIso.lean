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
import TauCeti.LinearAlgebra.Finsupp.Supported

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

* `TauCeti.BrownModel.fibrationComparison_mapDomain_sub_coefficientPairing_mem`: on the
  coefficients of generators whose images agree with the chains of the `n`-cells, the fibration
  comparison is the pairing with those chains, modulo the `(n - 1)`-skeleton.
* `TauCeti.exists_mapRange_eq_and_coefficientPairing_cellPathChain_add_differential_sub_mem`: the
  pairing of coefficients with the chains of the cells of one dimension is a quasi-isomorphism onto
  the graded piece of the skeletal filtration, for a CW complex relative to a base.
* `TauCeti.BrownModel.isRelativeQuasiIso_fibrationComparison`:
  the fibration comparison of a Brown model whose generators of one index are the cells of one
  dimension is a quasi-isomorphism on that graded piece of the filtrations.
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

universe u

namespace TauCeti

open MooreReplacement

section Cell

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C D : Set B}
  [RelCWComplex C D] {H : Type*} {R : Type u} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (p : C(E, B))

/-- **The cells of one dimension.** For the cells of dimension `n` of a CW complex `C` relative to a
base `D`, every relative cycle `(c, w)` of the pairing of coefficients with the chains of the cells,
with `w` over the `n`-skeleton, is a relative boundary modulo the `(n - 1)`-skeleton, which is the
chains over `D` when `n = 0`: the zero-cells and the cells of positive dimension, treated
separately. -/
theorem exists_mapRange_eq_and_coefficientPairing_cellPathChain_add_differential_sub_mem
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

/-- **The fibration comparison on the cells of one dimension.** Let `M` be a Brown model at `b`
and `ι` a map from the `n`-cells of `C` to its generators such that the image of `ι j` agrees with
the chain of the cell `TauCeti.cellPathChain τ n j` modulo the chains over the `(n - 1)`-skeleton.
On the coefficients carried by the generators `ι j`, the fibration comparison of `M` is the pairing
with the chains of the cells, modulo the chains over the preimage of the `(n - 1)`-skeleton. -/
theorem BrownModel.fibrationComparison_mapDomain_sub_coefficientPairing_mem {P : Type*}
    {ind : P → ℤ} (M : BrownModel B b H R P ind) {n : ℕ} {ι : cell C n → P}
    (hι : ∀ j, M.comparison (ι j) - cellPathChain H R τ n j ∈
      pathFromChainSkeleton b C H R ((n : ℤ) - 1))
    (c : cell C n →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
    M.fibrationComparison p (mapDomain ι c) -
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
      (mem_pathFromChainSkeleton.1 (hι j))
    simpa [mem_preimageSkeleton_iff, MoorePathFrom.endpoint_apply] using hδ

/-- **The graded pieces of the skeletal filtrations.** Let `M` be a Brown model at `b` on
generators `P`, filtered by an index `φ : P → ℤ` such that the image of every generator `x` lies
over the `φ x`-skeleton of `C`, and let `ι` be an injection from the `n`-cells of `C` onto the
generators of index `n`, such that

* the image of `ι j` agrees with the chain of the cell `TauCeti.cellPathChain τ n j` modulo the
  chains over the `(n - 1)`-skeleton;
* the row of a generator of index at most `n` involves generators of index `< n` only.

Then the fibration comparison of `M` is a quasi-isomorphism from the coefficients carried by the
generators of index at most `n` to the chains over the `n`-skeleton, modulo the generators of index
at most `n - 1` and the chains over the `(n - 1)`-skeleton. -/
theorem BrownModel.isRelativeQuasiIso_fibrationComparison
    {P : Type*} {ind : P → ℤ} (M : BrownModel B b H R P ind) {φ : P → ℤ}
    (hMφ : ∀ x, M.comparison x ∈ pathFromChainSkeleton b C H R (φ x)) {n : ℕ} {ι : cell C n → P}
    (hι : Function.Injective ι) (hφ : ∀ x, φ x = n ↔ x ∈ range ι)
    (hcell : ∀ j, M.comparison (ι j) - cellPathChain H R τ n j ∈
      pathFromChainSkeleton b C H R ((n : ℤ) - 1))
    (hm : ∀ x y, φ x ≤ n → (n : ℤ) ≤ φ y → M.cocycle.m x y = 0) :
    IsRelativeQuasiIso (M.fibrationComparison p)
      (M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R))
      (cubicalChainModuleDifferential (MooreReplacement p) H R)
      (rowFiniteIndexFiltration φ ((n : ℤ) - 1)) (rowFiniteIndexFiltration φ n)
      (cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)))
      (cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n)) := by
  have hφι (j : cell C n) : φ (ι j) = n := (hφ _).2 ⟨j, rfl⟩
  -- Read on coefficients on the cells of dimension `n`, the comparison is the pairing with the
  -- chains of the cells.
  have hΨ := M.fibrationComparison_mapDomain_sub_coefficientPairing_mem τ p hcell
  have hΨN (u) (hu : u ∈ rowFiniteIndexFiltration (R := R) φ ((n : ℤ) - 1)) :=
    M.fibrationComparison_mem_cubicalChainModuleSupportedIn p hMφ hu
  simp only [rowFiniteIndexFiltration_eq_supported] at hΨN ⊢
  refine isRelativeQuasiIso_iff.2 fun u hu w hw hDu huw ↦
    exists_sub_mem_supported_and_add_sub_mem_of_mapDomain R hι (fun j ↦ (hφι j).le)
      (fun j hj ↦ ?_) (fun x hx ↦ ?_)
      (fun v hv ↦ RowFiniteTwistingCocycle.coefficientDifferential_sub_mapRange_mem_supported _ _
        (fun x hx y hy ↦ hm x y hx ?_) hv)
      hΨN (fun c hc w hw hcw ↦ ?_) hu hw hDu huw
  · rw [mem_ofPred_eq, hφι] at hj
    omega
  · exact (le_iff_eq_or_lt.1 hx).imp (hφ x).1 fun h ↦ Int.le_sub_one_of_lt h
  · rw [mem_ofPred_eq] at hy
    omega
  · obtain ⟨c', w', hw', hc', hcw'⟩ :=
      exists_mapRange_eq_and_coefficientPairing_cellPathChain_add_differential_sub_mem τ p n c w hc
        hw (by simpa using sub_mem hcw (hΨ c))
    refine ⟨c', w', hw', hc', ?_⟩
    convert add_mem hcw' (hΨ c') using 1
    abel

end Cell

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type u} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

variable (p) in
/-- **The graded pieces of the skeletal filtrations.** For Brown's model of a CW complex, the
fibration comparison is a quasi-isomorphism from the coefficients carried by the cells of dimension
at most `n` to the chains over the `n`-skeleton, modulo the cells of dimension at most `n - 1` and
the chains over the `(n - 1)`-skeleton. -/
private theorem isRelativeQuasiIso_brownModel_fibrationComparison (n : ℕ) :
    IsRelativeQuasiIso ((brownModel H R τ hC).fibrationComparison p)
      ((brownModel H R τ hC).cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R))
      (cubicalChainModuleDifferential (MooreReplacement p) H R)
      (rowFiniteIndexFiltration (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) ((n : ℤ) - 1))
      (rowFiniteIndexFiltration (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) n)
      (cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)))
      (cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) n)) :=
  (brownModel H R τ hC).isRelativeQuasiIso_fibrationComparison τ p
    (brownModel_comparison_mem_pathFromChainSkeleton τ hC) sigma_mk_injective
    (fun _ ↦ by rw [range_sigmaMk, mem_preimage, mem_singleton_iff, Nat.cast_inj])
    (fun j ↦ brownModel_comparison_sub_cellPathChain_mem_pathFromChainSkeleton τ hC ⟨n, j⟩)
    fun _ _ hx hy ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le (hx.trans hy)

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
      (fun k hk ↦ by
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) - 1 := ⟨(k + 1).toNat, by omega⟩
        rw [sub_add_cancel]
        exact isRelativeQuasiIso_brownModel_fibrationComparison τ hC p n)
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
    (fun q hq ↦ by
      lift q to ℕ using hq
      exact isRelativeQuasiIso_brownModel_fibrationComparison τ hC p q)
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
