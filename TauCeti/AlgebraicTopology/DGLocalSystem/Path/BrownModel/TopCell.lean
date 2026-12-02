/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.TopIndex
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.QuasiIso

/-!
# The component at the top cells of Brown's twisted complex

Let `C ⊆ B` be a CW complex containing the path component of `b`, `M` Brown's model of the chains
on the Moore paths from `b` built on the cells of `C` (`TauCeti.brownModel`), and `p : E → B` a
map whose Moore-path replacement `E' → B` has its end points in `C`. The fibration comparison of
`M` (`TauCeti.BrownModel.fibrationComparison`)

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,  `σ ⊗ x ↦ append_*(σ × g(x))`,

is a quasi-isomorphism from the twisted complex of `M` with coefficients in the DG local system
`C_*(F'_b)` of `p` to the chains on `E'`, and also from the coefficients carried by the cells of
dimension at most `q` to the chains over the preimage `E'_q` of the `q`-skeleton of `C` under the
end point map, for every `q` (Brown's theorem,
`TauCeti.exists_mem_rowFiniteIndexFiltration_and_brownModel_fibrationComparison_add_eq`). So `Ψ`
identifies the classes coming from the cells of dimension at most `q` with the classes of `E'`
coming from `E'_q`: a cycle `u` of the twisted complex is homologous to one carried by the cells
of dimension at most `q` exactly when `Ψ u` is homologous to a chain over `E'_q`
(`exists_sub_coefficientDifferential_mem_iff_exists_sub_brownModel_fibrationComparison_mem`).

Suppose now that every cell of `C` has dimension at most `n`, as for a closed `n`-manifold with a
CW structure. Since every twisting term of Brown's model strictly lowers the dimension of the
cells, the component `u_j ∈ C_*(F'_b)` of a cycle `u` at an `n`-cell `j` is a cycle
(`TauCeti.RowFiniteTwistingCocycle.dM_apply_eq_zero_of_coefficientDifferential_eq_zero`), and these
components decide whether the class of `Ψ u` comes from the part of `E'` over the
`(n - 1)`-skeleton: it does exactly when every `u_j` is a boundary of `C_*(F'_b)`
(`TauCeti.forall_mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`). With a single
`n`-cell `j` it does exactly when the class of the component `u_j` vanishes in the homology of
the fibre (`TauCeti.mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`).

This is the Brown-model half of the chain characterization of Barraud, Damian, Humilière and
Oancea (Proposition 2.5) of the classes of the total space living over the fundamental class of
the base. The statements here are about cubical chains of `E'`, and their transport to singular
chains of `E` is not made here. Once it is, they would combine with
`TauCeti.TopCat.livesOverFundamentalClass_iff_notMem_range`, which says in singular homology of
`E`, for a Serre fibration over a CW complex `C = B` with a single top cell, that a class lives
over the fundamental class at the centre of the top cell exactly when it does not come from the
part of `E` over the `(n - 1)`-skeleton. Together they would identify the classes living over the
fundamental class with those whose component at the top cell is nonzero in the homology of the
fibre.

## Main results

* `exists_sub_coefficientDifferential_mem_iff_exists_sub_brownModel_fibrationComparison_mem`:
  a cycle of the twisted complex is homologous to one carried by the cells of dimension at most
  `q` exactly when its image is homologous to a chain over the preimage of the `q`-skeleton.
* `TauCeti.forall_mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`: for a CW complex
  of dimension at most `n`, the image of a cycle is homologous to a chain over the preimage of
  the `(n - 1)`-skeleton exactly when its components at the `n`-cells are boundaries.
* `TauCeti.mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`: the same with a single
  `n`-cell.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.5 and Lemma 2.9.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex

namespace TauCeti

open MooreReplacement

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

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

/-- **The components at the top cells detect the classes over the lower skeleton.** Let `C` be a
CW complex of dimension at most `n` containing the path component of `b`, and `p` a map whose
Moore-path replacement has its end points in `C`. For a cycle `u` of the twisted complex of
Brown's model with coefficients in the chains on the fibre, the image `Ψ u` under the fibration
comparison is homologous to a chain over the preimage of the `(n - 1)`-skeleton of `C` exactly
when the component of `u` at every `n`-cell is a boundary of the chains on the fibre. -/
theorem forall_mem_range_iff_exists_sub_brownModel_fibrationComparison_mem
    (hpC : range (endpoint p) ⊆ C) {n : ℕ} (hn : ∀ x : Σ k, cell C k, x.1 ≤ n)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) :
    (∀ j : cell C n, u ⟨n, j⟩ ∈
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R)) ↔
      ∃ w, (brownModel H R τ hC).fibrationComparison p u -
          cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
        cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  -- Every vector is carried by the cells of dimension at most `n`.
  have htop (f : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) :
      f ∈ rowFiniteIndexFiltration (R := R) (fun x : Σ n, cell C n ↦ (x.1 : ℤ)) n := by
    rw [rowFiniteIndexFiltration_eq_top _ fun x ↦ Int.ofNat_le.2 (hn x)]
    exact Submodule.mem_top
  rw [← exists_sub_coefficientDifferential_mem_iff_exists_sub_brownModel_fibrationComparison_mem
    τ hC hpC _ hu]
  calc (∀ j : cell C n, u ⟨n, j⟩ ∈ LinearMap.range _) ↔
        ∀ x : Σ k, cell C k, (x.1 : ℤ) = n → u x ∈ LinearMap.range
          (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
        refine ⟨fun h ⟨k, j⟩ hk ↦ ?_, fun h j ↦ h ⟨n, j⟩ rfl⟩
        obtain rfl : k = n := by exact_mod_cast hk
        exact h j
    _ ↔ _ := (RowFiniteTwistingCocycle.exists_sub_coefficientDifferential_mem_iff
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ ↦ brownModel_cocycle_m_eq_zero τ hC) (htop u)).symm
    _ ↔ _ := ⟨fun ⟨v, _, hv⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, htop v, hv⟩⟩

/-- **The component at the only top cell detects the classes over the lower skeleton.** Let `C`
be a CW complex of dimension at most `n` with a single `n`-cell `j`, containing the path component
of `b`, and `p` a map whose Moore-path replacement has its end points in `C`. For a cycle `u` of
the twisted complex of Brown's model with coefficients in the chains on the fibre, the image `Ψ u`
under the fibration comparison is homologous to a chain over the preimage of the
`(n - 1)`-skeleton of `C` exactly when the component of `u` at `j` is a boundary of the chains on
the fibre. -/
theorem mem_range_iff_exists_sub_brownModel_fibrationComparison_mem
    (hpC : range (endpoint p) ⊆ C) {n : ℕ} (hn : ∀ x : Σ k, cell C k, x.1 ≤ n)
    [Subsingleton (cell C n)] (j : cell C n)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) :
    u ⟨n, j⟩ ∈
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) ↔
      ∃ w, (brownModel H R τ hC).fibrationComparison p u -
          cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
        cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  rw [← forall_mem_range_iff_exists_sub_brownModel_fibrationComparison_mem τ hC hpC hn hu]
  exact ⟨fun h j' ↦ Subsingleton.elim j j' ▸ h, fun h ↦ h j⟩

end TauCeti
