/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.TopIndex
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.QuasiIso
public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Support
import TauCeti.AlgebraicTopology.Singular.Homotopy.FiberHomotopyEquiv
import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv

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
(`TauCeti.exists_sub_coefficientDifferential_mem_iff_exists_sub_brownModel_fibrationComparison_mem`,
in `TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.QuasiIso`).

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
the base. The statements here are about cubical chains of `E'`. For a Hurewicz fibration
`p : E → B` over a CW complex `B` of dimension `n` with a single `n`-cell `j`, they are carried to
the singular homology of `E`. A cubical `k`-cycle `Ψ u` of `E'` has a singular class in `H_k(E')`
(`TauCeti.singularCubicalHomologyIso`), which the projection `E' → E` carries to a class
`α ∈ H_k(E)`; the inclusion `E → E'` is a fibre homotopy equivalence over `B`, so `Ψ u` is
homologous to a chain over the preimage of the `(n - 1)`-skeleton exactly when `α` comes from
the part of `E` over that skeleton. By the singular criterion
`TauCeti.TopCat.livesOverFundamentalClass_iff_notMem_range`, `α` lives over the fundamental class
at the centre of `j` exactly when the component `u_j` is not a boundary of `C_*(F'_b)`, that is,
when its class in the homology of the fibre is nonzero
(`TauCeti.livesOverFundamentalClass_iff_notMem_range_cubicalChainModuleDifferential`). The same
criterion for a CW complex `C ⊆ B` and any class of `E` whose image in `E'` is that of `Ψ u`
(`TauCeti.livesOverFundamentalClass_iff_notMem_range_of_brownModel`), and for the classes of `E'`
for an arbitrary map `p`
(`TauCeti.livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel`), is in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.LivesOver`.

## Main results

* `TauCeti.forall_mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`: for a CW complex
  of dimension at most `n`, the image of a cycle is homologous to a chain over the preimage of
  the `(n - 1)`-skeleton exactly when its components at the `n`-cells are boundaries.
* `TauCeti.mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`: the same with a single
  `n`-cell.
* `TauCeti.livesOverFundamentalClass_iff_notMem_range_cubicalChainModuleDifferential`: for a
  Hurewicz fibration over a CW complex of dimension `n` with a single `n`-cell, the class of `E`
  corresponding to `Ψ u` lives over the fundamental class at the centre of the top cell exactly
  when the component of `u` at the top cell is not a boundary.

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

section TopCells

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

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

end TopCells

/-! ### Living over the fundamental class -/

section LivesOver

open CategoryTheory

universe w

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B}
  [CWComplex (univ : Set B)] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell (univ : Set B) n), MoorePathBetween B b (map n j 0))
  {p : C(E, B)}

/-- **The classes living over the fundamental class, through Brown's model.** Let `p : E → B` be a
Hurewicz fibration over a CW complex `B` of dimension at most `n` with a single `n`-cell `j`, and
`u` a cycle of the twisted complex of Brown's model with coefficients in the chains on the fibre,
whose image `Ψ u` under the fibration comparison is a cubical `k`-cycle `z` of the Moore-path
replacement `E'`. The class of `E` corresponding to `z`, the image under the projection `E' → E`
of its singular class, lives over the fundamental class at the centre of `j` exactly when the
component of `u` at `j` is not a boundary of the chains on the fibre. -/
theorem livesOverFundamentalClass_iff_notMem_range_cubicalChainModuleDifferential
    (hp : IsHurewiczFibration.{w} p) {n : ℕ} (hn : ∀ x : Σ k, cell (univ : Set B) k, x.1 ≤ n)
    [Subsingleton (cell (univ : Set B) n)] (j : cell (univ : Set B) n)
    {u : (Σ n, cell (univ : Set B) n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ (subset_univ _)).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    {k : ℕ} (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : (brownModel H R τ (subset_univ _)).fibrationComparison p u =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k z)) :
    LivesOverFundamentalClass (ModuleCat.of R R) p (map n j 0)
        (ContinuousMap.singularHomologyMap R k (proj p)
          ((singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv
            (((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).homologyπ
              k z))) ↔
      u ⟨n, j⟩ ∉ LinearMap.range
        (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  have hp₀ : IsHurewiczFibration.{0} p := hp.down
  -- The skeleton below the top cell, and its preimage in the Moore-path replacement.
  set A : Set B := (skeletonLT (univ : Set B) n : Set B)
  have hE' : preimageSkeleton (univ : Set B) (endpoint p) ((n : ℤ) - 1) = endpoint p ⁻¹' A := by
    rw [preimageSkeleton_def]
    simp [A]
  -- The CW complex is its `n`-skeleton.
  have hB : (skeletonLT (univ : Set B) ((n + 1 : ℕ) : ℕ∞) : Set B) = univ :=
    skeletonLT_eq_complex_of_isEmpty_cell _ (n + 1) fun m hm ↦
      ⟨fun i ↦ by have := hn ⟨m, i⟩; dsimp at this; omega⟩
  set x := (singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv
    (((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).homologyπ k z)
  -- Brown's theorem at the top cell, read in the singular homology of `E'`.
  have h1 := mem_range_iff_exists_sub_brownModel_fibrationComparison_mem τ (subset_univ _)
    (subset_univ _) hn j hu
  rw [hz, hE'] at h1
  have h2 := h1.trans
    ((exists_cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff
      (H := H)).trans
      (exists_sub_boundary_mem_supportedIn_iff_singularCubicalHomologyIso_inv_mem_range z))
  -- The inclusion `E → E'` sends the class to `x`, since it is a homotopy inverse of the
  -- projection.
  have hx : ContinuousMap.singularHomologyMap R k (fiberHomotopyEquiv hp₀).toFun
      (ContinuousMap.singularHomologyMap R k (proj p) x) = x := by
    have hH : ((incl p).comp (proj p)).Homotopic (.id _) := by
      convert (homotopyEquiv p).right_inv <;> ext <;> simp
    rw [fiberHomotopyEquiv_toFun, ← ContinuousMap.singularHomologyMap_comp,
      ContinuousMap.singularHomologyMap_eq_of_homotopic R k hH,
      ContinuousMap.singularHomologyMap_id]
  have h3 := (fiberHomotopyEquiv hp₀).mem_range_singularHomologyMap_subtypeVal_iff A
    (ContinuousMap.singularHomologyMap R k (proj p) x)
  rw [hx] at h3
  -- The singular criterion for living over the fundamental class.
  have h4 := TopCat.livesOverFundamentalClass_iff_notMem_range (E := TopCat.of E)
    (B := TopCat.of B) (p := TopCat.ofHom p) (C := univ) (D := ∅) (j := j)
    (IsHurewiczFibration.mem_serreFibrations hp) (ModuleCat.of R R) hB
    (ContinuousMap.singularHomologyMap R k (proj p) x)
  simp only [TopPair.ofSubset_map, TopCat.hom_ofHom] at h4
  rw [h2, ← h3]
  exact h4

end LivesOver

end TauCeti
