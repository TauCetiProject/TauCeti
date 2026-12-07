/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.TopIndex
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Independence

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

The same holds for every Brown model `M` at `b` whose generators have index at most `n`, with the
generators of index `n` in place of the `n`-cells, whatever the generators are: for instance the
Barraud–Cornea cocycle of a Morse function, whose generators are its critical points
(`TauCeti.BrownModel.forall_mem_range_iff_exists_sub_fibrationComparison_mem`, and
`TauCeti.BrownModel.mem_range_iff_exists_sub_fibrationComparison_mem` for a single generator of
index `n`). Indeed `M` is homologous to Brown's model of `C`, with fibration
comparisons agreeing up to homotopy along the continuation `ν` between them
(`TauCeti.BrownModel.exists_rowFiniteHomologous_fibrationComparison_sub_eq`), and the coefficients
of a cycle `u` at the generators of index `n` are boundaries exactly when those of `ν u` at the
`n`-cells are (`TauCeti.RowFiniteHomologous.forall_mem_range_iff_forall_coefficientMap_mem_range`),
since the loop chains have no elements of positive cohomological degree.

This is the Brown-model half of the chain characterization of Barraud, Damian, Humilière and
Oancea (Proposition 2.5) of the classes of the total space living over the fundamental class of
the base. The statements here are about cubical chains of `E'`. Read in singular homology, and
combined with `TauCeti.TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero`, they
identify the classes living over the fundamental class with those whose component at the top cell
is nonzero in the homology of the fibre
(`TauCeti.livesOverFundamentalClass_iff_notMem_range_of_brownModel`, in
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.LivesOver`).

## Main results

* `TauCeti.forall_mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`: for a CW complex
  of dimension at most `n`, the image of a cycle is homologous to a chain over the preimage of
  the `(n - 1)`-skeleton exactly when its components at the `n`-cells are boundaries.
* `TauCeti.mem_range_iff_exists_sub_brownModel_fibrationComparison_mem`: the same with a single
  `n`-cell.
* `TauCeti.BrownModel.forall_mem_range_iff_exists_sub_fibrationComparison_mem`: the same for every
  Brown model with generators of index at most `n`, at its generators of index `n`.
* `TauCeti.BrownModel.mem_range_iff_exists_sub_fibrationComparison_mem`: the same with a single
  generator of index `n`.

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
        (fun _ _ ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le) (htop u)).symm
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

/-! ### Every Brown model -/

namespace BrownModel

universe uP

variable {P : Type uP} {ind : P → ℤ}

include τ hC

/-- **The components at the generators of top index detect the classes over the lower skeleton,
for every Brown model.** Let `C` be a CW complex of dimension at most `n` containing the path
component of `b`, `p` a map whose Moore-path replacement has its end points in `C`, and `M` a
Brown model at `b` whose generators have index at most `n`. For a cycle `u` of the twisted complex
of `M` with coefficients in the chains on the fibre, the image `Ψ_M u` under the fibration
comparison is homologous to a chain over the preimage of the `(n - 1)`-skeleton of `C` exactly when
the component of `u` at every generator of index `n` is a boundary of the chains on the fibre. The
Moore paths `τ` from `b` to the centres of the cells are an auxiliary datum, on which the statement
does not depend. -/
theorem forall_mem_range_iff_exists_sub_fibrationComparison_mem (M : BrownModel B b H R P ind)
    (hpC : range (endpoint p) ⊆ C) {n : ℕ} (hn : ∀ x : Σ k, cell C k, x.1 ≤ n)
    (hind : ∀ x, ind x ≤ n)
    {u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) :
    (∀ x, ind x = n → u x ∈
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R)) ↔
      ∃ w, M.fibrationComparison p u -
          cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
        cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  set hF := cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R
  have h𝒜 (i : ℤ) (hi : 0 < i) := cubicalChainGrading_eq_bot (MooreLoopSpace B b) R hi
  -- Compare with Brown's model of `C`: `Ψ_M u - Ψ (ν u) = ∂ (K u)` for the cycle `u`.
  obtain ⟨η, K, hK⟩ := M.exists_rowFiniteHomologous_fibrationComparison_sub_eq
    (brownModel H R τ hC) p
  have hKu := hK u
  rw [hu, map_zero, add_zero, sub_eq_iff_eq_add] at hKu
  have hνu :
      (brownModel H R τ hC).cocycle.coefficientDifferential hF (η.ν.coefficientMap u) = 0 := by
    rw [η.ν.coefficientMap_differential hF, hu, map_zero]
  rw [η.forall_mem_range_iff_forall_coefficientMap_mem_range hF
      (fun _ _ ↦ M.cocycle_m_eq_zero_of_le)
      (fun _ _ ↦ (brownModel _ _ τ hC).cocycle_m_eq_zero_of_le)
      (fun _ _ ↦ η.ν.ν_eq_zero_of_lt_of_nonpos h𝒜) (fun _ _ ↦ η.ν'.ν_eq_zero_of_lt_of_nonpos h𝒜)
      hind (fun x ↦ Int.ofNat_le.2 (hn x)) hu]
  refine Iff.trans ⟨fun h j ↦ h ⟨n, j⟩ rfl, fun h ⟨k, j⟩ hk ↦ ?_⟩
    ((forall_mem_range_iff_exists_sub_brownModel_fibrationComparison_mem τ hC hpC hn hνu).trans
      ⟨fun ⟨w, hw⟩ ↦ ⟨w + K u, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w - K u, ?_⟩⟩)
  · obtain rfl : k = n := by exact_mod_cast hk
    exact h j
  -- The two images differ by the boundary `∂ (K u)`.
  · rw [hKu]
    convert hw using 1
    rw [map_add]
    abel
  · rw [hKu] at hw
    convert hw using 1
    rw [map_sub]
    abel

/-- **The component at the only generator of top index detects the classes over the lower
skeleton, for every Brown model.** Let `C` be a CW complex of dimension at most `n` containing
the path component of `b`, `p` a map whose Moore-path replacement has its end
points in `C`, and `M` a Brown model at `b` whose generators have index at most `n`, with a single
generator `x` of index `n`. For a cycle `u` of the twisted complex of `M` with coefficients in the
chains on the fibre, the image `Ψ_M u` under the fibration comparison is homologous to a chain
over the preimage of the `(n - 1)`-skeleton of `C` exactly when the component of `u` at `x` is a
boundary of the chains on the fibre. -/
theorem mem_range_iff_exists_sub_fibrationComparison_mem (M : BrownModel B b H R P ind)
    (hpC : range (endpoint p) ⊆ C) {n : ℕ} (hn : ∀ x : Σ k, cell C k, x.1 ≤ n)
    (hind : ∀ x, ind x ≤ n) {x : P} (hx : ind x = n) (hxu : ∀ x', ind x' = n → x' = x)
    {u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) :
    u x ∈ LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) ↔
      ∃ w, M.fibrationComparison p u -
          cubicalChainModuleDifferential (MooreReplacement p) H R w ∈
        cubicalChainModuleSupportedIn H R (preimageSkeleton C (endpoint p) ((n : ℤ) - 1)) := by
  rw [← M.forall_mem_range_iff_exists_sub_fibrationComparison_mem τ hC hpC hn hind hu]
  exact ⟨fun h x' hx' ↦ hxu x' hx' ▸ h, fun h ↦ h x hx⟩

end BrownModel

end TauCeti
