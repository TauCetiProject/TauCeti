/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Global approximation by Scott–Zhang interpolation

Let `M` be a mesh of `ℝᵈ` of dimension `d = n + 1 ≥ 2` with connected stars whose cells satisfy
`h_K ≤ σ ρ_K`, let `1 ≤ p < ∞`, `0 < k` and `s ≤ k`. For `u ∈ W^{s+1,p}` and Scott–Zhang
interpolation `I u` of degree `k`, this file proves the global approximation estimates

`∑_K ‖u - I u‖^p_{Lᵖ(K)} ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p`,
`∑_K ‖∇(u - I u)‖^p_{Lᵖ(K)} ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`,

with `C` depending only on `d, k, s, p` and `σ`
(`TauCeti.SimplicialMesh.exists_sum_rpow_le_of_isScottZhangNodeFunctional`, for any Lagrange
function whose nodal values are Scott–Zhang moments of `u`). Together with the projection property
and the preservation of zero boundary values, this gives the Scott–Zhang operator
(`TauCeti.SimplicialMesh.exists_scottZhang`). Its gradient estimate with `p = 2` is the
approximation property behind the rate `h^s` of the Lagrange finite element method in the energy
norm.

The local estimate on a cell `K` bounds the error on `K` by `C h_K^(s+1)` times the sum of the
seminorms `|u|_{s+1,p,K'}` over the patch of cells `K'` meeting `K`
(`TauCeti.SimplicialMesh.exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellDiam_pow`). In
dimension at least two, neighbouring cells have comparable diameters, so `h_K ≤ κ h_K'` on the patch
(`TauCeti.SimplicialMesh.exists_cellDiam_le_mul_cellDiam_of_inter_nonempty`). A shape-regular mesh
has bounded patches, each with at most `N` cells
(`TauCeti.SimplicialMesh.ncard_cells_inter_nonempty_le`), and the relation of meeting is symmetric,
so every cell lies in at most `N` patches. Raising the local bounds to the power `p` and summing
over the cells then counts each term at most `N` times
(`TauCeti.SimplicialMesh.sum_rpow_le_of_le_sum_inter_nonempty`).

In dimension one, neighbouring cells need not have comparable diameters. There the functionals at
the vertices are point values, so the operator acts cell by cell and the estimates are local to each
cell; that case is not treated here.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, §4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.8, (4.8.10)–(4.8.16).
-/

public section

noncomputable section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- **Global approximation by Scott–Zhang interpolation.** Let `1 ≤ p < ∞`, `0 < k`, `s ≤ k` and
`σ` be given and `d = n + 1 ≥ 2`. There is `C ≥ 0` such that on every mesh of `ℝᵈ` with connected
stars whose cells satisfy `h ≤ σ ρ`, if `L_a` are Scott–Zhang moment functionals at the global
nodes, `u ∈ W^{s+1,p}` and `v` is the Lagrange function of degree `k` with `v(a) = L_a u`, then
`∑_K ‖u - v‖^p_{Lᵖ(K)} ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p` and
`∑_K ‖∇(u - v)‖^p_{Lᵖ(K)} ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`. -/
theorem exists_sum_rpow_le_of_isScottZhangNodeFunctional (hn : 1 ≤ n) (hp : p ≠ ⊤) (hk : 0 < k)
    (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : Wkp volume M.domainOpens p (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (Wkp.firstOrder s u)) →
        let w := fun i : Fin M.numCells ↦ W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        (∑ i, ‖W1p.value (w i)‖ ^ p.toReal ≤
          C * ∑ i, ((M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal) ∧
        ∑ i, ‖W1p.gradient (w i)‖ ^ p.toReal ≤
          C * ∑ i, ((M.cell i).cellDiam ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal := by
  obtain ⟨C₀, hC₀, happrox⟩ :=
    exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellDiam_pow (n := n) hn hp hk hs σ
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (by omega : 2 ≤ n + 1) σ
  set N : ℕ := (n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊
  set D : ℝ := C₀ * κ ^ (s + 1)
  have hD : 0 ≤ D := mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans hκ) _)
  refine ⟨(N : ℝ) ^ p.toReal * D ^ p.toReal, by positivity, fun M hσ hM L hL u v hv ↦ ?_⟩
  intro w
  set U : Fin M.numCells → ℝ := fun j ↦ Wkp.seminorm (s + 1) (s + 1) le_rfl
    (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u)
  have hU (j : Fin M.numCells) (m : ℕ) : 0 ≤ (M.cell j).cellDiam ^ m * U j :=
    mul_nonneg (pow_nonneg (M.cell j).cellDiam_nonneg m) (apply_nonneg _ _)
  set P : Fin M.numCells → Finset (Fin M.numCells) := fun i ↦
    {j | ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty}
  -- As neighbouring cells have `h_K ≤ κ h_K'`, the local estimate moves onto the patch `P i`.
  have hpatch (i : Fin M.numCells) {m : ℕ} (hm : m ≤ s + 1) :
      C₀ * (M.cell i).cellDiam ^ m * ∑ j ∈ P i, U j ≤
        ∑ j ∈ P i, D * ((M.cell j).cellDiam ^ m * U j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hhj := (M.cell j).cellDiam_nonneg
    calc C₀ * (M.cell i).cellDiam ^ m * U j ≤ C₀ * (κ * (M.cell j).cellDiam) ^ m * U j := by
          gcongr
          exacts [(M.cell i).cellDiam_nonneg, hcmp M hσ hM (Finset.mem_filter.1 hj).2]
      _ ≤ C₀ * (κ ^ (s + 1) * (M.cell j).cellDiam ^ m) * U j := by
          rw [mul_pow]
          gcongr
      _ = D * ((M.cell j).cellDiam ^ m * U j) := by ring
  -- Dropping one term of the local estimate (and dividing by `h_K`) bounds value and gradient.
  have h (i : Fin M.numCells) :
      ‖W1p.value (w i)‖ + (M.cell i).cellDiam * ‖W1p.gradient (w i)‖ ≤
        (M.cell i).cellDiam * (C₀ * (M.cell i).cellDiam ^ s * ∑ j ∈ P i, U j) :=
    (happrox M hσ hM L hL u v hv i).trans_eq (by ring)
  have hval (i : Fin M.numCells) :
      ‖W1p.value (w i)‖ ≤ ∑ j ∈ P i, D * ((M.cell j).cellDiam ^ (s + 1) * U j) :=
    (le_add_of_nonneg_right (mul_nonneg (M.cell i).cellDiam_nonneg (norm_nonneg _))).trans
      ((happrox M hσ hM L hL u v hv i).trans (hpatch i le_rfl))
  have hgrad (i : Fin M.numCells) :
      ‖W1p.gradient (w i)‖ ≤ ∑ j ∈ P i, D * ((M.cell j).cellDiam ^ s * U j) :=
    (le_of_mul_le_mul_left ((le_add_of_nonneg_left (norm_nonneg _)).trans (h i))
      (M.cell i).cellDiam_pos).trans (hpatch i (Nat.le_succ s))
  -- Summing the `p`-th powers over the cells counts each patch term at most `N` times.
  have hsum {a : Fin M.numCells → ℝ} {m : ℕ} (ha : ∀ i, 0 ≤ a i)
      (hab : ∀ i, a i ≤ ∑ j ∈ P i, D * ((M.cell j).cellDiam ^ m * U j)) :
      ∑ i, a i ^ p.toReal ≤
        (N : ℝ) ^ p.toReal * D ^ p.toReal * ∑ i, ((M.cell i).cellDiam ^ m * U i) ^ p.toReal := by
    refine (M.sum_rpow_le_of_le_sum_inter_nonempty hσ ha (fun j ↦ mul_nonneg hD (hU j m)) hab
      (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))).trans_eq ?_
    simp only [Real.mul_rpow hD (hU _ m), ← Finset.mul_sum, mul_assoc, N]
  exact ⟨hsum (fun i ↦ norm_nonneg _) hval, hsum (fun i ↦ norm_nonneg _) hgrad⟩

/-- **The Scott–Zhang operator.** Let `1 ≤ p < ∞`, `0 < k`, `s ≤ k` and `σ` be given and
`d = n + 1 ≥ 2`. There is `C ≥ 0` such that every mesh of `ℝᵈ` with connected stars whose cells
satisfy `h ≤ σ ρ` has a bounded linear projection `I` of `W^{1,p}` onto its Lagrange functions of
degree `k`, preserving `W₀^{1,p}`, whose nodal values `(I u)(a) = L_a u` are given by Scott–Zhang
moment functionals `L_a`, such that for every `u ∈ W^{s+1,p}`
`∑_K ‖u - I u‖^p_{Lᵖ(K)} ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p` and
`∑_K ‖∇(u - I u)‖^p_{Lᵖ(K)} ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`. -/
theorem exists_scottZhang (hn : 1 ≤ n) (hp : p ≠ ⊤) (hk : 0 < k) (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ (I : W1p volume M.domainOpens p →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p)
        (L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p)),
        (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) ∧
        (∀ u (a : M.globalNodes k), ((M.lagrangeEquivW1p k p).symm (I u)).val a = L a u) ∧
        (∀ v : M.lagrangeSubmoduleW1p k M.domainOpens p, I v = v) ∧
        (∀ u ∈ w1p0Submodule volume M.domainOpens p,
          (I u : W1p volume M.domainOpens p) ∈ w1p0Submodule volume M.domainOpens p) ∧
        ∀ u : Wkp volume M.domainOpens p (s + 1),
          let w := fun i : Fin M.numCells ↦ W1p.restrictL (M.cellOpen_le_domainOpens i)
            (Wkp.firstOrder s u - (I (Wkp.firstOrder s u) : W1p volume M.domainOpens p))
          (∑ i, ‖W1p.value (w i)‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal) ∧
          ∑ i, ‖W1p.gradient (w i)‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal := by
  obtain ⟨C, hC, happrox⟩ := exists_sum_rpow_le_of_isScottZhangNodeFunctional hn hp hk hs σ
  refine ⟨C, hC, fun M hσ hM ↦ ?_⟩
  obtain ⟨I, L, hL, hIL, hproj, -, hzero⟩ := M.exists_scottZhangProjection (p := p) hk hp
  refine ⟨I, L, hL, hIL, hproj, fun u hu ↦ (hzero u hu).2, fun u ↦ ?_⟩
  -- `I u` is the Sobolev version of the Lagrange function with nodal values `L_a u`.
  simpa only [LinearEquiv.apply_symm_apply] using
    happrox M hσ hM L hL u _ (hIL (Wkp.firstOrder s u))

end TauCeti.SimplicialMesh
