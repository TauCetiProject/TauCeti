/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Cellwise stability of Scott–Zhang interpolation

Let `L_a` be Scott–Zhang moment functionals at the global nodes of a mesh of `ℝᵈ`
(`d = n + 1`), of positive degree `k` and finite exponent `p`, and let `v` be the Lagrange
function with nodal values `v(a) = L_a u` for `u ∈ W^{1,p}`. Its Sobolev version is the image of
`u` under the Scott–Zhang projection of `TauCeti.SimplicialMesh.exists_scottZhangProjection`.
This file proves the local `W^{1,p}` stability of this interpolation on a cell `K`,

`‖v‖_{Lᵖ(K)} + h_K ‖∇v‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} (h_K / h_K') ^ (d/p)
  (‖u‖_{Lᵖ(K')} + h_K' ‖∇u‖_{Lᵖ(K')})`,

where the sum runs over the cells `K'` meeting `K`, and `C` depends only on `d, k, p` and the
shape bound `σ` of those cells (`TauCeti.SimplicialMesh.exists_norm_restrictL_lagrangeEquivW1p_le`).
On meshes of dimension at least two with connected stars, neighbouring cells have comparable
diameters, the ratios `h_K / h_K'` are bounded, and the bound has no ratios
(`TauCeti.SimplicialMesh.exists_norm_restrictL_lagrangeEquivW1p_le_of_hasConnectedStars`).

The proof combines two scaled estimates. On `K`, `v` is a polynomial `q` of degree at most `k`,
and a polynomial whose values at the Lagrange nodes of `K` are at most `B` has
`‖q‖_{Lᵖ(K)} + h_K ‖∇q‖_{Lᵖ(K)} ≤ C h_K ^ (d/p) B`
(`TauCeti.exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le`). The value of `q` at
a node `a` is `L_a u`, and `|L_a u| ≤ C h_K' ^ (-d/p) (‖u‖_{Lᵖ(K')} + h_K' ‖∇u‖_{Lᵖ(K')})` on a
cell `K'` containing `a` (`TauCeti.SimplicialMesh.exists_abs_le_of_isScottZhangNodeFunctional`),
which therefore meets `K`.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, (4.1)–(4.3).
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.8, the display before (4.8.9).
-/

public section

noncomputable section

open Affine MeasureTheory Set
open scoped ENNReal Gradient

namespace TauCeti

variable {d : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **First-order stability of polynomials with bounded nodal values** on shape-regular cells.
Let `1 ≤ p ≤ ∞`. For every real `σ` there is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ`
with `h_K ≤ σ ρ_K`, every `w ∈ W^{1,p}(int K)` represented by a polynomial `q` of degree at most
`k` whose values at the Lagrange nodes of degree `k` are at most `B` in absolute value satisfies
`‖w‖_{Lᵖ} + h_K ‖∇w‖_{Lᵖ} ≤ C h_K ^ (d/p) B`. -/
theorem exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (w : W1p volume K.cellOpen p)
        {q : EuclideanSpace ℝ (Fin d) → ℝ}, q ∈ polynomialsDegLE (Fin d) k →
        ⇑(W1p.value w) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] q →
        ∀ {B : ℝ}, (∀ α, |q (K.node k α)| ≤ B) →
          ‖W1p.value w‖ + K.cellDiam * ‖W1p.gradient w‖ ≤
            C * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
  obtain ⟨C₀, hC₀, hC₀K⟩ := exists_eLpNorm_iteratedFDeriv_le_of_forall_abs_node_le (d := d)
    (p := p) σ k 0
  obtain ⟨C₁, hC₁, hC₁K⟩ := exists_eLpNorm_iteratedFDeriv_le_of_forall_abs_node_le (d := d)
    (p := p) σ k 1
  refine ⟨C₀ + C₁, by positivity, fun K hK w q hq hw B hB ↦ ?_⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary _))
  have hh : 0 < K.cellDiam := K.cellDiam_pos
  have hsub : volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d))) ≤
      volume.restrict K.closedInterior :=
    Measure.restrict_mono K.cellOpen_subset_closedInterior le_rfl
  have hqd := contDiff_of_mem_polynomialsDegLE (n := 1) hq
  have hqc (m : ℕ) : Continuous (iteratedFDeriv ℝ m q) :=
    (contDiff_of_mem_polynomialsDegLE hq).continuous_iteratedFDeriv le_top
  -- The `Lᵖ` norm of the value is the order-zero estimate.
  have hvalue : ‖W1p.value w‖ ≤ C₀ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc eLpNorm (W1p.value w) p (volume.restrict (K.cellOpen : Set _))
        = eLpNorm (iteratedFDeriv ℝ 0 q) p (volume.restrict (K.cellOpen : Set _)) :=
          eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (hqc 0).aestronglyMeasurable
            (hw.mono fun x hx ↦ by rw [hx, norm_iteratedFDeriv_zero])
      _ ≤ eLpNorm (iteratedFDeriv ℝ 0 q) p (volume.restrict K.closedInterior) :=
          eLpNorm_mono_measure _ hsub
      _ ≤ _ := by simpa only [Nat.cast_zero, sub_zero] using hC₀K K hK hq hB
  -- The `Lᵖ` norm of the weak gradient is the order-one estimate.
  have hgrad : K.cellDiam * ‖W1p.gradient w‖ ≤ C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
    have h : ‖W1p.gradient w‖ ≤ C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal - 1) * B := by
      rw [Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg hh.le _)) hB₀) ?_
      calc eLpNorm (W1p.gradient w) p (volume.restrict (K.cellOpen : Set _))
          = eLpNorm (iteratedFDeriv ℝ 1 q) p (volume.restrict (K.cellOpen : Set _)) :=
            eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (hqc 1).aestronglyMeasurable
              ((W1p.gradient_ae_eq_of_contDiffOn w hqd.contDiffOn hw).mono
              fun x hx ↦ by rw [hx, norm_iteratedFDeriv_one, norm_gradient_eq_norm_fderiv])
        _ ≤ eLpNorm (iteratedFDeriv ℝ 1 q) p (volume.restrict K.closedInterior) :=
            eLpNorm_mono_measure _ hsub
        _ ≤ _ := by simpa only [Nat.cast_one] using hC₁K K hK hq hB
    calc K.cellDiam * ‖W1p.gradient w‖
        ≤ K.cellDiam * (C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal - 1) * B) :=
          mul_le_mul_of_nonneg_left h hh.le
      _ = C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := by
          rw [Real.rpow_sub_one hh.ne']
          field_simp
  calc ‖W1p.value w‖ + K.cellDiam * ‖W1p.gradient w‖
      ≤ C₀ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B +
          C₁ * K.cellDiam ^ ((d : ℝ) / p.toReal) * B := add_le_add hvalue hgrad
    _ = _ := by ring

namespace SimplicialMesh

variable {n k : ℕ}

open scoped Classical in
/-- **Cellwise stability of Scott–Zhang interpolation.** Let `1 ≤ p < ∞`, `0 < k` and `σ` be
given and `d = n + 1`. There is `C ≥ 0` with the following property. Let `L_a` be Scott–Zhang
moment functionals at the global nodes of a mesh of `ℝᵈ`, `u ∈ W^{1,p}` and `v` the Lagrange
function of degree `k` with nodal values `v(a) = L_a u`, so that the Sobolev version of `v` is
the image of `u` under the projection of `TauCeti.SimplicialMesh.exists_scottZhangProjection`.
On every cell `K` such that `K` and all cells meeting it satisfy `h ≤ σ ρ`,
`‖v‖_{Lᵖ(K)} + h_K ‖∇v‖_{Lᵖ(K)}` is at most `C` times the sum over the cells `K'` meeting `K` of
`(h_K / h_K') ^ (d/p) (‖u‖_{Lᵖ(K')} + h_K' ‖∇u‖_{Lᵖ(K')})`. -/
theorem exists_norm_restrictL_lagrangeEquivW1p_le (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1))
      (L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p)),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) →
      ∀ i : Fin M.numCells,
        (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)
        ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
          C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            ((M.cell i).cellDiam / (M.cell j).cellDiam) ^ ((n + 1) * (1 / p).toReal) *
              (‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ +
                (M.cell j).cellDiam *
                  ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖) := by
  obtain ⟨C₁, hC₁, hnode⟩ := exists_abs_le_of_isScottZhangNodeFunctional (n := n) hp k σ
  obtain ⟨C₂, hC₂, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := n + 1) (p := p) σ k
  refine ⟨C₂ * C₁, by positivity, fun M L hL u v hv i hshape ↦ ?_⟩
  set e : ℝ := (n + 1) * (1 / p).toReal with he
  set K := M.cell i
  set N : Fin M.numCells → ℝ := fun j ↦
    ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ +
      (M.cell j).cellDiam * ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖
  set S := Finset.univ.filter fun j ↦ (K.closedInterior ∩ (M.cell j).closedInterior).Nonempty
  have hN (j : Fin M.numCells) : 0 ≤ N j :=
    add_nonneg (norm_nonneg _) (mul_nonneg (M.cell j).cellDiam_nonneg (norm_nonneg _))
  have hterm (j : Fin M.numCells) : 0 ≤ (M.cell j).cellDiam ^ (-e) * N j :=
    mul_nonneg (Real.rpow_nonneg (M.cell j).cellDiam_nonneg _) (hN j)
  -- On `K`, `v` is its cell polynomial `q`.
  set q := M.cellPolynomial k i v
  -- Each nodal value of `q` is a Scott–Zhang moment, bounded on a cell meeting `K`.
  have hB (α : LatticeIndex (n + 1) k) :
      |(q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K.node k α)| ≤
        C₁ * ∑ j ∈ S, (M.cell j).cellDiam ^ (-e) * N j := by
    have hα := K.node_mem_closedInterior hk α
    let a : M.globalNodes k := ⟨K.node k α, M.range_node_subset_globalNodes k i (mem_range_self α)⟩
    rw [← M.eqOn_cellPolynomial k v i hα, show K.node k α = a.val from rfl, hv a]
    obtain ⟨j, haj, hj⟩ := hnode M (hL a)
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val, hα, haj⟩
    refine (hj (hshape j ⟨a.val, hα, haj⟩) u).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ (M.cell j).cellDiam ^ (-e) * N j)
        (fun j _ ↦ hterm j) hjS) hC₁
  have hpe : ((n + 1 : ℕ) : ℝ) / p.toReal = e := by
    rw [he, ENNReal.toReal_div, ENNReal.toReal_one]
    push_cast
    ring
  have h := hpoly K (hshape i ⟨_, (M.cell i).node_mem_closedInterior hk
      (Classical.arbitrary _), (M.cell i).node_mem_closedInterior hk (Classical.arbitrary _)⟩)
    _ q.property (M.value_restrictL_ae_cellPolynomial v (M.value_lagrangeEquivW1p_ae v) i) hB
  rw [hpe] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.div_rpow K.cellDiam_nonneg (M.cell j).cellDiam_nonneg, div_eq_mul_inv,
    ← Real.rpow_neg (M.cell j).cellDiam_nonneg]
  ring

open scoped Classical in
/-- **Cellwise stability of Scott–Zhang interpolation on meshes with connected stars.** Let
`1 ≤ p < ∞`, `0 < k` and `σ` be given and `d = n + 1 ≥ 2`. There is `C ≥ 0` such that on every
mesh of `ℝᵈ` with connected stars whose cells satisfy `h ≤ σ ρ`, if `L_a` are Scott–Zhang moment
functionals at the global nodes, `u ∈ W^{1,p}` and `v` is the Lagrange function of degree `k`
with `v(a) = L_a u`, then on every cell `K`,
`‖v‖_{Lᵖ(K)} + h_K ‖∇v‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} (‖u‖_{Lᵖ(K')} + h_K' ‖∇u‖_{Lᵖ(K')})`.
The ratios of diameters in `TauCeti.SimplicialMesh.exists_norm_restrictL_lagrangeEquivW1p_le`
are bounded since neighbouring cells have comparable diameters. -/
theorem exists_norm_restrictL_lagrangeEquivW1p_le_of_hasConnectedStars (hn : 1 ≤ n)
    (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) →
      ∀ i : Fin M.numCells,
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)
        ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
          C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            (‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ +
              (M.cell j).cellDiam *
                ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖) := by
  obtain ⟨C, hC, hstab⟩ := exists_norm_restrictL_lagrangeEquivW1p_le (n := n) hp hk σ
  set e : ℝ := (n + 1) * (1 / p).toReal
  set κ : ℝ := σ ^ (⌊(1 + 2 * σ) ^ (n + 1)⌋₊ - 1)
  refine ⟨C * max κ 0 ^ e, by positivity, fun M hσ hM L hL u v hv i ↦ ?_⟩
  refine (hstab M L hL u v hv i fun j _ ↦ hσ j).trans ?_
  rw [mul_assoc, Finset.mul_sum (a := max κ 0 ^ e)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hC
  have hij := (Finset.mem_filter.mp hj).2
  have hratio : (M.cell i).cellDiam / (M.cell j).cellDiam ≤ max κ 0 :=
    (div_le_iff₀ (M.cell j).cellDiam_pos).mpr
      ((M.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty (by omega) hσ hM hij).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.cell j).cellDiam_nonneg))
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg (M.cell i).cellDiam_nonneg (M.cell j).cellDiam_nonneg) hratio
      (by positivity))
    (add_nonneg (norm_nonneg _) (mul_nonneg (M.cell j).cellDiam_nonneg (norm_nonneg _)))

end SimplicialMesh

end TauCeti
