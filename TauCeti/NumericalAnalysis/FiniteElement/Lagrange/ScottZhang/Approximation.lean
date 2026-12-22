/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Approximation by Scott–Zhang interpolation

On a mesh of `ℝᵈ`, `d = n + 1`, with connected stars and cells satisfying `h_K ≤ σ ρ_K`, let `I` be
Scott–Zhang interpolation of positive degree `k` on `W^{1,p}`, `1 ≤ p < ∞`. This file proves its
approximation estimates for `u ∈ W^{s+1,p}`, `s ≤ k`, with constants depending only on `d`, `k`,
`p` and `σ`:

* on one cell
  (`TauCeti.SimplicialMesh.exists_norm_value_sub_le_and_norm_gradient_sub_le`),
  `‖u - I u‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} h_K'^(s+1) |u|_{s+1,p,K'}` and
  `‖∇(u - I u)‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} h_K'^s |u|_{s+1,p,K'}`;
* summed over the mesh (`TauCeti.SimplicialMesh.exists_scottZhang`),
  `∑_K ‖u - I u‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p` and
  `∑_K ‖∇(u - I u)‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`,
  for a bounded projection onto the Lagrange space that preserves `W₀^{1,p}`.

Unlike nodal interpolation, `I` needs no point values of `u`, so the estimates hold whatever the
dimension. With Céa's lemma they give convergence rates of the finite element method.

## Proof

The textbook proof approximates `u` by one polynomial on the whole patch of cells meeting `K`, which
needs a Bramble–Hilbert lemma on patches. Here each cell `K'` has its own polynomial `q_{K'}` from
the Bramble–Hilbert lemma on `K'`. The two polynomials on cells sharing a facet are compared at a
point `a` of the facet: `q(a)` is the integral over the facet of `q` against a reproducing weight,
and the traces of `u` from the two sides agree, so `q_K(a) - q_{K'}(a)` is a moment of the traces of
`u - q_K` and `u - q_{K'}`. The nodal functional `L_a` reproduces polynomials, which bounds
`L_a u - q_{K₀}(a)` for its own cell `K₀`, and walking through the star of `a` across shared facets
from `K₀` to `K` bounds `L_a u - q_K(a)`. These are the nodal values of `I u - q_K` on `K`.

In dimension one the diameters of neighbouring cells need not be comparable, but there `L_a` is
evaluation at `a` and may be taken from the cell `K` itself, so no other cell enters.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, Section 4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 4.8, (4.8.7)–(4.8.16).
-/

public section

noncomputable section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (M : SimplicialMesh (n + 1))

/-! ### Global polynomials and the scaled norm on a cell -/

/-- A global polynomial, cut off outside the mesh region, as a Lagrange function. -/
private theorem exists_lagrangeSpace_eqOn (q : polynomialsDegLE (Fin (n + 1)) k) :
    ∃ v : M.lagrangeSpace k, ∀ i, EqOn (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) q
      (M.cell i).closedInterior :=
  M.exists_mem_lagrangeSpace_of_compatible k (fun _ ↦ q) fun _ _ ↦ eqOn_refl _ _

variable (p) in
/-- The class in `W^{1,p}` of the open mesh domain of a global polynomial. -/
private def polyW1p (q : polynomialsDegLE (Fin (n + 1)) k) : W1p volume M.domainOpens p :=
  M.lagrangeEquivW1p k p (M.exists_lagrangeSpace_eqOn q).choose

private theorem value_restrictL_polyW1p_ae (q : polynomialsDegLE (Fin (n + 1)) k)
    (i : Fin M.numCells) :
    W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) (M.polyW1p p q)) =ᵐ[
      volume.restrict ((M.cell i).cellOpen : Set _)] q := by
  have h := M.value_restrictL_ae_cellPolynomial _
    (M.value_lagrangeEquivW1p_ae (p := p) (M.exists_lagrangeSpace_eqOn q).choose) i
  rwa [(M.cellPolynomial_eq_iff k _ i q).2 ((M.exists_lagrangeSpace_eqOn q).choose_spec i)] at h

/-- The scaled norm `‖u‖_{Lᵖ(K)} + h_K ‖∇u‖_{Lᵖ(K)}` on the cell `i`. -/
private def cellNorm (i : Fin M.numCells) (u : W1p volume M.domainOpens p) : ℝ :=
  ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ +
    (M.cell i).cellDiam * ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖

variable {M}

private theorem cellNorm_nonneg (i : Fin M.numCells) (u : W1p volume M.domainOpens p) :
    0 ≤ M.cellNorm i u :=
  add_nonneg (norm_nonneg _) (mul_nonneg (M.cell i).cellDiam_nonneg (norm_nonneg _))

private theorem cellNorm_sub_le (i : Fin M.numCells) (u v w : W1p volume M.domainOpens p) :
    M.cellNorm i (u - v) ≤ M.cellNorm i (u - w) + M.cellNorm i (v - w) := by
  have h : u - v = (u - w) - (v - w) := (sub_sub_sub_cancel_right u v w).symm
  have hv := norm_sub_le (W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) (u - w)))
    (W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) (v - w)))
  have hg := norm_sub_le (W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (u - w)))
    (W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (v - w)))
  rw [← map_sub, ← map_sub, ← h] at hv
  rw [← map_sub, ← map_sub, ← h] at hg
  have := mul_le_mul_of_nonneg_left hg (M.cell i).cellDiam_nonneg
  simp only [cellNorm]
  linarith

/-! ### Estimates at one node -/

/-- **Bramble–Hilbert for the scaled norm.** For `s ≤ k`, on a shape-regular cell a `W^{s+1,p}`
function is within `C h_K^(s+1) |u|_{s+1,p,K}` of a polynomial of degree at most `k` in the
scaled norm. -/
private theorem exists_cellNorm_sub_polyW1p_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ k, ∀ (M : SimplicialMesh (n + 1)) (i : Fin M.numCells),
      (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      ∀ u : Wkp volume M.domainOpens p (s + 1), ∃ q : polynomialsDegLE (Fin (n + 1)) k,
        M.cellNorm i (Wkp.firstOrder s u - M.polyW1p p q) ≤ C * ((M.cell i).cellDiam ^ (s + 1) *
          Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) := by
  choose C hC hBH using fun s ↦ exists_bramble_hilbert_of_cellDiam_le (d := n + 1) (p := p) σ s
  refine ⟨∑ s ∈ Finset.range (k + 1), 2 * C s,
    Finset.sum_nonneg fun s _ ↦ mul_nonneg zero_le_two (hC s), fun s hs M i hi u ↦ ?_⟩
  obtain ⟨q, hq, w, hw, hwj⟩ := hBH s (M.cell i) hi
    (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)
  refine ⟨⟨q, polynomialsDegLE_mono _ hs hq⟩, ?_⟩
  -- The remainder on the cell is the first-order part of `w`.
  have hfirst : W1p.restrictL (M.cellOpen_le_domainOpens i) (Wkp.firstOrder s u -
      M.polyW1p p ⟨q, polynomialsDegLE_mono _ hs hq⟩) = Wkp.firstOrder s w := by
    refine W1p.ext_value_ae ?_
    rw [map_sub]
    filter_upwards [W1p.value_sub_ae (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (Wkp.firstOrder s u)) (W1p.restrictL (M.cellOpen_le_domainOpens i)
        (M.polyW1p p ⟨q, polynomialsDegLE_mono _ hs hq⟩)), hw,
      M.value_restrictL_polyW1p_ae (p := p) ⟨q, polynomialsDegLE_mono _ hs hq⟩ i,
      W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) (Wkp.firstOrder s u),
      Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) (s + 1) u] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.sub_apply, h₃, h₄, Wkp.value_firstOrder, Wkp.value_firstOrder, h₂, h₅]
  have h₀ := hwj 0 (Nat.zero_le _)
  have h₁ := hwj 1 (by omega)
  rw [Wkp.seminorm_zero_apply, Nat.sub_zero] at h₀
  rw [Wkp.seminorm_one_apply, Nat.add_sub_cancel] at h₁
  have h₁' := mul_le_mul_of_nonneg_left h₁ (M.cell i).cellDiam_nonneg
  rw [cellNorm, hfirst, Wkp.value_firstOrder]
  refine (add_le_add h₀ h₁').trans ?_
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun s ↦ 2 * C s) (fun s _ ↦ mul_nonneg zero_le_two (hC s))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    (mul_nonneg (pow_nonneg (M.cell i).cellDiam_nonneg _) (apply_nonneg _ _)))

/-- **Neighbouring polynomials at a node.** If the polynomials `q` and `r` approximate `u` on two
shape-regular cells sharing a facet, their values at a point of that facet differ by at most the
two scaled errors. The value of each is its moment against a reproducing weight on the facet, and
the traces of `u` from the two sides agree. -/
private theorem exists_abs_sub_le_of_neighborFacet (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) {i j : Fin M.numCells} {a b : Fin (n + 2)},
      M.neighborFacet i a = some (j, b) → (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball →
      ∀ (u : W1p volume M.domainOpens p) (q r : polynomialsDegLE (Fin (n + 1)) k),
      ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior, |q.val x - r.val x| ≤
        C * ((M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellNorm i (u - M.polyW1p p q) +
          (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellNorm j (u - M.polyW1p p r)) := by
  obtain ⟨C, hC, hmoment⟩ := exists_abs_setIntegral_mul_facetTrace_le (n := n) hp k σ
  refine ⟨C, hC, fun M i j a b hab hi hj u q r x hx ↦ ?_⟩
  obtain ⟨g, hg, T, hT, hrep, -⟩ := (M.cell i).exists_polynomial_facet_moment_functional
    (μ := volume) finrank_euclideanSpace_fin hp a k hx
  have hFF := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hab
  have hint (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hf : f ∈ polynomialsDegLE (Fin (n + 1)) k) :
      ∫ y in ((M.cell i).faceOpposite a).closedInterior, g y * f y ∂μHE[n] = f x := by
    have hv := M.value_restrictL_polyW1p_ae (p := p) ⟨f, hf⟩ i
    rw [← hrep f hf _ hv, hT]
    exact integral_congr_ae ((M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin
      hp a (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn hv).symm.mul_left
  let R (w : W1p volume M.domainOpens p) := T (W1p.restrictL (M.cellOpen_le_domainOpens i) w)
  -- The moments of the two errors, taken from the respective cells.
  have h₁ : |R (u - M.polyW1p p q)| ≤ C * (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
      M.cellNorm i (u - M.polyW1p p q) := by
    rw [show R (u - M.polyW1p p q) = _ from hT _]
    exact hmoment _ hi a hx hg hint _
  have h₂ : |R (u - M.polyW1p p r)| ≤ C * (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
      M.cellNorm j (u - M.polyW1p p r) := by
    rw [show R (u - M.polyW1p p r) = _ from hT _,
      M.setIntegral_mul_facetTrace_eq_of_neighborFacet hp hab]
    exact hmoment _ hj b (hFF ▸ hx) hg (hFF ▸ hint) _
  -- Their difference is the moment of `r - q`.
  have h₃ : R (u - M.polyW1p p r) - R (u - M.polyW1p p q) = q.val x - r.val x := by
    rw [← map_sub, ← map_sub, sub_sub_sub_cancel_left, map_sub]
    refine hrep (q.val - r.val) (sub_mem q.property r.property) _ ?_
    filter_upwards [W1p.value_sub_ae (W1p.restrictL (M.cellOpen_le_domainOpens i) (M.polyW1p p q))
      (W1p.restrictL (M.cellOpen_le_domainOpens i) (M.polyW1p p r)),
      M.value_restrictL_polyW1p_ae (p := p) q i, M.value_restrictL_polyW1p_ae (p := p) r i]
      with y hy₁ hy₂ hy₃
    rw [hy₁, Pi.sub_apply, hy₂, hy₃, Pi.sub_apply]
  rw [← h₃]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
  ring

/-- **A nodal functional against an approximating polynomial.** The Scott–Zhang functional at `a`
reproduces polynomials, so on its cell `L u - q(a) = L (u - q)` is bounded by the scaled error. -/
private theorem exists_abs_apply_sub_le (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) {a : M.globalNodes k}
      {L : StrongDual ℝ (W1p volume M.domainOpens p)}, M.IsScottZhangNodeFunctional hp a L →
      ∃ i₀, a.val ∈ (M.cell i₀).closedInterior ∧ ∀ i, a.val ∈ (M.cell i).closedInterior →
        i = i₀ ∨ n = 0 → (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
        ∀ (u : W1p volume M.domainOpens p) (q : polynomialsDegLE (Fin (n + 1)) k),
          |L u - q.val a| ≤ C * ((M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellNorm i (u - M.polyW1p p q)) := by
  obtain ⟨C, hC, hnode⟩ := exists_abs_le_of_isScottZhangNodeFunctional (n := n) hp k σ
  refine ⟨C, hC, fun M a L hL ↦ ?_⟩
  obtain ⟨i₀, ha₀, hi₀⟩ := hnode M hL
  refine ⟨i₀, ha₀, fun i ha hi hσ u q ↦ ?_⟩
  have hq : L (M.polyW1p p q) = q.val a :=
    (hL.apply_eq_of_value_ae_eq _ (M.value_lagrangeEquivW1p_ae _)).trans
      ((M.exists_lagrangeSpace_eqOn q).choose_spec i ha)
  rw [← hq, ← map_sub, ← mul_assoc]
  exact hi₀ i ha hi hσ _

open scoped Classical in
/-- **Chaining through the star of a node.** Let polynomials `q j` be chosen on the cells. At a
node `a` of the cell `i`, the Scott–Zhang functional differs from `q i` by at most the scaled
errors of the `q j` on the cells meeting `i`; in dimension one the cell `i` alone suffices. -/
private theorem exists_abs_apply_sub_le_sum (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
      M.IsScottZhangNodeFunctional hp a L → ∀ (u : W1p volume M.domainOpens p)
      (q : Fin M.numCells → polynomialsDegLE (Fin (n + 1)) k),
      ∀ i, a.val ∈ (M.cell i).closedInterior → |L u - (q i).val a| ≤
        C * ∑ j with (j = i ∨ n ≠ 0) ∧
            ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
          (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellNorm j (u - M.polyW1p p (q j)) := by
  obtain ⟨C₁, hC₁, hnode⟩ := exists_abs_apply_sub_le (n := n) hp k σ
  obtain ⟨C₂, hC₂, hjump⟩ := exists_abs_sub_le_of_neighborFacet (n := n) hp k σ
  refine ⟨C₁ + 2 * C₂, by positivity, fun M hσ hM a L hL u q i ha ↦ ?_⟩
  obtain ⟨i₀, ha₀, hi₀⟩ := hnode M hL
  set X : Fin M.numCells → ℝ := fun j ↦ (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
    M.cellNorm j (u - M.polyW1p p (q j))
  have hX (j : Fin M.numCells) : 0 ≤ X j :=
    mul_nonneg (Real.rpow_nonneg (M.cell j).cellDiam_nonneg _) (cellNorm_nonneg _ _)
  set S := Finset.univ.filter fun j ↦ (j = i ∨ n ≠ 0) ∧
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  obtain hn | hn := eq_or_ne n 0
  · -- In dimension one, the nodal bound holds on the cell `i` itself.
    have hiS : X i ≤ ∑ j ∈ S, X j := Finset.single_le_sum (fun j _ ↦ hX j)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl rfl, a.val, ha, ha⟩)
    refine (hi₀ i ha (.inr hn) (hσ i) u (q i)).trans ?_
    exact mul_le_mul (by linarith) hiS (hX i) (by positivity)
  · -- Otherwise chain from the cell `i₀` of the functional to `i` through cells containing `a`.
    have hchain := hM.dist_le_two_mul_sum (x := a.val) (f := fun j ↦ (q j).val a)
      (w := fun j ↦ C₂ * X j) (fun j ↦ mul_nonneg hC₂ (hX j)) (fun b c hbc hb hc ↦ by
        obtain ⟨b', c', h⟩ := M.sharesFacet_iff_exists_neighborFacet_eq_some.1 hbc
        rw [Real.dist_eq, ← mul_add]
        exact hjump M h (hσ b) (hσ c) u (q b) (q c) a
          (M.closedInterior_inter_eq_of_neighborFacet_eq_some h ▸ ⟨hb, hc⟩)) ha₀ ha
    have hsub : ∑ j with a.val ∈ (M.cell j).closedInterior, X j ≤ ∑ j ∈ S, X j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, .inr hn, a.val, ha, (Finset.mem_filter.1 hj).2⟩) fun j _ _ ↦ hX j
    have hi₀S : X i₀ ≤ ∑ j ∈ S, X j := Finset.single_le_sum (fun j _ ↦ hX j)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr hn, a.val, ha, ha₀⟩)
    rw [Real.dist_eq, ← Finset.mul_sum] at hchain
    have h₁ := mul_le_mul_of_nonneg_left hsub hC₂
    have h₂ := mul_le_mul_of_nonneg_left hi₀S hC₁
    have h₃ := hi₀ i₀ ha₀ (.inl rfl) (hσ i₀) u (q i₀)
    have h₄ := abs_sub_le (L u) ((q i₀).val a) ((q i).val a)
    linarith

/-! ### Estimates on one cell -/

/-- Cells that meet have comparable diameters in dimension at least two, and a cell is comparable
to itself in every dimension. -/
private theorem cellDiam_le_max_mul_cellDiam {σ : ℝ}
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) (hM : M.HasConnectedStars)
    {i j : Fin M.numCells} (h : i = j ∨ n ≠ 0)
    (hij : ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty) :
    (M.cell i).cellDiam ≤ max (σ ^ (⌊(1 + 2 * σ) ^ (n + 1)⌋₊ - 1)) 1 * (M.cell j).cellDiam := by
  obtain rfl | hn := h
  · exact le_mul_of_one_le_left (M.cell i).cellDiam_nonneg (le_max_right _ _)
  · exact (M.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty (by omega) hσ hM hij).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.cell j).cellDiam_nonneg)

/-- **From nodal values to the scaled norm.** On a shape-regular cell, if a Lagrange function `v`
and a polynomial `q` differ by at most `B` at the global nodes in the cell, then `v - q` has scaled
norm at most `C h_K^((n + 1)/p) B`. -/
private theorem exists_cellNorm_lagrange_sub_polyW1p_le (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) (i : Fin M.numCells),
      (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      ∀ (v : M.lagrangeSpace k) (q : polynomialsDegLE (Fin (n + 1)) k) {B : ℝ},
      (∀ x ∈ M.globalNodes k, x ∈ (M.cell i).closedInterior → |v.val x - q.val x| ≤ B) →
      M.cellNorm i ((M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) - M.polyW1p p q) ≤
        C * (M.cell i).cellDiam ^ ((n + 1) * (1 / p).toReal) * B := by
  obtain ⟨C, hC, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := n + 1) (p := p) σ k
  refine ⟨C, hC, fun M i hi v q B hB ↦ ?_⟩
  -- On the cell, `v - q` is a polynomial.
  have hae : W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
      ((M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) - M.polyW1p p q)) =ᵐ[
        volume.restrict ((M.cell i).cellOpen : Set _)]
      (M.cellPolynomial k i v).val - q.val := by
    rw [map_sub]
    filter_upwards [W1p.value_sub_ae (W1p.restrictL (M.cellOpen_le_domainOpens i)
      (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
      (W1p.restrictL (M.cellOpen_le_domainOpens i) (M.polyW1p p q)),
      M.value_restrictL_ae_cellPolynomial v (M.value_lagrangeEquivW1p_ae (p := p) v) i,
      M.value_restrictL_polyW1p_ae (p := p) q i] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, Pi.sub_apply]
  have h := hpoly (M.cell i) hi _ (sub_mem (M.cellPolynomial k i v).property q.property) hae
    (B := B) fun α ↦ by
      have hα := (M.cell i).node_mem_closedInterior hk α
      rw [Pi.sub_apply, ← M.eqOn_cellPolynomial k v i hα]
      exact hB _ (M.range_node_subset_globalNodes k i (mem_range_self α)) hα
  rwa [show ((n + 1 : ℕ) : ℝ) / p.toReal = (n + 1) * (1 / p).toReal by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]; push_cast; ring] at h

open scoped Classical in
/-- The scaled interpolation error on a cell is bounded by the scaled errors of any polynomials
chosen on the cells meeting it. -/
private theorem exists_cellNorm_sub_le_sum (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) →
      ∀ (q : Fin M.numCells → polynomialsDegLE (Fin (n + 1)) k) (i : Fin M.numCells),
        M.cellNorm i (u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)) ≤
          C * ∑ j with (j = i ∨ n ≠ 0) ∧
              ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            M.cellNorm j (u - M.polyW1p p (q j)) := by
  obtain ⟨C₁, hC₁, hnode⟩ := exists_abs_apply_sub_le_sum (n := n) hp k σ
  obtain ⟨C₂, hC₂, hpoly⟩ := exists_cellNorm_lagrange_sub_polyW1p_le (n := n) (p := p) hk σ
  set e : ℝ := (n + 1) * (1 / p).toReal
  set κ : ℝ := max (σ ^ (⌊(1 + 2 * σ) ^ (n + 1)⌋₊ - 1)) 1
  have hκ : 0 ≤ κ := zero_le_one.trans (le_max_right _ _)
  refine ⟨1 + C₂ * C₁ * κ ^ e, by positivity, fun M hσ hM L hL u v hv q i ↦ ?_⟩
  set S := Finset.univ.filter fun j ↦ (j = i ∨ n ≠ 0) ∧
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  set Y : Fin M.numCells → ℝ := fun j ↦ M.cellNorm j (u - M.polyW1p p (q j))
  have hY (j : Fin M.numCells) : 0 ≤ Y j := cellNorm_nonneg _ _
  have hmem := (M.cell i).node_mem_closedInterior hk (Classical.arbitrary _)
  have hiS : Y i ≤ ∑ j ∈ S, Y j := Finset.single_le_sum (fun j _ ↦ hY j)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl rfl, _, hmem, hmem⟩)
  have h := hpoly M i (hσ i) v (q i) fun x hx ha ↦ hv ⟨x, hx⟩ ▸ hnode M hσ hM (hL ⟨x, hx⟩) u q i ha
  rw [mul_assoc C₂, mul_left_comm _ C₁, ← mul_assoc C₂, Finset.mul_sum] at h
  -- The powers of the comparable diameters cancel.
  have hsum : ∑ j ∈ S, (M.cell i).cellDiam ^ e * ((M.cell j).cellDiam ^ (-e) * Y j) ≤
      κ ^ e * ∑ j ∈ S, Y j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨-, hj, hij⟩ := Finset.mem_filter.1 hj
    rw [← mul_assoc, Real.rpow_neg (M.cell j).cellDiam_nonneg, ← div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀
      (Real.rpow_pos_of_pos (M.cell j).cellDiam_pos _)).2 ?_) (hY j)
    rw [← Real.mul_rpow hκ (M.cell j).cellDiam_nonneg]
    exact Real.rpow_le_rpow (M.cell i).cellDiam_nonneg
      (cellDiam_le_max_mul_cellDiam hσ hM (hj.imp_left Eq.symm) hij) (by positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  refine (cellNorm_sub_le i u _ (M.polyW1p p (q i))).trans ((add_le_add hiS h').trans_eq ?_)
  ring

open scoped Classical in
/-- **Local approximation by Scott–Zhang interpolation.** Let `1 ≤ p < ∞`, `0 < k` and `σ` be
given. There is `C ≥ 0` such that on every mesh with connected stars whose cells satisfy
`h ≤ σ ρ`, if `L_a` are Scott–Zhang moment functionals at the global nodes, `s ≤ k`,
`u ∈ W^{s+1,p}` and `v` is the Lagrange function of degree `k` with `v(a) = L_a u`, then on every
cell `K`

`‖u - v‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} h_K'^(s+1) |u|_{s+1,p,K'}` and
`‖∇(u - v)‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} h_K'^s |u|_{s+1,p,K'}`.

The space dimension `n + 1` is arbitrary. In dimension one, where neighbouring cells need not have
comparable diameters, the proof uses only the cell `K` itself. -/
theorem exists_norm_value_sub_le_and_norm_gradient_sub_le
    (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ s ≤ k, ∀ (u : Wkp volume M.domainOpens p (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (Wkp.firstOrder s u)) → ∀ i : Fin M.numCells,
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        let E (j : Fin M.numCells) : ℝ := Wkp.seminorm (s + 1) (s + 1) le_rfl
          (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u)
        ‖W1p.value w‖ ≤
            C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              (M.cell j).cellDiam ^ (s + 1) * E j ∧
          ‖W1p.gradient w‖ ≤
            C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              (M.cell j).cellDiam ^ s * E j := by
  obtain ⟨C₁, hC₁, hBH⟩ := exists_cellNorm_sub_polyW1p_le (n := n) (p := p) k σ
  obtain ⟨C₂, hC₂, hcell⟩ := exists_cellNorm_sub_le_sum (n := n) hp hk σ
  set κ : ℝ := max (σ ^ (⌊(1 + 2 * σ) ^ (n + 1)⌋₊ - 1)) 1
  have hκ : 1 ≤ κ := le_max_right _ _
  refine ⟨C₂ * C₁ * κ, by positivity, fun M hσ hM L hL s hs u v hv i ↦ ?_⟩
  intro w E
  choose q hq using fun j ↦ hBH s hs M j (hσ j) u
  set S := Finset.univ.filter fun j ↦ (j = i ∨ n ≠ 0) ∧
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  have hE (j : Fin M.numCells) (m : ℕ) : 0 ≤ (M.cell j).cellDiam ^ m * E j :=
    mul_nonneg (pow_nonneg (M.cell j).cellDiam_nonneg _) (apply_nonneg _ _)
  have hSsub (m : ℕ) : ∑ j ∈ S, (M.cell j).cellDiam ^ m * E j ≤
      ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
        (M.cell j).cellDiam ^ m * E j :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩) fun j _ _ ↦ hE j m
  have hmain : ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
      C₂ * C₁ * ∑ j ∈ S, (M.cell j).cellDiam ^ (s + 1) * E j := by
    refine (hcell M hσ hM L hL _ v hv q i).trans ?_
    rw [mul_assoc, Finset.mul_sum (a := C₁)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hq j) hC₂
  constructor
  · refine (le_add_of_nonneg_right (mul_nonneg (M.cell i).cellDiam_nonneg
      (norm_nonneg _))).trans (hmain.trans (mul_le_mul ?_ (hSsub _)
        (Finset.sum_nonneg fun j _ ↦ hE j _) (by positivity)))
    exact le_mul_of_one_le_right (by positivity) hκ
  · -- One diameter is traded for that of the cell `i`.
    have hle : ∑ j ∈ S, (M.cell j).cellDiam ^ (s + 1) * E j ≤
        κ * (M.cell i).cellDiam * ∑ j ∈ S, (M.cell j).cellDiam ^ s * E j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨-, hj, hij⟩ := Finset.mem_filter.1 hj
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (cellDiam_le_max_mul_cellDiam hσ hM hj (inter_comm _ _ ▸ hij)) (hE j s)
    refine le_of_mul_le_mul_left ?_ (M.cell i).cellDiam_pos
    refine (le_add_of_nonneg_left (norm_nonneg _)).trans (hmain.trans
      ((mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left (hSsub s)
        (mul_nonneg (by positivity) (M.cell i).cellDiam_nonneg))) (by positivity)).trans_eq ?_))
    ring

/-! ### The global estimate -/

open scoped Classical in
/-- Cellwise bounds by patch sums give a bound of the `ℓᵖ` sums, since on a shape-regular mesh each
cell meets boundedly many others. -/
private theorem sum_rpow_le_of_le_sum_inter_nonempty {σ C : ℝ} (hC : 0 ≤ C)
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) {x y : Fin M.numCells → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ i, x i ≤ C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
      y j) :
    ∑ i, x i ^ r ≤ C ^ r * ((((n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊ : ℕ) : ℝ) ^ (r - 1) *
      ((n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊ : ℕ)) * ∑ j, y j ^ r := by
  have hcard (i : Fin M.numCells) : (Finset.univ.filter fun j ↦
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty).card ≤
        (n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊ := by
    simpa [← ncard_coe_finset] using M.ncard_cells_inter_nonempty_le hσ i
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_rpow_sum_filter_le
    (s := Finset.univ) (t := Finset.univ)
    (fun i j ↦ ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty)
    (fun i _ ↦ hcard i) (fun j _ ↦ by simpa only [inter_comm] using hcard j)
    (fun j _ ↦ hy j) hr) (Real.rpow_nonneg hC r))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Real.mul_rpow hC (Finset.sum_nonneg fun j _ ↦ hy j)]
  exact Real.rpow_le_rpow (hx i) (h i) (by linarith)

/-- **Existence and approximation properties of Scott–Zhang interpolation.** Let `1 ≤ p < ∞`,
`0 < k` and `σ` be given. There is `C ≥ 0` such that every mesh with connected stars whose cells
satisfy `h ≤ σ ρ` has a bounded linear operator `I` on `W^{1,p}` of its open domain with these
properties:

* `I u` belongs to the Lagrange space of degree `k`, and `I` is the identity on that space;
* `I` maps `W₀^{1,p}` to itself;
* for every `s ≤ k` and `u ∈ W^{s+1,p}`,
  `∑_K ‖u - I u‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p` and
  `∑_K ‖∇(u - I u)‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`.

One operator serves all smoothness orders `s ≤ k`, and `C` depends only on `n`, `k`, `p` and `σ`.
No continuity of `u` is needed, in contrast to nodal interpolation. -/
theorem exists_scottZhang (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ I : W1p volume M.domainOpens p →L[ℝ] W1p volume M.domainOpens p,
        (∀ u, I u ∈ M.lagrangeSubmoduleW1p k M.domainOpens p) ∧
        (∀ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens p, I v = v) ∧
        (∀ u ∈ w1p0Submodule volume M.domainOpens p,
          I u ∈ w1p0Submodule volume M.domainOpens p) ∧
        ∀ s ≤ k, ∀ u : Wkp volume M.domainOpens p (s + 1),
          ∑ i, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (Wkp.firstOrder s u - I (Wkp.firstOrder s u)))‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal ∧
          ∑ i, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (Wkp.firstOrder s u - I (Wkp.firstOrder s u)))‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal := by
  obtain ⟨C, hC, hloc⟩ :=
    exists_norm_value_sub_le_and_norm_gradient_sub_le (n := n) hp hk σ
  have hr : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp Fact.out
  set N : ℕ := (n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊
  refine ⟨C ^ p.toReal * ((N : ℝ) ^ (p.toReal - 1) * N), by positivity, fun M hσ hM ↦ ?_⟩
  obtain ⟨I, L, hL, hIL, hproj, -, hzero⟩ := M.exists_scottZhangProjection (p := p) hk hp
  refine ⟨(M.lagrangeSubmoduleW1p k M.domainOpens p).subtypeL ∘L I, fun u ↦ (I u).property,
    fun v hv ↦ congrArg Subtype.val (hproj ⟨v, hv⟩), fun u hu ↦ (hzero u hu).2, fun s hs u ↦ ?_⟩
  have h := hloc M hσ hM L hL s hs u ((M.lagrangeEquivW1p k p).symm (I (Wkp.firstOrder s u)))
    (hIL _)
  simp only [LinearEquiv.apply_symm_apply] at h
  have hE (m : ℕ) (j : Fin M.numCells) : 0 ≤ (M.cell j).cellDiam ^ m *
      Wkp.seminorm (s + 1) (s + 1) le_rfl
        (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) :=
    mul_nonneg (pow_nonneg (M.cell j).cellDiam_nonneg _) (apply_nonneg _ _)
  exact ⟨sum_rpow_le_of_le_sum_inter_nonempty hC hσ (fun _ ↦ norm_nonneg _) (hE _) hr
      fun i ↦ (h i).1,
    sum_rpow_le_of_le_sum_inter_nonempty hC hσ (fun _ ↦ norm_nonneg _) (hE _) hr
      fun i ↦ (h i).2⟩

end TauCeti.SimplicialMesh
