/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Polynomial
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.NumericalAnalysis.FiniteElement.ContinuousRepresentative
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Scott–Zhang interpolation in `W^{1,∞}`

The Scott–Zhang nodal functionals are moments of a Sobolev function on a cell or of its trace on a
facet. They are defined on `W^{1,p}` for `p < ∞`, but the region `Ω` of a mesh is bounded, so they
also act on `W^{1,∞}(Ω) ⊆ W^{1,p}(Ω)`. This file proves the local estimates of the resulting
interpolation in the `L^∞` norm. Let `v` be the Lagrange function of degree `k` whose nodal values
are the Scott–Zhang moments of `u`. On a mesh with connected stars whose cells satisfy `h ≤ σ ρ`,
on every cell `K` with patch `S_K`, the union of the cells meeting `K`,

* `‖u - v‖_{L^∞(K)} ≤ C h_K^(s+1) |u|_{s+1,∞,S_K}` and
  `‖∇(u - v)‖_{L^∞(K)} ≤ C h_K^s |u|_{s+1,∞,S_K}` for `s ≤ k`
  (`TauCeti.SimplicialMesh.exists_norm_value_sub_le_and_norm_gradient_sub_le_top`);
* `‖v‖_{L^∞(K)} ≤ ‖u‖_{L^∞(K)} + C h_K ‖∇u‖_{L^∞(S_K)}` and `‖∇v‖_{L^∞(K)} ≤ C ‖∇u‖_{L^∞(S_K)}`
  (`TauCeti.SimplicialMesh.exists_norm_value_le_and_norm_gradient_le_top`).

An `L^∞` norm on the patch is the maximum of the norms on its cells, so it is stated through a
common bound `B` on those cells. `TauCeti.SimplicialMesh.exists_scottZhang_top` collects the
estimates for one bounded projection of `W^{1,∞}`, the restriction of a Scott–Zhang projection of
`W^{1,p}`.

On a mesh with connected stars `u` has a representative `f` continuous on the closed mesh region
(`TauCeti.SimplicialMesh.HasConnectedStars.exists_continuousOn_domain_value_ae_eq`), so `v` can be
compared with the nodal interpolant of `f`, whose error is known. The two differ on `K` by a
polynomial whose value at a node `a` is the nodal error `f a - L_a u`. A Scott–Zhang functional
reproduces polynomials and is bounded on `W^{1,∞}` by the scaled norm on one cell containing `a`, so
the nodal error is of order `h^(s+1)` by the Bramble–Hilbert lemma on that cell. In dimension one,
where the diameters of neighbouring cells need not be comparable, the nodal error at a vertex is
zero.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, §§3–4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.8, (4.8.9)–(4.8.10).
-/

public section

noncomputable section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a cell `K` of dimension `n + 1`, the factor `|K|^(1/p)` lost in passing from `L^∞` to `Lᵖ`
is at most a dimensional constant times `h_K^((n + 1)/p)`. -/
private theorem exists_measure_cellOpen_rpow_le (n : ℕ) (p : ℝ≥0∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      (volume (K.cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))) ^
        (1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal)).toReal ≤
          C * K.cellDiam ^ ((n + 1) * (1 / p).toReal) := by
  set b := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  refine ⟨b ^ (1 / p.toReal), by positivity, fun K ↦ ?_⟩
  have hsub : (K.cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      Metric.closedBall K.incenter K.cellDiam := fun x hx ↦
    K.dist_le_cellDiam (K.cellOpen_subset_closedInterior hx)
      (K.interior_subset_closedInterior K.incenter_mem_interior)
  have hle : volume.real (K.cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
      K.cellDiam ^ (n + 1) * b := by
    refine (measureReal_mono hsub measure_closedBall_lt_top.ne).trans_eq ?_
    rw [Measure.addHaar_real_closedBall _ _ K.cellDiam_nonneg, finrank_euclideanSpace_fin]
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_top, div_zero, sub_zero, ENNReal.toReal_div,
    ENNReal.toReal_one]
  refine (Real.rpow_le_rpow measureReal_nonneg hle (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (pow_nonneg K.cellDiam_nonneg _) measureReal_nonneg, mul_comm,
    ← Real.rpow_natCast, ← Real.rpow_mul K.cellDiam_nonneg]
  push_cast
  rfl

/-- **Stability of the Scott–Zhang degrees of freedom in `W^{1,∞}`.** Let `1 ≤ p < ∞`, `k` and `σ`
be given. There is `C ≥ 0` such that on every mesh of `ℝⁿ⁺¹`, each Scott–Zhang nodal functional
`L` on `W^{1,p}` at a node `a` admits a cell `K` containing `a` such that, whenever `K` satisfies
the shape bound, `|L u| ≤ C (‖u‖_{L^∞(K)} + h_K ‖∇u‖_{L^∞(K)})` for every `u ∈ W^{1,∞}`. -/
private theorem exists_abs_ofExponentLEL_le_of_isScottZhangNodeFunctional (hp : p ≠ ⊤) (k : ℕ)
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
        M.IsScottZhangNodeFunctional hp a L → ∃ i, a.val ∈ (M.cell i).closedInterior ∧
          ∀ (_ : (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) (u : W1p volume M.domainOpens ∞),
            let v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
            |L (W1p.ofExponentLEL le_top u)| ≤
              C * (‖W1p.value v‖ + (M.cell i).cellDiam * ‖W1p.gradient v‖) := by
  obtain ⟨C₁, hC₁, hnode⟩ := exists_abs_le_of_isScottZhangNodeFunctional (n := n) hp k σ
  obtain ⟨C₂, hC₂, hvol⟩ := exists_measure_cellOpen_rpow_le n p
  refine ⟨C₁ * C₂, by positivity, fun M a L hL ↦ ?_⟩
  obtain ⟨i, ha, hi⟩ := hnode M hL
  refine ⟨i, ha, fun hσ u ↦ ?_⟩
  set K := M.cell i
  intro v
  have hfin : IsFiniteMeasure (volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ _))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top K.isCompact_closedInterior.measure_lt_top.ne
      (measure_mono K.cellOpen_subset_closedInterior))
  -- Restriction to the cell commutes with lowering the exponent.
  have hv : W1p.restrictL (M.cellOpen_le_domainOpens i) (W1p.ofExponentLEL le_top u) =
      W1p.ofExponentLEL (le_top : p ≤ ⊤) v := by
    have h := Wkp.restrictL_ofExponentLEL (M.cellOpen_le_domainOpens i) (le_top : p ≤ ⊤) 1 u
    simp only [Wkp.ofExponentLEL_one, Wkp.restrictL_one] at h
    exact h
  have h := hi hσ (W1p.ofExponentLEL le_top u)
  simp only [hv, W1p.value_ofExponentLEL, W1p.gradient_ofExponentLEL] at h
  set e : ℝ := (n + 1) * (1 / p).toReal
  have hh : 0 < K.cellDiam := K.cellDiam_pos
  have hvalue := (Lp.norm_ofExponentLEL_apply_le (𝕜 := ℝ) (le_top : p ≤ ⊤) (W1p.value v)).trans
    (mul_le_mul_of_nonneg_right (by simpa using hvol K) (norm_nonneg _))
  have hgrad := (Lp.norm_ofExponentLEL_apply_le (𝕜 := ℝ) (le_top : p ≤ ⊤) (W1p.gradient v)).trans
    (mul_le_mul_of_nonneg_right (by simpa using hvol K) (norm_nonneg _))
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hvalue
    (mul_le_mul_of_nonneg_left hgrad hh.le)) (by positivity)).trans_eq ?_)
  have hcancel : K.cellDiam ^ (-e) * K.cellDiam ^ e = 1 := by
    rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]
  linear_combination (C₁ * C₂ * (‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖)) * hcancel

/-! ### The nodal error -/

/-- In dimension one the facets are points, so a Scott–Zhang functional at a point of a facet is
evaluation of the continuous representative. -/
private theorem apply_eq_of_mem_faceOpposite {M : SimplicialMesh (0 + 1)} {hp : p ≠ ⊤}
    {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)}
    (hL : M.IsScottZhangNodeFunctional hp a L)
    (hface : ∃ i j, a.val ∈ ((M.cell i).faceOpposite j).closedInterior)
    {u : W1p volume M.domainOpens p} {f : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ}
    (hf : ContinuousOn f M.domain) (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] f) :
    L u = f a := by
  cases hL with
  | cell i _ hface' =>
    obtain ⟨i, j, h⟩ := hface
    exact absurd h (hface' i j)
  | facet i j ha _ g T hT hrep =>
    let K := M.cell i
    let F := (K.faceOpposite j).closedInterior
    have hK : Bornology.IsBounded (K.cellOpen : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
      simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior
    have hF : F.Subsingleton := by
      have : Subsingleton (Fin (0 + 1 - 1 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have h : (range (K.faceOpposite j).points).Subsingleton := subsingleton_range _
      simpa only [F, ← Simplex.convexHull_eq_closedInterior, h.convex.convexHull_eq] using h
    -- The constant `c = f a` has the same trace on the facet `F = {a}` as `u`.
    let c : polynomialsDegLE (Fin (0 + 1)) k := ⟨fun _ ↦ f a, const_mem_polynomialsDegLE _ k (f a)⟩
    let P : W1p volume K.cellOpen p := Wkp.polynomialL hK 1 k c
    have hP : W1p.value P =ᵐ[volume.restrict (K.cellOpen : Set _)] c := by
      rw [← Wkp.value_one]
      exact Wkp.value_polynomialL_ae hK 1 k c
    set w := W1p.restrictL (M.cellOpen_le_domainOpens i) u
    have hw : W1p.value w =ᵐ[volume.restrict (K.cellOpen : Set _)] f :=
      (W1p.value_restrictL_ae _ u).trans (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)) hu)
    have hcl : closure (K.cellOpen : Set (EuclideanSpace ℝ (Fin (0 + 1)))) ⊆ M.domain := by
      rw [K.closure_cellOpen (K.cellOpen_nonempty (M.affineSpan_cell_eq_top i))]
      exact M.closedInterior_subset_domain i
    have hT' : T w = T P := by
      rw [hT, hT]
      refine integral_congr_ae ?_
      filter_upwards [K.facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j
          (hf.mono hcl) hw,
        K.facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp j continuousOn_const hP,
        ae_restrict_mem (K.faceOpposite j).isClosed_closedInterior.measurableSet] with x h₁ h₂ hx
      rw [h₁, h₂, hF hx ha]
    rw [ContinuousLinearMap.comp_apply, hT', hrep c P hP]

/-- A cell containing a point that lies on no facet is the only cell containing it. -/
private theorem eq_of_mem_closedInterior_of_forall_notMem {M : SimplicialMesh (n + 1)}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hface : ∀ i j, x ∉ ((M.cell i).faceOpposite j).closedInterior) {i i' : Fin M.numCells}
    (hi : x ∈ (M.cell i).closedInterior) (hi' : x ∈ (M.cell i').closedInterior) : i = i' := by
  have hint (l : Fin M.numCells) (hl : x ∈ (M.cell l).closedInterior) :
      x ∈ (M.cell l).interior := by
    have hs := M.affineSpan_cell_eq_top l
    have h := ((M.cell l).mem_closedInterior_iff_coord_nonneg hs).1 hl
    exact ((M.cell l).mem_interior_iff_coord_pos hs).2 fun j ↦ (h j).lt_of_ne fun h0 ↦
      hface l j (((M.cell l).mem_closedInterior_faceOpposite_iff_coord hs j).2 ⟨h, h0.symm⟩)
  by_contra hne
  exact disjoint_left.1 (M.disjoint_interior hne) (hint i hi) (hint i' hi')

/-- On a shape-regular cell `K`, a function of class `W^{s+1,∞}`, `s ≤ k`, is approximated by a
polynomial of degree at most `k`, with Sobolev version `P` on the whole mesh domain, in the scaled
`W^{1,∞}(K)` norm and pointwise on the closed cell. -/
private theorem exists_polynomial_norm_sub_le (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) (i : Fin M.numCells),
      (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      ∀ (u : Wkp volume M.domainOpens ∞ (s + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        ContinuousOn f M.domain → Wkp.value (s + 1) u =ᵐ[volume.restrict M.domainOpens] f →
        ∃ (q : polynomialsDegLE (Fin (n + 1)) k) (P : W1p volume M.domainOpens ∞),
          W1p.value P =ᵐ[volume.restrict M.domainOpens] q ∧
          let z := W1p.restrictL (M.cellOpen_le_domainOpens i) (Wkp.firstOrder s u - P)
          let t := Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)
          ‖W1p.value z‖ ≤ C * (M.cell i).cellDiam ^ (s + 1) * t ∧
          ‖W1p.gradient z‖ ≤ C * (M.cell i).cellDiam ^ s * t ∧
          ∀ x ∈ (M.cell i).closedInterior,
            |f x - q.val x| ≤ C * (M.cell i).cellDiam ^ (s + 1) * t := by
  obtain ⟨C, hC, hBH⟩ := exists_bramble_hilbert_of_cellDiam_le (d := n + 1) (p := ∞) σ s
  refine ⟨C, hC, fun M i hσ u f hf hu ↦ ?_⟩
  have hle := M.cellOpen_le_domainOpens i
  obtain ⟨q, hq, w, hw, hwj⟩ := hBH (M.cell i) hσ (Wkp.restrictL hle (s + 1) u)
  have hΩ : Bornology.IsBounded (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain
  let Q : polynomialsDegLE (Fin (n + 1)) k := ⟨q, polynomialsDegLE_mono _ hs hq⟩
  let P : W1p volume M.domainOpens ∞ := Wkp.polynomialL hΩ 1 k Q
  have hP : W1p.value P =ᵐ[volume.restrict M.domainOpens] q := by
    rw [← Wkp.value_one]
    exact Wkp.value_polynomialL_ae hΩ 1 k Q
  -- On the cell, both `u - P` and `f - q` represent the Bramble–Hilbert remainder `w`.
  have hfw : f - q =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)]
      W1p.value (Wkp.firstOrder s w) := by
    rw [Wkp.value_firstOrder]
    filter_upwards [hw, Wkp.value_restrictL_ae hle (s + 1) u, ae_restrict_of_ae_restrict_of_subset
      (μ := volume) (SetLike.coe_subset_coe.2 hle) hu] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, Pi.sub_apply]
  have hzw : W1p.restrictL hle (Wkp.firstOrder s u - P) = Wkp.firstOrder s w := by
    refine W1p.ext_value_ae ((W1p.value_restrictL_ae hle _).trans (.trans ?_ hfw))
    refine ae_restrict_of_ae_restrict_of_subset (μ := volume) (SetLike.coe_subset_coe.2 hle) ?_
    filter_upwards [W1p.value_sub_ae (Wkp.firstOrder s u) P, hP, hu] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, Pi.sub_apply, h₂, Wkp.value_firstOrder, h₃]
  have h₀ := hwj 0 (Nat.zero_le _)
  have h₁ := hwj 1 (Nat.le_add_left 1 s)
  rw [Wkp.seminorm_zero_apply, Nat.sub_zero] at h₀
  rw [Wkp.seminorm_one_apply, Nat.add_sub_cancel] at h₁
  refine ⟨Q, P, hP, ?_, hzw ▸ h₁, fun x hx ↦ le_trans ?_ h₀⟩
  · simpa only [hzw, Wkp.value_firstOrder] using h₀
  -- The remainder is continuous up to the boundary, hence bounded everywhere by its norm.
  have hcont : ContinuousWithinAt (f - q) ((M.cell i).cellOpen : Set _) x :=
    ((hf.mono (M.closedInterior_subset_domain i)).sub
      (contDiff_of_mem_polynomialsDegLE hq (n := 0)).continuous.continuousOn x hx).mono
      (M.cell i).cellOpen_subset_closedInterior
  have h := hcont.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior (μ := volume) (by
    rwa [(M.cell i).cellOpen.isOpen.interior_eq,
      (M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))])
  rw [eLpNorm_congr_ae hfw] at h
  simpa [Lp.norm_def, Wkp.value_firstOrder] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h

/-- **The nodal error on one cell.** For a function of class `W^{s+1,∞}`, `s ≤ k`, with a continuous
representative `f`, a Scott–Zhang functional at `a` differs from `f a` by at most
`C h_K^(s+1) |u|_{s+1,∞,K}` for some cell `K` containing `a`: both reproduce the polynomials of
degree at most `s`. -/
private theorem exists_abs_apply_sub_le_cell (hp : p ≠ ⊤) (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
        M.IsScottZhangNodeFunctional hp a L → ∃ i, a.val ∈ (M.cell i).closedInterior ∧
          ∀ (_ : (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball)
            (u : Wkp volume M.domainOpens ∞ (s + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
            ContinuousOn f M.domain →
            Wkp.value (s + 1) u =ᵐ[volume.restrict M.domainOpens] f →
            |L (W1p.ofExponentLEL le_top (Wkp.firstOrder s u)) - f a| ≤
              C * (M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
                (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u) := by
  obtain ⟨C₁, hC₁, hnode⟩ :=
    exists_abs_ofExponentLEL_le_of_isScottZhangNodeFunctional (n := n) hp k σ
  obtain ⟨C₂, hC₂, happrox⟩ := exists_polynomial_norm_sub_le (n := n) hs σ
  refine ⟨C₁ * (C₂ + C₂) + C₂, by positivity, fun M a L hL ↦ ?_⟩
  obtain ⟨i, ha, hi⟩ := hnode M hL
  refine ⟨i, ha, fun hσ u f hf hu ↦ ?_⟩
  obtain ⟨q, P, hP, h₀, h₁, hfq⟩ := happrox M i hσ u hf hu
  have hLz := hi hσ (Wkp.firstOrder s u - P)
  have hLP : L (W1p.ofExponentLEL le_top P) = q.val a :=
    hL.apply_eq_of_value_ae_eq_polynomial q
      (by rw [W1p.ofExponentLEL_apply, W1p.coeFn_value_ofExponentLE]; exact hP)
  have hsub : L (W1p.ofExponentLEL le_top (Wkp.firstOrder s u - P)) =
      L (W1p.ofExponentLEL le_top (Wkp.firstOrder s u)) - q.val a := by
    rw [← hLP, ← map_sub, ← map_sub]
  rw [hsub] at hLz
  set t := Wkp.seminorm (s + 1) (s + 1) le_rfl
    (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)
  have hh : 0 ≤ (M.cell i).cellDiam := (M.cell i).cellDiam_nonneg
  calc _ = |(L (W1p.ofExponentLEL le_top (Wkp.firstOrder s u)) - q.val a) - (f a - q.val a)| := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ C₁ * (C₂ * (M.cell i).cellDiam ^ (s + 1) * t +
            (M.cell i).cellDiam * (C₂ * (M.cell i).cellDiam ^ s * t)) +
          C₂ * (M.cell i).cellDiam ^ (s + 1) * t :=
        (abs_sub _ _).trans (add_le_add (hLz.trans (mul_le_mul_of_nonneg_left
          (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hh)) hC₁)) (hfq a ha))
    _ = _ := by ring

/-- **The nodal error on a patch.** On a shape-regular mesh with connected stars, the cell of
`exists_abs_apply_sub_le_cell` can be compared with any cell `K` containing the node. In dimension
at least two the diameters of the two cells are comparable. In dimension one either the node lies
in the interior of `K`, or it is a vertex and there is no error. -/
private theorem exists_abs_apply_sub_le (hp : p ≠ ⊤) (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
        M.IsScottZhangNodeFunctional hp a L →
        ∀ (u : Wkp volume M.domainOpens ∞ (s + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          ContinuousOn f M.domain → Wkp.value (s + 1) u =ᵐ[volume.restrict M.domainOpens] f →
          ∀ {i : Fin M.numCells}, a.val ∈ (M.cell i).closedInterior → ∀ {B : ℝ},
          (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
            Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) ≤ B) →
          |L (W1p.ofExponentLEL le_top (Wkp.firstOrder s u)) - f a| ≤
            C * (M.cell i).cellDiam ^ (s + 1) * B := by
  obtain ⟨C, hC, hcell⟩ := exists_abs_apply_sub_le_cell (n := n) (k := k) hp hs σ
  set κ : ℝ := max (σ ^ (⌊(1 + 2 * σ) ^ (n + 1)⌋₊ - 1)) 1
  have hκ : 1 ≤ κ := le_max_right _ _
  refine ⟨C * κ ^ (s + 1), by positivity, fun M hσ hM a L hL u f hf hu i ha B hB ↦ ?_⟩
  have hB₀ : 0 ≤ B := (apply_nonneg _ _).trans (hB i ⟨a, ha, ha⟩)
  have hh := (M.cell i).cellDiam_nonneg
  obtain ⟨j, haj, hj⟩ := hcell M hL
  -- It suffices to compare the diameters of the cells `j` and `i`.
  have hmain (hji : (M.cell j).cellDiam ≤ κ * (M.cell i).cellDiam) :
      |L (W1p.ofExponentLEL le_top (Wkp.firstOrder s u)) - f a| ≤
        C * κ ^ (s + 1) * (M.cell i).cellDiam ^ (s + 1) * B := by
    refine (hj (hσ j) u hf hu).trans ?_
    rw [mul_assoc C (κ ^ (s + 1)), ← mul_pow]
    have hj₀ := (M.cell j).cellDiam_nonneg
    gcongr
    exact hB j ⟨a, ha, haj⟩
  rcases n with - | n
  · by_cases hface : ∃ i j, a.val ∈ ((M.cell i).faceOpposite j).closedInterior
    · rw [apply_eq_of_mem_faceOpposite hL hface hf (by
        rwa [W1p.ofExponentLEL_apply, W1p.coeFn_value_ofExponentLE, Wkp.value_firstOrder]),
        sub_self, abs_zero]
      positivity
    · push Not at hface
      obtain rfl := eq_of_mem_closedInterior_of_forall_notMem hface ha haj
      exact hmain (le_mul_of_one_le_left hh hκ)
  · exact hmain ((M.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty (by omega) hσ hM
      ⟨a, haj, ha⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh))

/-! ### Local approximation and stability -/

/-- A cell meets itself, so it belongs to its own patch. -/
private theorem nonempty_closedInterior_inter_self (M : SimplicialMesh (n + 1))
    (i : Fin M.numCells) :
    ((M.cell i).closedInterior ∩ (M.cell i).closedInterior).Nonempty := by
  rw [inter_self]
  exact (M.cell i).nonempty_closedInterior

/-- The error of nodal interpolation of a function of class `W^{s+1,∞}`, `s ≤ k`, in the scaled
`W^{1,∞}` norm of a cell. -/
private theorem exists_norm_sub_nodal_le (hk : 0 < k) (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (u : Wkp volume M.domainOpens ∞ (s + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        ContinuousOn f M.domain → Wkp.value (s + 1) u =ᵐ[volume.restrict M.domainOpens] f →
        ∀ v : M.lagrangeSpace k, EqOn v.val f (M.globalNodes k) → ∀ i : Fin M.numCells,
          let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
            (Wkp.firstOrder s u - (M.lagrangeEquivW1p k ∞ v : W1p volume M.domainOpens ∞))
          ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
            C * (M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u) := by
  have hsob : ((n + 1 : ℕ) : ℝ≥0∞) < (s + 1 : ℕ) * ∞ ∨ ((∞ : ℝ≥0∞) = 1 ∧ n + 1 ≤ s + 1) :=
    .inl (by rw [ENNReal.mul_top (by simp)]; exact ENNReal.natCast_lt_top _)
  obtain ⟨C₀, hC₀, h₀⟩ := exists_globalInterpolation_error_le (d := n + 1) (p := ∞) σ
    (r := s + 1) hk (Nat.succ_le_succ hs) (Nat.zero_le (s + 1)) hsob
  obtain ⟨C₁, hC₁, h₁⟩ := exists_globalInterpolation_error_le (d := n + 1) (p := ∞) σ
    (r := s + 1) hk (Nat.succ_le_succ hs) (Nat.le_add_left 1 s) hsob
  refine ⟨C₀ + C₁, by positivity, fun M hσ u f hf hu v hvf i ↦ ?_⟩
  have hle := M.cellOpen_le_domainOpens i
  intro w
  obtain ⟨e, he, heb⟩ := h₀ M hσ u f v hf hu v.property (fun x hx ↦ hvf hx) i
  obtain ⟨e', he', heb'⟩ := h₁ M hσ u f v hf hu v.property (fun x hx ↦ hvf hx) i
  obtain rfl : e = e' := Wkp.ext _ (Lp.ext (he.trans he'.symm))
  have hfe : f - v.val =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)]
      W1p.value (Wkp.firstOrder s e) := by
    rw [Wkp.value_firstOrder]
    exact he.symm
  have hw : w = Wkp.firstOrder s e := by
    refine W1p.ext_value_ae ((W1p.value_restrictL_ae hle _).trans (.trans ?_ hfe))
    refine ae_restrict_of_ae_restrict_of_subset (μ := volume) (SetLike.coe_subset_coe.2 hle) ?_
    filter_upwards [W1p.value_sub_ae (Wkp.firstOrder s u)
      (M.lagrangeEquivW1p k ∞ v : W1p volume M.domainOpens ∞),
      M.value_lagrangeEquivW1p_ae (p := ∞) v, hu] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, Pi.sub_apply, h₂, Wkp.value_firstOrder, h₃]
  rw [Wkp.seminorm_zero_apply, ← Wkp.value_firstOrder, Nat.sub_zero] at heb
  rw [Wkp.seminorm_one_apply, Nat.add_sub_cancel] at heb'
  rw [hw]
  refine (add_le_add heb (mul_le_mul_of_nonneg_left heb' (M.cell i).cellDiam_nonneg)).trans_eq ?_
  ring

/-- `exists_norm_value_sub_le_and_norm_gradient_sub_le_top` at a fixed order `s`. -/
private theorem exists_norm_sub_le_of_le (hp : p ≠ ⊤) (hk : 0 < k) (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : Wkp volume M.domainOpens ∞ (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (W1p.ofExponentLEL le_top (Wkp.firstOrder s u))) →
      ∀ (i : Fin M.numCells) {B : ℝ},
        (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) ≤ B) →
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k ∞ v : W1p volume M.domainOpens ∞))
        ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
          C * (M.cell i).cellDiam ^ (s + 1) * B := by
  obtain ⟨C₁, hC₁, hnodal⟩ := exists_norm_sub_nodal_le (n := n) hk hs σ
  obtain ⟨C₂, hC₂, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := n + 1) (p := ∞) σ k
  obtain ⟨C₃, hC₃, hnode⟩ := exists_abs_apply_sub_le (n := n) (k := k) hp hs σ
  refine ⟨C₁ + C₂ * C₃, by positivity, fun M hσ hM L hL u v hv i B hB ↦ ?_⟩
  have hle := M.cellOpen_le_domainOpens i
  intro w
  have hh := (M.cell i).cellDiam_nonneg
  -- Compare with the nodal interpolant `v₀` of the continuous representative `f` of `u`.
  obtain ⟨f, hf, huf⟩ := hM.exists_continuousOn_domain_value_ae_eq (Wkp.firstOrder s u)
  rw [Wkp.value_firstOrder] at huf
  obtain ⟨v₀, hv₀, hv₀f⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hk f
  set y := W1p.restrictL hle (Wkp.firstOrder s u -
    (M.lagrangeEquivW1p k ∞ ⟨v₀, hv₀⟩ : W1p volume M.domainOpens ∞))
  have hy := (hnodal M hσ u hf huf ⟨v₀, hv₀⟩ hv₀f i).trans (mul_le_mul_of_nonneg_left
    (hB i (M.nonempty_closedInterior_inter_self i)) (by positivity))
  -- The difference `r = v₀ - v` is a polynomial on the cell, small at the nodes.
  set r : M.lagrangeSpace k := ⟨v₀, hv₀⟩ - v with hr
  set z := W1p.restrictL hle (M.lagrangeEquivW1p k ∞ r : W1p volume M.domainOpens ∞)
  have hz := hpoly (M.cell i) (hσ i) z (M.cellPolynomial k i r).property
    (M.value_restrictL_ae_cellPolynomial r (M.value_lagrangeEquivW1p_ae r) i)
    (B := C₃ * (M.cell i).cellDiam ^ (s + 1) * B) fun α ↦ by
      have hα := (M.cell i).node_mem_closedInterior hk α
      let a : M.globalNodes k :=
        ⟨(M.cell i).node k α, M.range_node_subset_globalNodes k i (mem_range_self α)⟩
      have hra : r.val a = f a - L a (W1p.ofExponentLEL le_top (Wkp.firstOrder s u)) := by
        rw [hr, Submodule.coe_sub, Pi.sub_apply, hv a]
        exact congrArg (· - _) (hv₀f a.property)
      rw [← M.eqOn_cellPolynomial k r i hα]
      refine (congrArg abs hra).trans_le ?_
      rw [abs_sub_comm]
      exact hnode M hσ hM (hL a) u hf huf hα hB
  rw [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one] at hz
  have hw : w = y + z := by
    rw [← map_add, hr, map_sub, Submodule.coe_sub, sub_add_sub_cancel]
  rw [hw, map_add, map_add]
  have h₁ := norm_add_le (W1p.value y) (W1p.value z)
  have h₂ := mul_le_mul_of_nonneg_left (norm_add_le (W1p.gradient y) (W1p.gradient z)) hh
  linear_combination h₁ + h₂ + hy + hz

/-- **Local approximation by Scott–Zhang interpolation in `W^{1,∞}`.** Let `1 ≤ p < ∞`, `0 < k` and
`σ` be given. There is `C ≥ 0` such that on every mesh with connected stars whose cells satisfy
`h ≤ σ ρ`, if `L_a` are Scott–Zhang moment functionals on `W^{1,p}` at the global nodes, `s ≤ k`,
`u ∈ W^{s+1,∞}` and `v` is the Lagrange function of degree `k` with `v(a) = L_a u`, then on every
cell `K`

`‖u - v‖_{L^∞(K)} ≤ C h_K^(s+1) B` and `‖∇(u - v)‖_{L^∞(K)} ≤ C h_K^s B`

whenever `B` bounds `|u|_{s+1,∞,K'}` on all cells `K'` meeting `K`, that is, the seminorm of `u` on
the patch of `K`. The space dimension `n + 1` is arbitrary: although neighbouring cells need not
have comparable diameters in dimension one, only the diameter of `K` appears. -/
theorem exists_norm_value_sub_le_and_norm_gradient_sub_le_top (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ s ≤ k, ∀ (u : Wkp volume M.domainOpens ∞ (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (W1p.ofExponentLEL le_top (Wkp.firstOrder s u))) →
      ∀ (i : Fin M.numCells) {B : ℝ},
        (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) ≤ B) →
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k ∞ v : W1p volume M.domainOpens ∞))
        ‖W1p.value w‖ ≤ C * (M.cell i).cellDiam ^ (s + 1) * B ∧
          ‖W1p.gradient w‖ ≤ C * (M.cell i).cellDiam ^ s * B := by
  choose c hc₀ hc using fun s : Fin (k + 1) ↦
    exists_norm_sub_le_of_le (n := n) (s := s) hp hk (Nat.lt_succ_iff.1 s.isLt) σ
  refine ⟨∑ s, c s, Finset.sum_nonneg fun s _ ↦ hc₀ s, fun M hσ hM L hL s hs u v hv i B hB ↦ ?_⟩
  intro w
  have hh := (M.cell i).cellDiam_pos
  have hB₀ : 0 ≤ B := (apply_nonneg _ _).trans (hB i (M.nonempty_closedInterior_inter_self i))
  have hle : c ⟨s, Nat.lt_succ_iff.2 hs⟩ ≤ ∑ s, c s :=
    Finset.single_le_sum (fun s _ ↦ hc₀ s) (Finset.mem_univ _)
  have h : ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
      (∑ s, c s) * (M.cell i).cellDiam ^ (s + 1) * B :=
    (hc ⟨s, Nat.lt_succ_iff.2 hs⟩ M hσ hM L hL u v hv i hB).trans (by gcongr)
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans h, le_of_mul_le_mul_left ?_ hh⟩
  refine ((le_add_of_nonneg_left (norm_nonneg _)).trans h).trans_eq ?_
  ring

/-- **Local stability of Scott–Zhang interpolation in `W^{1,∞}`.** Let `1 ≤ p < ∞`, `0 < k` and `σ`
be given. There is `C ≥ 0` such that on every mesh with connected stars whose cells satisfy
`h ≤ σ ρ`, if `L_a` are Scott–Zhang moment functionals on `W^{1,p}` at the global nodes,
`u ∈ W^{1,∞}` and `v` is the Lagrange function of degree `k` with `v(a) = L_a u`, then on every
cell `K`

`‖v‖_{L^∞(K)} ≤ ‖u‖_{L^∞(K)} + C h_K B` and `‖∇v‖_{L^∞(K)} ≤ C B`

whenever `B` bounds `‖∇u‖_{L^∞(K')}` on all cells `K'` meeting `K`. -/
theorem exists_norm_value_le_and_norm_gradient_le_top (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens ∞) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (W1p.ofExponentLEL le_top u)) →
      ∀ (i : Fin M.numCells) {B : ℝ},
        (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ ≤ B) →
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (M.lagrangeEquivW1p k ∞ v : W1p volume M.domainOpens ∞)
        ‖W1p.value w‖ ≤ ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ +
            C * (M.cell i).cellDiam * B ∧
          ‖W1p.gradient w‖ ≤ C * B := by
  obtain ⟨C, hC, hloc⟩ := exists_norm_sub_le_of_le (n := n) (s := 0) hp hk (Nat.zero_le k) σ
  refine ⟨C + 1, by positivity, fun M hσ hM L hL u v hv i B hB ↦ ?_⟩
  intro w
  set z := W1p.restrictL (M.cellOpen_le_domainOpens i) u
  have hh := (M.cell i).cellDiam_pos
  have hBi : ‖W1p.gradient z‖ ≤ B := hB i (M.nonempty_closedInterior_inter_self i)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hBi
  let u' : Wkp volume M.domainOpens ∞ (0 + 1) := u
  have hu' : Wkp.firstOrder 0 u' = u := Wkp.firstOrder_zero u
  -- Stability is the approximation property of order `s = 0`.
  have h := hloc M hσ hM L hL u' v (by rwa [hu']) i (B := B) fun j hj ↦ by
    rw [Wkp.seminorm_one_apply, Wkp.firstOrder_zero, Wkp.restrictL_one]
    exact hB j hj
  rw [hu', zero_add, pow_one] at h
  have hzw : W1p.restrictL (M.cellOpen_le_domainOpens i)
      (u - (M.lagrangeEquivW1p k ∞ v : W1p volume M.domainOpens ∞)) = z - w := map_sub _ _ _
  simp only [hzw, map_sub] at h
  have h₁ := norm_le_norm_add_norm_sub (W1p.value z) (W1p.value w)
  have h₂ := norm_le_norm_add_norm_sub (W1p.gradient z) (W1p.gradient w)
  have h₃ : ‖W1p.gradient z - W1p.gradient w‖ ≤ C * B := by
    refine le_of_mul_le_mul_left ?_ hh
    refine ((le_add_of_nonneg_left (norm_nonneg _)).trans h).trans_eq (by ring)
  have h₄ := (le_add_of_nonneg_right (mul_nonneg hh.le (norm_nonneg _))).trans h
  have h₅ := mul_nonneg hh.le hB₀
  constructor
  · linear_combination h₁ + h₄ + h₅
  · linear_combination h₂ + h₃ + hBi

/-- **The Scott–Zhang operator on `W^{1,∞}`.** Let `1 ≤ p < ∞`, `0 < k` and `σ` be given. There is
`C ≥ 0` such that every mesh with connected stars whose cells satisfy `h ≤ σ ρ` has a bounded
linear projection `I` of `W^{1,p}` onto its Lagrange functions of degree `k`, preserving
`W₀^{1,p}`, which restricts to a bounded linear projection `J` of `W^{1,∞}` onto the same
functions with the following local bounds on every cell `K`, where the *patch* of `K` consists of
the cells meeting `K`:

* stability: if `‖∇u‖_{L^∞} ≤ B` on the patch of `K`, then
  `‖J u‖_{L^∞(K)} ≤ ‖u‖_{L^∞(K)} + C h_K B` and `‖∇(J u)‖_{L^∞(K)} ≤ C B`;
* approximation: if `s ≤ k`, `u ∈ W^{s+1,∞}` and `|u|_{s+1,∞} ≤ B` on the patch of `K`, then
  `‖u - J u‖_{L^∞(K)} ≤ C h_K^(s+1) B` and `‖∇(u - J u)‖_{L^∞(K)} ≤ C h_K^s B`. -/
theorem exists_scottZhang_top (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ (I : W1p volume M.domainOpens p →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p)
        (J : W1p volume M.domainOpens ∞ →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens ∞),
        (∀ v : M.lagrangeSubmoduleW1p k M.domainOpens p, I v = v) ∧
        (∀ u ∈ w1p0Submodule volume M.domainOpens p,
          (I u : W1p volume M.domainOpens p) ∈ w1p0Submodule volume M.domainOpens p) ∧
        (∀ u, W1p.ofExponentLEL le_top (J u : W1p volume M.domainOpens ∞) =
          (I (W1p.ofExponentLEL le_top u) : W1p volume M.domainOpens p)) ∧
        (∀ v : M.lagrangeSubmoduleW1p k M.domainOpens ∞, J v = v) ∧
        (∀ (u : W1p volume M.domainOpens ∞) (i : Fin M.numCells) {B : ℝ},
          (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
            ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ ≤ B) →
          let v := W1p.restrictL (M.cellOpen_le_domainOpens i) (J u : W1p volume M.domainOpens ∞)
          ‖W1p.value v‖ ≤
              ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ +
                C * (M.cell i).cellDiam * B ∧
            ‖W1p.gradient v‖ ≤ C * B) ∧
        ∀ s ≤ k, ∀ (u : Wkp volume M.domainOpens ∞ (s + 1)) (i : Fin M.numCells) {B : ℝ},
          (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
            Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) ≤ B) →
          let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
            (Wkp.firstOrder s u - (J (Wkp.firstOrder s u) : W1p volume M.domainOpens ∞))
          ‖W1p.value w‖ ≤ C * (M.cell i).cellDiam ^ (s + 1) * B ∧
            ‖W1p.gradient w‖ ≤ C * (M.cell i).cellDiam ^ s * B := by
  obtain ⟨C, hC, happrox⟩ :=
    exists_norm_value_sub_le_and_norm_gradient_sub_le_top (n := n) hp hk σ
  obtain ⟨C', -, hstab⟩ := exists_norm_value_le_and_norm_gradient_le_top (n := n) hp hk σ
  refine ⟨max C C', hC.trans (le_max_left _ _), fun M hσ hM ↦ ?_⟩
  obtain ⟨I, L, hL, hIL, hproj, -, hzero⟩ := M.exists_scottZhangProjection (p := p) hk hp
  let R := (M.lagrangeEquivW1p k p).symm.trans (M.lagrangeEquivW1p k ∞)
  let J : W1p volume M.domainOpens ∞ →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens ∞ :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := M.lagrangeSubmoduleW1p k M.domainOpens p)
      (F' := M.lagrangeSubmoduleW1p k M.domainOpens ∞) R.toLinearMap).comp I).comp
        (W1p.ofExponentLEL le_top)
  -- Both operators give the Lagrange function with the same nodal values.
  have hJ (u : W1p volume M.domainOpens ∞) : J u =
      M.lagrangeEquivW1p k ∞ ((M.lagrangeEquivW1p k p).symm (I (W1p.ofExponentLEL le_top u))) :=
    rfl
  refine ⟨I, J, hproj, fun u hu ↦ (hzero u hu).2, fun u ↦ ?_, fun v ↦ ?_, fun u i B hB ↦ ?_,
    fun s hs u i B hB ↦ ?_⟩
  · rw [hJ, M.ofExponentLEL_lagrangeEquivW1p, LinearEquiv.apply_symm_apply]
  · have h : W1p.ofExponentLEL le_top (v : W1p volume M.domainOpens ∞) =
        (M.lagrangeEquivW1p k p ((M.lagrangeEquivW1p k ∞).symm v) : W1p volume _ p) := by
      rw [← M.ofExponentLEL_lagrangeEquivW1p (le_top : p ≤ ∞), LinearEquiv.apply_symm_apply]
    rw [hJ, h, hproj, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  · have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB i (M.nonempty_closedInterior_inter_self i))
    have hh := (M.cell i).cellDiam_nonneg
    obtain ⟨h₁, h₂⟩ := hstab M hσ hM L hL u _ (hIL _) i hB
    exact ⟨h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh) hB₀) _),
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB₀)⟩
  · have hB₀ : 0 ≤ B := (apply_nonneg _ _).trans (hB i (M.nonempty_closedInterior_inter_self i))
    have hh (m : ℕ) : 0 ≤ (M.cell i).cellDiam ^ m := pow_nonneg (M.cell i).cellDiam_nonneg m
    obtain ⟨h₁, h₂⟩ := happrox M hσ hM L hL s hs u _ (hIL _) i hB
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hh _)) hB₀),
      h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hh _)) hB₀)⟩

end TauCeti.SimplicialMesh
