/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
import TauCeti.NumericalAnalysis.FiniteElement.ContinuousRepresentative
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Scott–Zhang interpolation in `W^{1,∞}`

The Scott–Zhang nodal functionals are moments of a Sobolev function on a cell or of its trace on a
facet. They are defined on `W^{1,p}` for `p < ∞`, but the region `Ω` of a mesh is bounded, so they
also act on `W^{1,∞}(Ω) ⊆ W^{1,p}(Ω)`. This file proves the local estimates of the resulting
interpolation in the `L^∞` norm. Let `0 < k`, and let `v` be the Lagrange function of degree `k`
whose nodal values are the Scott–Zhang moments of `u`. On a mesh with connected stars whose cells
satisfy `h ≤ σ ρ`, on every cell `K` with patch `S_K`, the union of the cells meeting `K`,

* `‖u - v‖_{L^∞(K)} ≤ C h_K^(s+1) |u|_{s+1,∞,S_K}` and
  `‖∇(u - v)‖_{L^∞(K)} ≤ C h_K^s |u|_{s+1,∞,S_K}` for `s ≤ k`
  (`TauCeti.SimplicialMesh.exists_norm_value_sub_le_and_norm_gradient_sub_le_top`);
* `‖v‖_{L^∞(K)} ≤ ‖u‖_{L^∞(K)} + C h_K ‖∇u‖_{L^∞(S_K)}` and `‖∇v‖_{L^∞(K)} ≤ C ‖∇u‖_{L^∞(S_K)}`
  (`TauCeti.SimplicialMesh.exists_norm_value_le_and_norm_gradient_le_top`).

An `L^∞` norm on the patch is the maximum of the norms on its cells, so it is stated through a
common bound `B` on those cells. `TauCeti.SimplicialMesh.exists_scottZhang_top` collects the
estimates for one bounded projection of `W^{1,∞}`, the restriction of a projection of `W^{1,p}`. It
also returns the Scott–Zhang functionals `L_a` that give the nodal values of the projection, so the
estimates for finite exponents in `ScottZhang/Stability.lean` apply to the same operator.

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
  set C₂ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ^ (1 / p.toReal)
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
  have h := hi i ha (.inl rfl) hσ (W1p.ofExponentLEL le_top u)
  rw [hv] at h
  have hh : 0 < K.cellDiam := K.cellDiam_pos
  have hb : Bornology.IsBounded (K.cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    simpa only [K.coe_cellOpen] using K.isBounded_interior_closedInterior
  -- Compare the diameter-weighted seminorms of orders `0` and `1` for the exponents `p` and `∞`.
  let v' : Wkp volume K.cellOpen ∞ (0 + 1) := v
  have hv' : Wkp.firstOrder 0 v' = v := Wkp.firstOrder_zero v
  have hvp : Wkp.firstOrder 0 (Wkp.ofExponentLEL (le_top : p ≤ ⊤) (0 + 1) v') =
      W1p.ofExponentLEL (le_top : p ≤ ⊤) v := by
    rw [Wkp.firstOrder_zero, Wkp.ofExponentLEL_one]
    rfl
  have hvalue := Wkp.diam_rpow_mul_seminorm_ofExponentLEL_le hb (le_top : p ≤ ⊤)
    (Nat.zero_le (0 + 1)) v'
  have hgrad := Wkp.diam_rpow_mul_seminorm_ofExponentLEL_le hb (le_top : p ≤ ⊤)
    (Nat.le_add_left 1 0) v'
  rw [K.diam_cellOpen (K.cellOpen_nonempty (M.affineSpan_cell_eq_top i)),
    finrank_euclideanSpace_fin] at hvalue hgrad
  rw [Wkp.seminorm_zero_apply, Wkp.seminorm_zero_apply, ← Wkp.value_firstOrder,
    ← Wkp.value_firstOrder, hv', hvp] at hvalue
  rw [Wkp.seminorm_one_apply, Wkp.seminorm_one_apply, hv', hvp] at hgrad
  set e : ℝ := (n + 1) * (1 / p).toReal
  have he : ((n + 1 : ℕ) : ℝ) / p.toReal = e := by simp [e, div_eq_mul_inv]
  simp only [he, ENNReal.toReal_top, div_zero, sub_zero, Nat.cast_zero, zero_sub, Real.rpow_zero,
    mul_one] at hvalue
  simp only [he, ENNReal.toReal_top, div_zero, Nat.cast_one, Real.rpow_one,
    sub_eq_add_neg, Real.rpow_add hh, neg_zero, add_zero] at hgrad
  refine h.trans ?_
  linear_combination C₁ * hvalue + C₁ * hgrad

/-! ### The nodal error -/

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
  obtain ⟨C₂, hC₂, happrox⟩ := exists_polynomial_norm_sub_le (d := n + 1) (p := ∞) σ s
  refine ⟨C₁ * (C₂ + C₂) + C₂, by positivity, fun M a L hL ↦ ?_⟩
  obtain ⟨i, ha, hi⟩ := hnode M hL
  refine ⟨i, ha, fun hσ u f hf hu ↦ ?_⟩
  have hle := M.cellOpen_le_domainOpens i
  obtain ⟨q, P, hP, h₀, h₁, hfq⟩ := happrox (M.cell i) hσ
    (M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain) hle u
  have hfa := hfq (.inl (by rw [ENNReal.mul_top (by simp)]; exact ENNReal.natCast_lt_top _))
    (hf.mono (M.closedInterior_subset_domain i))
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle) hu) a ha
  rw [ENNReal.toReal_top, div_zero, sub_zero, ← Nat.cast_add_one, Real.rpow_natCast] at hfa
  have hLz := hi hσ (Wkp.firstOrder s u - P)
  have hLP : L (W1p.ofExponentLEL le_top P) = q.val a :=
    hL.apply_eq_of_value_ae_eq_polynomial ⟨q, polynomialsDegLE_mono _ hs q.property⟩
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
          (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hh)) hC₁)) hfa)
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
    · rw [hL.apply_eq_of_mem_faceOpposite hface hf (by
        rwa [W1p.ofExponentLEL_apply, W1p.coeFn_value_ofExponentLE, Wkp.value_firstOrder]),
        sub_self, abs_zero]
      positivity
    · push Not at hface
      have hai : a.val ∈ (M.cell i).interior := by
        rw [Simplex.closedInterior_eq_interior_union] at ha
        exact ha.resolve_right fun h => (mem_iUnion.1 h).elim (hface i)
      obtain rfl := eq_of_mem_interior_of_mem_closedInterior hai haj
      exact hmain (le_mul_of_one_le_left hh hκ)
  · exact hmain ((M.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty (by omega) hσ hM
      ⟨a, haj, ha⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh))

/-! ### Local approximation and stability -/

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
  have hsob : ((n + 1 : ℕ) : ℝ≥0∞) < (s + 1 : ℕ) * ∞ ∨ ((∞ : ℝ≥0∞) = 1 ∧ n + 1 ≤ s + 1) :=
    .inl (by rw [ENNReal.mul_top (by simp)]; exact ENNReal.natCast_lt_top _)
  obtain ⟨C₁, hC₁, hnodal⟩ := exists_globalInterpolation_norm_value_add_mul_norm_gradient_le
    (d := n + 1) (p := ∞) σ hk hs hsob
  obtain ⟨C₂, hC₂, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := n + 1) (p := ∞) σ k
  obtain ⟨C₃, hC₃, hnode⟩ := exists_abs_apply_sub_le (n := n) (k := k) hp hs σ
  refine ⟨C₁ + C₂ * C₃, by positivity, fun M hσ hM L hL u v hv i B hB ↦ ?_⟩
  have hle := M.cellOpen_le_domainOpens i
  intro w
  have hh := (M.cell i).cellDiam_nonneg
  -- Compare with the nodal interpolant `v₀` of the continuous representative `f` of `u`.
  obtain ⟨f, hf, huf⟩ := hM.exists_continuousOn_domain_value_ae_eq hsob u
  obtain ⟨v₀, hv₀, hv₀f⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hk f
  set y := W1p.restrictL hle (Wkp.firstOrder s u -
    (M.lagrangeEquivW1p k ∞ ⟨v₀, hv₀⟩ : W1p volume M.domainOpens ∞))
  have hy := (hnodal M u hf huf ⟨v₀, hv₀⟩ hv₀f i (hσ i)).trans (mul_le_mul_of_nonneg_left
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
`W₀^{1,p}`, whose nodal values `(I u)(a) = L_a u` are given by Scott–Zhang moment functionals `L_a`,
and which restricts to a bounded linear projection `J` of `W^{1,∞}` onto the same functions with the
following local bounds on every cell `K`, where the *patch* of `K` consists of
the cells meeting `K`:

* stability: if `‖∇u‖_{L^∞} ≤ B` on the patch of `K`, then
  `‖J u‖_{L^∞(K)} ≤ ‖u‖_{L^∞(K)} + C h_K B` and `‖∇(J u)‖_{L^∞(K)} ≤ C B`;
* approximation: if `s ≤ k`, `u ∈ W^{s+1,∞}` and `|u|_{s+1,∞} ≤ B` on the patch of `K`, then
  `‖u - J u‖_{L^∞(K)} ≤ C h_K^(s+1) B` and `‖∇(u - J u)‖_{L^∞(K)} ≤ C h_K^s B`. -/
theorem exists_scottZhang_top (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ (I : W1p volume M.domainOpens p →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p)
        (L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p))
        (J : W1p volume M.domainOpens ∞ →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens ∞),
        (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) ∧
        (∀ u (a : M.globalNodes k), ((M.lagrangeEquivW1p k p).symm (I u)).val a = L a u) ∧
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
      M.lagrangeEquivW1p k ∞ ((M.lagrangeEquivW1p k p).symm (I (W1p.ofExponentLEL le_top u))) := by
    simp only [J, R, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  refine ⟨I, L, J, hL, hIL, hproj, fun u hu ↦ (hzero u hu).2, fun u ↦ ?_, fun v ↦ ?_,
    fun u i B hB ↦ ?_, fun s hs u i B hB ↦ ?_⟩
  · rw [hJ, M.ofExponentLEL_lagrangeEquivW1p, LinearEquiv.apply_symm_apply]
  · have h : W1p.ofExponentLEL le_top (v : W1p volume M.domainOpens ∞) =
        (M.lagrangeEquivW1p k p ((M.lagrangeEquivW1p k ∞).symm v) : W1p volume _ p) := by
      rw [← M.ofExponentLEL_lagrangeEquivW1p (le_top : p ≤ ∞), LinearEquiv.apply_symm_apply]
    rw [hJ, h, hproj, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  · have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB i (M.nonempty_closedInterior_inter_self i))
    have hh := (M.cell i).cellDiam_nonneg
    obtain ⟨h₁, h₂⟩ := hstab M hσ hM L hL u _ (hIL _) i hB
    rw [hJ]
    exact ⟨h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh) hB₀) _),
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB₀)⟩
  · have hB₀ : 0 ≤ B := (apply_nonneg _ _).trans (hB i (M.nonempty_closedInterior_inter_self i))
    have hh (m : ℕ) : 0 ≤ (M.cell i).cellDiam ^ m := pow_nonneg (M.cell i).cellDiam_nonneg m
    obtain ⟨h₁, h₂⟩ := happrox M hσ hM L hL s hs u _ (hIL _) i hB
    rw [hJ]
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hh _)) hB₀),
      h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hh _)) hB₀)⟩

end TauCeti.SimplicialMesh
