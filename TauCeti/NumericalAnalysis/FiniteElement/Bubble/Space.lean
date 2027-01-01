/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp

/-!
# The space of cell bubbles of a simplicial mesh

The cell bubbles of a simplicial mesh of `ℝᵈ` are the piecewise polynomial functions of degree at
most `d + 1` that vanish on every facet of every cell. On each cell such a function is a multiple of
the bubble function of the cell, so the bubble functions of the cells, extended by zero, form a
basis of the space and its dimension is the number of cells. Cell bubbles vanish on the frontier of
the mesh region, hence lie in `W^{1,p}_0` for `p < ∞`.

The integrals over the cells are unisolvent on the space of cell bubbles. For a function `w` the
cell bubble with the same integral as `w` over every cell is the correction
`TauCeti.SimplicialMesh.bubbleCorrection`, and on a cell with `h_K ≤ σ ρ_K` it satisfies
`‖v‖_{Lᵖ(K)} + h_K ‖∇v‖_{Lᵖ(K)} ≤ C ‖w‖_{Lᵖ(K)}`. Adding it to a finite element
approximation repairs the cell means of the approximation at the cost of its error divided by the
cell diameter.

## Main declarations

* `TauCeti.SimplicialMesh.bubbleSpace`: the space of cell bubbles, a subspace of the Lagrange space
  of degree `d + 1`.
* `TauCeti.SimplicialMesh.miniSubmoduleW1p0` enriches the continuous piecewise affine space
  with cell bubbles in `W^{1,p}_0(Ω)`.
* `TauCeti.SimplicialMesh.cellBubble`: the bubble function of one cell extended by zero. These
  functions are linearly independent and span the space
  (`TauCeti.SimplicialMesh.linearIndependent_cellBubble`,
  `TauCeti.SimplicialMesh.span_range_cellBubble`).
* `TauCeti.SimplicialMesh.exists_W1p0_of_mem_bubbleSpace`: conformity in `W^{1,p}_0`.
* `TauCeti.SimplicialMesh.finrank_bubbleSpace`: the dimension is the number of cells.
* `TauCeti.SimplicialMesh.bubbleCorrection`: the cell bubble with prescribed cell integrals,
  characterized by `TauCeti.SimplicialMesh.eq_bubbleCorrection_iff`. It fixes the cell bubbles
  (`TauCeti.SimplicialMesh.bubbleCorrection_of_mem_bubbleSpace`).
* `TauCeti.SimplicialMesh.exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_bubbleCorrection`:
  its local stability.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Lemma 54.5.
-/

public section

noncomputable section

open Module Set MeasureTheory TopologicalSpace
open scoped ENNReal Gradient

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {v : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The space of cell bubbles of a mesh of `ℝᵈ`: the piecewise polynomial functions of degree at
most `d + 1` that vanish on every closed facet of every cell. -/
def bubbleSpace : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {v | v ∈ M.lagrangeSpace (d + 1) ∧
    ∀ i j, EqOn v 0 ((M.cell i).faceOpposite j).closedInterior}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ eqOn_refl _ _⟩
  add_mem' := fun hv hw ↦ ⟨add_mem hv.1 hw.1, fun i j x hx ↦ by
    simp [hv.2 i j hx, hw.2 i j hx]⟩
  smul_mem' := fun c _ hv ↦ ⟨Submodule.smul_mem _ c hv.1, fun i j x hx ↦ by simp [hv.2 i j hx]⟩

/-- A function is a cell bubble iff it lies in the Lagrange space of degree `d + 1` and vanishes on
every closed facet of every cell. -/
theorem mem_bubbleSpace_iff : v ∈ M.bubbleSpace ↔ v ∈ M.lagrangeSpace (d + 1) ∧
    ∀ i j, EqOn v 0 ((M.cell i).faceOpposite j).closedInterior :=
  Iff.rfl

theorem bubbleSpace_le_lagrangeSpace : M.bubbleSpace ≤ M.lagrangeSpace (d + 1) :=
  fun _ hv ↦ hv.1

/-- The space of cell bubbles is finite-dimensional. -/
instance finiteDimensional_bubbleSpace : FiniteDimensional ℝ M.bubbleSpace :=
  Submodule.finiteDimensional_of_le M.bubbleSpace_le_lagrangeSpace

/-- Cell bubbles vanish on the frontier of the mesh region. -/
theorem eqOn_zero_frontier_of_mem_bubbleSpace (hv : v ∈ M.bubbleSpace) :
    EqOn v 0 (frontier M.domain) := fun _ hx ↦ by
  obtain ⟨i, j, hj, -⟩ := M.mem_frontier_domain_iff.1 hx
  exact hv.2 i j hj

/-- **Conformity of the cell bubbles in `W^{1,p}_0`.** For `1 ≤ p < ∞` every cell bubble is the
value of an element of `W^{1,p}_0` of the open mesh domain, whose weak gradient is its classical
gradient almost everywhere. -/
theorem exists_W1p0_of_mem_bubbleSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hv : v ∈ M.bubbleSpace) :
    ∃ u : W1p0 volume M.domainOpens p,
      W1p.value (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] v ∧
        W1p.gradient (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens] ∇ v :=
  M.exists_W1p0_of_mem_lagrangeSpace hp hv.1 (M.eqOn_zero_frontier_of_mem_bubbleSpace hv)

/-! ### The scalar MINI velocity space -/

section Mini

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (Ω p) in
/-- The scalar MINI velocity space consists of elements of `W^{1,p}_0(Ω)` that agree almost
everywhere on `Ω` with the sum of a continuous piecewise affine function on the mesh and a
linear combination of its cell bubbles. -/
def miniSubmoduleW1p0 : Submodule ℝ (W1p0 volume Ω p) :=
  (Ω.submoduleW1pOf p (M.lagrangeSpace 1 ⊔ M.bubbleSpace)).comap (W1p0 volume Ω p).subtype

/-- Membership amounts to having a piecewise affine plus bubble representative. -/
theorem mem_miniSubmoduleW1p0_iff {u : W1p0 volume Ω p} :
    u ∈ M.miniSubmoduleW1p0 Ω p ↔ ∃ f ∈ M.lagrangeSpace 1 ⊔ M.bubbleSpace,
      W1p.value (u : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set _)] f :=
  Opens.mem_submoduleW1pOf_iff

/-- The MINI velocity space contains the continuous piecewise affine functions in
`W^{1,p}_0(Ω)`. -/
theorem lagrangeSubmoduleW1p0_le_miniSubmoduleW1p0 :
    M.lagrangeSubmoduleW1p0 1 Ω p ≤ M.miniSubmoduleW1p0 Ω p := by
  rw [lagrangeSubmoduleW1p0_def]
  exact Submodule.comap_mono (Opens.submoduleW1pOf_mono le_sup_left)

/-- A MINI velocity component is a Dirichlet Lagrange function of degree at most `d + 1`. -/
theorem miniSubmoduleW1p0_le_lagrangeSubmoduleW1p0 :
    M.miniSubmoduleW1p0 Ω p ≤ M.lagrangeSubmoduleW1p0 (d + 1) Ω p := by
  rw [lagrangeSubmoduleW1p0_def]
  exact Submodule.comap_mono (Opens.submoduleW1pOf_mono
    (sup_le (M.lagrangeSpace_mono (by omega)) M.bubbleSpace_le_lagrangeSpace))

instance finiteDimensional_miniSubmoduleW1p0 : FiniteDimensional ℝ (M.miniSubmoduleW1p0 Ω p) :=
  Submodule.finiteDimensional_of_le M.miniSubmoduleW1p0_le_lagrangeSubmoduleW1p0

end Mini

/-! ### The bubble of a cell -/

/-- The bubble function of cell `i`, extended by zero to the whole space. -/
def cellBubble (i : Fin M.numCells) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (M.cell i).closedInterior.indicator ((M.cell i).bubble (M.affineSpan_cell_eq_top i))

omit [NeZero d] in
/-- The bubble of a cell is the indicator of the closed cell applied to its bubble function. -/
theorem cellBubble_def (i : Fin M.numCells) : M.cellBubble i =
    (M.cell i).closedInterior.indicator ((M.cell i).bubble (M.affineSpan_cell_eq_top i)) :=
  (rfl)

omit [NeZero d] in
/-- At a point of its closed cell, the bubble of a cell is the bubble function of the cell. -/
@[simp]
theorem cellBubble_of_mem {i : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell i).closedInterior) :
    M.cellBubble i x = (M.cell i).bubble (M.affineSpan_cell_eq_top i) x :=
  indicator_of_mem hx _

omit [NeZero d] in
/-- On its closed cell, `cellBubble` is the bubble function of the cell. -/
theorem eqOn_cellBubble (i : Fin M.numCells) :
    EqOn (M.cellBubble i) ((M.cell i).bubble (M.affineSpan_cell_eq_top i))
      (M.cell i).closedInterior :=
  fun _ ↦ M.cellBubble_of_mem

omit [NeZero d] in
/-- The bubble of a cell vanishes off its closed cell. -/
@[simp]
theorem cellBubble_of_notMem {i : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ (M.cell i).closedInterior) : M.cellBubble i x = 0 :=
  indicator_of_notMem hx _

/-- The bubble of one cell vanishes on every other closed cell. -/
theorem eqOn_cellBubble_zero_of_ne {i j : Fin M.numCells} (hij : i ≠ j) :
    EqOn (M.cellBubble i) 0 (M.cell j).closedInterior := by
  intro x hxj
  by_cases hxi : x ∈ (M.cell i).closedInterior
  · have hspan := M.affineSpan_cell_eq_top i
    -- The point `x` is not in the open cell `i`, which would meet the open cell `j`.
    have hx : x ∉ (M.cell i).interior := fun hx ↦ by
      rw [← (M.cell i).interior_closedInterior hspan] at hx
      rw [← (M.cell j).closure_cellOpen ((M.cell j).cellOpen_nonempty
        (M.affineSpan_cell_eq_top j)), Affine.Simplex.coe_cellOpen] at hxj
      exact disjoint_left.1
        ((M.disjoint_interior_closedInterior hij).closure_right isOpen_interior) hx hxj
    -- Hence `x` lies on a facet of cell `i`, where the bubble function vanishes.
    obtain ⟨l, hl⟩ := mem_iUnion.1 ((M.cell i).closedInterior_sdiff_interior.subset ⟨hxi, hx⟩)
    rw [M.eqOn_cellBubble i hxi]
    exact (M.cell i).bubble_eq_zero_of_mem_closedInterior_faceOpposite hspan hl
  · exact M.cellBubble_of_notMem hxi

theorem cellBubble_mem_bubbleSpace (i : Fin M.numCells) : M.cellBubble i ∈ M.bubbleSpace := by
  refine ⟨M.mem_lagrangeSpace_iff.2 ⟨fun x hx ↦ M.cellBubble_of_notMem
    fun h ↦ hx (M.closedInterior_subset_domain i h), fun j ↦ ?_⟩, fun j l x hx ↦ ?_⟩
  · obtain rfl | hij := eq_or_ne i j
    · exact ⟨_, (M.cell i).bubble_mem_polynomialsDegLE _, M.eqOn_cellBubble i⟩
    · exact ⟨0, zero_mem _, M.eqOn_cellBubble_zero_of_ne hij⟩
  · have hxj := (M.cell j).closedInterior_faceOpposite_subset_closedInterior l hx
    obtain rfl | hij := eq_or_ne i j
    · rw [M.eqOn_cellBubble i hxj]
      exact (M.cell i).bubble_eq_zero_of_mem_closedInterior_faceOpposite _ hx
    · exact M.eqOn_cellBubble_zero_of_ne hij hxj

/-- On the closed cell `i`, a combination of the cell bubbles is its `i`-th term. -/
theorem eqOn_sum_smul_cellBubble (c : Fin M.numCells → ℝ) (i : Fin M.numCells) :
    EqOn (∑ j, c j • M.cellBubble j) (c i • (M.cell i).bubble (M.affineSpan_cell_eq_top i))
      (M.cell i).closedInterior := fun x hx ↦ by
  rw [Finset.sum_apply, Finset.sum_eq_single i, Pi.smul_apply, Pi.smul_apply,
    M.eqOn_cellBubble i hx]
  · exact fun j _ hj ↦ by simp [M.eqOn_cellBubble_zero_of_ne hj hx]
  · simp

/-- Every cell bubble is a combination of the bubbles of the cells. -/
theorem mem_bubbleSpace_iff_exists_eq_sum :
    v ∈ M.bubbleSpace ↔ ∃ c : Fin M.numCells → ℝ, v = ∑ i, c i • M.cellBubble i := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨h0, hq⟩ := M.mem_lagrangeSpace_iff.1 hv.1
    choose q hq hvq using hq
    have hc (i) : ∃ c : ℝ, q i = c • (M.cell i).bubble (M.affineSpan_cell_eq_top i) :=
      (M.cell i).exists_eq_smul_bubble _ (hq i) fun j x hx ↦ by
        rw [← hvq i ((M.cell i).closedInterior_faceOpposite_subset_closedInterior j hx),
          hv.2 i j hx]
    choose c hc using hc
    refine ⟨c, funext fun x ↦ ?_⟩
    by_cases hx : x ∈ M.domain
    · obtain ⟨i, hi⟩ := M.mem_domain.1 hx
      rw [M.eqOn_sum_smul_cellBubble c i hi, hvq i hi, hc i]
    · have hsum := M.bubbleSpace.sum_mem (t := Finset.univ) (f := fun i ↦ c i • M.cellBubble i)
        fun i _ ↦ Submodule.smul_mem _ (c i) (M.cellBubble_mem_bubbleSpace i)
      rw [h0 hx, (M.mem_lagrangeSpace_iff.1 hsum.1).1 hx]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (c i) (M.cellBubble_mem_bubbleSpace i)

/-- Multiplying each cell polynomial by its bubble gives a linear assembly into
the zero-trace Sobolev space for every finite exponent `p ≥ 1`. The assembled value
agrees almost everywhere on each cell with the corresponding product. -/
theorem exists_cellBubble_mul_map (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ A : (Fin M.numCells → polynomialsDegLE (Fin d) k) →ₗ[ℝ] W1p0 volume M.domainOpens p,
      ∀ w i, W1p.value (A w : W1p volume M.domainOpens p)
        =ᵐ[volume.restrict (M.cell i).closedInterior]
          (M.cell i).bubble (M.affineSpan_cell_eq_top i) * (w i).val := by
  let B : (Fin M.numCells → polynomialsDegLE (Fin d) k) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    LinearMap.lsum ℝ _ ℝ fun i ↦
      LinearMap.mul ℝ _ (M.cellBubble i) ∘ₗ (polynomialsDegLE (Fin d) k).subtype
  have hB (w : Fin M.numCells → polynomialsDegLE (Fin d) k) (x : EuclideanSpace ℝ (Fin d)) :
      B w x = ∑ i, M.cellBubble i x * (w i).val x := by
    simp [B, LinearMap.sum_apply, Finset.sum_apply]
  have heq (w) (i) : EqOn (B w)
      ((M.cell i).bubble (M.affineSpan_cell_eq_top i) * (w i).val)
      (M.cell i).closedInterior := by
    intro x hx
    simpa only [hB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_comm] using
      M.eqOn_sum_smul_cellBubble (fun j ↦ (w j).val x) i hx
  have hmem (w) : B w ∈ M.lagrangeSpace (d + 1 + k) := by
    refine M.mem_lagrangeSpace_iff.2 ⟨fun x hx ↦ ?_, fun i ↦
      ⟨_, mul_mem_polynomialsDegLE ((M.cell i).bubble_mem_polynomialsDegLE _)
        (w i).property, heq w i⟩⟩
    rw [hB]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [M.cellBubble_of_notMem (fun hi ↦ hx (M.closedInterior_subset_domain i hi)), zero_mul]
  let L := (M.lagrangeEquivW1p (d + 1 + k) p).toLinearMap ∘ₗ B.codRestrict _ hmem
  have hzero (w) : (L w : W1p volume M.domainOpens p) ∈ w1p0Submodule volume M.domainOpens p := by
    apply M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp
    intro x hx
    rw [LinearMap.codRestrict_apply, hB, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [M.eqOn_zero_frontier_of_mem_bubbleSpace (M.cellBubble_mem_bubbleSpace i) hx,
        Pi.zero_apply, zero_mul]
  refine ⟨((M.lagrangeSubmoduleW1p _ _ _).subtype.comp L).codRestrict _ hzero, fun w i ↦ ?_⟩
  have h := M.value_lagrangeEquivW1p_ae (p := p) (B.codRestrict _ hmem w)
  exact Filter.EventuallyEq.trans (M.ae_restrict_domainOpens_iff.mp h i)
    ((heq w i).aeEq_restrict (M.cell i).isClosed_closedInterior.measurableSet)

/-! ### Matching the cell means -/

/-- The cell bubble with the same integral over every cell as `w`. -/
def bubbleCorrection (w : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  ∑ i, ((∫ x in (M.cell i).closedInterior, w x) /
    ∫ x in (M.cell i).closedInterior, (M.cell i).bubble (M.affineSpan_cell_eq_top i) x) •
      M.cellBubble i

variable (w : EuclideanSpace ℝ (Fin d) → ℝ)

omit [NeZero d] in
/-- The correction as a combination of the bubbles of the cells: the coefficient of a cell is the
integral of `w` over the cell divided by the integral of the bubble function of the cell. -/
theorem bubbleCorrection_def : M.bubbleCorrection w =
    ∑ i, ((∫ x in (M.cell i).closedInterior, w x) /
      ∫ x in (M.cell i).closedInterior, (M.cell i).bubble (M.affineSpan_cell_eq_top i) x) •
        M.cellBubble i :=
  (rfl)

omit [NeZero d] in
/-- The correction of the zero function is zero. -/
@[simp]
theorem bubbleCorrection_zero : M.bubbleCorrection 0 = 0 := by
  simp [bubbleCorrection_def]

omit [NeZero d] in
/-- The correction commutes with negation. -/
@[simp]
theorem bubbleCorrection_neg : M.bubbleCorrection (-w) = -M.bubbleCorrection w := by
  simp [bubbleCorrection_def, integral_neg, neg_div]

omit [NeZero d] in
/-- The correction commutes with scalar multiplication. -/
@[simp]
theorem bubbleCorrection_smul (c : ℝ) :
    M.bubbleCorrection (c • w) = c • M.bubbleCorrection w := by
  simp [bubbleCorrection_def, integral_const_mul, mul_div_assoc, mul_smul, Finset.smul_sum]

variable {w} in
omit [NeZero d] in
/-- The correction is additive on functions integrable on every cell. -/
theorem bubbleCorrection_add {w' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ i, IntegrableOn w (M.cell i).closedInterior)
    (hw' : ∀ i, IntegrableOn w' (M.cell i).closedInterior) :
    M.bubbleCorrection (w + w') = M.bubbleCorrection w + M.bubbleCorrection w' := by
  simp only [bubbleCorrection_def, ← Finset.sum_add_distrib, ← add_smul, ← add_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  rw [integral_add (hw i) (hw' i)]

variable {w} in
omit [NeZero d] in
/-- The correction commutes with subtraction on functions integrable on every cell. -/
theorem bubbleCorrection_sub {w' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ i, IntegrableOn w (M.cell i).closedInterior)
    (hw' : ∀ i, IntegrableOn w' (M.cell i).closedInterior) :
    M.bubbleCorrection (w - w') = M.bubbleCorrection w - M.bubbleCorrection w' := by
  rw [sub_eq_add_neg, M.bubbleCorrection_add hw fun i ↦ (hw' i).neg, bubbleCorrection_neg,
    ← sub_eq_add_neg]

variable {w} in
omit [NeZero d] in
/-- The correction depends only on the almost everywhere class on the open mesh domain. -/
theorem bubbleCorrection_congr_ae {w' : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : w =ᵐ[volume.restrict M.domainOpens] w') :
    M.bubbleCorrection w = M.bubbleCorrection w' := by
  simp only [bubbleCorrection_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_congr_ae (ae_mono (M.restrict_closedInterior_le i) h)]

/-- On a closed cell the correction is the multiple of the bubble function of the cell with the
integral of `w` over the cell. -/
theorem eqOn_bubbleCorrection (i : Fin M.numCells) :
    EqOn (M.bubbleCorrection w) (((∫ x in (M.cell i).closedInterior, w x) /
      ∫ x in (M.cell i).closedInterior, (M.cell i).bubble (M.affineSpan_cell_eq_top i) x) •
        (M.cell i).bubble (M.affineSpan_cell_eq_top i)) (M.cell i).closedInterior :=
  M.eqOn_sum_smul_cellBubble _ i

theorem bubbleCorrection_mem_bubbleSpace : M.bubbleCorrection w ∈ M.bubbleSpace :=
  M.mem_bubbleSpace_iff_exists_eq_sum.2 ⟨_, rfl⟩

/-- The correction of `w` has the same integral as `w` over every cell. -/
@[simp]
theorem setIntegral_bubbleCorrection (i : Fin M.numCells) :
    ∫ x in (M.cell i).closedInterior, M.bubbleCorrection w x =
      ∫ x in (M.cell i).closedInterior, w x := by
  rw [setIntegral_congr_fun (M.cell i).isClosed_closedInterior.measurableSet
    (M.eqOn_bubbleCorrection w i)]
  simp only [Pi.smul_apply, integral_const_mul, smul_eq_mul]
  exact div_mul_cancel₀ _ ((M.cell i).setIntegral_bubble_pos _).ne'

variable {w} in
/-- **Unisolvence of the cell means on the cell bubbles.** A cell bubble is the correction of `w`
iff it has the same integral as `w` over every cell. -/
theorem eq_bubbleCorrection_iff (hv : v ∈ M.bubbleSpace) :
    v = M.bubbleCorrection w ↔ ∀ i, ∫ x in (M.cell i).closedInterior, v x =
      ∫ x in (M.cell i).closedInterior, w x := by
  refine ⟨fun h i ↦ by rw [h, setIntegral_bubbleCorrection], fun h ↦ ?_⟩
  obtain ⟨c, rfl⟩ := M.mem_bubbleSpace_iff_exists_eq_sum.1 hv
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • M.cellBubble i) ?_
  rw [← h i, setIntegral_congr_fun (M.cell i).isClosed_closedInterior.measurableSet
    (M.eqOn_sum_smul_cellBubble c i)]
  simp only [Pi.smul_apply, integral_const_mul, smul_eq_mul]
  exact (mul_div_cancel_right₀ _ ((M.cell i).setIntegral_bubble_pos _).ne').symm

/-- The correction of a cell bubble is the cell bubble. -/
theorem bubbleCorrection_of_mem_bubbleSpace (hv : v ∈ M.bubbleSpace) : M.bubbleCorrection v = v :=
  ((M.eq_bubbleCorrection_iff hv).2 fun _ ↦ rfl).symm

/-- The correction is idempotent. -/
@[simp]
theorem bubbleCorrection_bubbleCorrection :
    M.bubbleCorrection (M.bubbleCorrection w) = M.bubbleCorrection w :=
  M.bubbleCorrection_of_mem_bubbleSpace (M.bubbleCorrection_mem_bubbleSpace w)

/-- The bubbles of the cells are linearly independent. -/
theorem linearIndependent_cellBubble : LinearIndependent ℝ M.cellBubble := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨x, hx⟩ := (M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i)
  have h := M.eqOn_sum_smul_cellBubble c i ((M.cell i).cellOpen_subset_closedInterior hx)
  rw [(M.cell i).coe_cellOpen_eq_interior (M.affineSpan_cell_eq_top i)] at hx
  rw [hc, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_eq_mul] at h
  exact h.resolve_right ((M.cell i).bubble_pos _ hx).ne'

/-- The bubbles of the cells span the space of cell bubbles. -/
theorem span_range_cellBubble : Submodule.span ℝ (range M.cellBubble) = M.bubbleSpace := by
  ext v
  rw [Submodule.mem_span_range_iff_exists_fun, mem_bubbleSpace_iff_exists_eq_sum]
  simp only [eq_comm]

/-- The dimension of the space of cell bubbles is the number of cells. -/
theorem finrank_bubbleSpace : finrank ℝ M.bubbleSpace = M.numCells := by
  rw [← span_range_cellBubble, finrank_span_eq_card M.linearIndependent_cellBubble,
    Fintype.card_fin]

/-- **Local stability of the correction** on shape-regular cells. Let `1 ≤ p ≤ ∞`. For every real
`σ` there is `C ≥ 0` such that for every mesh of `ℝᵈ`, every function `w` and every `v ∈ W^{1,p}` of
the open mesh domain represented by the cell bubble with the same integrals over the cells as `w`,
every cell `K` with `h_K ≤ σ ρ_K` and `w ∈ Lᵖ(K)` satisfies
`‖v‖_{Lᵖ(K)} + h_K ‖∇v‖_{Lᵖ(K)} ≤ C ‖w‖_{Lᵖ(K)}`. -/
theorem exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_bubbleCorrection {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) {w : EuclideanSpace ℝ (Fin d) → ℝ}
      (v : W1p volume M.domainOpens p),
      W1p.value v =ᵐ[volume.restrict M.domainOpens] M.bubbleCorrection w →
      ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
        MemLp w p (volume.restrict (M.cell i).closedInterior) →
        ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) v)‖ +
            (M.cell i).cellDiam *
              ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) v)‖ ≤
          C * lpNorm w p (volume.restrict (M.cell i).closedInterior) := by
  obtain ⟨C, hC₀, hC⟩ :=
    Affine.Simplex.exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_smul_bubble
      (n := d) (p := p) σ
  refine ⟨C, hC₀, fun M w v hv i hσ hw ↦ ?_⟩
  have hle := M.cellOpen_le_domainOpens i
  refine hC (M.cell i) (M.affineSpan_cell_eq_top i) hσ hw _ ?_
  filter_upwards [W1p.value_restrictL_ae hle v,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle) hv,
    ae_restrict_mem (M.cell i).cellOpen.isOpen.measurableSet] with x hx hvx hmem
  rw [hx, hvx, M.eqOn_bubbleCorrection _ i ((M.cell i).cellOpen_subset_closedInterior hmem)]

local notation "H" m:max => W1p volume (domainOpens m) 2
local notation "K" m:max i:max => Affine.Simplex.closedInterior (cell m i)

/-- Arbitrary scalar cell means admit a zero-boundary bubble lifting. On each cell satisfying
the shape bound, the diameter times the L² norm of the gradient is bounded by a uniform
constant times the L² norm of the prescribed constant on that cell. -/
theorem exists_bubble_mean (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ (M : SimplicialMesh d) (a : Fin M.numCells → ℝ),
      ∃ v : W1p0 volume M.domainOpens 2,
        (∃ f ∈ M.bubbleSpace, W1p.value (v : H M) =ᵐ[volume.restrict M.domainOpens] f) ∧
        (∀ i, ∫ x in K M i, W1p.value (v : H M) x = volume.real (K M i) * a i) ∧
        ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
          (M.cell i).cellDiam ^ 2 *
            ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (v : H M))‖ ^ 2 ≤
          C ^ 2 * (volume.real (K M i) * (a i) ^ 2) := by
  obtain ⟨C, hC, hstab⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_ae_eq_bubbleCorrection (d := d) (p := 2) σ
  refine ⟨C + 1, by positivity, fun M a ↦ ?_⟩
  let w := M.brokenPolyToLp 2 fun i ↦ MvPolynomial.C (a i)
  have hw (i) : ⇑w =ᵐ[volume.restrict (K M i)] fun _ ↦ a i := by
    simpa only [polynomialEvalₗ_C] using
      M.coeFn_brokenPolyToLp 2 (fun j ↦ MvPolynomial.C (a j)) i
  obtain ⟨v, hv, -⟩ := M.exists_W1p0_of_mem_bubbleSpace (p := 2) (by simp)
    (M.bubbleCorrection_mem_bubbleSpace w)
  refine ⟨v, ⟨_, M.bubbleCorrection_mem_bubbleSpace w, hv⟩, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [integral_congr_ae (ae_mono (M.restrict_closedInterior_le i) hv),
      M.setIntegral_bubbleCorrection, integral_congr_ae (hw i), setIntegral_const, smul_eq_mul]
  have hm := (Lp.memLp w).mono_measure (M.restrict_closedInterior_le i)
  have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans (hstab M v hv i hi hm)
  have hs : lpNorm w 2 (volume.restrict (K M i)) ^ 2 = volume.real (K M i) * a i ^ 2 := by
    rw [lpNorm_two_eq_sqrt_integral_norm_sq hm.aestronglyMeasurable, Real.sq_sqrt (by positivity),
      integral_congr_ae ((hw i).mono fun x hx ↦ congrArg (fun z : ℝ ↦ ‖z‖ ^ 2) hx),
      setIntegral_const, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [← hs, ← mul_pow, ← mul_pow]
  have := (M.cell i).cellDiam_pos
  exact pow_le_pow_left₀ (by positivity) (hb.trans
    (mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg)) 2

end SimplicialMesh

end TauCeti
