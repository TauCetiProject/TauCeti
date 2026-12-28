/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.MeasureTheory.Function.L2Space.BilinForm
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# Lifting polynomial moments by cell bubbles

To reconstruct a broken pressure in the Dirichlet Sobolev space, one can first smooth
it across facets and then correct the lost moments independently on each cell. The
correction must preserve the traces of the smoothed function. Multiplying a polynomial
of degree at most `k` by the cell bubble ensures this and leaves just enough freedom to
match all moments through degree `k`.

The weighted mass matrix is positive definite because the bubble is positive in the
open cell. Pulling both sides of the moment equation back to the reference simplex
cancels the volume factor. The cell estimate in `Affine.Simplex.exists_bubble_moment_lifting`
is therefore independent of shape. On shape-regular meshes,
`TauCeti.SimplicialMesh.exists_bubble_lifting_starProjection_eq` gives a uniform L² bound
and a gradient estimate with one inverse cell diameter per cell. If `S q` is a smoothed
pressure, adding the lift of `q - S q` to `S q` restores all the moments of `q`.

This is the local moment correction for a pressure reconstruction dual to commuting
Raviart–Thomas projections. For the commuting projection problem see A. Ern and
J.-L. Guermond, *Finite Elements I*, Springer, 2021, Theorem 23.12.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti Module
open scoped ENNReal

namespace Affine.Simplex

variable {d : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => polynomialsDegLE (Fin d)
local notation "b" => K.bubble (K.affineSpan_eq_top finrank_euclideanSpace_fin)

private theorem eq_zero_of_setIntegral_bubble_mul_self_eq_zero {k : ℕ} {q : E → ℝ}
    (hq : q ∈ P k) (h : ∫ x in K.closedInterior, b x * q x * q x = 0) : q = 0 := by
  have hK := K.affineSpan_eq_top finrank_euclideanSpace_fin
  have hc := (contDiff_of_mem_polynomialsDegLE (n := 0) hq).continuous
  have hi := (((K.continuous_bubble hK).mul hc).mul hc).continuousOn.integrableOn_compact
    (μ := volume) K.isCompact_closedInterior
  have hpos : 0 ≤ᵐ[volume.restrict K.closedInterior] fun x ↦ b x * q x * q x := by
    filter_upwards [ae_restrict_mem K.isClosed_closedInterior.measurableSet] with x hx
    rw [Pi.zero_apply, mul_assoc]
    exact mul_nonneg (K.bubble_mem_Icc hK hx).1 (mul_self_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp h
  refine eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := volume) hq
    ((P k).zero_mem) K.cellOpen.isOpen (K.cellOpen_nonempty hK) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset K.cellOpen_subset_closedInterior hz,
    ae_restrict_mem K.cellOpen.isOpen.measurableSet] with x hx hxK
  have hb : 0 < b x := by
    rcases eq_zero_or_neZero d with rfl | _
    · simp
    rw [K.coe_cellOpen_eq_interior hK] at hxK
    exact K.bubble_pos hK hxK
  simp only [Pi.zero_apply, mul_assoc, mul_eq_zero, hb.ne', false_or, or_self] at hx
  exact hx

private theorem exists_bubble_moment_map (k : ℕ) :
    ∃ T : P k →ₗ[ℝ] P k, ∀ w q : P k,
      (∫ x in K.closedInterior, b x * (T w).val x * q.val x) =
        ∫ x in K.closedInterior, w.val x * q.val x := by
  let S := P (d + 1 + k)
  let J := Submodule.inclusion (polynomialsDegLE_mono (Fin d) (Nat.le_add_left k (d + 1)))
  let B : P k →ₗ[ℝ] S :=
    ((LinearMap.mul ℝ (E → ℝ) b).comp (P k).subtype).codRestrict S fun q ↦
      mul_mem_polynomialsDegLE (K.bubble_mem_polynomialsDegLE _) q.property
  have hm (q : S) : MemLp q.val 2 (volume.restrict K.closedInterior) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (contDiff_of_mem_polynomialsDegLE (n := 0) q.property).continuous.continuousOn
      K.isCompact_closedInterior K.isClosed_closedInterior.measurableSet subset_rfl 2
  let G := S.subtype.integralMulBilinForm hm
  let A : P k →ₗ[ℝ] Dual ℝ (P k) := G.compl₁₂ B J
  have hA (p q : P k) :
      A p q = ∫ x in K.closedInterior, b x * p.val x * q.val x :=
    S.subtype.integralMulBilinForm_apply hm (B p) (J q)
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro p hp
    apply Subtype.ext
    apply K.eq_zero_of_setIntegral_bubble_mul_self_eq_zero p.property
    rw [← hA, hp, LinearMap.zero_apply]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A) Subspace.dual_finrank_eq.symm).mp hinj
  let e := LinearEquiv.ofBijective A ⟨hinj, hsurj⟩
  refine ⟨e.symm.toLinearMap.comp (G.compl₁₂ J J), fun w q ↦ ?_⟩
  have he (y) : A (e.symm y) = y := e.apply_symm_apply y
  rw [← hA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he]
  exact S.subtype.integralMulBilinForm_apply hm (J w) (J q)

private theorem exists_lpNorm_bubble_moment_map_le (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : P k →ₗ[ℝ] P k, (∀ w q : P k,
      (∫ x in K.closedInterior, b x * (T w).val x * q.val x) =
        ∫ x in K.closedInterior, w.val x * q.val x) ∧
      ∀ w, lpNorm (T w).val p (volume.restrict K.closedInterior) ≤
        C * lpNorm w.val p (volume.restrict K.closedInterior) := by
  obtain ⟨T, hT⟩ := K.exists_bubble_moment_map k
  have hm (w : P k) : MemLp w.val p (volume.restrict K.closedInterior) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (contDiff_of_mem_polynomialsDegLE (n := 0) w.property).continuous.continuousOn
      K.isCompact_closedInterior K.isClosed_closedInterior.measurableSet subset_rfl p
  let J : P k →ₗ[ℝ] Lp ℝ p (volume.restrict K.closedInterior) :=
    { toFun := fun w ↦ (hm w).toLp w.val
      map_add' := fun u v ↦ MemLp.toLp_add (hm u) (hm v)
      map_smul' := fun c v ↦ MemLp.toLp_const_smul c (hm v) }
  have hinj : Function.Injective J := by
    intro u v huv
    have heq := ((hm u).toLp_eq_toLp_iff (hm v)).mp huv
    exact Subtype.ext (eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen u.property v.property
      K.cellOpen.isOpen (K.cellOpen_nonempty (K.affineSpan_eq_top finrank_euclideanSpace_fin))
      (ae_restrict_of_ae_restrict_of_subset K.cellOpen_subset_closedInterior heq))
  obtain ⟨C, hC⟩ := (J.comp T).exists_norm_le_mul_norm_of_inf_ker_le
    (S := ⊤) (D := J) (by simp [LinearMap.ker_eq_bot.mpr hinj])
  refine ⟨|C|, abs_nonneg _, T, hT, fun w ↦ ?_⟩
  have h := (hC w Submodule.mem_top).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  simpa only [LinearMap.comp_apply, J, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
    toReal_eLpNorm] using h

/-- A linear lifting of polynomial moments on a simplex. Multiplying the output
by the bubble recovers every moment of the input through degree `k`. The Lᵖ bound
for the polynomial factor is independent of the size and shape of the cell. -/
theorem exists_bubble_moment_lifting (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ E d,
      ∃ T : P k →ₗ[ℝ] P k, (∀ w q : P k,
        (∫ x in K.closedInterior, K.bubble (K.affineSpan_eq_top finrank_euclideanSpace_fin) x *
          (T w).val x * q.val x) = ∫ x in K.closedInterior, w.val x * q.val x) ∧
        ∀ w, lpNorm (T w).val p (volume.restrict K.closedInterior) ≤
          C * lpNorm w.val p (volume.restrict K.closedInterior) := by
  obtain ⟨C, hC, T, hT, hbound⟩ := (refSimplex d).exists_lpNorm_bubble_moment_map_le k p
  simp only [closedInterior_refSimplex] at hT hbound
  refine ⟨C, hC, fun K ↦ ?_⟩
  let e := AffineEquiv.ofBijective (K.cellMap_bijective
    (K.affineSpan_eq_top finrank_euclideanSpace_fin))
  let L := e.polynomialsDegLECongr k
  let U := L.symm.toLinearMap ∘ₗ T ∘ₗ L.toLinearMap
  have hL (w : P k) : w.val ∘ K.cellMap = (L w).val :=
    (e.coe_polynomialsDegLECongr_apply k w).symm
  have hU (w : P k) : (U w).val ∘ K.cellMap = (T (L w)).val := by
    rw [hL]
    simp [U]
  refine ⟨U, fun w q ↦ ?_, fun w ↦ ?_⟩
  · rw [K.setIntegral_closedInterior_eq, K.setIntegral_closedInterior_eq
      (fun x ↦ w.val x * q.val x)]
    simp only [bubble_cellMap]
    have h := hT (L w) (L q)
    simp only [← hU, ← hL, Function.comp_apply] at h
    rw [h]
  · simp only [← toReal_eLpNorm, K.eLpNorm_restrict_closedInterior_eq, ENNReal.toReal_mul,
      hU, hL]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hbound (L w)) ENNReal.toReal_nonneg

variable [NeZero d]

/-- Scaled stability on shape-regular cells of the polynomial bubble lifting.
The value and the gradient are those of any Sobolev representative of the product. -/
theorem exists_bubble_moment_lifting_norm_le (k : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ E d,
      ∃ T : P k →ₗ[ℝ] P k, (∀ w q : P k,
        (∫ x in K.closedInterior, K.bubble (K.affineSpan_eq_top finrank_euclideanSpace_fin) x *
          (T w).val x * q.val x) = ∫ x in K.closedInterior, w.val x * q.val x) ∧
        (K.cellDiam ≤ σ * K.cellInball → ∀ w (v : W1p volume K.cellOpen p),
          W1p.value v =ᵐ[volume.restrict (K.cellOpen : Set E)]
            K.bubble (K.affineSpan_eq_top finrank_euclideanSpace_fin) * (T w).val →
          ‖W1p.value v‖ + K.cellDiam * ‖W1p.gradient v‖ ≤
            C * lpNorm w.val p (volume.restrict K.closedInterior)) := by
  obtain ⟨A, hA, hT⟩ := exists_bubble_moment_lifting (d := d) k p
  obtain ⟨B, hB, hsup⟩ := exists_abs_apply_le_mul_lpNorm (d := d) k (p := p) Fact.out σ
  obtain ⟨D, hD, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := d) (p := p) σ
      (d + 1 + k)
  refine ⟨D * B * A, by positivity, fun K ↦ ?_⟩
  obtain ⟨T, hmoment, hnorm⟩ := hT K
  refine ⟨T, hmoment, fun hK w v hv ↦ ?_⟩
  have hb := K.bubble_mem_polynomialsDegLE (K.affineSpan_eq_top finrank_euclideanSpace_fin)
  have hnode (α) :
      |(K.bubble (K.affineSpan_eq_top finrank_euclideanSpace_fin) * (T w).val)
        (K.node (d + 1 + k) α)| ≤ B * K.cellDiam ^ (-((d : ℝ) / p.toReal)) *
          lpNorm (T w).val p (volume.restrict K.closedInterior) := by
    have hx := K.node_mem_closedInterior (k := d + 1 + k) (by omega) α
    have h := K.bubble_mem_Icc (K.affineSpan_eq_top finrank_euclideanSpace_fin) hx
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans
      (hsup K hK _ (T w).property _ hx)
  refine (hpoly K hK v (mul_mem_polynomialsDegLE hb (T w).property) hv hnode).trans ?_
  have hscale : K.cellDiam ^ ((d : ℝ) / p.toReal) *
      K.cellDiam ^ (-((d : ℝ) / p.toReal)) = 1 := by
    rw [← Real.rpow_add K.cellDiam_pos, add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, mul_mul_mul_comm D _ B, hscale, mul_one, mul_assoc (D * B)]
  exact mul_le_mul_of_nonneg_left (hnorm w) (mul_nonneg hD hB)

end Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) (k : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => polynomialsDegLE (Fin d)
local notation "H" => W1p volume M.domainOpens 2
local notation "H₀" => W1p0 volume M.domainOpens 2

private theorem exists_cell_polynomial_map :
    ∃ F : M.brokenPolyLp 2 k →ₗ[ℝ] (Fin M.numCells → P k),
      ∀ (w : M.brokenPolyLp 2 k) i,
        ⇑w.val =ᵐ[volume.restrict (M.cell i).closedInterior] (F w i).val := by
  let e : M.brokenPoly k ≃ₗ[ℝ] M.brokenPolyLp 2 k :=
    (Submodule.equivMapOfInjective (M.brokenPolyToLp 2) (M.brokenPolyToLp_injective 2)
      (M.brokenPoly k)).trans (LinearEquiv.ofEq _ _ (M.brokenPolyLp_def k).symm)
  let F (i : Fin M.numCells) := (polynomialEvalₗ (Fin d)) ∘ₗ
    (LinearMap.proj i) ∘ₗ (M.brokenPoly k).subtype ∘ₗ e.symm.toLinearMap
  have hF (i) (w) : F i w ∈ P k :=
    (polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).2
      (M.mem_brokenPoly.mp (e.symm w).property i)
  refine ⟨LinearMap.pi fun i ↦ (F i).codRestrict _ (hF i), fun w i ↦ ?_⟩
  have hw : M.brokenPolyToLp 2 (e.symm w).val = w.val := by
    simpa only [e, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      Submodule.coe_equivMapOfInjective_apply] using congrArg Subtype.val (e.apply_symm_apply w)
  rw [← hw]
  exact M.coeFn_brokenPolyToLp 2 (e.symm w).val i

private theorem exists_cellBubble_mul_map :
    ∃ A : (Fin M.numCells → P k) →ₗ[ℝ] H₀,
      ∀ w i, W1p.value (A w : H) =ᵐ[volume.restrict (M.cell i).closedInterior]
        (M.cell i).bubble (M.affineSpan_cell_eq_top i) * (w i).val := by
  let B : (Fin M.numCells → P k) →ₗ[ℝ] (E → ℝ) :=
    ∑ i, LinearMap.mul ℝ (E → ℝ) (M.cellBubble i) ∘ₗ (P k).subtype ∘ₗ LinearMap.proj i
  have hB (w : Fin M.numCells → P k) (x : E) :
      B w x = ∑ i, M.cellBubble i x * (w i).val x := by
    simp [B, LinearMap.sum_apply, Finset.sum_apply]
  have heq (w) (i) : EqOn (B w)
      ((M.cell i).bubble (M.affineSpan_cell_eq_top i) * (w i).val)
      (M.cell i).closedInterior := by
    intro x hx
    rw [hB, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), M.cellBubble_of_mem hx,
      Pi.mul_apply]
    exact fun j _ hj ↦ by simp [M.eqOn_cellBubble_zero_of_ne hj hx]
  have hmem (w) : B w ∈ M.lagrangeSpace (d + 1 + k) := by
    refine M.mem_lagrangeSpace_iff.2 ⟨fun x hx ↦ ?_, fun i ↦
      ⟨_, mul_mem_polynomialsDegLE ((M.cell i).bubble_mem_polynomialsDegLE _)
        (w i).property, heq w i⟩⟩
    rw [hB]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [M.cellBubble_of_notMem (fun hi ↦ hx (M.closedInterior_subset_domain i hi)), zero_mul]
  let L := (M.lagrangeEquivW1p (d + 1 + k) 2).toLinearMap ∘ₗ B.codRestrict _ hmem
  have hzero (w) : (L w : H) ∈ w1p0Submodule volume M.domainOpens 2 := by
    apply M.coe_lagrangeEquivW1p_mem_w1p0Submodule (by simp)
    intro x hx
    rw [LinearMap.codRestrict_apply, hB, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [M.eqOn_zero_frontier_of_mem_bubbleSpace (M.cellBubble_mem_bubbleSpace i) hx,
        Pi.zero_apply, zero_mul]
  refine ⟨((M.lagrangeSubmoduleW1p _ _ _).subtype.comp L).codRestrict _ hzero, fun w i ↦ ?_⟩
  have h := M.value_lagrangeEquivW1p_ae (p := 2) (B.codRestrict _ hmem w)
  exact Filter.EventuallyEq.trans (M.ae_restrict_domainOpens_iff.mp h i)
    ((ae_restrict_mem (M.cell i).isClosed_closedInterior.measurableSet).mono fun _ hx ↦ heq w i hx)

private theorem exists_bubble_lifting_local (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      ∃ R : M.brokenPolyLp 2 k →ₗ[ℝ] W1p0 volume M.domainOpens 2,
        ∀ w : M.brokenPolyLp 2 k,
          (M.brokenPolyLp 2 k).starProjection (W1p.value (R w : W1p volume M.domainOpens 2)) =
            w.val ∧
          ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
            let v := W1p.restrictL (M.cellOpen_le_domainOpens i)
              (R w : W1p volume M.domainOpens 2)
            ‖W1p.value v‖ + (M.cell i).cellDiam * ‖W1p.gradient v‖ ≤
              C * lpNorm w.val 2 (volume.restrict (M.cell i).closedInterior) := by
  obtain ⟨C, hC, hT⟩ :=
    Affine.Simplex.exists_bubble_moment_lifting_norm_le (d := d) k (p := 2) σ
  refine ⟨C, hC, fun M ↦ ?_⟩
  obtain ⟨F, hF⟩ := M.exists_cell_polynomial_map k
  obtain ⟨A, hA⟩ := M.exists_cellBubble_mul_map k
  choose T hm hb using fun i ↦ hT (M.cell i)
  let U := LinearMap.pi fun i ↦ T i ∘ₗ LinearMap.proj i ∘ₗ F
  refine ⟨A ∘ₗ U, fun w ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
  · refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero w.property ?_
    intro q hq
    let z : M.brokenPolyLp 2 k := ⟨q, hq⟩
    rw [inner_sub_left, sub_eq_zero, LinearMap.comp_apply,
      M.inner_eq_sum_setIntegral_mul (hA (U w)) (hF z),
      M.inner_eq_sum_setIntegral_mul (hF w) (hF z)]
    exact Finset.sum_congr rfl fun i _ ↦ hm i (F w i) (F z i)
  · dsimp only
    rw [← toReal_eLpNorm, eLpNorm_congr_ae (hF w i), toReal_eLpNorm]
    apply hb i hi (F w i)
    exact (W1p.value_restrictL_ae _ _).trans
      (ae_restrict_of_ae_restrict_of_subset (M.cell i).cellOpen_subset_closedInterior (hA (U w) i))

/-- **Stable lifting of broken polynomial moments.** On shape-regular meshes there is a
linear map from L² to H¹₀ that preserves the broken L² projection, with a uniform L²
bound. On each cell the scaled H¹ norm of the lift is bounded by the local L² norm of
the input. The global gradient bound keeps the individual cell diameters, so that
the map can correct the residual of a smoothing operator on graded meshes. -/
theorem exists_bubble_lifting_starProjection_eq (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∃ B : Lp ℝ 2 (volume.restrict M.domainOpens) →L[ℝ] W1p0 volume M.domainOpens 2,
        ∀ w, (M.brokenPolyLp 2 k).starProjection (W1p0.valueL (B w)) =
            (M.brokenPolyLp 2 k).starProjection w ∧
          (∀ i,
            let v := W1p.restrictL (M.cellOpen_le_domainOpens i)
              (B w : W1p volume M.domainOpens 2)
            ‖W1p.value v‖ + (M.cell i).cellDiam * ‖W1p.gradient v‖ ≤
              C * lpNorm w 2 (volume.restrict (M.cell i).closedInterior)) ∧
          ‖W1p0.valueL (B w)‖ ≤ C * ‖w‖ ∧
          ‖W1p.gradient (B w : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C ^ 2 * ∑ i, (lpNorm w 2 (volume.restrict (M.cell i).closedInterior) /
              (M.cell i).cellDiam) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_bubble_lifting_local (d := d) k σ
  refine ⟨C, hC, fun M hM ↦ ?_⟩
  obtain ⟨R, hR⟩ := h M
  let Q := M.brokenPolyLp 2 k
  let B := R.toContinuousLinearMap.comp Q.orthogonalProjectionOnto
  refine ⟨B, fun w ↦ ?_⟩
  obtain ⟨hproj, hloc⟩ := hR (Q.orthogonalProjectionOnto w)
  have hcell (i) := (hloc i (hM i)).trans
    (mul_le_mul_of_nonneg_left (M.lpNorm_starProjection_brokenPolyLp_le k w i) hC)
  refine ⟨?_, hcell, ?_, ?_⟩
  · rw [W1p0.valueL_apply, Submodule.starProjection_apply _ w]
    exact hproj
  · have hw (i) := (Lp.memLp w).mono_measure
      (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)))
    apply le_of_sq_le_sq _ (by positivity)
    rw [W1p0.valueL_apply, M.norm_value_sq_eq_sum, mul_pow,
      M.norm_sq_eq_sum_of_ae_eq w _ (fun i ↦ (hw i).coeFn_toLp), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    conv_rhs =>
      rw [← mul_pow, Lp.norm_toLp, toReal_eLpNorm, Affine.Simplex.coe_cellOpen,
        ← (M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((le_add_of_nonneg_right (mul_nonneg (M.cell i).cellDiam_nonneg (norm_nonneg _))).trans
        (hcell i)) 2
  · rw [M.norm_gradient_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow, ← mul_div_assoc]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [le_div_iff₀ (M.cell i).cellDiam_pos, mul_comm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hcell i)

end TauCeti.SimplicialMesh
