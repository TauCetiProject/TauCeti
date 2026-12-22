/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Transition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Bounds
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.ContDiff.Compactness
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Convergence
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth extraction of metric-preserving coordinate transitions

Uniform bounds on map values, the metric comparisons, and all connection derivatives give smooth
subsequential convergence of coordinate transitions. Pointwise compact target containment keeps
the limit in the target domain. Convergence of the metric coefficients preserves the pullback
identity in the limit.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 5.6 and 5.11.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

open TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivatives of a family of smooth local metric isometries have uniform bounds on an
open source domain when values, metric comparisons and all connection derivatives are bounded. -/
theorem _root_.IsOpen.hasUniformJetBoundsOn_of_metric_pullback
    {ι : Type*} {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : ι → E → F} {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    {B : ι → F → F →L[ℝ] F →L[ℝ] ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) V)
    (hmap : ∀ i, MapsTo (f i) U V)
    (hpos : ∀ i x, x ∈ U → ∀ v, v ≠ 0 → 0 < A i x v v)
    {a C : ℝ} (ha : 0 < a)
    (hupper : ∀ i x, x ∈ U → ∀ v, A i x v v ≤ C * ‖v‖ ^ 2)
    (hlower : ∀ i y, y ∈ V → ∀ v, a * ‖v‖ ^ 2 ≤ B i y v v)
    (hsymm : ∀ i y, y ∈ V → ∀ u v, B i y u v = B i y v u)
    (hAj : ∀ n, HasUniformJetBoundsOn ℝ n U (fun i ↦ christoffelSecondKind (A i)))
    (hBj : ∀ n, HasUniformJetBoundsOn ℝ n V (fun i ↦ christoffelSecondKind (B i)))
    (hzero : ∃ C : ℝ, ∀ i x, x ∈ U → ‖f i x‖ ≤ C)
    (hmetric : ∀ i x, x ∈ U → ∀ v w,
      B i (f i x) (fderiv ℝ (f i) x v) (fderiv ℝ (f i) x w) = A i x v w) :
    ∀ n, HasUniformJetBoundsOn ℝ n U f := by
  have hBpos i y (hy : y ∈ V) (v : F) (hv : v ≠ 0) : 0 < B i y v v :=
    (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hlower i y hy v)
  have hAnd i x (hx : x ∈ U) : (A i x).toBilinForm.Nondegenerate :=
    ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp
      (ContinuousLinearMap.isInvertible_of_pos (hpos i x hx))
  have hBnd i y (hy : y ∈ V) : (B i y).toBilinForm.Nondegenerate :=
    ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp
      (ContinuousLinearMap.isInvertible_of_pos (hBpos i y hy))
  have hA i : ContDiffOn ℝ ∞ (A i) U := by
    have hD := (hf i).fderiv_of_isOpen hU (m := ∞) (by simp)
    exact (((hB i).comp (hf i) (hmap i)).clm_bilinearComp hD hD).congr fun x hx ↦ by
      ext u v
      exact (hmetric i x hx u v).symm
  have hca i := contDiffOn_christoffelSecondKind hU (hA i) (n := ∞) (by simp) (hAnd i)
  have hcb i := contDiffOn_christoffelSecondKind hV (hB i) (n := ∞) (by simp) (hBnd i)
  apply hU.hasUniformJetBoundsOn_of_connection_hessian hV hf hca hcb hmap hAj hBj hzero
  · exact ⟨Real.sqrt (C / a), fun i x hx ↦
      ContinuousLinearMap.opNorm_le_sqrt_of_pullback_quadratic_bounds _ _ _ ha
        (hupper i x hx) (hlower i _ (hmap i hx)) fun v ↦ hmetric i x hx v v⟩
  · intro i x hx u v
    have hxV := hmap i hx
    have hdim' := ContinuousLinearMap.surjective_of_pullback_pos
      (fderiv ℝ (f i) x) hdim (hpos i x hx)
      (fun v ↦ hmetric i x hx v v)
    apply DifferentiableAt.fderiv_fderiv_eq_christoffelSecondKind_sub
      ((hB i).contDiffAt (hV.mem_nhds hxV) |>.differentiableAt (by simp))
      (hAnd i x hx) (hsymm i _ hxV)
      (((hf i).contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)) hdim'
    filter_upwards [hU.mem_nhds hx] with y hy v w using (hmetric i y hy v w).symm

/-- Uniform bounds on map values, the metric comparisons, and the connection derivatives give a
smoothly convergent subsequence of coordinate transitions. Compact target containment keeps its
limit in the target domain, and metric coefficient convergence preserves the pullback identity. -/
theorem _root_.IsOpen.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv_of_metric_pullback
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : ℕ → E → F} {A : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {B : ℕ → F → F →L[ℝ] F →L[ℝ] ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) V)
    (hmap : ∀ i, MapsTo (f i) U V)
    (hpos : ∀ i x, x ∈ U → ∀ v, v ≠ 0 → 0 < A i x v v)
    {a C : ℝ} (ha : 0 < a)
    (hupper : ∀ i x, x ∈ U → ∀ v, A i x v v ≤ C * ‖v‖ ^ 2)
    (hlower : ∀ i y, y ∈ V → ∀ v, a * ‖v‖ ^ 2 ≤ B i y v v)
    (hsymm : ∀ i y, y ∈ V → ∀ u v, B i y u v = B i y v u)
    (hAj : ∀ n, HasUniformJetBoundsOn ℝ n U (fun i ↦ christoffelSecondKind (A i)))
    (hBj : ∀ n, HasUniformJetBoundsOn ℝ n V (fun i ↦ christoffelSecondKind (B i)))
    (hzero : ∃ M : ℝ, ∀ i x, x ∈ U → ‖f i x‖ ≤ M)
    (htarget : ∀ x ∈ U, ∃ L ⊆ V, IsCompact L ∧ ∀ᶠ i in atTop, f i x ∈ L)
    (hmetric : ∀ i x, x ∈ U → ∀ v w,
      B i (f i x) (fderiv ℝ (f i) x v) (fderiv ℝ (f i) x w) = A i x v w)
    {A₀ : E → E →L[ℝ] E →L[ℝ] ℝ} {B₀ : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hAlim : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ 0 (A i)) (iteratedFDeriv ℝ 0 A₀) atTop K)
    (hBlim : ∀ K, IsCompact K → K ⊆ V → TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ 0 (B i)) (iteratedFDeriv ℝ 0 B₀) atTop K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ MapsTo g U V ∧
      (∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
        (fun i ↦ iteratedFDeriv ℝ m (f (σ i))) (iteratedFDeriv ℝ m g) atTop K) ∧
      ∀ x ∈ U, ∀ v w, B₀ (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) = A₀ x v w := by
  have hj := hU.hasUniformJetBoundsOn_of_metric_pullback hV hdim hf hB hmap hpos ha
    hupper hlower hsymm hAj hBj hzero hmetric
  obtain ⟨σ, hσ, g, hg, hlim⟩ := hU.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv hf
    (fun K _ hKU m ↦ by
      obtain ⟨M, hM⟩ := hasUniformJetBoundsOn_iff.mp (hj m) m le_rfl
      exact ⟨M, Eventually.of_forall fun i x hx ↦ hM i x (hKU hx)⟩)
  have hgLim : TendstoLocallyUniformlyOn (fun i ↦ f (σ i)) g atTop U :=
    hU.tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero (hlim 0)
  have hgV : MapsTo g U V := by
    intro x hx
    obtain ⟨L, hLV, hL, hmem⟩ := htarget x hx
    apply hLV
    apply hL.isClosed.mem_of_tendsto (hgLim.tendsto_at hx)
    exact hσ.tendsto_atTop.eventually hmem
  refine ⟨σ, hσ, g, hg, hgV, hlim, ?_⟩
  have hBconv : TendstoLocallyUniformlyOn B B₀ atTop V :=
    hV.tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero hBlim
  have hBc := hBconv.continuousOn
    (Eventually.of_forall fun i ↦ (hB i).continuousOn).frequently
  exact hV.pullback_bilin_eq_of_tendstoUniformlyOn_iteratedFDeriv
    (fun K hK hKU ↦ (hAlim K hK hKU).comp_tendsto hσ.tendsto_atTop)
    (fun K hK hKV ↦ (hBlim K hK hKV).comp_tendsto hσ.tendsto_atTop)
    (fun m _ ↦ hlim m) hBc hgV (fun x hx ↦ Eventually.of_forall fun i ↦ hmetric (σ i) x hx)

end TauCeti
