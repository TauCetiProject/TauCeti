/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Estimate.Subspace
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Analysis.PDE.Regularity.DivCurl.Harmonic
import TauCeti.Analysis.PDE.Regularity.DivCurl.Inversion
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Basic

/-!
# The div–curl estimate on the unit ball for one-forms with zero normal component

Let `E` be a finite-dimensional real inner product space with unit ball `B`, let `V` be a
finite-dimensional real normed space, and let `1 < p < ∞`. A `V`-valued one-form `a` of class
`W^{1,p}` on `B` whose normal component `a x x` vanishes on the unit sphere is controlled by its
divergence and its exterior derivative:
`‖a‖_{Lᵖ(B)} + ‖∇a‖_{Lᵖ(B)} ≤ C (‖div a‖_{Lᵖ(B)} + ‖da‖_{Lᵖ(B)})`,
with `C` depending only on `E`, `V` and `p`. This is the elliptic estimate for the Coulomb gauge on
a ball with Neumann boundary condition.

As in `TauCeti.Analysis.PDE.Regularity.DivCurl`, the one-form is a function `a : E → E →L[ℝ] V`, its
weak derivative is `U : E → E →L[ℝ] E →L[ℝ] V` with `U x v w = ∂ᵥ (a w)`, its divergence is
`∑ₖ U eₖ eₖ` for an orthonormal basis `eₖ`, and its exterior derivative is `U - U.flip`.

## Main statements

* `TauCeti.exists_eLpNorm_add_eLpNorm_unitBall_le_of_w1p0`: the estimate for `W^{1,p}` one-forms
  such that `x ↦ ℓ (a x x)` is in `W^{1,p}_0` for every continuous linear functional `ℓ` on `V`.
* `TauCeti.exists_eLpNorm_add_eLpNorm_unitBall_le_of_frontierTrace_eq_zero`: the same, with the
  boundary condition stated by the trace operator on the unit sphere.
* `TauCeti.exists_eLpNorm_add_eLpNorm_fderiv_unitBall_le_of_contDiffOn`: the estimate for one-forms
  that are `C¹` up to the boundary.
* `TauCeti.HasWeakFDerivOn.exists_w1p_value_ae_eq_apply_self`: for a `W^{1,p}` one-form `a` the
  function `x ↦ ℓ (a x x)` is in `W^{1,p}`.

## Implementation notes

The estimate is proved for real one-forms, which are given by their components in an orthonormal
basis, elements of `W^{1,p}(B)`. For a `C¹` one-form on the whole space with zero normal component
on the sphere, `TauCeti.exists_eLpNorm_fderiv_unitBall_le_of_apply_self_eq_zero` gives the estimate
with the term `‖a‖_p` added on the right. These one-forms are dense in the closed subspace of
`W^{1,p}` one-forms with zero normal component: if `a` is approximated by restrictions of test
functions `φ` and the function `a x x` by test functions `g` on `B`, then the one-forms
`φ x + (g x - φ x x) ⟪x, ·⟫` have zero normal component on the sphere and converge to `a`. By the
Rellich–Kondrachov theorem the term `‖a‖_p` is compact, and by
`TauCeti.HasWeakFDerivOn.ae_eq_zero_of_sum_eq_zero_of_flip_eq_of_w1p0` a closed divergence-free
one-form with zero normal component is zero, so the term can be removed.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory Metric Set Filter Topology
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

variable {E V ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {p : ℝ≥0∞}

/-! ### Auxiliary bounds

The following lemmas are stated for abstract normed spaces. Elaborating the lemmas they use directly
at `E →L[ℝ] E →L[ℝ] V` or at tuples of Sobolev functions is slow. -/

section Auxiliary

variable {X κ F G W Z : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem memLp_clm_apply (L : F →L[ℝ] G) {f : X → F} (hf : MemLp f p μ) :
    MemLp (fun x ↦ L (f x)) p μ :=
  L.comp_memLp' hf

private theorem memLp_clm_comp (L : F →L[ℝ] G) {f : X → W →L[ℝ] F} (hf : MemLp f p μ) :
    MemLp (fun x ↦ L.comp (f x)) p μ :=
  (compL ℝ W F G L).comp_memLp' hf

omit [NormedSpace ℝ F] in
private theorem eLpNorm_eq_zero_of_subsingleton [Subsingleton F] (f : X → F) :
    eLpNorm f p μ = 0 := by
  rw [Subsingleton.elim f 0]
  exact eLpNorm_zero

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
/-- An `Lᵖ` bound from a pointwise bound by a finite sum of norms. -/
private theorem eLpNorm_le_sum_mul_of_norm_le [Fact (1 ≤ p)] [Fintype κ] {f : X → F}
    {g : κ → X → G} (c : κ → ℝ≥0) (hf : AEStronglyMeasurable f μ)
    (hg : ∀ j, AEStronglyMeasurable (g j) μ) (h : ∀ x, ‖f x‖ ≤ ∑ j, c j * ‖g j x‖) :
    eLpNorm f p μ ≤ ∑ j, c j * eLpNorm (g j) p μ := by
  calc eLpNorm f p μ ≤ eLpNorm (∑ j, (c j : ℝ) • fun x ↦ ‖g j x‖) p μ :=
        eLpNorm_mono_real hf fun x ↦ by simpa [Finset.sum_apply] using h x
    _ ≤ ∑ j, eLpNorm ((c j : ℝ) • fun x ↦ ‖g j x‖) p μ := eLpNorm_sum_le Fact.out
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by
        rw [eLpNorm_const_smul, eLpNorm_norm _ (hg j), Real.eNorm_eq_ofReal (c j).coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
private theorem eLpNorm_le_mul_of_norm_le {f : X → F} {g : X → G} (c : ℝ≥0)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) :
    eLpNorm f p μ ≤ c * eLpNorm g p μ :=
  eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hf (ae_of_all _ h) p

/-- Removal of a compact error under a closed linear side condition `N x ∈ Z₀`. -/
private theorem exists_norm_le_of_compact_estimate [CompleteSpace F] {T : F →L[ℝ] G}
    {S : F →L[ℝ] W} (hS : IsCompactOperator S) (N : F →L[ℝ] Z) {Z₀ : Submodule ℝ Z}
    (hZ₀ : IsClosed (Z₀ : Set Z)) {C : ℝ}
    (hC : ∀ x, N x ∈ Z₀ → ‖x‖ ≤ C * (‖T x‖ + ‖S x‖)) (h0 : ∀ x, T x = 0 → N x ∈ Z₀ → x = 0) :
    ∃ C' : ℝ≥0, ∀ x, N x ∈ Z₀ → ‖x‖ ≤ C' * ‖T x‖ := by
  obtain ⟨c, hc, hcx⟩ := T.exists_pos_mul_norm_le_of_forall_mem_compact_estimate
    (M := Z₀.comap N.toLinearMap) hS (hZ₀.preimage N.continuous) (fun x hx ↦ hC x hx)
    (Submodule.disjoint_def.2 fun x hT hN ↦ h0 x (LinearMap.mem_ker.1 hT) hN)
  refine ⟨c⁻¹.toNNReal, fun x hx ↦ ?_⟩
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), le_inv_mul_iff₀ hc]
  exact hcx x hx

end Auxiliary

variable [Fact (1 ≤ p)]

section Coordinates

variable {a : E → E →L[ℝ] ℝ} {U : E → E →L[ℝ] E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_apply_apply_le (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    ‖B v w‖ ≤ ‖B‖ * ‖v‖ * ‖w‖ := B.le_opNorm₂ v w

/-- An extended-norm version of `pi_norm_le_iff_of_nonneg`, in one direction. -/
private theorem eNorm_pi_le {κ G : Type*} [Fintype κ] [SeminormedAddCommGroup G] {f : κ → G}
    {r : ℝ≥0∞} (h : ∀ i, ‖f i‖ₑ ≤ r) : ‖f‖ₑ ≤ r := by
  induction r with
  | top => exact le_top
  | coe r => exact eNorm_le_coe.2 (pi_nnNorm_le_iff.2 fun i ↦ eNorm_le_coe.1 (h i))

private theorem eNorm_apply_le_pi {κ G : Type*} [Fintype κ] [SeminormedAddCommGroup G] (f : κ → G)
    (i : κ) : ‖f i‖ₑ ≤ ‖f‖ₑ :=
  eNorm_le_iff_norm_le.2 (norm_le_pi_norm f i)

/-- Multiplication by the linear coordinates `x ↦ ⟪e k, x⟫` on `W^{1,p}` of the unit ball. -/
private theorem exists_coordMul (e : OrthonormalBasis ι ℝ E) :
    ∃ M : ι → W1p volume (unitBallOpens E) p →L[ℝ] W1p volume (unitBallOpens E) p,
      ∀ k u, W1p.value (M k u) =ᵐ[volume.restrict (unitBallOpens E)]
        fun x ↦ ⟪e k, x⟫ * W1p.value u x := by
  have hψ : ∀ k, ContDiff ℝ ∞ fun x : E ↦ ⟪e k, x⟫ := fun k ↦ (innerSL ℝ (e k)).contDiff
  have hM : ∀ k, ∀ x ∈ unitBallOpens E, |⟪e k, x⟫| ≤ 1 := fun k x hx ↦ by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.norm_eq_one, one_mul]
    exact (mem_unitBallOpens.1 hx).le
  have hg : ∀ k, ∀ x ∈ unitBallOpens E, ‖∇ (fun x : E ↦ ⟪e k, x⟫) x‖ ≤ 1 := fun k x _ ↦ by
    have h : fderiv ℝ (fun x : E ↦ ⟪e k, x⟫) x = innerSL ℝ (e k) := (innerSL ℝ (e k)).fderiv
    rw [norm_gradient_eq_norm_fderiv, h, innerSL_apply_norm, e.norm_eq_one]
  refine ⟨fun k ↦ W1p.contDiffSMulL _ (hψ k) (hM k) (hg k), fun k u ↦ ?_⟩
  rw [W1p.contDiffSMulL_apply]
  exact W1p.value_contDiffSMul_ae _ _ _ u

/-- The directional derivatives of a Sobolev function representing the component `a v`. -/
private theorem directionalGradientL_ae_eq
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U) {w : W1p volume (unitBallOpens E) p} {v : E}
    (hw : W1p.value w =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x v) (v' : E) :
    W1p.directionalGradientL v' w =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ U x v' v := by
  have h1 := ((W1p.hasWeakFDerivOn w).congr_ae hw).ae_eq
    (h.clm_comp (ContinuousLinearMap.apply ℝ ℝ v))
  filter_upwards [h1, W1p.coeFn_directionalGradientL v' w] with x hx hx'
  rw [hx', real_inner_comm]
  simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L v') hx

/-- The `W^{1,p}` norm of a component of a one-form is bounded by the `Lᵖ` norms of the one-form
and of its derivative. -/
private theorem eNorm_le_of_value_ae_eq
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U) {w : W1p volume (unitBallOpens E) p} {v : E}
    (hv : ‖v‖ = 1)
    (hw : W1p.value w =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x v) :
    ‖w‖ₑ ≤ eLpNorm a p (volume.restrict (unitBallOpens E)) +
      eLpNorm U p (volume.restrict (unitBallOpens E)) := by
  have h1 := ((W1p.hasWeakFDerivOn w).congr_ae hw).ae_eq
    (h.clm_comp (ContinuousLinearMap.apply ℝ ℝ v))
  refine (W1p.enorm_le_enorm_value_add_enorm_gradient w).trans (add_le_add ?_ ?_)
  · rw [Lp.eNorm_def]
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hw] with x hx
    rw [hx]
    simpa [hv] using (a x).le_opNorm v
  · rw [Lp.eNorm_def]
    refine eLpNorm_mono_ae (G := E →L[ℝ] E →L[ℝ] ℝ) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [h1] with x hx
    rw [← innerSL_apply_norm (𝕜 := ℝ), hx]
    refine opNorm_le_bound _ (opNorm_nonneg (U x)) fun v' ↦ ?_
    simpa [hv] using norm_apply_apply_le (E := E) (U x) v' v

/-- The divergence, in the first component, and the coordinates of the exterior derivative, in the
second, of the one-form with components `u k` in the orthonormal basis `e`. -/
private def divCurlL (e : OrthonormalBasis ι ℝ E) :
    (ι → W1p volume (unitBallOpens E) p) →L[ℝ]
      Lp ℝ p (volume.restrict (unitBallOpens E : Set E)) ×
        (ι × ι → Lp ℝ p (volume.restrict (unitBallOpens E : Set E))) :=
  (∑ k, (W1p.directionalGradientL (e k)).comp (proj k)).prod
    (ContinuousLinearMap.pi fun ij ↦ (W1p.directionalGradientL (e ij.1)).comp (proj ij.2) -
      (W1p.directionalGradientL (e ij.2)).comp (proj ij.1))

private theorem divCurlL_fst_ae_eq (e : OrthonormalBasis ι ℝ E)
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U) {u : ι → W1p volume (unitBallOpens E) p}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k)) :
    (divCurlL e u).1 =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ ∑ k, U x (e k) (e k) := by
  have h1 : (divCurlL e u).1 = ∑ k, W1p.directionalGradientL (e k) (u k) := by simp [divCurlL]
  rw [h1]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k ↦ W1p.directionalGradientL (e k) (u k),
    ae_all_iff.2 fun k ↦ directionalGradientL_ae_eq h (hu k) (e k)] with x hx hx'
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hx' k

private theorem divCurlL_snd_ae_eq (e : OrthonormalBasis ι ℝ E)
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U) {u : ι → W1p volume (unitBallOpens E) p}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k))
    (i j : ι) : (divCurlL e u).2 (i, j) =ᵐ[volume.restrict (unitBallOpens E)]
      fun x ↦ (U x - (U x).flip) (e i) (e j) := by
  have h1 : (divCurlL e u).2 (i, j) =
      W1p.directionalGradientL (e i) (u j) - W1p.directionalGradientL (e j) (u i) := by
    simp [divCurlL]
  rw [h1]
  filter_upwards [Lp.coeFn_sub (W1p.directionalGradientL (e i) (u j))
    (W1p.directionalGradientL (e j) (u i)), directionalGradientL_ae_eq h (hu j) (e i),
    directionalGradientL_ae_eq h (hu i) (e j)] with x hx hx1 hx2
  rw [hx, Pi.sub_apply, hx1, hx2]
  simp

/-- The operator `divCurlL` is bounded by the `Lᵖ` norms of the divergence and the exterior
derivative. -/
private theorem eNorm_divCurlL_le (e : OrthonormalBasis ι ℝ E)
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U) {u : ι → W1p volume (unitBallOpens E) p}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k)) :
    ‖divCurlL e u‖ₑ ≤
      eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p (volume.restrict (unitBallOpens E)) +
        eLpNorm (fun x ↦ U x - (U x).flip) p (volume.restrict (unitBallOpens E)) := by
  have h1 : ‖(divCurlL e u).1‖ₑ =
      eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p (volume.restrict (unitBallOpens E)) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (divCurlL_fst_ae_eq e h hu)]
  have h2 : ‖(divCurlL e u).2‖ₑ ≤
      eLpNorm (fun x ↦ U x - (U x).flip) p (volume.restrict (unitBallOpens E)) := by
    refine eNorm_pi_le fun ij ↦ ?_
    rw [Lp.eNorm_def]
    refine eLpNorm_mono_ae (G := E →L[ℝ] E →L[ℝ] ℝ) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [divCurlL_snd_ae_eq e h hu ij.1 ij.2] with x hx
    rw [hx]
    simpa using norm_apply_apply_le (E := E) (U x - (U x).flip) (e ij.1) (e ij.2)
  have h3 : ‖divCurlL e u‖ₑ = max ‖(divCurlL e u).1‖ₑ ‖(divCurlL e u).2‖ₑ := by
    simp only [eNorm_eq_nnNorm, Prod.nnNorm_def, ENNReal.coe_max]
  rw [h3, ← h1]
  exact max_le le_self_add (h2.trans le_add_self)

/-- The `Lᵖ` norms of the divergence and the exterior derivative are bounded by `divCurlL`. -/
private theorem eLpNorm_div_add_curl_le (e : OrthonormalBasis ι ℝ E)
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U) {u : ι → W1p volume (unitBallOpens E) p}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k)) :
    eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p (volume.restrict (unitBallOpens E)) +
        eLpNorm (fun x ↦ U x - (U x).flip) p (volume.restrict (unitBallOpens E)) ≤
      (1 + Fintype.card ι * Fintype.card ι) * ‖divCurlL e u‖ₑ := by
  have hp : 1 ≤ p := Fact.out
  have h3 : ‖divCurlL e u‖ₑ = max ‖(divCurlL e u).1‖ₑ ‖(divCurlL e u).2‖ₑ := by
    simp only [eNorm_eq_nnNorm, Prod.nnNorm_def, ENNReal.coe_max]
  have hUm : AEStronglyMeasurable U (volume.restrict (unitBallOpens E : Set E)) :=
    h.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hWm : AEStronglyMeasurable (fun x ↦ U x - (U x).flip)
      (volume.restrict (unitBallOpens E : Set E)) :=
    hUm.sub ((flipₗᵢ ℝ E E ℝ).continuous.comp_aestronglyMeasurable hUm)
  have hcurl : eLpNorm (fun x ↦ U x - (U x).flip) p (volume.restrict (unitBallOpens E)) ≤
      ∑ _i : ι, ∑ _j : ι, ‖divCurlL e u‖ₑ := by
    refine (hWm.eLpNorm_le_sum_eLpNorm_apply e hp).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine ((hWm.apply_continuousLinearMap (e i)).eLpNorm_le_sum_eLpNorm_apply e hp).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← eLpNorm_congr_ae (divCurlL_snd_ae_eq e h hu i j), ← Lp.eNorm_def, h3]
    exact (eNorm_apply_le_pi _ (i, j)).trans (le_max_right _ _)
  rw [add_mul, one_mul]
  refine add_le_add ?_ (hcurl.trans_eq (by simp [mul_assoc]))
  rw [← eLpNorm_congr_ae (divCurlL_fst_ae_eq e h hu), ← Lp.eNorm_def, h3]
  exact le_max_left _ _

/-- The `Lᵖ` norms of a one-form and of its derivative are bounded by the `W^{1,p}` norms of its
components. -/
private theorem eLpNorm_add_eLpNorm_le (e : OrthonormalBasis ι ℝ E)
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U) {u : ι → W1p volume (unitBallOpens E) p}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k)) :
    eLpNorm a p (volume.restrict (unitBallOpens E)) +
        eLpNorm U p (volume.restrict (unitBallOpens E)) ≤
      (Fintype.card ι + Fintype.card ι * Fintype.card ι) * ‖u‖ₑ := by
  have hp : 1 ≤ p := Fact.out
  have hUm : AEStronglyMeasurable U (volume.restrict (unitBallOpens E : Set E)) :=
    h.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hU : eLpNorm U p (volume.restrict (unitBallOpens E)) ≤ ∑ _i : ι, ∑ _j : ι, ‖u‖ₑ := by
    refine (hUm.eLpNorm_le_sum_eLpNorm_apply e hp).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine ((hUm.apply_continuousLinearMap (e i)).eLpNorm_le_sum_eLpNorm_apply e hp).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    calc _ ≤ ‖W1p.gradient (u j)‖ₑ := by
          rw [← eLpNorm_congr_ae (directionalGradientL_ae_eq h (hu j) (e i)), Lp.eNorm_def]
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          filter_upwards [W1p.coeFn_directionalGradientL (e i) (u j)] with x hx
          rw [hx]
          simpa using norm_inner_le_norm (𝕜 := ℝ) (e i) (W1p.gradient (u j) x)
      _ ≤ _ := (W1p.enorm_gradient_le _).trans (eNorm_apply_le_pi u j)
  rw [add_mul]
  refine add_le_add (((h.locallyIntegrableOn.aestronglyMeasurable).eLpNorm_le_sum_eLpNorm_apply e
    hp).trans ?_) (hU.trans_eq (by simp [mul_assoc]))
  calc _ ≤ ∑ _i : ι, ‖u‖ₑ := Finset.sum_le_sum fun k _ ↦ by
        rw [← eLpNorm_congr_ae (hu k), ← Lp.eNorm_def]
        exact (W1p.enorm_value_le _).trans (eNorm_apply_le_pi u k)
    _ = _ := by simp

/-- Every tuple of `W^{1,p}` functions consists of the components of a one-form with a weak
derivative. -/
private theorem exists_oneForm (e : OrthonormalBasis ι ℝ E)
    (u : ι → W1p volume (unitBallOpens E) p) :
    ∃ (a : E → E →L[ℝ] ℝ) (U : E → E →L[ℝ] E →L[ℝ] ℝ),
      HasWeakFDerivOn volume (unitBallOpens E) a U ∧
        ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k) := by
  classical
  refine ⟨_, _, HasWeakFDerivOn.sum Finset.univ fun k _ ↦
    (W1p.hasWeakFDerivOn (u k)).clm_comp (toSpanSingleton ℝ (innerSL ℝ (e k))), fun k ↦
      ae_of_all _ fun x ↦ ?_⟩
  simp [e.inner_eq_ite]

/-- Multiplication by the `k`-th coordinate on `W^{1,p}` of the unit ball. -/
private def coordMul (e : OrthonormalBasis ι ℝ E) :
    ι → W1p volume (unitBallOpens E) p →L[ℝ] W1p volume (unitBallOpens E) p :=
  (exists_coordMul e).choose

private theorem value_coordMul (e : OrthonormalBasis ι ℝ E) (k : ι)
    (u : W1p volume (unitBallOpens E) p) :
    W1p.value (coordMul e k u) =ᵐ[volume.restrict (unitBallOpens E)]
      fun x ↦ ⟪e k, x⟫ * W1p.value u x :=
  (exists_coordMul e).choose_spec k u

/-- The contraction with the position vector field of the one-form with components `u k`. -/
private def normalL (e : OrthonormalBasis ι ℝ E) :
    (ι → W1p volume (unitBallOpens E) p) →L[ℝ] W1p volume (unitBallOpens E) p :=
  ∑ k, (coordMul e k).comp (proj k)

private theorem value_normalL (e : OrthonormalBasis ι ℝ E)
    {u : ι → W1p volume (unitBallOpens E) p}
    (hu : ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k)) :
    W1p.value (normalL e u) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x x := by
  have h1 : W1p.value (normalL e u) = ∑ k, W1p.value (coordMul e k (u k)) := by simp [normalL]
  rw [h1]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k ↦ W1p.value (coordMul e k (u k)),
    ae_all_iff.2 fun k ↦ value_coordMul e k (u k), ae_all_iff.2 hu] with x hx h2 h3
  rw [hx, Finset.sum_apply]
  conv_rhs => enter [2]; rw [← e.sum_repr' x]
  simp only [h2, h3, map_sum, map_smul, smul_eq_mul]

/-- The components of a one-form as elements of `Lᵖ`. -/
private def valueL (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : (ι → W1p volume (unitBallOpens E) p) →L[ℝ]
      (ι → Lp ℝ p (volume.restrict (unitBallOpens E : Set E))) :=
  ContinuousLinearMap.pi fun k ↦ W1p.value.comp (proj k)

omit [Fintype ι] in
private theorem isCompactOperator_valueL [Finite ι] [Nontrivial E] :
    IsCompactOperator (valueL ι E p) := by
  have hball : unitBallOpens E = ⟨ball 0 1, isOpen_ball⟩ := Opens.ext (coe_unitBallOpens E)
  have h : IsCompactOperator (W1p.value (mu := (volume : Measure E)) (Omega := unitBallOpens E)
      (p := p)) := by
    rw [hball]
    exact W1p.isCompactOperator_value_ball 0 1
  have hk (k : ι) : IsCompactOperator fun u : ι → W1p volume (unitBallOpens E) p ↦
      W1p.value (u k) :=
    h.comp_clm (proj (R := ℝ) (φ := fun _ : ι ↦ W1p (volume : Measure E) (unitBallOpens E) p) k)
  exact IsCompactOperator.pi hk

/-- The estimate with a compact error, for one-forms of class `C¹` on the whole space. -/
private theorem exists_eNorm_le_of_contDiff (hp : 1 < p) (hp_top : p ≠ ⊤)
    (e : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ≥0, ∀ {b : E → E →L[ℝ] ℝ} {u : ι → W1p volume (unitBallOpens E) p},
      ContDiff ℝ 1 b → (∀ x, ‖x‖ = 1 → b x x = 0) →
      (∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ b x (e k)) →
      ‖u‖ₑ ≤ C * (‖divCurlL e u‖ₑ + ‖valueL ι E p u‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_unitBall_le_of_apply_self_eq_zero (E := E) (V := ℝ)
    (ι := ι) hp hp_top
  set n : ℝ≥0 := (Fintype.card ι : ℝ≥0)
  refine ⟨(1 + C) * (1 + n * n + n), fun {b u} hb h0 hu ↦ ?_⟩
  have hw : HasWeakFDerivOn volume (unitBallOpens E) b (fderiv ℝ b) :=
    hb.contDiffOn.hasWeakFDerivOn_fderiv
  have hA : eLpNorm b p (volume.restrict (unitBallOpens E)) ≤ n * ‖valueL ι E p u‖ₑ := by
    calc _ ≤ ∑ _k : ι, ‖valueL ι E p u‖ₑ :=
          (hb.continuous.aestronglyMeasurable.eLpNorm_le_sum_eLpNorm_apply e hp.le).trans
            (Finset.sum_le_sum fun k _ ↦ by
              rw [← eLpNorm_congr_ae (hu k), ← Lp.eNorm_def]
              exact eNorm_apply_le_pi (valueL ι E p u) k)
      _ = _ := by simp [n]
  have hE := hC e hb h0
  rw [← coe_unitBallOpens] at hE
  refine eNorm_pi_le fun k ↦ (eNorm_le_of_value_ae_eq hw (e.norm_eq_one k) (hu k)).trans ?_
  set T := ‖divCurlL e u‖ₑ
  have hD : eLpNorm (fun x ↦ ∑ k, fderiv ℝ b x (e k) (e k)) p (volume.restrict (unitBallOpens E)) +
      eLpNorm (fun x ↦ fderiv ℝ b x - (fderiv ℝ b x).flip) p (volume.restrict (unitBallOpens E)) ≤
        (1 + n * n) * T := by
    simpa [n] using eLpNorm_div_add_curl_le e hw hu
  set R := ‖valueL ι E p u‖ₑ
  calc _ ≤ n * R + C * ((1 + n * n) * T + n * R) :=
        add_le_add hA (hE.trans (by gcongr))
    _ ≤ ((1 + n * n) * T + n * R) + C * ((1 + n * n) * T + n * R) := by
        gcongr
        exact le_add_self
    _ = (1 + C) * ((1 + n * n) * T + n * R) := by ring
    _ ≤ (1 + C) * ((1 + n * n + n) * T + (1 + n * n + n) * R) :=
        mul_le_mul' le_rfl
          (add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl))
    _ = _ := by push_cast; ring

/-- Correct a one-form with components `z.1` so that its contraction with the position vector field
becomes `z.2` on the unit sphere. The correction is `x ↦ (z.2 x - a x x) x`. -/
private def correctL (e : OrthonormalBasis ι ℝ E) :
    ((ι → W1p volume (unitBallOpens E) p) × W1p volume (unitBallOpens E) p) →L[ℝ]
      (ι → W1p volume (unitBallOpens E) p) :=
  ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.pi fun k ↦
    (coordMul e k).comp (ContinuousLinearMap.snd ℝ _ _ -
      (normalL e).comp (ContinuousLinearMap.fst ℝ _ _))

private theorem correctL_normalL (e : OrthonormalBasis ι ℝ E)
    (u : ι → W1p volume (unitBallOpens E) p) : correctL e (u, normalL e u) = u := by
  ext1 k
  simp [correctL]

/-- The corrected one-form of a tuple of test functions on the space and a test function on the
ball is the restriction of a `C¹` one-form with zero normal component on the sphere. -/
private theorem exists_contDiff_correctL (e : OrthonormalBasis ι ℝ E)
    (φ : ι → 𝓓((⊤ : Opens E), ℝ)) (g : 𝓓(unitBallOpens E, ℝ)) :
    ∃ b : E → E →L[ℝ] ℝ, ContDiff ℝ 1 b ∧ (∀ x, ‖x‖ = 1 → b x x = 0) ∧
      ∀ k, W1p.value (correctL e (fun j ↦ W1p.restrictL (le_top : unitBallOpens E ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ p (φ j)), W1p.ofTestFunctionₗ volume _ p g) k)
        =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ b x (e k) := by
  classical
  -- The uncorrected one-form.
  set b₀ : E → E →L[ℝ] ℝ := fun x ↦ ∑ j, φ j x • innerSL ℝ (e j)
  have hb₀ : ContDiff ℝ 1 b₀ := ContDiff.sum fun j _ ↦
    ((φ j).contDiff.of_le (by simp)).smul contDiff_const
  have hb₀e : ∀ x k, b₀ x (e k) = φ k x := fun x k ↦ by simp [b₀, e.inner_eq_ite]
  refine ⟨fun x ↦ b₀ x + (g x - b₀ x x) • innerSL ℝ x, ?_, fun x hx ↦ ?_, fun k ↦ ?_⟩
  · exact hb₀.add (((g.contDiff.of_le (by simp)).sub (hb₀.clm_apply contDiff_id)).smul
      (innerSL ℝ).contDiff)
  · have hg : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      simpa [hx] using mem_unitBallOpens.1 (g.tsupport_subset h)
    simp [hg, hx]
  · set u : ι → W1p volume (unitBallOpens E) p := fun j ↦
      W1p.restrictL (le_top : unitBallOpens E ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p (φ j))
    set w : W1p volume (unitBallOpens E) p := W1p.ofTestFunctionₗ volume _ p g
    have hu : ∀ j, W1p.value (u j) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ b₀ x (e j) :=
      fun j ↦ (W1p.value_restrictL_ofTestFunctionₗ_ae _ (φ j)).trans
        (ae_of_all _ fun x ↦ (hb₀e x j).symm)
    have h1 : W1p.value (correctL e (u, w) k) =
        W1p.value (u k) + W1p.value (coordMul e k (w - normalL e u)) := by
      simp [correctL]
    have h2 : W1p.value (w - normalL e u) = W1p.value w - W1p.value (normalL e u) := map_sub _ _ _
    rw [h1]
    filter_upwards [Lp.coeFn_add (W1p.value (u k)) (W1p.value (coordMul e k (w - normalL e u))),
      hu k, value_coordMul e k (w - normalL e u),
      h2 ▸ Lp.coeFn_sub (W1p.value w) (W1p.value (normalL e u)),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) g, value_normalL e hu]
      with x hx1 hx2 hx3 hx4 hx5 hx6
    rw [hx1, Pi.add_apply, hx2, hx3, hx4, Pi.sub_apply, hx5, hx6]
    simp [real_inner_comm x, mul_comm]

/-- The estimate with a compact error, for `W^{1,p}` one-forms with zero normal component. -/
private theorem exists_norm_le_of_normalL_mem (hp : 1 < p) (hp_top : p ≠ ⊤) [Nontrivial E]
    (e : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ, ∀ u : ι → W1p volume (unitBallOpens E) p,
      normalL e u ∈ w1p0Submodule volume (unitBallOpens E) p →
        ‖u‖ ≤ C * (‖divCurlL e u‖ + ‖valueL ι E p u‖) := by
  obtain ⟨C, hC⟩ := exists_eNorm_le_of_contDiff hp hp_top e
  refine ⟨C, fun u hu ↦ ?_⟩
  set Z : Set ((ι → W1p volume (unitBallOpens E) p) × W1p volume (unitBallOpens E) p) :=
    {z | ‖correctL e z‖ ≤ C * (‖divCurlL e (correctL e z)‖ + ‖valueL ι E p (correctL e z)‖)}
  have hZ : IsClosed Z := isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨ν, hν⟩ := exists_norm_eq E zero_le_one
  have hdense := W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := (volume : Measure E)) (Ω := unitBallOpens E) hp_top
    (by rw [coe_unitBallOpens]; exact isLipschitzDomain_ball 0 1 hν) (isBounded_unitBallOpens E)
  have hsub : (Set.range (Pi.map fun (_ : ι) φ ↦ W1p.restrictL (le_top : unitBallOpens E ≤ ⊤)
      (W1p.ofTestFunctionₗ (volume : Measure E) ⊤ p φ))) ×ˢ
        Set.range (W1p.ofTestFunctionₗ volume (unitBallOpens E) p) ⊆ Z := by
    rintro ⟨_, _⟩ ⟨⟨φ, rfl⟩, ⟨g, rfl⟩⟩
    obtain ⟨b, hb, h0, hbk⟩ := exists_contDiff_correctL (p := p) e φ g
    have h := hC hb h0 hbk
    simp only [eNorm_eq_nnNorm] at h
    exact_mod_cast h
  have hmem : (u, normalL e u) ∈ closure ((Set.range (Pi.map fun (_ : ι) φ ↦
      W1p.restrictL (le_top : unitBallOpens E ≤ ⊤)
        (W1p.ofTestFunctionₗ (volume : Measure E) ⊤ p φ))) ×ˢ
          Set.range (W1p.ofTestFunctionₗ volume (unitBallOpens E) p)) := by
    rw [closure_prod_eq]
    refine ⟨DenseRange.piMap (fun _ ↦ hdense) u, ?_⟩
    rw [← coe_w1p0Submodule]
    exact hu
  have h := closure_minimal hsub hZ hmem
  simpa only [Z, mem_ofPred_eq, correctL_normalL] using h

/-- A closed divergence-free `W^{1,p}` one-form with zero normal component on the unit ball is
zero. -/
private theorem eq_zero_of_divCurlL_eq_zero (e : OrthonormalBasis ι ℝ E)
    {u : ι → W1p volume (unitBallOpens E) p} (h0 : divCurlL e u = 0)
    (hu : normalL e u ∈ w1p0Submodule volume (unitBallOpens E) p) : u = 0 := by
  obtain ⟨a, U, h, hau⟩ := exists_oneForm e u
  have hzero : (0 : Lp ℝ p (volume.restrict (unitBallOpens E : Set E))) =ᵐ[
      volume.restrict (unitBallOpens E)] fun _ ↦ (0 : ℝ) := Lp.coeFn_zero _ _ _
  have hdiv : ∀ᵐ x ∂volume.restrict (unitBallOpens E), ∑ k, U x (e k) (e k) = 0 := by
    have h1 := divCurlL_fst_ae_eq e h hau
    rw [h0, Prod.fst_zero] at h1
    filter_upwards [h1, hzero] with x hx hx'
    rw [← hx, hx']
  have hcurl : ∀ᵐ x ∂volume.restrict (unitBallOpens E), (U x).flip = U x := by
    have h1 : ∀ i j, ∀ᵐ x ∂volume.restrict (unitBallOpens E),
        (U x - (U x).flip) (e i) (e j) = 0 := fun i j ↦ by
      have h2 := divCurlL_snd_ae_eq e h hau i j
      rw [h0, Prod.snd_zero, Pi.zero_apply] at h2
      filter_upwards [h2, hzero] with x hx hx'
      rw [← hx, hx']
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (h1 i)] with x hx
    rw [eq_comm, ← sub_eq_zero]
    refine coe_injective (e.toBasis.ext fun i ↦ coe_injective (e.toBasis.ext fun j ↦ ?_))
    simpa using hx i j
  have ha := h.ae_eq_zero_of_sum_eq_zero_of_flip_eq_of_w1p0 e hdiv hcurl
    ⟨normalL e u, hu⟩ (value_normalL e hau)
  ext1 k
  refine W1p.ext_value_ae ?_
  rw [Pi.zero_apply, map_zero]
  filter_upwards [hau k, ha, hzero] with x h1 h2 h3
  rw [h1, h2, h3]
  simp

/-- The estimate without error term, for the components of a one-form. -/
private theorem exists_norm_le_divCurlL (hp : 1 < p) (hp_top : p ≠ ⊤) [Nontrivial E]
    (e : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ≥0, ∀ u : ι → W1p volume (unitBallOpens E) p,
      normalL e u ∈ w1p0Submodule volume (unitBallOpens E) p → ‖u‖ ≤ C * ‖divCurlL e u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_normalL_mem hp hp_top e
  exact exists_norm_le_of_compact_estimate (F := ι → W1p volume (unitBallOpens E) p)
    (T := divCurlL e) isCompactOperator_valueL (normalL e)
    (Z₀ := W1p0 volume (unitBallOpens E) p) (w1p0Submodule volume (unitBallOpens E) p).isClosed hC
    fun u h0 hu ↦ eq_zero_of_divCurlL_eq_zero e h0 hu

/-- The components of a one-form in `Lᵖ` with derivative in `Lᵖ` are `W^{1,p}` functions. -/
private theorem exists_w1p_components (e : OrthonormalBasis ι ℝ E)
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U)
    (ha : MemLp a p (volume.restrict (unitBallOpens E)))
    (hU : MemLp U p (volume.restrict (unitBallOpens E))) :
    ∃ u : ι → W1p volume (unitBallOpens E) p,
      ∀ k, W1p.value (u k) =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k) := by
  have hk (k : ι) : ∃ w : W1p volume (unitBallOpens E) p,
      W1p.value w =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x (e k) := by
    obtain ⟨w, hw, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (memLp_clm_apply (ContinuousLinearMap.apply ℝ ℝ (e k)) ha)
      (memLp_clm_comp (ContinuousLinearMap.apply ℝ ℝ (e k)) hU)
      (h.clm_comp (ContinuousLinearMap.apply ℝ ℝ (e k)))
    exact ⟨w, hw⟩
  exact ⟨fun k ↦ (hk k).choose, fun k ↦ (hk k).choose_spec⟩

/-- The estimate for real one-forms. -/
private theorem exists_eLpNorm_add_eLpNorm_le_real (hp : 1 < p) (hp_top : p ≠ ⊤) [Nontrivial E]
    (e : OrthonormalBasis ι ℝ E) :
    ∃ C : ℝ≥0, ∀ {a : E → E →L[ℝ] ℝ} {U : E → E →L[ℝ] E →L[ℝ] ℝ},
      HasWeakFDerivOn volume (unitBallOpens E) a U →
      MemLp a p (volume.restrict (unitBallOpens E)) →
      MemLp U p (volume.restrict (unitBallOpens E)) →
      (∃ w : W1p0 volume (unitBallOpens E) p, W1p.value (w : W1p volume (unitBallOpens E) p)
        =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ a x x) →
      eLpNorm a p (volume.restrict (unitBallOpens E)) +
          eLpNorm U p (volume.restrict (unitBallOpens E)) ≤
        C * (eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p (volume.restrict (unitBallOpens E)) +
          eLpNorm (fun x ↦ U x - (U x).flip) p (volume.restrict (unitBallOpens E))) := by
  obtain ⟨C, hC⟩ := exists_norm_le_divCurlL hp hp_top e
  set n : ℝ≥0 := (Fintype.card ι : ℝ≥0)
  refine ⟨(n + n * n) * C, fun {a U} h ha hU ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_w1p_components e h ha hU
  have hwu : normalL e u = w := W1p.ext_value_ae ((value_normalL e hu).trans hw.symm)
  have hle : ‖u‖ₑ ≤ C * ‖divCurlL e u‖ₑ := by
    have h1 := hC u (hwu ▸ w.property)
    simp only [eNorm_eq_nnNorm]
    exact_mod_cast h1
  calc _ ≤ (n + n * n) * ‖u‖ₑ := by simpa [n] using eLpNorm_add_eLpNorm_le e h hu
    _ ≤ (n + n * n) * (C * ‖divCurlL e u‖ₑ) := by gcongr
    _ ≤ _ := by
        rw [← mul_assoc]
        push_cast
        gcongr
        exact eNorm_divCurlL_le e h hu

end Coordinates

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The operator norm of a map into a finite-dimensional space is bounded by those of its
coordinates. -/
private theorem norm_le_sum_norm_coord {X κ : Type*} [Fintype κ] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ V] (c : Module.Basis κ ℝ V) (A : X →L[ℝ] V) :
    ‖A‖ ≤ ∑ j, ‖c j‖₊ * ‖(LinearMap.toContinuousLinearMap (c.coord j)).comp A‖ := by
  refine A.opNorm_le_bound (by positivity) fun x ↦ ?_
  conv_lhs => rw [← c.sum_repr (A x)]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  rw [norm_smul, coe_nnNorm, mul_comm, mul_assoc]
  gcongr
  exact ((LinearMap.toContinuousLinearMap (c.coord j)).comp A).le_opNorm x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The operator norm of a bilinear map into a finite-dimensional space is bounded by those of its
coordinates. -/
private theorem norm_le_sum_norm_coord_comp {κ : Type*} [Fintype κ] [FiniteDimensional ℝ V]
    (c : Module.Basis κ ℝ V) (B : E →L[ℝ] E →L[ℝ] V) :
    ‖B‖ ≤ ∑ j, ‖c j‖₊ *
      ‖(compL ℝ E V ℝ (LinearMap.toContinuousLinearMap (c.coord j))).comp B‖ := by
  refine B.opNorm_le_bound (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (opNorm_nonneg _)) fun v ↦ ?_
  refine (norm_le_sum_norm_coord c (B v)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_assoc]
  gcongr
  exact ((compL ℝ E V ℝ (LinearMap.toContinuousLinearMap (c.coord j))).comp B).le_opNorm v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The antisymmetric part of `ℓ ∘ B` is bounded by that of `B`. -/
private theorem norm_compL_comp_sub_flip_le (ℓ : V →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] V) :
    ‖(compL ℝ E V ℝ ℓ).comp B - ((compL ℝ E V ℝ ℓ).comp B).flip‖ ≤ ‖ℓ‖ * ‖B - B.flip‖ := by
  refine opNorm_le_bound₂ _ (mul_nonneg (norm_nonneg _) (opNorm_nonneg _)) fun v w ↦ ?_
  have h : ((compL ℝ E V ℝ ℓ).comp B - ((compL ℝ E V ℝ ℓ).comp B).flip) v w =
      ℓ ((B - B.flip) v w) := by simp
  rw [h, mul_assoc, mul_assoc]
  refine (ℓ.le_opNorm _).trans ?_
  gcongr
  exact ((B - B.flip).le_opNorm₂ v w).trans_eq (mul_assoc _ _ _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace of a bilinear map does not depend on the orthonormal basis. -/
private theorem sum_apply_apply_eq {κ : Type*} [Fintype κ] (e : OrthonormalBasis ι ℝ E)
    (e' : OrthonormalBasis κ ℝ E) (B : E →L[ℝ] E →L[ℝ] V) :
    ∑ k, B (e k) (e k) = ∑ k, B (e' k) (e' k) := by
  simpa using (LinearMap.BilinMap.metricTrace_eq_sum B.toLinearMap₁₂ e).symm.trans
    (LinearMap.BilinMap.metricTrace_eq_sum B.toLinearMap₁₂ e')

omit [BorelSpace E] [Fact (1 ≤ p)] in
/-- The divergence and the exterior derivative of `ℓ ∘ a` are bounded by those of `a`. -/
private theorem eLpNorm_compL_le {κ : Type*} [Fintype κ] {ν : Measure E} (ℓ : V →L[ℝ] ℝ)
    (e : OrthonormalBasis ι ℝ E) (e₀ : OrthonormalBasis κ ℝ E) {U : E → E →L[ℝ] E →L[ℝ] V}
    (hU : MemLp (fun x ↦ (compL ℝ E V ℝ ℓ).comp (U x)) p ν) :
    eLpNorm (fun x ↦ ∑ k, (compL ℝ E V ℝ ℓ).comp (U x) (e₀ k) (e₀ k)) p ν +
        eLpNorm (fun x ↦ (compL ℝ E V ℝ ℓ).comp (U x) -
          ((compL ℝ E V ℝ ℓ).comp (U x)).flip) p ν ≤
      ‖ℓ‖₊ * (eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p ν +
        eLpNorm (fun x ↦ U x - (U x).flip) p ν) := by
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine eLpNorm_le_mul_of_norm_le _
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (hU.aestronglyMeasurable.apply_continuousLinearMap (e₀ k)).apply_continuousLinearMap
          (e₀ k)) fun x ↦ ?_
    have hx : ∑ k, (compL ℝ E V ℝ ℓ).comp (U x) (e₀ k) (e₀ k) = ℓ (∑ k, U x (e k) (e k)) := by
      rw [sum_apply_apply_eq e e₀]
      simp
    rw [hx]
    exact ℓ.le_opNorm _
  · exact eLpNorm_le_mul_of_norm_le (F := E →L[ℝ] E →L[ℝ] ℝ) (G := E →L[ℝ] E →L[ℝ] V) _
      (hU.aestronglyMeasurable.sub ((flipₗᵢ ℝ E E ℝ).continuous.comp_aestronglyMeasurable
        hU.aestronglyMeasurable))
      fun x ↦ norm_compL_comp_sub_flip_le ℓ (U x)

section Main

variable {a : E → E →L[ℝ] V} {U : E → E →L[ℝ] E →L[ℝ] V}

/-- **The normal component of a `W^{1,p}` one-form is a `W^{1,p}` function.** If the one-form `a`
with values in `V` lies in `Lᵖ` of the unit ball together with its weak derivative, then for every
continuous linear functional `ℓ` on `V` the function `x ↦ ℓ (a x x)` belongs to `W^{1,p}`. On the
unit sphere it is the normal component of `ℓ ∘ a`. -/
theorem HasWeakFDerivOn.exists_w1p_value_ae_eq_apply_self
    (h : HasWeakFDerivOn volume (unitBallOpens E) a U)
    (ha : MemLp a p (volume.restrict (unitBallOpens E)))
    (hU : MemLp U p (volume.restrict (unitBallOpens E))) (ℓ : V →L[ℝ] ℝ) :
    ∃ w : W1p volume (unitBallOpens E) p,
      W1p.value w =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ ℓ (a x x) := by
  set L := compL ℝ E V ℝ ℓ
  obtain ⟨u, hu⟩ := exists_w1p_components (stdOrthonormalBasis ℝ E) (h.clm_comp L)
    (memLp_clm_apply L ha) (memLp_clm_comp L hU)
  exact ⟨_, value_normalL _ hu⟩

/-- **The div–curl estimate on the unit ball for one-forms with zero normal component.** Let `E` be
a finite-dimensional real inner product space, `V` a finite-dimensional real normed space and
`1 < p < ∞`. There is a constant `C`, depending only on `E`, `V` and `p`, such that every one-form
`a` on the unit ball with values in `V`, lying in `Lᵖ` with weak derivative `U` in `Lᵖ`, whose
normal component has zero boundary values, satisfies `‖a‖_p + ‖U‖_p ≤ C (‖div a‖_p + ‖da‖_p)`.
Here `U x v w = ∂ᵥ (a w)`, `div a = ∑ₖ U eₖ eₖ` for an orthonormal basis `eₖ`, and
`da = U - U.flip`. The boundary condition is that for every continuous linear functional `ℓ` on `V`
the function `x ↦ ℓ (a x x)` belongs to `W^{1,p}_0`. -/
theorem exists_eLpNorm_add_eLpNorm_unitBall_le_of_w1p0 [FiniteDimensional ℝ V] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (e : OrthonormalBasis ι ℝ E) {a : E → E →L[ℝ] V} {U : E → E →L[ℝ] E →L[ℝ] V},
      HasWeakFDerivOn volume (unitBallOpens E) a U →
      MemLp a p (volume.restrict (unitBallOpens E)) →
      MemLp U p (volume.restrict (unitBallOpens E)) →
      (∀ ℓ : V →L[ℝ] ℝ, ∃ w : W1p0 volume (unitBallOpens E) p,
        W1p.value (w : W1p volume (unitBallOpens E) p)
          =ᵐ[volume.restrict (unitBallOpens E)] fun x ↦ ℓ (a x x)) →
      eLpNorm a p (volume.restrict (unitBallOpens E)) +
          eLpNorm U p (volume.restrict (unitBallOpens E)) ≤
        C * (eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p (volume.restrict (unitBallOpens E)) +
          eLpNorm (fun x ↦ U x - (U x).flip) p (volume.restrict (unitBallOpens E))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, fun e a U _ _ _ _ ↦ ?_⟩
    have h1 : Subsingleton (E →L[ℝ] V) := ⟨fun f g ↦ by ext v; simp [Subsingleton.elim v 0]⟩
    have h2 : Subsingleton (E →L[ℝ] E →L[ℝ] V) :=
      ⟨fun f g ↦ by ext v; simp [Subsingleton.elim v 0]⟩
    rw [eLpNorm_eq_zero_of_subsingleton (F := E →L[ℝ] V) a,
      eLpNorm_eq_zero_of_subsingleton (F := E →L[ℝ] E →L[ℝ] V) U, add_zero]
    exact zero_le
  set e₀ := stdOrthonormalBasis ℝ E
  obtain ⟨C, hC⟩ := exists_eLpNorm_add_eLpNorm_le_real (E := E) hp hp_top e₀
  set c := Module.finBasis ℝ V
  set ℓ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun j ↦
    LinearMap.toContinuousLinearMap (c.coord j)
  refine ⟨∑ j, ‖c j‖₊ * (C * ‖ℓ j‖₊), fun e a U h ha hU hn ↦ ?_⟩
  set ν : Measure E := volume.restrict (unitBallOpens E)
  set D := eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p ν
  set W := eLpNorm (fun x ↦ U x - (U x).flip) p ν
  -- The coordinates of `a` and of its derivative.
  set L : Fin (Module.finrank ℝ V) → (E →L[ℝ] V) →L[ℝ] E →L[ℝ] ℝ := fun j ↦ compL ℝ E V ℝ (ℓ j)
  have haj : ∀ j, MemLp (fun x ↦ L j (a x)) p ν := fun j ↦ memLp_clm_apply (L j) ha
  have hUj : ∀ j, MemLp (fun x ↦ (L j).comp (U x)) p ν := fun j ↦ memLp_clm_comp (L j) hU
  have hj : ∀ j, eLpNorm (fun x ↦ L j (a x)) p ν + eLpNorm (fun x ↦ (L j).comp (U x)) p ν ≤
      C * (‖ℓ j‖₊ * (D + W)) := fun j ↦ by
    refine (hC (h.clm_comp (L j)) (haj j) (hUj j) (hn (ℓ j))).trans ?_
    gcongr
    exact eLpNorm_compL_le (ℓ j) e e₀ (hUj j)
  calc eLpNorm a p ν + eLpNorm U p ν
      ≤ (∑ j, ‖c j‖₊ * eLpNorm (fun x ↦ L j (a x)) p ν) +
          ∑ j, ‖c j‖₊ * eLpNorm (fun x ↦ (L j).comp (U x)) p ν :=
        add_le_add
          (eLpNorm_le_sum_mul_of_norm_le _ ha.aestronglyMeasurable
            (fun j ↦ (haj j).aestronglyMeasurable) fun x ↦ norm_le_sum_norm_coord c (a x))
          (eLpNorm_le_sum_mul_of_norm_le (F := E →L[ℝ] E →L[ℝ] V) (G := E →L[ℝ] E →L[ℝ] ℝ) _
            hU.aestronglyMeasurable
            (fun j ↦ (hUj j).aestronglyMeasurable) fun x ↦ norm_le_sum_norm_coord_comp c (U x))
    _ ≤ ∑ j, ‖c j‖₊ * (C * (‖ℓ j‖₊ * (D + W))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_add]
        gcongr
        exact hj j
    _ = _ := by
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The div–curl estimate on the unit ball, with the boundary condition in terms of traces.** This
is `exists_eLpNorm_add_eLpNorm_unitBall_le_of_w1p0` for one-forms whose normal component has zero
trace on the unit sphere: for every continuous linear functional `ℓ` on `V`, the Sobolev function
`x ↦ ℓ (a x x)`, which exists by `HasWeakFDerivOn.exists_w1p_value_ae_eq_apply_self`, has zero
trace.
The hypotheses `hΩ` and `hb` are the data that the trace operator
`W1p.frontierTraceOfIsLipschitzDomain` takes. They hold for the unit ball, by
`isLipschitzDomain_ball` and `isBounded_unitBallOpens`. -/
theorem exists_eLpNorm_add_eLpNorm_unitBall_le_of_frontierTrace_eq_zero [Nontrivial E]
    [FiniteDimensional ℝ V] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hp : 1 < p)
    (hp_top : p ≠ ⊤)
    (hΩ : (unitBallOpens E : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (unitBallOpens E : Set E)) :
    ∃ C : ℝ≥0, ∀ (e : OrthonormalBasis ι ℝ E) {a : E → E →L[ℝ] V} {U : E → E →L[ℝ] E →L[ℝ] V},
      HasWeakFDerivOn volume (unitBallOpens E) a U →
      MemLp a p (volume.restrict (unitBallOpens E)) →
      MemLp U p (volume.restrict (unitBallOpens E)) →
      (∀ (ℓ : V →L[ℝ] ℝ) (w : W1p volume (unitBallOpens E) p),
        W1p.value w =ᵐ[volume.restrict (unitBallOpens E)] (fun x ↦ ℓ (a x x)) →
          W1p.frontierTraceOfIsLipschitzDomain hp_top hΩ hb w = 0) →
      eLpNorm a p (volume.restrict (unitBallOpens E)) +
          eLpNorm U p (volume.restrict (unitBallOpens E)) ≤
        C * (eLpNorm (fun x ↦ ∑ k, U x (e k) (e k)) p (volume.restrict (unitBallOpens E)) +
          eLpNorm (fun x ↦ U x - (U x).flip) p (volume.restrict (unitBallOpens E))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_add_eLpNorm_unitBall_le_of_w1p0 (E := E) (V := V) (ι := ι)
    hp hp_top
  refine ⟨C, fun e a U h ha hU hn ↦ hC e h ha hU fun ℓ ↦ ?_⟩
  obtain ⟨w, hw⟩ := h.exists_w1p_value_ae_eq_apply_self ha hU ℓ
  exact ⟨⟨w, (W1p.mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq_zero hp_top hΩ hb
    w).2 (hn ℓ w hw)⟩, hw⟩

/-- **The div–curl estimate on the unit ball for `C¹` one-forms.** For `1 < p < ∞` there is a
constant `C`, depending only on `E`, `V` and `p`, such that every one-form `a` that is `C¹` up to
the boundary of the unit ball `B` and has `a x x = 0` on the unit sphere satisfies
`‖a‖_{Lᵖ(B)} + ‖∇a‖_{Lᵖ(B)} ≤ C (‖div a‖_{Lᵖ(B)} + ‖da‖_{Lᵖ(B)})`. -/
theorem exists_eLpNorm_add_eLpNorm_fderiv_unitBall_le_of_contDiffOn [FiniteDimensional ℝ V]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (e : OrthonormalBasis ι ℝ E) {a : E → E →L[ℝ] V},
      ContDiffOn ℝ 1 a (closedBall 0 1) → (∀ x, ‖x‖ = 1 → a x x = 0) →
      eLpNorm a p (volume.restrict (ball 0 1)) +
          eLpNorm (fderiv ℝ a) p (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun x ↦ ∑ k, fderiv ℝ a x (e k) (e k)) p (volume.restrict (ball 0 1)) +
          eLpNorm (fun x ↦ fderiv ℝ a x - (fderiv ℝ a x).flip) p
            (volume.restrict (ball 0 1))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_add_eLpNorm_unitBall_le_of_w1p0 (E := E) (V := V) (ι := ι)
    hp hp_top
  refine ⟨C, fun e a ha h0 ↦ ?_⟩
  have hsub : (unitBallOpens E : Set E) ⊆ closedBall 0 1 := by
    simpa using ball_subset_closedBall
  have hw : HasWeakFDerivOn volume (unitBallOpens E) a (fderiv ℝ a) :=
    (ha.mono hsub).hasWeakFDerivOn_fderiv
  have hK := isCompact_closedBall (0 : E) 1
  have hmeas : MeasurableSet (unitBallOpens E : Set E) := (unitBallOpens E).isOpen.measurableSet
  have ha' : MemLp a p (volume.restrict (unitBallOpens E)) :=
    ha.continuousOn.memLp_restrict_of_subset_isCompact hK hmeas hsub p
  have hU' : MemLp (fderiv ℝ a) p (volume.restrict (unitBallOpens E)) := by
    have h1 : ContinuousOn (fderivWithin ℝ a (closedBall 0 1)) (closedBall 0 1) :=
      ha.continuousOn_fderivWithin (uniqueDiffOn_convex (convex_closedBall 0 1)
        ⟨0, ball_subset_interior_closedBall (by simp)⟩) le_rfl
    have h2 := ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
      (E := E →L[ℝ] E →L[ℝ] V) h1 hK hmeas hsub p
    refine h2.ae_eq ((ae_restrict_mem hmeas).mono fun x hx ↦ ?_)
    exact fderivWithin_of_mem_nhds
      (mem_of_superset ((unitBallOpens E).isOpen.mem_nhds hx) hsub)
  have h := hC e hw ha' hU' fun ℓ ↦ by
    obtain ⟨w, hw'⟩ := hw.exists_w1p_value_ae_eq_apply_self ha' hU' ℓ
    refine ⟨⟨w, W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top (isBounded_unitBallOpens E)
      ?_ (fun x hx ↦ ?_) hw'⟩, hw'⟩
    · exact (ℓ.continuous.comp_continuousOn (ha.continuousOn.clm_apply continuousOn_id)).mono
        (closure_minimal hsub isClosed_closedBall)
    · rw [coe_unitBallOpens] at hx
      rw [h0 x (mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hx)), map_zero]
  simpa only [coe_unitBallOpens] using h

end Main

end TauCeti
