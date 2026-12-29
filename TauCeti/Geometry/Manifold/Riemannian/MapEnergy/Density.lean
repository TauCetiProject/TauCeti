/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic

/-!
# The energy density of a map between Riemannian manifolds

Let `u : M → N` be a map between Riemannian manifolds `(M, g)` and `(N, h)`. Its **energy density**
at `x` is

`e(u)(x) = ½ |du_x|² = ½ ∑ᵢ h(du_x eᵢ, du_x eᵢ)`,

where `(eᵢ)` is any `g`-orthonormal basis of `T_xM`. Here `|du_x|` is the Hilbert–Schmidt norm of
the differential, so that `e(u) = ½ tr_g (u^* h)`; it is not the operator norm, with which it is
compared by `‖du_x‖² ≤ 2 e(u)(x) ≤ (dim M) ‖du_x‖²`. The integral of `e(u)` is the energy of `u`,
whose critical points are the harmonic maps. Only the source has to be finite-dimensional.

At a point where `u` is not differentiable, `mfderiv` is zero by convention, and so is the density.

## Main definitions

* `TauCeti.Manifold.energyDensity`: the energy density `e(u) = ½ |du|²`.

## Main results

* `TauCeti.Manifold.energyDensity_eq_sum`, `TauCeti.Manifold.energyDensity_eq_metricTrace`: the
  density in an orthonormal basis, and as half the metric trace of the pulled-back metric.
* `TauCeti.Manifold.norm_mfderiv_sq_le_two_mul_energyDensity`,
  `TauCeti.Manifold.two_mul_energyDensity_le`: comparison with the operator norm.
* `TauCeti.Manifold.energyDensity_eq_mapDirichletEnergyDensity`: on a Euclidean source, `e(u)` is
  `TauCeti.mapDirichletEnergyDensity`.
* `TauCeti.Manifold.energyDensity_eq_frobenius_fderiv`: for a map `u` between Euclidean spaces,
  `e(u)` is half the squared Frobenius norm of `fderiv ℝ u`.
* `TauCeti.Manifold.energyDensity_eq_norm_sq_mgradient_div_two`: for a real function `φ`,
  `e(φ) = ½ |grad φ|²`.
* `TauCeti.Manifold.energyDensity_eq_norm_sq_curveVelocity_div_two`: for a curve `γ`,
  `e(γ) = ½ |γ'|²`.
* `TauCeti.Manifold.energyDensity_comp_left_of_norm_mfderiv`,
  `TauCeti.IsLocalRiemannianIsometry.energyDensity_comp_right`,
  `TauCeti.RiemannianIsometry.energyDensity_comp_left`,
  `TauCeti.RiemannianIsometry.energyDensity_comp_right`: invariance under isometries.
* `TauCeti.Manifold.energyDensity_id`: the identity has density `dim M / 2`.
* `ContMDiffAt.continuousAt_energyDensity`, `ContMDiff.continuous_energyDensity`: the energy
  density of a `C¹` map is continuous.

## References

* J. Eells, J. H. Sampson, *Harmonic mappings of Riemannian manifolds*, Amer. J. Math. 86 (1964),
  109–160, Chapter I.
* M. Karpukhin, D. Stern, *Existence of harmonic maps and eigenvalue optimization in higher
  dimensions*, Invent. Math. 236 (2024), §2.
-/

public section

open Bundle Filter Set
open scoped InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

open ContinuousLinearMap UnitarilyInvariantSeminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable (I J) in
/-- The **energy density** `e(u)(x) = ½ |du_x|²` of a map `u : M → N` between Riemannian manifolds:
half the squared Hilbert–Schmidt (Frobenius) norm of its differential. It is zero where `u` is not
differentiable. -/
def energyDensity (u : M → N) (x : M) : ℝ :=
  frobenius ℝ (TangentSpace I x) (TangentSpace J (u x)) (mfderiv I J u x).toLinearMap ^ 2 / 2

variable {u v : M → N} {x : M}

/-- The energy density is half the squared Frobenius norm of the differential. -/
theorem energyDensity_def (u : M → N) (x : M) :
    energyDensity I J u x = frobenius ℝ (TangentSpace I x) (TangentSpace J (u x))
      (mfderiv I J u x).toLinearMap ^ 2 / 2 :=
  (rfl)

/-- The energy density is half the sum of the squared lengths `|du_x eᵢ|²` over any orthonormal
basis `(eᵢ)` of the tangent space. -/
theorem energyDensity_eq_sum {ι : Type*} [Fintype ι] (u : M → N)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    energyDensity I J u x = (∑ i, ‖mfderiv I J u x (b i)‖ ^ 2) / 2 := by
  simp only [energyDensity_def, sq_frobenius_apply b, coe_coe]

/-- The energy density is half the metric trace of the pulled-back metric:
`e(u) = ½ tr_g (u^* h)`, where `(u^* h)_x(v, w) = h(du_x v, du_x w)`. -/
theorem energyDensity_eq_metricTrace (u : M → N) (x : M) :
    energyDensity I J u x = LinearMap.BilinMap.metricTrace
      ((innerₗ (TangentSpace J (u x))).compl₁₂ (mfderiv I J u x).toLinearMap
        (mfderiv I J u x).toLinearMap) / 2 := by
  rw [energyDensity_eq_sum u (stdOrthonormalBasis ℝ (TangentSpace I x)),
    LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp

/-- The energy density is nonnegative. -/
theorem energyDensity_nonneg (u : M → N) (x : M) : 0 ≤ energyDensity I J u x := by
  rw [energyDensity_def]
  positivity

/-- The energy density vanishes exactly where the differential does. -/
@[simp]
theorem energyDensity_eq_zero_iff : energyDensity I J u x = 0 ↔ mfderiv I J u x = 0 := by
  rw [energyDensity_def, div_eq_zero_iff, or_iff_left two_ne_zero, sq_eq_zero_iff,
    frobenius_apply_eq_zero_iff, ← ContinuousLinearMap.toLinearMap_zero,
    ContinuousLinearMap.coe_inj]

/-- The energy density vanishes, by convention, where the map is not differentiable. -/
theorem energyDensity_of_not_mdifferentiableAt (hu : ¬MDifferentiableAt I J u x) :
    energyDensity I J u x = 0 :=
  energyDensity_eq_zero_iff.2 (mfderiv_zero_of_not_mdifferentiableAt hu)

/-- A constant map has zero energy density. -/
@[simp]
theorem energyDensity_const (y : N) : energyDensity I J (fun _ : M ↦ y) = 0 :=
  funext fun _ ↦ energyDensity_eq_zero_iff.2 mfderiv_const

/-- Maps which agree near a point have the same energy density there. -/
theorem _root_.Filter.EventuallyEq.energyDensity_eq (h : u =ᶠ[𝓝 x] v) :
    energyDensity I J u x = energyDensity I J v x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hnorm (w : TangentSpace I x) : ‖mfderiv I J u x w‖ = ‖mfderiv I J v x w‖ := by
    refine apply_eq_of_tangentSpaceCast (fun y (z : TangentSpace J y) ↦ ‖z‖) h.eq_of_nhds ?_
    rw [h.mfderiv_eq]
    exact (tangentSpaceCast_trans h.eq_of_nhds.symm h.eq_of_nhds _).trans (tangentSpaceCast_self _)
  simp only [energyDensity_eq_sum _ b, hnorm]

/-- The squared operator norm of the differential is at most its squared Hilbert–Schmidt norm
`2 e(u)`. -/
theorem norm_mfderiv_sq_le_two_mul_energyDensity (u : M → N) (x : M) :
    ‖mfderiv I J u x‖ ^ 2 ≤ 2 * energyDensity I J u x := by
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ (TangentSpace I x)
  rw [energyDensity_def, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← hilbertSchmidtNorm_eq_frobenius]
  gcongr
  exact (mfderiv I J u x).norm_le_hilbertSchmidtNorm b (hilbertSchmidtEnergy_ne_top _ b)

/-- The squared Hilbert–Schmidt norm `2 e(u)` of the differential is at most `dim M` times its
squared operator norm. -/
theorem two_mul_energyDensity_le (u : M → N) (x : M) :
    2 * energyDensity I J u x ≤ Module.finrank ℝ E * ‖mfderiv I J u x‖ ^ 2 := by
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  rw [energyDensity_def, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← hilbertSchmidtNorm_eq_frobenius,
    ← finrank_tangentSpace (I := I) x]
  exact sq_hilbertSchmidtNorm_le_finrank_mul_sq_norm _

/-- If the differential of `u` at `x` preserves the lengths of tangent vectors, the energy density
of `u` at `x` is half the dimension of the source. -/
theorem energyDensity_eq_finrank_div_two (h : ∀ w, ‖mfderiv I J u x w‖ = ‖w‖) :
    energyDensity I J u x = Module.finrank ℝ E / 2 := by
  rw [energyDensity_eq_sum u (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp [h, finrank_tangentSpace]

/-- The identity map of an `m`-dimensional Riemannian manifold has energy density `m / 2`. -/
@[simp]
theorem energyDensity_id (x : M) : energyDensity I I (id : M → M) x = Module.finrank ℝ E / 2 :=
  energyDensity_eq_finrank_div_two fun w ↦ by simp

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a Euclidean source, the energy density is `TauCeti.mapDirichletEnergyDensity`. -/
theorem energyDensity_eq_mapDirichletEnergyDensity (u : F → N) (x : F) :
    energyDensity 𝓘(ℝ, F) J u x = mapDirichletEnergyDensity J u x := by
  rw [mapDirichletEnergyDensity_eq_sum (stdOrthonormalBasis ℝ F),
    energyDensity_eq_sum u ((stdOrthonormalBasis ℝ F).map (fromTangentSpaceₗᵢ x).symm)]
  simp only [OrthonormalBasis.map_apply, fromTangentSpaceₗᵢ_symm_apply]
  -- `NormedSpace.fromTangentSpace` is by definition the identity of the model space.
  rfl

/-- The energy density of a map between Euclidean spaces is half the squared Frobenius norm of its
derivative. Both sides vanish where the map is not differentiable. -/
theorem energyDensity_eq_frobenius_fderiv {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (u : F → F') (x : F) :
    energyDensity 𝓘(ℝ, F) 𝓘(ℝ, F') u x = frobenius ℝ F F' (fderiv ℝ u x).toLinearMap ^ 2 / 2 := by
  let b := stdOrthonormalBasis ℝ F
  rw [energyDensity_eq_sum _ (b.map (fromTangentSpaceₗᵢ x).symm), sq_frobenius_apply b]
  simp only [OrthonormalBasis.map_apply, fromTangentSpaceₗᵢ_symm_apply, mfderiv_eq_fderiv,
    norm_tangentSpace_vectorSpace]
  -- `NormedSpace.fromTangentSpace` is by definition the identity of the model space.
  rfl

/-- The energy density of a linear map between Euclidean spaces is half its squared Frobenius
norm. -/
theorem _root_.ContinuousLinearMap.energyDensity_eq {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] (A : F →L[ℝ] F') (x : F) :
    energyDensity 𝓘(ℝ, F) 𝓘(ℝ, F') A x = frobenius ℝ F F' A.toLinearMap ^ 2 / 2 := by
  rw [energyDensity_eq_frobenius_fderiv, A.fderiv]

/-- The energy density of a curve is half its squared speed. -/
theorem energyDensity_eq_norm_sq_curveVelocity_div_two (γ : ℝ → N) (t : ℝ) :
    energyDensity 𝓘(ℝ, ℝ) J γ t = ‖curveVelocity J γ t‖ ^ 2 / 2 := by
  rw [energyDensity_eq_sum γ
    ((OrthonormalBasis.singleton (Fin 1) ℝ).map (fromTangentSpaceₗᵢ t).symm)]
  simp only [Finset.univ_unique, Finset.sum_singleton, OrthonormalBasis.map_apply,
    OrthonormalBasis.singleton_apply, fromTangentSpaceₗᵢ_symm_apply, curveVelocity_apply]
  -- `NormedSpace.fromTangentSpace` is by definition the identity of the model space.
  rfl

end Euclidean

/-- The energy density of a real function is half the squared length of its gradient. -/
theorem energyDensity_eq_norm_sq_mgradient_div_two [IsManifold I 1 M] (φ : M → ℝ) (x : M) :
    energyDensity I 𝓘(ℝ) φ x = ‖mgradient I φ x‖ ^ 2 / 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [energyDensity_eq_sum φ b, ← b.sum_sq_norm_inner_right (mgradient I φ x)]
  simp only [inner_mgradient_right, norm_tangentSpace_vectorSpace,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]

section Comp

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]

/-- Composing on the left with a map whose differential at `u x` preserves the lengths of tangent
vectors, such as an isometric immersion, does not change the energy density at `x`. -/
theorem energyDensity_comp_left_of_norm_mfderiv {φ : N → P}
    (hφ : MDifferentiableAt J K φ (u x)) (hu : MDifferentiableAt I J u x)
    (h : ∀ w, ‖mfderiv J K φ (u x) w‖ = ‖w‖) :
    energyDensity I K (φ ∘ u) x = energyDensity I J u x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [energyDensity_eq_sum _ b, energyDensity_eq_sum _ b]
  simp only [mfderiv_comp_apply x hφ hu, h]

end Comp

end TauCeti.Manifold

namespace TauCeti

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]

/-- Composing on the right with a local Riemannian isometry `ψ` pulls the energy density back:
`e(u ∘ ψ) = e(u) ∘ ψ` where `u` is differentiable. -/
theorem IsLocalRiemannianIsometry.energyDensity_comp_right [FiniteDimensional ℝ E'] {ψ : M → N}
    (hψ : IsLocalRiemannianIsometry I J ψ) {u : N → P} {x : M}
    (hu : MDifferentiableAt J K u (ψ x)) :
    energyDensity I K (u ∘ ψ) x = energyDensity J K u (ψ x) := by
  obtain ⟨e, he⟩ := hψ.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [energyDensity_eq_sum _ b, energyDensity_eq_sum _ (b.map e)]
  simp only [mfderiv_comp_apply x hu (hψ.mdifferentiableAt x), OrthonormalBasis.map_apply, he]

/-- Composing on the left with a Riemannian isometry does not change the energy density. -/
@[simp]
theorem RiemannianIsometry.energyDensity_comp_left (φ : RiemannianIsometry J K N P) (u : M → N)
    (x : M) : energyDensity I K (φ ∘ u) x = energyDensity I J u x := by
  by_cases hu : MDifferentiableAt I J u x
  · exact energyDensity_comp_left_of_norm_mfderiv (φ.mdifferentiable _) hu (φ.norm_mfderiv _)
  · rw [energyDensity_of_not_mdifferentiableAt hu, energyDensity_of_not_mdifferentiableAt]
    intro h
    refine hu ?_
    simpa [← Function.comp_assoc] using (φ.symm.mdifferentiable _).comp x h

/-- Composing on the right with a Riemannian isometry pulls the energy density back:
`e(u ∘ ψ) = e(u) ∘ ψ`. -/
@[simp]
theorem RiemannianIsometry.energyDensity_comp_right [FiniteDimensional ℝ E']
    (ψ : RiemannianIsometry I J M N) (u : N → P) (x : M) :
    energyDensity I K (u ∘ ψ) x = energyDensity J K u (ψ x) := by
  by_cases hu : MDifferentiableAt J K u (ψ x)
  · exact ψ.isLocalRiemannianIsometry.energyDensity_comp_right hu
  · rw [energyDensity_of_not_mdifferentiableAt hu, energyDensity_of_not_mdifferentiableAt]
    intro h
    refine hu ?_
    rw [← ψ.symm_apply_apply x] at h
    simpa [Function.comp_assoc] using h.comp (ψ x) (ψ.symm.mdifferentiable _)

end TauCeti

section Continuity

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace J y)]
  {u : M → N}

/-- For continuous Riemannian metrics, the energy density of `u` is continuous at each point where
`u` is `C¹`. -/
theorem ContMDiffAt.continuousAt_energyDensity {x₀ : M} (hu : ContMDiffAt I J 1 u x₀) :
    ContinuousAt (energyDensity I J u) x₀ := by
  -- Near `x₀`, compute the density in a continuous orthonormal frame of `TM`.
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  let c := Module.finBasisOfFinrankEq ℝ E (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  have hx₀ : e.baseSet ∈ 𝓝 x₀ :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have hframe (i) : ContinuousAt (fun x ↦ ‖mfderiv I J u x (e.orthonormalFrameAt c b x (b i))‖)
      x₀ := by
    have h := ((e.continuousOn_totalSpaceMk_orthonormalFrameAt c b (b i)).continuousAt hx₀)
    have h' := ContinuousAt.comp (g := tangentMap I J u) (hu.continuousAt_tangentMap le_rfl) h
    exact (TauCeti.continuous_norm_bundle E' (fun y : N ↦ TangentSpace J y)).continuousAt.comp h'
  have hsum : ContinuousAt
      (fun x ↦ (∑ i, ‖mfderiv I J u x (e.orthonormalFrameAt c b x (b i))‖ ^ 2) / 2) x₀ :=
    (tendsto_finsetSum Finset.univ fun i _ ↦ (hframe i).pow 2).div_const 2
  refine hsum.congr (.of_forall fun x ↦ ?_)
  rw [energyDensity_eq_sum u (b.map (e.orthonormalFrameAt c b x))]
  simp only [OrthonormalBasis.map_apply]

/-- For continuous Riemannian metrics, the energy density of a `C¹` map is continuous. -/
theorem ContMDiff.continuous_energyDensity (hu : ContMDiff I J 1 u) :
    Continuous (energyDensity I J u) :=
  continuous_iff_continuousAt.2 fun x ↦ (hu x).continuousAt_energyDensity

end Continuity

end
