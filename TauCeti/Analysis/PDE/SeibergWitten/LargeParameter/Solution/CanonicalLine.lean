/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ZeroLocalization
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Summand
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.System
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Symplectic.Transport
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic

/-!
# The canonical line of a solution on a closed symplectic four-manifold

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
`j` and the metric they define, and let `χ` be the normalized spinor of a solution of the
Seiberg–Witten equations perturbed by `r ω`, with bounded forcing, in the form of
`TauCeti.SeibergWitten.IsLargeParameterSolution`. Let `L` be the canonical line, a real bundle of
rank two with an isometric inclusion `i` into the Clifford module bundle `V` and the adjoint
projection `q : V → L`, so that `P = i q` is the projection of the positive spinors to the canonical
line. In Taubes's notation `χ = α + β` with `α = q χ` a section of `L`. If the `Spinᶜ` structure is
the canonical one twisted by a Hermitian line, then `L` is that Hermitian line.

The results about the zeros of `α` are stated for a section of a Hermitian line that satisfies a
list of estimates. This file derives these estimates for `α`, for `r ≥ r₀` and with constants that
depend on the background and on the bound for the forcing, but not on `r` or on the solution. It
then localizes the zeros of `α`: for every `ε > 0` there is a threshold `δ > 0` such that every
point `z` with `|α(z)| ≤ δ` has a zero of `α` at distance less than `ε / √r`. In particular a
solution for which `α` has no zero satisfies `|α| > δ` everywhere.

## The argument

1. The connection `∇' = ∇ + θ ⊗ J` of the solution induces the connection `q ∇' i` on `L`, which is
   metric, so `L` is a Hermitian line. The curvature form of `q ∇' i` is `f₀ + dθ`, where `f₀` is
   the curvature form of `q ∇ i`. As `f₀` is a fixed closed form, the coarse estimates for `-dθ`
   hold for `-f₀ - dθ` as well, with a larger constant.
2. In the Dirac equation `∑ₖ c(eₖ) (i ∇ₖα + (∇ₖP) P χ + ∇ₖβ) = 0` the first term sees only `∂bar α`,
   so `|∂bar α| ≤ 2 (|∇β| + O(1))`, and Taubes's gradient bound gives `|∇β| = O(1)`.
3. The projection of the vector equation to the canonical line, paired with `P χ`, is the
   Weitzenböck inequality for `|α|²`.

## Main results

* `TauCeti.SeibergWitten.isHermitianLine_canonicalLine`: the canonical line, with every metric
  connection, is a Hermitian line.
* `TauCeti.SeibergWitten.exists_forall_isCoarselyBounded_canonicalLine`: Taubes's coarse estimates
  for the curvature of the canonical line, and the bound on the total defect energy.
* `TauCeti.SeibergWitten.exists_forall_canonicalLine_estimates`: the bounds on `β`, `∇α`, `∇β` and
  `∂bar α`, and the Weitzenböck inequality for `|α|²`.
* `TauCeti.SeibergWitten.`
  `exists_forall_exists_apply_eq_zero_dist_lt_of_isLargeParameterSolution`: the localization.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative Set
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The canonical line in a fibre -/

section Fibre

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {J : X →L[ℝ] X} {i : Y →L[ℝ] X} {q : X →L[ℝ] Y} {κ : X ≃ₗᵢ[ℝ] W} {Ω : ⋀[ℝ]^2 U}

omit [FiniteDimensional ℂ W] [Fact (finrank ℝ U = 4)] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] in
/-- The inclusion of a direct summand by a map with adjoint left inverse is an isometry. -/
private theorem norm_apply_eq_of_adjoint (hqi : ∀ a, q (i a) = a)
    (hadj : ∀ a b, ⟪i a, b⟫_ℝ = ⟪a, q b⟫_ℝ) (a : Y) : ‖i a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, hadj, hqi]

omit [FiniteDimensional ℂ W] [Fact (finrank ℝ U = 4)] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] in
/-- The projection `i q` to a direct summand is self-adjoint. -/
private theorem inner_apply_apply_eq_of_adjoint (hadj : ∀ a b, ⟪i a, b⟫_ℝ = ⟪a, q b⟫_ℝ) (a b : X) :
    ⟪i (q a), b⟫_ℝ = ⟪a, i (q b)⟫_ℝ :=
  (hadj _ _).trans ((real_inner_comm _ _).trans ((hadj _ _).symm.trans (real_inner_comm _ _)))

variable (hκJ : ∀ s, κ (J s) = Complex.I • κ s) (hqi : ∀ a, q (i a) = a)
  (hadj : ∀ a b, ⟪i a, b⟫_ℝ = ⟪a, q b⟫_ℝ) (hiκ : ∀ a, κ (i a) ∈ positiveHalfSpinors o ρ)
  (hPκ : ∀ (s : X) (ψ : positiveHalfSpinors o ρ), κ s = ψ →
    κ (i (q s)) = cliffordProjection o ρ Ω ψ)

include hqi hPκ in
/-- The image of the line consists of eigenvectors of the Clifford projection. -/
private theorem cliffordProjection_apply_eq_self (a : Y) :
    cliffordProjection o ρ Ω ⟨κ (i a), hiκ a⟩ = ⟨κ (i a), hiκ a⟩ :=
  Subtype.ext (by rw [← hPκ (i a) ⟨κ (i a), hiκ a⟩ rfl, hqi])

include hκJ hqi hiκ hPκ in
/-- The image of the line is a complex subspace of the spinors. -/
private theorem apply_apply_apply_eq (a : Y) : i (q (J (i a))) = J (i a) := by
  apply κ.injective
  rw [hPκ (J (i a)) (Complex.I • ⟨κ (i a), hiκ a⟩) (hκJ _), map_smul,
    cliffordProjection_apply_eq_self o hqi hiκ hPκ, hκJ]
  rfl

include hκJ hqi hadj hiκ hPκ in
/-- The projection to the canonical line is complex linear. -/
private theorem comp_comp_eq : (i.comp q).comp J = J.comp (i.comp q) := by
  have hadj' := inner_apply_apply_eq_of_adjoint hadj
  have hJ := inner_apply_eq_neg_inner_apply_of_isometry κ.toLinearIsometry hκJ
  refine ContinuousLinearMap.ext fun s ↦ ext_inner_right ℝ fun t ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [hadj', hJ, ← apply_apply_apply_eq o hκJ hqi hiκ hPκ (q t), ← hadj' s, ← hJ,
    ← hadj' (J (i (q s))) t, apply_apply_apply_eq o hκJ hqi hiκ hPκ (q s)]

include hκJ hadj in
omit [FiniteDimensional ℂ W] in
/-- Multiplication by `i` on the canonical line is skew-adjoint. -/
private theorem inner_apply_apply_apply (a b : Y) :
    ⟪q (J (i a)), b⟫_ℝ = -⟪a, q (J (i b))⟫_ℝ := by
  rw [← hadj a, ← inner_apply_eq_neg_inner_apply_of_isometry κ.toLinearIsometry hκJ,
    real_inner_comm, ← hadj, real_inner_comm]

include hκJ hqi hiκ hPκ in
/-- Multiplication by `i` on the canonical line squares to `-1`. -/
private theorem apply_apply_apply_apply (a : Y) : q (J (i (q (J (i a))))) = -a := by
  rw [apply_apply_apply_eq o hκJ hqi hiκ hPκ,
    apply_apply_eq_neg_of_isometry κ.toLinearIsometry hκJ, map_neg, hqi]

include hqi hiκ hPκ in
/-- **The canonical line has real rank two.** -/
private theorem finrank_line_eq_two (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hΩ : o.hodgeStar (Fact.out : finrank ℝ U = 4).symm Ω = Ω) (hΩ₂ : ‖Ω‖ ^ 2 = 2) :
    finrank ℝ Y = 2 := by
  obtain ⟨ψ, hψ₀, hψ, hspan⟩ := exists_ne_zero_cliffordProjection_apply_eq_self_forall_eq_smul o ρ
    hQ _ hΩ hΩ₂ h₂
  -- The line is the preimage of the eigenline of the Clifford projection.
  let f : ℂ →ₗ[ℝ] Y := q.toLinearMap ∘ₗ κ.symm.toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.toSpanSingleton ℂ W (ψ : W)).restrictScalars ℝ
  have hf (z : ℂ) : κ (i (f z)) = z • (ψ : W) :=
    (hPκ _ (z • ψ) (κ.apply_symm_apply _)).trans (by rw [map_smul, hψ]; rfl)
  have hinj : Function.Injective f := fun z w h ↦
    smul_left_injective ℂ (fun h ↦ hψ₀ (Subtype.ext h) : (ψ : W) ≠ 0) (by
      simpa only [hf] using congrArg (fun a ↦ κ (i a)) h)
  have hsurj : Function.Surjective f := fun a ↦ by
    obtain ⟨z, hz⟩ := hspan _ (cliffordProjection_apply_eq_self o hqi hiκ hPκ a)
    have h : i (f z) = i a := κ.injective ((hf z).trans (congrArg Subtype.val hz).symm)
    exact ⟨z, by rw [← hqi (f z), h, hqi]⟩
  rw [← (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Complex.finrank_real_complex]

include hκJ hqi hadj hiκ hPκ in
/-- **The Dirac equation bounds `∂bar α` on the canonical line.** Let `τ` be an isometry of the
tangent space `T` with `U` which reads the Clifford multiplication `c`, and let `Ω` represent the
Kähler form of the orthogonal complex structure `j` of `T`. If `A : T → Y` satisfies
`∑ₖ c(bₖ) (A bₖ + wₖ) = 0` in an orthonormal basis `b`, then the antilinear part `D` of `A`
satisfies `‖D‖ ≤ √(∑ₖ ‖wₖ‖²)`. -/
private theorem norm_le_sqrt_sum_norm_sq_of_sum_eq_zero (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (hY : finrank ℝ Y = 2)
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] (τ : T ≃ₗᵢ[ℝ] U)
    {c : T →L[ℝ] X →L[ℝ] X} (hκc : ∀ v s, κ (c v s) = ρ (ι Q (τ v)) (κ s))
    (j : AlmostComplexStructure T) (hj : ∀ v w, ⟪j v, j w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hΩj : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = ⟪j u, w⟫_ℝ)
    {k : Type*} [Fintype k] (b : OrthonormalBasis k ℝ T) {A D : T →L[ℝ] Y}
    (hD : ∀ v, D v = (2⁻¹ : ℝ) • (A v + q (J (i (A (j v)))))) {w : k → X}
    (hdirac : ∑ l, c (b l) (i (A (b l)) + w l) = 0) : ‖D‖ ≤ √(∑ l, ‖w l‖ ^ 2) := by
  have : Nontrivial Y := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_norm_eq Y zero_le_one
  set JY : Y →L[ℝ] Y := q.comp (J.comp i)
  have hs (a b : Y) : ⟪JY a, b⟫_ℝ = -⟪a, JY b⟫_ℝ := inner_apply_apply_apply hκJ hadj a b
  have hsq (a : Y) : JY (JY a) = -a := apply_apply_apply_apply o hκJ hqi hiκ hPκ a
  -- The coordinate of the line in the frame `u`, `i u` identifies it with the eigenline.
  have hκi (a : Y) : κ (i a) = frameCoord JY u a • κ (i u) := by
    have h := (orthonormal_self_apply_of_skew_of_sq_neg_id hs hsq hu).eq_inner_smul_add_inner_smul
      hY a
    have hJu : κ (i (JY u)) = Complex.I • κ (i u) := by
      rw [← hκJ]
      exact congrArg κ (apply_apply_apply_eq o hκJ hqi hiκ hPκ u)
    conv_lhs => rw [h, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hJu]
    rw [frameCoord_def, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  set J₀ := j.transport τ.toLinearEquiv
  have hJ₀τ (v : T) : J₀ (τ v) = τ (j v) := by simp [J₀]
  have hJ₀ (v w : U) : ⟪J₀ v, J₀ w⟫_ℝ = ⟪v, w⟫_ℝ := by
    obtain ⟨v, rfl⟩ := τ.surjective v
    obtain ⟨w, rfl⟩ := τ.surjective w
    rw [hJ₀τ, hJ₀τ, τ.inner_map_map, τ.inner_map_map, hj]
  have hΩ : Ω = J₀.kahlerForm := exteriorPower.ext_inner_ιMulti_two fun v w ↦ by
    obtain ⟨v, rfl⟩ := τ.surjective v
    obtain ⟨w, rfl⟩ := τ.surjective w
    rw [hΩj, AlmostComplexStructure.inner_kahlerForm_ιMulti hJ₀, hJ₀τ, τ.inner_map_map]
  let e : U →L[ℝ] T := τ.symm.toContinuousLinearEquiv
  have he (v : T) : e (τ v) = v := τ.symm_apply_apply v
  have h := norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero hQ hJ₀ (b.map τ) hρ
    (ψ := ⟨κ (i u), hiκ u⟩) (D := (frameCoordCLM JY u).comp (D.comp e)) (w := fun l ↦ κ (w l))
    (hΩ ▸ cliffordProjection_apply_eq_self o hqi hiκ hPκ u) ((frameCoordCLM JY u).comp (A.comp e))
    (fun v ↦ by
      obtain ⟨v, rfl⟩ := τ.surjective v
      have hJY (a : Y) : q (J (i a)) = JY a := rfl
      simp only [ContinuousLinearMap.comp_apply, hJ₀τ, he, frameCoordCLM_apply, hD, hJY,
        frameCoord_smul_right, frameCoord_add_right, frameCoord_apply_right hs hsq]
      push_cast
      ring)
    (by
      have h := congrArg κ hdirac
      simp only [map_sum, map_zero, hκc, map_add κ, hκi (A _)] at h
      simpa only [OrthonormalBasis.map_apply, ContinuousLinearMap.comp_apply, he,
        frameCoordCLM_apply] using h)
  have hn : ‖(⟨κ (i u), hiκ u⟩ : positiveHalfSpinors o ρ)‖ = 1 := by
    exact (Submodule.norm_coe _).symm.trans
      ((κ.norm_map _).trans ((norm_apply_eq_of_adjoint hqi hadj u).trans hu))
  simp only [hn, mul_one, κ.norm_map] at h
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hv := ((frameCoordCLM JY u).comp (D.comp e)).le_of_opNorm_le h (τ v)
  simpa only [ContinuousLinearMap.comp_apply, he, frameCoordCLM_apply,
    norm_frameCoord hs hsq hY, hu, one_mul, τ.norm_map] using hv

end Fibre

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {FL : Type*} [NormedAddCommGroup FL] [NormedSpace ℝ FL] [FiniteDimensional ℝ FL]
  {L : M → Type*} [TopologicalSpace (TotalSpace FL L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle FL L] [VectorBundle ℝ FL L] [ContMDiffVectorBundle ∞ FL L I]
  [IsContMDiffRiemannianBundle I ∞ FL L]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}

/-! ### The Weitzenböck inequality for the canonical component -/

/-- **The Weitzenböck inequality for `|P χ|²`.** Let the vector equation
`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) (χ - P χ) = O(S |χ|)` hold for a metric connection `∇` and a
field `P` of orthogonal projections with `|∇P| ≤ p` and `|∇*∇P| ≤ p`. Then `φ = P χ` and
`β = χ - P χ` satisfy `-Δ|φ|² / 2 + |∇ᴾφ|² + (r / 4) (|φ|² + |β|² - 1) |φ|² ≥ -C |φ| (|∇ᴾβ| + |φ| +
|β|)`, with `C = 2 n p + 2 n p² + p + S` and `n = dim M`. -/
private theorem neg_mul_le_neg_laplaceBeltrami_norm_sq_div_two_add
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    {P : Π x : M, V x →L[ℝ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
    (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
    {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) {r p S : ℝ} (hS : 0 ≤ S)
    (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ p)
    (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ p)
    (hW : ∀ x, ‖cov.roughLaplacian (leviCivitaConnection I M) χ x +
      (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ S * ‖χ x‖) (x : M) :
    -((2 * finrank ℝ E * p + 2 * finrank ℝ E * p ^ 2 + p + S) * ‖P x (χ x)‖ *
        (√((cov.projected P).innerCovariantDerivative (fun y ↦ χ y - P y (χ y))
          (fun y ↦ χ y - P y (χ y)) x) + ‖P x (χ x)‖ + ‖χ x - P x (χ x)‖)) ≤
      -laplaceBeltrami I (fun y ↦ ‖P y (χ y)‖ ^ 2) x / 2 +
        (cov.projected P).innerCovariantDerivative (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) x +
        r / 4 * (‖P x (χ x)‖ ^ 2 + ‖χ x - P x (χ x)‖ ^ 2 - 1) * ‖P x (χ x)‖ ^ 2 := by
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have := ContMDiffCovariantDerivative.projected cov hP
  have hcov' := hcov.projected (fun x ↦ hP.mdifferentiable (by simp) x) hPadj hPP
  set φ : Π y : M, V y := fun y ↦ P y (χ y)
  set β : Π y : M, V y := fun y ↦ χ y - P y (χ y)
  have hφ : CMDiff ∞ (T% φ) := hP.clm_bundle_apply hχ
  have hβ : CMDiff ∞ (T% β) := hχ.sub_section hφ
  have hsum : φ + β = χ := by
    funext y
    exact add_sub_cancel _ _
  have hsum' (y : M) : φ y + β y = χ y := congrFun hsum y
  -- The remainder of the vector equation, and that of its canonical component.
  set R : Π y : M, V y := fun y ↦ -(cov.roughLaplacian (leviCivitaConnection I M) χ y +
    (r / 4 * (‖χ y‖ ^ 2 - 1)) • χ y + (r / 2) • β y)
  have hrem := norm_roughLaplacian_projected_sub_smul_le_canonical (ρ := R) (r := r)
    (leviCivitaConnection I M) hP hPP hφ hβ (fun y ↦ hPP y _) (fun y ↦ by simp [β, hPP]) x
    (hPadj x) (by rw [hsum, hsum' x]; exact add_neg_cancel _) (hP₁ x) (hP₂ x) hS
    (by rw [norm_neg, hsum' x]; exact hW x)
  have h := neg_laplaceBeltrami_norm_sq_div_two_add_eq_inner_of_roughLaplacian_eq (β := β) (r := r)
    (𝔞 := fun y ↦ (cov.projected P).roughLaplacian (leviCivitaConnection I M) φ y -
      (r / 4 * (1 - ‖φ y‖ ^ 2 - ‖β y‖ ^ 2)) • φ y) hcov' hφ (fun y ↦ by abel) x
  rw [neg_div, h]
  refine neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans ?_)
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hrem (norm_nonneg _)
    _ = _ := by ring

/-! ### The connection on the canonical line -/

section Line

variable {i : Π x : M, L x →L[ℝ] V x} {q : Π x : M, V x →L[ℝ] L x}
  (hi : ContMDiff I (I.prod 𝓘(ℝ, FL →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (FL →L[ℝ] F) (E := fun y ↦ L y →L[ℝ] V y) x (i x)))
  (hq : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] FL)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] FL) (E := fun y ↦ V y →L[ℝ] L y) x (q x)))
  (hqi : ∀ x a, q x (i x a) = a) (hadj : ∀ x a b, ⟪i x a, b⟫_ℝ = ⟪a, q x b⟫_ℝ)

include hq in
omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [FiniteDimensional ℝ FL] [ContMDiffVectorBundle ∞ FL L I]
  [IsContMDiffRiemannianBundle I ∞ FL L] in
/-- On the canonical component `P χ = i (q χ)`, the projected connection is the image under `i` of
the connection induced on the line. -/
private theorem projected_apply_eq {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) (x : M)
    (v : TangentSpace I x) :
    cov.projected (fun y ↦ (i y).comp (q y)) (fun y ↦ i y (q y (χ y))) x v =
      i x (cov.summand i q (hi.mdifferentiable (by simp)) hqi (fun y ↦ q y (χ y)) x v) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  rw [cov.projected_apply_of_apply_eq_self (fun y ↦ by simp [hqi])
    ((hi.clm_bundle_comp hq).mdifferentiable (by simp) x)
    ((hi.clm_bundle_apply (hq.clm_bundle_apply hχ)).mdifferentiable (by simp) x), summand_apply]
  rfl

include hq hadj in
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [FiniteDimensional ℝ FL] [ContMDiffVectorBundle ∞ FL L I]
  [IsContMDiffRiemannianBundle I ∞ FL L] in
/-- The derivatives of `P χ = i (q χ)` and of the section `q χ` of the line have the same
Hilbert–Schmidt norm. -/
private theorem innerCovariantDerivative_projected_eq {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ))
    (x : M) :
    (cov.projected fun y ↦ (i y).comp (q y)).innerCovariantDerivative (fun y ↦ i y (q y (χ y)))
        (fun y ↦ i y (q y (χ y))) x =
      (cov.summand i q (hi.mdifferentiable (by simp)) hqi).innerCovariantDerivative
        (fun y ↦ q y (χ y)) (fun y ↦ q y (χ y)) x := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [innerCovariantDerivative_eq_sum _ _ _ x b, innerCovariantDerivative_eq_sum _ _ _ x b]
  simp only [projected_apply_eq hi hq hqi hχ, hadj, hqi]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The part of `∇χ` other than `∇ᴾ(P χ)` is bounded by `|∇ᴾ(χ - P χ)| + 4 p |χ|`, if
`|∇P| ≤ p`. -/
private theorem norm_hom_apply_add_apply_le {P : Π x : M, V x →L[ℝ] V x} {x : M}
    (hPP : ∀ s, P x (P x s) = P x s) (hPadj : ∀ u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) {p : ℝ}
    (hp : ‖cov.hom cov P x‖ ≤ p) (χ : Π y : M, V y) {k : Type*} [Fintype k]
    (b : OrthonormalBasis k ℝ (TangentSpace I x)) (l : k) :
    ‖cov.hom cov P x (b l) (P x (χ x)) + cov (fun y ↦ χ y - P y (χ y)) x (b l)‖ ≤
      √((cov.projected P).innerCovariantDerivative (fun y ↦ χ y - P y (χ y))
        (fun y ↦ χ y - P y (χ y)) x) + 4 * p * ‖χ x‖ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have hp₀ : 0 ≤ p := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  have hproj := ContinuousLinearMap.isSymmetricProjection_of_apply hPP hPadj
  have h₁ : ‖cov.hom cov P x (b l) (P x (χ x))‖ ≤ p * ‖χ x‖ :=
    ((cov.hom cov P x).norm_apply_orthonormalBasis_apply_le b l _).trans
      (mul_le_mul hp (hproj.norm_apply_le _) (norm_nonneg _) hp₀)
  have h₂ := cov.norm_apply_le_sqrt_innerCovariantDerivative_projected_add hPP hPadj
    (fun y ↦ χ y - P y (χ y)) (b l)
  rw [b.norm_eq_one, mul_one] at h₂
  have h₃ : 3 * ‖cov.hom cov P x‖ * ‖χ x - P x (χ x)‖ ≤ 3 * p * ‖χ x‖ := by
    gcongr
    exact hproj.norm_sub_apply_le _
  refine (norm_add_le _ _).trans ((add_le_add h₁ (h₂.trans (add_le_add le_rfl h₃))).trans ?_)
  exact le_of_eq (by ring)

include hq hadj in
omit [IsContMDiffRiemannianBundle I ∞ F V] [FiniteDimensional ℝ FL] [ContMDiffVectorBundle ∞ FL L I]
  [IsContMDiffRiemannianBundle I ∞ FL L] in
/-- **The Dirac equation bounds `∂bar α`.** For a solution `χ` of the Dirac equation with canonical
component `P χ = i α`, `|∂bar α| ≤ 2 (|∇ᴾ(χ - P χ)| + 4 p |χ|)`, if `|∇P| ≤ p`. -/
private theorem norm_covariantDBar_le_of_diracOperator_eq_zero
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {x : M}
    {τ : TangentSpace I x ≃ₗᵢ[ℝ] U} {κ : V x ≃ₗᵢ[ℝ] W}
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)
    (hj : ∀ x (v w : TangentSpace I x), ⟪j x v, j x w⟫_ℝ = ⟪v, w⟫_ℝ) {Ω : ⋀[ℝ]^2 U}
    (hΩω : ∀ u w, ⟪Ω, exteriorPower.ιMulti ℝ 2 ![τ u, τ w]⟫_ℝ = (j.kahlerTwoForm hj).val x ![u, w])
    (hiκ : ∀ a, κ (i x a) ∈ positiveHalfSpinors o ρ)
    (hPκ : ∀ (s : V x) (ψ : positiveHalfSpinors o ρ), κ s = ψ →
      κ (i x (q x s)) = cliffordProjection o ρ Ω ψ) (hL : finrank ℝ (L x) = 2)
    {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) (hD : cov.diracOperator c χ x = 0) {p : ℝ}
    (hp : ‖cov.hom cov (fun y ↦ (i y).comp (q y)) x‖ ≤ p) :
    ‖(cov.summand i q (hi.mdifferentiable (by simp)) hqi).covariantDBar
        (fun y ↦ (q y).comp ((J y).comp (i y))) j (fun y ↦ q y (χ y)) x‖ ≤
      2 * (√((cov.projected fun y ↦ (i y).comp (q y)).innerCovariantDerivative
        (fun y ↦ χ y - i y (q y (χ y))) (fun y ↦ χ y - i y (q y (χ y))) x) + 4 * p * ‖χ x‖) := by
  set P : Π y : M, V y →L[ℝ] V y := fun y ↦ (i y).comp (q y)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have hp₀ : 0 ≤ p := (ContinuousLinearMap.opNorm_nonneg _).trans hp
  set φ : Π y : M, V y := fun y ↦ i y (q y (χ y))
  set β : Π y : M, V y := fun y ↦ χ y - i y (q y (χ y))
  have hφ : CMDiff ∞ (T% φ) := hi.clm_bundle_apply (hq.clm_bundle_apply hχ)
  have hβ : CMDiff ∞ (T% β) := hχ.sub_section hφ
  have hPP (y : M) (s : V y) : P y (P y s) = P y s := congrArg (i y) (hqi y _)
  have hPadj (u w : V x) : ⟪P x u, w⟫_ℝ = ⟪u, P x w⟫_ℝ :=
    inner_apply_apply_eq_of_adjoint (hadj x) u w
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set G := √((cov.projected P).innerCovariantDerivative β β x)
  -- `∇χ = i ∇α + ((∇P) φ + ∇β)`.
  set w : Fin (finrank ℝ (TangentSpace I x)) → V x := fun l ↦
    cov.hom cov P x (b l) (φ x) + cov β x (b l)
  have hw (l) : ‖w l‖ ≤ G + 4 * p * ‖χ x‖ := norm_hom_apply_add_apply_le (hPP x) hPadj hp χ b l
  have hdirac : ∑ l, c x (b l) (i x (cov.summand i q (hi.mdifferentiable (by simp)) hqi
      (fun y ↦ q y (χ y)) x (b l)) + w l) = 0 := by
    rw [cov.diracOperator_eq_sum c χ x b] at hD
    rw [← hD]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
    have hadd : cov χ x (b l) = cov φ x (b l) + cov β x (b l) := by
      have hsum : χ = φ + β := funext fun y ↦ (add_sub_cancel _ _).symm
      conv_lhs => rw [hsum, cov.isCovariantDerivativeOnUniv.add (hφ.mdifferentiable (by simp) x)
        (hβ.mdifferentiable (by simp) x)]
      rfl
    rw [hadd, ← cov.projected_apply_add_hom_apply_of_apply_eq_self (P := P) (σ := φ) (hPP x _),
      projected_apply_eq hi hq hqi hχ, add_assoc]
  refine (norm_le_sqrt_sum_norm_sq_of_sum_eq_zero o hκJ (hqi x) (hadj x) hiκ hPκ hQ hρ hL τ hκc
    (j.almostComplexStructureAt x)
    (SmoothAlmostComplexStructure.inner_almostComplexStructureAt_almostComplexStructureAt hj x)
    (fun u w ↦ by rw [hΩω, j.kahlerTwoForm_apply_two, j.almostComplexStructureAt_apply]) b
    (fun v ↦ by simp) hdirac).trans ?_
  have hdim : finrank ℝ (TangentSpace I x) = 4 := τ.toLinearEquiv.finrank_eq.trans Fact.out
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ l, ‖w l‖ ^ 2 ≤ ∑ _l : Fin (finrank ℝ (TangentSpace I x)), (G + 4 * p * ‖χ x‖) ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw l) 2
    _ = (2 * (G + 4 * p * ‖χ x‖)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
        push_cast
        ring

end Line

/-! ### Localization of the zeros of a solution -/

/-- Taubes's gradient bound `a + r g ≤ C r w₊ + C`, for `a ≥ 0` and `w₊ ≤ 1`, gives
`√g ≤ √(2 C)`. -/
private theorem sqrt_le_sqrt_of_add_mul_le {a g s r C : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (h : a + r * g ≤ C * r * max (1 - s ^ 2) 0 + C) : √g ≤ √(2 * C) := by
  have hr0 : 0 < r := by linarith
  have hw : max (1 - s ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg s]) zero_le_one
  have h₁ : C * r * max (1 - s ^ 2) 0 ≤ C * r * 1 := by gcongr
  exact Real.sqrt_le_sqrt (le_of_mul_le_mul_left (by nlinarith) hr0)

omit [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Taubes's gradient bound gives `|∇α| ≤ (2 K + 1) √r`. -/
private theorem norm_le_mul_sqrt_of_innerCovariantDerivative_add_le
    (cov : _root_.CovariantDerivative I F V) (α : Π x : M, V x) {x : M} {K r t : ℝ} (hK : 0 ≤ K)
    (hr : 1 ≤ r)
    (h : cov.innerCovariantDerivative α α x + r * t ^ 2 ≤
      K * r * max (1 - ‖α x‖ ^ 2) 0 + K) : ‖cov α x‖ ≤ (2 * K + 1) * √r := by
  have hr0 : 0 < r := by linarith
  have hw : max (1 - ‖α x‖ ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg ‖α x‖]) zero_le_one
  refine (cov.norm_le_sqrt_innerCovariantDerivative α x).trans (Real.sqrt_le_iff.2
    ⟨by positivity, ?_⟩)
  rw [mul_pow, Real.sq_sqrt hr0.le]
  have h₁ : K * r * max (1 - ‖α x‖ ^ 2) 0 ≤ K * r * 1 := by gcongr
  nlinarith [mul_nonneg hr0.le (sq_nonneg t), mul_nonneg hK (by linarith : 0 ≤ r - 1),
    mul_nonneg (mul_nonneg hK hK) hr0.le, mul_nonneg hK hr0.le]

section Closed

variable [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M]
  [ContMDiffCovariantDerivative cov ∞]
  {i : Π x : M, L x →L[ℝ] V x} {q : Π x : M, V x →L[ℝ] L x}
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  -- The canonical line, with its inclusion and its orthogonal projection.
  (hi : ContMDiff I (I.prod 𝓘(ℝ, FL →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (FL →L[ℝ] F) (E := fun y ↦ L y →L[ℝ] V y) x (i x)))
  (hq : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] FL)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] FL) (E := fun y ↦ V y →L[ℝ] L y) x (q x)))
  (hqi : ∀ x a, q x (i x a) = a) (hadj : ∀ x a b, ⟪i x a, b⟫_ℝ = ⟪a, q x b⟫_ℝ)
  (hiκ : ∀ x a, κ x (i x a) ∈ positiveHalfSpinors o ρ)
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (i x (q x s)) = cliffordProjection o ρ (Ω x) ψ)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hω hΩω

/-- **The estimates of a solution, apart from those of
`TauCeti.SeibergWitten.IsCoarselyBounded`**, with one constant for all solutions with
`r ≥ r₀`: bounds on `∇'P`, `χ` and `∇ᴾ(χ - P χ)`, the refined bound on `|χ - P χ|²`, Taubes's
gradient bound, and the Weitzenböck inequality for `|P χ|²`. -/
private theorem exists_forall_projected_estimates {P : Π x : M, V x →L[ℝ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
    (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
    (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
    (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
      κ x (P x s) = cliffordProjection o ρ (Ω x) ψ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      let cov' := cov.addOneForm (smulRightOneForm θ J)
      let φ : Π y : M, V y := fun y ↦ P y (χ y)
      let β : Π y : M, V y := fun y ↦ χ y - P y (χ y)
      let t : M → ℝ := fun x ↦ √((cov'.projected P).innerCovariantDerivative β β x)
      (∀ x, ‖cov'.hom cov' P x‖ ≤ K) ∧ (∀ x, ‖χ x‖ ≤ K) ∧ (∀ x, t x ≤ K) ∧
      (∀ x, ‖β x‖ ^ 2 ≤ K / r * max (1 - ‖φ x‖ ^ 2) 0 + K / r ^ 2) ∧
      (∀ x, (cov'.projected P).innerCovariantDerivative φ φ x + r * t x ^ 2 ≤
        K * r * max (1 - ‖φ x‖ ^ 2) 0 + K) ∧
      ∀ x, -(K * ‖φ x‖ * (t x + ‖φ x‖ + ‖β x‖)) ≤ -laplaceBeltrami I (fun y ↦ ‖φ y‖ ^ 2) x / 2 +
        (cov'.projected P).innerCovariantDerivative φ φ x +
          r / 4 * (‖φ x‖ ^ 2 + ‖β x‖ ^ 2 - 1) * ‖φ x‖ ^ 2 := by
  -- One of the coarse bounds is an integral, for which `M` gets its Borel σ-algebra.
  borelize M
  have hΩ (x : M) := hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o (hτo x) (hΩω x)
  have hΩ₂ (x : M) :=
    SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
      (hΩω x)
  have hδ := hjo.codifferential_kahlerTwoForm ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω)
  obtain ⟨p, hp, hhom⟩ := exists_forall_norm_hom_le (cov := cov) hJs hJp hP hPJ
  obtain ⟨B, hB, D, hD, S, hS, r₁, hr₁, hcoarse⟩ :=
    exists_forall_coarse_bounds_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov hcomp hcd hJs hJp hτo
      hκc hκJ hP hPadj hPP hPJ hδ hΩω hΩ hΩ₂ hPκ hΛ
  obtain ⟨C, hC, r₂, -, hgrad⟩ :=
    exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov
      hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω
      (Fact.out : finrank ℝ U = 4).symm hΩ hΩ₂ hPκ hΛ
  set R := 2 * finrank ℝ E * p + 2 * finrank ℝ E * p ^ 2 + p + S
  obtain ⟨K, hK⟩ : ∃ K, K = p + (1 + B) + √(2 * C) + D + C + R := ⟨_, rfl⟩
  have hR : 0 ≤ R := by positivity
  have hs := Real.sqrt_nonneg (2 * C)
  refine ⟨K, by rw [hK]; positivity, max r₁ r₂, le_max_of_le_left hr₁, fun r hr θ η χ h ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  have hr1 : 1 ≤ r := hr₁.trans hr₁'
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  obtain ⟨hχ, hβ, hW, -⟩ := hcoarse r hr₁' θ η.val χ h.contMDiff h.mem_positiveHalfSpinors
    h.diracOperator_eq_zero h.add_hodgeStar_apply_eq h.abs_apply_le
  have hg := hgrad r hr₂' θ η χ h.contMDiff h.mem_positiveHalfSpinors h.diracOperator_eq_zero
    h.add_hodgeStar_apply_eq h.abs_apply_le h.abs_derivBilinearTensor_le
    h.abs_mextDerivₗ_codifferential_le
  obtain ⟨hhom₁, -, hhom₂, -⟩ := hhom θ
  refine ⟨fun x ↦ (hhom₁ x).trans (by linarith), fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ (hβ x).trans (by gcongr <;> linarith), fun x ↦ ?_, fun x ↦ (neg_le_neg ?_).trans
      (neg_mul_le_neg_laplaceBeltrami_norm_sq_div_two_add (hcov.addOneForm_smulRightOneForm θ
        fun x ↦ inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x))
          hP hPadj hPP h.contMDiff hS hhom₁ hhom₂ hW x)⟩
  · refine (abs_le_of_sq_le_sq' ((hχ x).trans ?_) (by positivity)).2.trans
      (by linarith : 1 + B ≤ K)
    nlinarith [div_le_self hB hr1]
  · exact (sqrt_le_sqrt_of_add_mul_le (innerCovariantDerivative_self_nonneg _ _ x) hr1 hC.le
      (hg x)).trans (by linarith)
  · rw [Real.sq_sqrt (innerCovariantDerivative_self_nonneg _ _ x)]
    exact (hg x).trans (by gcongr <;> linarith)
  · gcongr ?_ * _ * _
    exact (by linarith : R ≤ K)

include hi hq hqi hadj hiκ hPκ

omit [FiniteDimensional ℝ FL] [ContMDiffVectorBundle ∞ FL L I]
  [IsContMDiffRiemannianBundle I ∞ FL L] in
/-- **The estimates of a solution on the canonical line.** Let `α = q χ` be the canonical component
of a solution, `β = χ - i α`, and `t = |∇ᴾβ|` for the projected connection. With one constant `K`
for all solutions with `r ≥ r₀`, and `w₊ = max (1 - |α|²) 0`,

* `|β|² ≤ (K / r) w₊ + K / r²` and `|∇α|² + r t² ≤ K r w₊ + K`,
* `|∂bar α| ≤ K`,
* `-Δ|α|² / 2 + |∇α|² + (r / 4) (|α|² + |β|² - 1) |α|² ≥ -K |α| (t + |α| + |β|)`,

where `∇α` and `∂bar α` are taken for the connection that the solution induces on the line. The
estimates of the curvature are in
`TauCeti.SeibergWitten.exists_forall_isCoarselyBounded_canonicalLine`. -/
theorem exists_forall_canonicalLine_estimates {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      let covL := (cov.addOneForm (smulRightOneForm θ J)).summand i q
        (hi.mdifferentiable (by simp)) hqi
      let t : M → ℝ := fun x ↦ √(((cov.addOneForm (smulRightOneForm θ J)).projected
        fun y ↦ (i y).comp (q y)).innerCovariantDerivative (fun y ↦ χ y - i y (q y (χ y)))
          (fun y ↦ χ y - i y (q y (χ y))) x)
      (∀ x, ‖χ x - i x (q x (χ x))‖ ^ 2 ≤ K / r * max (1 - ‖q x (χ x)‖ ^ 2) 0 + K / r ^ 2) ∧
      (∀ x, covL.innerCovariantDerivative (fun y ↦ q y (χ y)) (fun y ↦ q y (χ y)) x +
        r * t x ^ 2 ≤ K * r * max (1 - ‖q x (χ x)‖ ^ 2) 0 + K) ∧
      (∀ x, ‖covL.covariantDBar (fun y ↦ (q y).comp ((J y).comp (i y))) j
        (fun y ↦ q y (χ y)) x‖ ≤ K) ∧
      ∀ x, -(K * ‖q x (χ x)‖ * (t x + ‖q x (χ x)‖ + ‖χ x - i x (q x (χ x))‖)) ≤
        -laplaceBeltrami I (fun y ↦ ‖q y (χ y)‖ ^ 2) x / 2 +
          covL.innerCovariantDerivative (fun y ↦ q y (χ y)) (fun y ↦ q y (χ y)) x +
          r / 4 * (‖q x (χ x)‖ ^ 2 + ‖χ x - i x (q x (χ x))‖ ^ 2 - 1) * ‖q x (χ x)‖ ^ 2 := by
  have hn (x : M) (a : L x) : ‖i x a‖ = ‖a‖ := norm_apply_eq_of_adjoint (hqi x) (hadj x) a
  obtain ⟨K, hK, r₀, hr₀, hest⟩ := exists_forall_projected_estimates o hQ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hκc hκJ hjo hω hΩω (hi.clm_bundle_comp hq)
    (fun x ↦ inner_apply_apply_eq_of_adjoint (hadj x)) (fun x s ↦ congrArg (i x) (hqi x _))
    (fun x ↦ comp_comp_eq o (hκJ x) (hqi x) (hadj x) (hiκ x) (hPκ x)) hPκ hΛ
  have hd : 0 ≤ 2 * (K + 4 * K * K) := by positivity
  refine ⟨K + 2 * (K + 4 * K * K), by positivity, r₀, hr₀, fun r hr θ η χ h ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hKK : K ≤ K + 2 * (K + 4 * K * K) := by linarith
  obtain ⟨hhom, hχ, ht, hβ, hg, hW⟩ := hest r hr h
  simp only [ContinuousLinearMap.comp_apply, hn, innerCovariantDerivative_projected_eq
    (cov := cov.addOneForm (smulRightOneForm θ J)) hi hq hqi hadj h.contMDiff] at ht hβ hg hW
  refine ⟨fun x ↦ (hβ x).trans (by gcongr),
    fun x ↦ (hg x).trans (by gcongr), fun x ↦ ?_, fun x ↦ (neg_le_neg (by gcongr)).trans (hW x)⟩
  refine (norm_covariantDBar_le_of_diracOperator_eq_zero o hi hq hqi hadj hQ hρ (hκc x) (hκJ x)
    hjo.inner_apply_apply (hΩω x) (hiκ x) (hPκ x)
    (finrank_line_eq_two o (hqi x) (hiκ x) (hPκ x) hQ h₂
      (hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o (hτo x) (hΩω x))
      (SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
        (hΩω x))) h.contMDiff (h.diracOperator_eq_zero x) (hhom x)).trans ?_
  have h₁ : 4 * K * ‖χ x‖ ≤ 4 * K * K := by gcongr; exact hχ x
  linarith [ht x]

omit [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M]
  [ContMDiffCovariantDerivative cov ∞] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] in
omit hρ hcov hcomp hcd hJp hκc hω in
/-- The canonical line, with every metric connection, is a Hermitian line. -/
theorem isHermitianLine_canonicalLine [Nonempty M] {cov₁ : _root_.CovariantDerivative I FL L}
    (h : cov₁.IsMetricCompatible) :
    cov₁.IsHermitianLine fun x ↦ (q x).comp ((J x).comp (i x)) := by
  have x₀ : M := Classical.arbitrary M
  have hFL : finrank ℝ FL = 2 := (VectorBundle.finrank_eq ℝ FL L x₀).symm.trans <|
    finrank_line_eq_two o (hqi x₀) (hiκ x₀) (hPκ x₀) hQ h₂
      (hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o (hτo x₀) (hΩω x₀))
      (SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
        (hΩω x₀))
  exact h.isHermitianLine hFL (hq.clm_bundle_comp (hJs.clm_bundle_comp hi))
    (fun x ↦ inner_apply_apply_apply (hκJ x) (hadj x))
    (fun x ↦ apply_apply_apply_apply o (hκJ x) (hqi x) (hiκ x) (hPκ x))

/-- **The curvature of the canonical line satisfies Taubes's coarse estimates.** With one constant
`K` for all solutions with `r ≥ r₀`, the curvature `F = i F_∇` of the connection that the solution
induces on the canonical line satisfies Taubes's coarse estimates with `|α| = |q χ|` and
`|β| = |χ - i q χ|`, and the total defect energy is at most `K`. The curvature form of the induced
connection is `f₀ + dθ`, for the curvature form `f₀` of the connection induced by the reference
connection. -/
theorem exists_forall_isCoarselyBounded_canonicalLine [MeasurableSpace M] [BorelSpace M] {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ [ContMDiffCovariantDerivative ((cov.addOneForm (smulRightOneForm θ J)).summand i q
        (hi.mdifferentiable (by simp)) hqi) ∞],
      ∃ Φ : SmoothForm I M ℝ 2,
        (∀ y, Φ.val y = -((cov.addOneForm (smulRightOneForm θ J)).summand i q
          (hi.mdifferentiable (by simp)) hqi).lineCurvatureForm
            (fun x ↦ (q x).comp ((J x).comp (i x))) y) ∧
        IsCoarselyBounded hjo Φ (fun y ↦ ‖q y (χ y)‖) (fun y ↦ ‖χ y - i y (q y (χ y))‖) r K ∧
        defectMeasure (riemannianVolume I M) r (fun y ↦ ‖q y (χ y)‖)
          (fun y ↦ ‖χ y - i y (q y (χ y))‖) univ ≤ ENNReal.ofReal K := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, le_rfl, 1, le_rfl, fun _ _ _ _ _ _ _ ↦ ⟨0, isEmptyElim, ⟨SmoothForm.isClosed_zero,
      continuous_of_discreteTopology, continuous_of_discreteTopology, isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim⟩, by simp [univ_eq_empty_iff.2 hM]⟩⟩
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 FL L := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 FL L I := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hid := hi.mdifferentiable (by simp)
  have := ContMDiffCovariantDerivative.summand (cov := cov) (n := ∞) (by simpa using hi) hq hqi
  have hn (x : M) (a : L x) : ‖i x a‖ = ‖a‖ := norm_apply_eq_of_adjoint (hqi x) (hadj x) a
  -- The fixed part of the curvature of the canonical line.
  have hL₀ := isHermitianLine_canonicalLine o hQ h₂ hJs hτo hκJ hjo hΩω hi hq hqi hadj hiκ hPκ
    (hcov.summand hid hqi hadj)
  let Φ₀ : SmoothForm I M ℝ 2 := ⟨_, hL₀.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  have hΦ₀ : (-Φ₀).IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_neg, neg_eq_zero]
    exact Subtype.ext ((mextDerivₗ_apply _ _ _).trans hL₀.mextDeriv_lineCurvatureForm)
  obtain ⟨B, hB, hadd⟩ := exists_forall_isCoarselyBounded_add (G := ℝ) (G' := ℝ) hjo hΦ₀
  obtain ⟨K, hK, r₀, hr₀, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o
    hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ (hi.clm_bundle_comp hq)
    (fun x ↦ inner_apply_apply_eq_of_adjoint (hadj x)) (fun x s ↦ congrArg (i x) (hqi x _))
    (fun x ↦ comp_comp_eq o (hκJ x) (hqi x) (hadj x) (hiκ x) (hPκ x)) hjo hω hΩω hPκ hΛ
  refine ⟨K + B, by positivity, r₀, hr₀, fun r hr θ η χ h _ ↦ ⟨-mextDerivₗ I 1 θ + -Φ₀,
    fun y ↦ ?_, ?_, ?_⟩⟩
  · have hcurv : ((cov.addOneForm (smulRightOneForm θ J)).summand i q hid hqi).lineCurvatureForm
          (fun x ↦ (q x).comp ((J x).comp (i x))) =
        (cov.summand i q hid hqi).lineCurvatureForm (fun x ↦ (q x).comp ((J x).comp (i x))) +
          mextDeriv θ.val := by
      rw [← hL₀.lineCurvatureForm_addOneForm_smulRightOneForm θ]
      congr 1
      exact cov.summand_addOneForm_smulRightOneForm θ J hid hqi
    rw [hcurv, Pi.add_apply, neg_add, add_comm, Submodule.coe_add, Submodule.coe_neg,
      Submodule.coe_neg, mextDerivₗ_apply]
    rfl
  · have h₁ := hadd (by linarith) (hsol r hr h).1
    simpa only [ContinuousLinearMap.comp_apply, hn] using h₁
  · have h₁ := (hsol r hr h).2.2
    simp only [ContinuousLinearMap.comp_apply, hn] at h₁
    exact h₁.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Taubes's zero localization for solutions.** On a closed symplectic four-manifold with a
compatible metric, let `L` be the canonical line, with isometric inclusion `i` into the Clifford
module bundle and adjoint projection `q`, and let `Λ ≥ 0` and `ε > 0`. There are constants `δ > 0`
and `r₀` such that for `r ≥ r₀` and every solution with forcing bounded by `Λ`, every point `z` at
which the canonical component `α = q χ` satisfies `|α(z)| ≤ δ` has a zero of `α` at distance less
than `ε / √r`. The constants do not depend on `r` or on the solution. In particular `|α| > δ`
everywhere if `α` has no zero. -/
theorem exists_forall_exists_apply_eq_zero_dist_lt_of_isLargeParameterSolution {Λ ε : ℝ}
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ z, ‖q z (χ z)‖ ≤ δ → ∃ y, q y (χ y) = 0 ∧ dist y z < ε / √r := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, 1, le_rfl, fun _ _ _ _ _ _ z ↦ isEmptyElim z⟩
  -- The proof uses the Riemannian volume, for which `M` gets its Borel σ-algebra.
  borelize M
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 FL L := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 FL L I := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨K₁, hK₁, r₁, hr₁, hsol⟩ := exists_forall_isCoarselyBounded_canonicalLine o hQ hρ h₂
    hcov hcomp hcd hJs hJp hτo hκc hκJ hjo hω hΩω hi hq hqi hadj hiκ hPκ hΛ
  obtain ⟨K₂, hK₂, r₂, -, hest⟩ := exists_forall_canonicalLine_estimates o hQ hρ h₂ hcov
    hcomp hcd hJs hJp hτo hκc hκJ hjo hω hΩω hi hq hqi hadj hiκ hPκ hΛ
  obtain ⟨δ, hδ, r₃, -, hloc⟩ := exists_forall_exists_eq_zero_dist_lt_of_norm_le (F := FL)
    (G := ℝ) hjo hω (fun x ↦ (q x).comp ((J x).comp (i x))) (by positivity : 0 ≤ K₁ + (2 * K₂ + 1))
    hK₁ hε
  refine ⟨δ, hδ, max r₁ (max r₂ r₃), le_max_of_le_left hr₁, fun r hr θ η χ h ↦ ?_⟩
  obtain ⟨hr₁', hr₂', hr₃'⟩ := by simpa only [max_le_iff] using hr
  have hr0 : 0 < r := by linarith
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have := ContMDiffCovariantDerivative.summand (cov := cov.addOneForm (smulRightOneForm θ J))
    (n := ∞) (by simpa using hi) hq hqi
  obtain ⟨Φ, hΦ, hcb, hmass⟩ := hsol r hr₁' h
  obtain ⟨-, hgrad, hdbar, -⟩ := hest r hr₂' h
  exact hloc r hr₃' _ (isHermitianLine_canonicalLine o hQ h₂ hJs hτo hκJ hjo hΩω hi hq hqi hadj hiκ
      hPκ ((hcov.addOneForm_smulRightOneForm θ fun x ↦
        inner_apply_eq_neg_inner_apply_of_isometry (κ x).toLinearIsometry (hκJ x)).summand
          (hi.mdifferentiable (by simp)) hqi hadj)) Φ hΦ (fun y ↦ q y (χ y)) _
    (hq.clm_bundle_apply h.contMDiff) (hcb.mono hr0.le (by linarith))
    (fun y ↦ (norm_le_mul_sqrt_of_innerCovariantDerivative_add_le _ _ hK₂ (hr₁.trans hr₁')
      (hgrad y)).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
    (fun y ↦ (hdbar y).trans (by linarith)) hmass

end Closed

end TauCeti.SeibergWitten
