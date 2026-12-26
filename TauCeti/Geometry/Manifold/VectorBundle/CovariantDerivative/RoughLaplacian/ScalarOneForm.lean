/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The rough Laplacian of a connection twisted by a scalar one-form

Let `V` be a real vector bundle with a smooth connection `∇`, let `J` be a smooth field of
endomorphisms of `V` and `θ` a smooth real one-form, and let `∇' = ∇ + θ ⊗ J` be the twisted
connection `∇'_v σ = ∇_v σ + θ(v) J σ` (`CovariantDerivative.smulRightOneForm`). For a complex
vector bundle with `J` the multiplication by `i`, this is the change `∇ ↦ ∇ + i θ` of a unitary
connection by an imaginary one-form.

This file compares the rough Laplacians `∇'*∇'` and `∇*∇`, built with the same connection `∇ᵀ` on
the tangent bundle, at a point `x` where `J` is parallel along the section `σ`,
`∇_v (J σ) = J ∇_v σ`. In an orthonormal basis `eᵢ` of `T_x M`,

`∇'*∇'σ = ∇*∇σ - 2 ∑ᵢ θ(eᵢ) J ∇_{eᵢ}σ - (∑ᵢ θ(eᵢ)²) J² σ + c J σ`

for some real number `c`
(`CovariantDerivative.exists_roughLaplacian_addOneForm_smulRightOneForm_eq`). The proof gives
`c = -∑ᵢ (∇ᵀ_{eᵢ} θ)(eᵢ)`, the codifferential of `θ` when `∇ᵀ` is the Levi-Civita connection, but
the statement only asserts that some `c` exists. What it records is that the twist changes the
rough Laplacian by a first-order term `-2 J ∇_{θ♯}σ`, a multiple `|θ|² σ` of `σ` when `J² = -1`,
and a multiple of `J σ`. Paired with a vector orthogonal to `σ` and to `J σ`, only the first-order
term survives. This is how the
projected Weitzenböck equations of the Seiberg–Witten equations at large parameter see the
connection on the twisting line.

The proof evaluates the second covariant derivatives `∇²σ(u, Y)` and `∇'²σ(u, Y)` on a smooth
vector field `Y`; their difference is
`θ(u) J ∇_Y σ + θ(Y) J ∇_u σ + θ(u) θ(Y) J² σ + (u (θ(Y)) - θ(∇ᵀ_u Y)) J σ`
(`CovariantDerivative.secondCovariantDerivative_addOneForm_smulRightOneForm_apply`).

## Main results

* `CovariantDerivative.secondCovariantDerivative_addOneForm_smulRightOneForm_apply`: the second
  covariant derivative of the twisted connection on a smooth vector field.
* `CovariantDerivative.exists_roughLaplacian_addOneForm_smulRightOneForm_eq`: the rough Laplacian
  of the twisted connection, up to a multiple of `J σ`.

## References

* P. Gilkey, *The spectral geometry of operators of Dirac and Laplace type*, §2 (operators of
  Laplace type and the connections they determine).
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  (θ : SmoothForm I M ℝ 1) {J : Π x : M, V x →L[ℝ] V x}
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  {σ : Π y : M, V y}

include hJs in
/-- **The second covariant derivative of a twisted connection.** Let `∇' = ∇ + θ ⊗ J`, and let `J`
be parallel along the smooth section `σ` at `x`, `∇_v (J σ) = J ∇_v σ`. For a smooth vector field
`Y` and a tangent vector `u` at `x`,

`∇'²σ(u, Y) = ∇²σ(u, Y) + θ(u) J ∇_Y σ + θ(Y) J ∇_u σ + θ(u) θ(Y) J² σ`
`    + (u (θ(Y)) - θ(∇ᵀ_u Y)) J σ`,

where the last coefficient is the covariant derivative `(∇ᵀ_u θ)(Y)` of the one-form `θ`. -/
theorem secondCovariantDerivative_addOneForm_smulRightOneForm_apply (hσ : CMDiff ∞ (T% σ))
    {x : M} (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v))
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (u : TangentSpace I x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).secondCovariantDerivative covT σ x u (Y x) =
      cov.secondCovariantDerivative covT σ x u (Y x) + θ.val x ![u] • J x (cov σ x (Y x)) +
        θ.val x ![Y x] • J x (cov σ x u) + (θ.val x ![u] * θ.val x ![Y x]) • J x (J x (σ x)) +
          (mvfderiv I (fun y ↦ θ.val y ![Y y]) x u - θ.val x ![covT Y x u]) • J x (σ x) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hσ' : CMDiff (∞ + 1) (T% σ) := by simpa using hσ
  -- The section `∇'_Y σ = ∇_Y σ + θ(Y) J σ` and its two summands.
  have hA : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x :=
    (cov.contMDiff_apply hY hσ' x).mdifferentiableAt (by simp)
  have hJσ : MDiffAt (T% (fun y ↦ J y (σ y))) x :=
    ((hJs.clm_bundle_apply hσ) x).mdifferentiableAt (by simp)
  have hθY : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ θ.val y ![Y y]) x := by
    simpa only [Matrix.vec_single_eq_const] using
      θ.mdifferentiableAt_apply_vectorField (V := fun _ ↦ Y)
        (fun _ ↦ (hY x).mdifferentiableAt (by simp))
  have hsplit : (fun y ↦ cov' σ y (Y y)) =
      (fun y ↦ cov σ y (Y y)) + (fun y ↦ θ.val y ![Y y]) • fun y ↦ J y (σ y) :=
    funext fun y ↦ addOneForm_smulRightOneForm_apply cov θ J σ y (Y y)
  -- `∇'` differentiates the twist `θ(Y) J σ` by the Leibniz rule and the parallelism of `J`.
  have htwist : cov' ((fun y ↦ θ.val y ![Y y]) • fun y ↦ J y (σ y)) x u =
      θ.val x ![Y x] • (J x (cov σ x u) + θ.val x ![u] • J x (J x (σ x))) +
        mvfderiv I (fun y ↦ θ.val y ![Y y]) x u • J x (σ x) := by
    rw [cov'.isCovariantDerivativeOnUniv.leibniz_apply hJσ hθY,
      addOneForm_smulRightOneForm_apply, hJ]
  rw [secondCovariantDerivative_apply cov' covT hσ x hY u,
    secondCovariantDerivative_apply cov covT hσ x hY u, hsplit,
    cov'.isCovariantDerivativeOnUniv.add hA (hθY.smul_section hJσ),
    add_apply, htwist,
    addOneForm_smulRightOneForm_apply, addOneForm_smulRightOneForm_apply]
  module

include hJs in
/-- **The rough Laplacian of a twisted connection.** Let `∇' = ∇ + θ ⊗ J`, and let `J` be parallel
along the smooth section `σ` at `x`, `∇_v (J σ) = J ∇_v σ`. For every orthonormal basis `eᵢ` of
`T_x M` there is a real number `c` with

`∇'*∇'σ = ∇*∇σ - 2 ∑ᵢ θ(eᵢ) J ∇_{eᵢ}σ - (∑ᵢ θ(eᵢ)²) J² σ + c J σ`

at `x`, the rough Laplacians being built with the same connection `∇ᵀ` on the tangent bundle. -/
theorem exists_roughLaplacian_addOneForm_smulRightOneForm_eq (hσ : CMDiff ∞ (T% σ)) {x : M}
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v))
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ∃ c : ℝ, (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian covT σ x =
      cov.roughLaplacian covT σ x - (2 : ℝ) • ∑ i, θ.val x ![b i] • J x (cov σ x (b i)) -
        (∑ i, θ.val x ![b i] ^ 2) • J x (J x (σ x)) + c • J x (σ x) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  -- On each basis vector the two second covariant derivatives differ by
  -- `2 θ(eᵢ) J ∇_{eᵢ}σ + θ(eᵢ)² J² σ` and a multiple of `J σ`.
  have hdiag (i : ι) : ∃ c : ℝ,
      (cov.addOneForm (smulRightOneForm θ J)).secondCovariantDerivative covT σ x (b i) (b i) =
        cov.secondCovariantDerivative covT σ x (b i) (b i) +
          (2 * θ.val x ![b i]) • J x (cov σ x (b i)) +
            θ.val x ![b i] ^ 2 • J x (J x (σ x)) + c • J x (σ x) := by
    obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
    have h := secondCovariantDerivative_addOneForm_smulRightOneForm_apply cov covT θ hJs hσ hJ hY
      (b i)
    rw [hYx] at h
    refine ⟨mvfderiv I (fun y ↦ θ.val y ![Y y]) x (b i) - θ.val x ![covT Y x (b i)],
      h.trans ?_⟩
    module
  choose c hc using hdiag
  refine ⟨-∑ i, c i, ?_⟩
  rw [roughLaplacian_eq_sum _ covT σ x b, roughLaplacian_eq_sum cov covT σ x b]
  simp only [hc, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.smul_sum, smul_smul]
  module

end CovariantDerivative
