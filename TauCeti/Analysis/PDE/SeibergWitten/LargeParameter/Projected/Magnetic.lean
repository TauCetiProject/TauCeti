/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.System
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected.UnitSection
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic

/-!
# Taubes's scalar equation for the canonical coefficient

On a symplectic four-manifold Taubes writes the normalized spinor of a solution of the
large-parameter Seiberg–Witten equations as `χ = α u₀ + β`, where `u₀` is the canonical unit
spinor, `α` a complex function and `β` a section of the orthogonal complement `K⁻¹ ⊗ E` of the
canonical line `ℂ u₀`. The connection `A = A₀ + 2 a` with `a = i b` induces on spinors the twist
`∇'' = ∇' + b ⊗ J` of the connection `∇'` adapted to `u₀`
(`CovariantDerivative.unitSectionConnection`), and on the coefficient `α` the connection
`∇_b = d + i b`. Taubes uses the canonical component of the projected Ginzburg–Landau system as a
scalar equation for `α`,

`∇_b*∇_b α - (r / 4) (1 - |α|² - |β|²) α = 𝔞`,   `|𝔞| ≤ c (|∇ᴾβ| + |α| + |β|)`,

with the magnetic Laplacian `∇_b*∇_b α = -Δ α - 2 i dα(b♯) - i (div b♯) α + |b♯|² α`. This file
derives it (`TauCeti.SeibergWitten.norm_magneticLaplacian_sub_smul_le_canonical`) from the
equation of the canonical component of the projected system for the vector equation
`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0`
(`TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`), in which `∇ᴾ` is
the connection `∇''` projected onto `ℂ u₀`. The projection onto `ℂ u₀` is
`P s = ⟪u₀, s⟫ u₀ + ⟪J u₀, s⟫ J u₀`, a self-adjoint idempotent fixing `α u₀ = f u₀ + g J u₀` for
`α = f + i g`, and on that line the projected rough Laplacian of `∇''` is the magnetic Laplacian of
the coefficients
(`CovariantDerivative.roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul`).
In the orthonormal frame `(u₀, J u₀)` the norm of `p u₀ + q J u₀` is `|p + i q|`, so the vector
equation becomes the scalar one.

## Main results

* `TauCeti.SeibergWitten.norm_magneticLaplacian_sub_smul_le_canonical`: the canonical component of
  the projected system is the scalar equation
  `∇_b*∇_b α - (r / 4) (1 - |α|² - |β|²) α = 𝔞` with `|𝔞| ≤ c (|∇ᴾβ| + |α| + |β|)`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and §2.
-/

public section

open Bundle CovariantDerivative Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J P : Π x : M, V x →L[ℝ] V x} {u β ρ : Π x : M, V x} {r K c₁ c₂ : ℝ}

/-- **Taubes's scalar equation for the canonical coefficient.** Let `u` be a smooth section of
unit vectors of a Hermitian bundle with complex structure `J`, `∇` a smooth metric connection
with `∇ (J u) = J ∇u`, `∇'` its connection adapted to `u` and `∇'' = ∇' + b ⊗ J` its twist by a
smooth real one-form `b`, the spin connection of `A₀ + 2 i b` for Taubes's canonical spinor `u`
and canonical connection `A₀`. Let `P` be the projection onto `ℂ u`. Suppose that the spinor
`χ = α u + β`, with `α` a smooth complex function, read as `Re α u + Im α J u`, and `β` a smooth
section with `P β = 0`, solves `∇''*∇''χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0` at `x`, for
the Levi-Civita connection of the tangent bundle, with `|ρ| ≤ K |χ|`, `|∇''P| ≤ c₁` and
`|∇''*∇''P| ≤ c₂`. Then

`|∇_b*∇_b α - (r / 4) (1 - |α|² - |β|²) α| ≤ c (|∇''ᴾβ| + |α| + |β|)`

at `x`, with `c = 2 n c₁ + 2 n c₁² + c₂ + K`, `n = dim M`, the Hilbert–Schmidt norm of `∇''ᴾβ`
for the projected connection, and the magnetic Laplacian
`∇_b*∇_b α = -Δ α - 2 i dα(b♯) - i (div b♯) α + |b♯|² α` of `∇_b = d + i b`, written through the
real and imaginary parts of `α`, the Laplace–Beltrami operator `Δ = div ∘ grad` and the metric
dual `b♯` of `b`. -/
theorem norm_magneticLaplacian_sub_smul_le_canonical (hcov : cov.IsMetricCompatible)
    (b : SmoothForm I M ℝ 1) (hJ : ∀ y (a b : V y), ⟪J y a, b⟫ = -⟪a, J y b⟫)
    (hJJ : ∀ y (a : V y), J y (J y a) = -a) (hu₁ : ∀ y, ‖u y‖ = 1)
    (hP : ∀ y (s : V y), P y s = ⟪u y, s⟫ • u y + ⟪J y (u y), s⟫ • J y (u y))
    (hPs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hu : CMDiff ∞ (T% u)) (hcomm : ∀ x v, cov (fun y ↦ J y (u y)) x v = J x (cov u x v))
    {α : M → ℂ} (hα : ContMDiff I 𝓘(ℝ, ℂ) ∞ α) (hβ : CMDiff ∞ (T% β))
    (hPβ : ∀ x, P x (β x) = 0) (x : M)
    (heq :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu) b hJs
      ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).roughLaplacian
        (leviCivitaConnection I M)
        ((fun y ↦ (α y).re) • u + (fun y ↦ (α y).im) • (fun y ↦ J y (u y)) + β) x +
      (r / 4 * (‖(α x).re • u x + (α x).im • J x (u x) + β x‖ ^ 2 - 1)) •
        ((α x).re • u x + (α x).im • J x (u x) + β x) + (r / 2) • β x + ρ x = 0)
    (hP₁ : ‖((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).hom
      ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)) P x‖ ≤ c₁)
    (hP₂ :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu) b hJs
      ‖(((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).hom
        ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J))).roughLaplacian
          (leviCivitaConnection I M) P x‖ ≤ c₂)
    (hK : 0 ≤ K) (hρ : ‖ρ x‖ ≤ K * ‖(α x).re • u x + (α x).im • J x (u x) + β x‖) :
    ‖(((-TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (α y).re) x +
          2 * mvfderiv I (fun y ↦ (α y).im) x (RoughForm.metricDual b.val x) +
          TauCeti.Manifold.divergence I (RoughForm.metricDual b.val) x * (α x).im +
          ‖RoughForm.metricDual b.val x‖ ^ 2 * (α x).re : ℝ) : ℂ) +
        ((-TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (α y).im) x -
          2 * mvfderiv I (fun y ↦ (α y).re) x (RoughForm.metricDual b.val x) -
          TauCeti.Manifold.divergence I (RoughForm.metricDual b.val) x * (α x).re +
          ‖RoughForm.metricDual b.val x‖ ^ 2 * (α x).im : ℝ) : ℂ) * Complex.I -
        (r / 4 * (1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) : ℝ) • α x)‖ ≤
      (2 * finrank ℝ E * c₁ + 2 * finrank ℝ E * c₁ ^ 2 + c₂ + K) *
        (√((((cov.unitSectionConnection J u).addOneForm (smulRightOneForm b J)).projected
          P).innerCovariantDerivative β β x) + ‖α x‖ + ‖β x‖) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (cov.contMDiffCovariantDerivative_unitSectionConnection J u hJs hu) b hJs
  set f : M → ℝ := fun y ↦ (α y).re
  set g : M → ℝ := fun y ↦ (α y).im
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := Complex.reCLM.contDiff.comp_contMDiff hα
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := Complex.imCLM.contDiff.comp_contMDiff hα
  have hJu : CMDiff ∞ (T% (fun y ↦ J y (u y))) := hJs.clm_bundle_apply hu
  have hφ : CMDiff ∞ (T% (f • u + g • fun y ↦ J y (u y))) :=
    (hf.smul_section hu).add_section (hg.smul_section hJu)
  -- The pair `(u, J u)` is orthonormal, so `P` is the orthogonal projection onto `ℂ u`.
  have huu (y : M) : ⟪u y, u y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have hJuu (y : M) : ⟪J y (u y), J y (u y)⟫ = 1 := by
    rw [TauCeti.inner_apply_apply_of_skew_of_sq_neg_id (hJ y) (hJJ y), huu]
  have huJu (y : M) : ⟪u y, J y (u y)⟫ = 0 := TauCeti.inner_self_apply_eq_zero_of_skew (hJ y) _
  have hJuu' (y : M) : ⟪J y (u y), u y⟫ = 0 := TauCeti.inner_apply_self_eq_zero_of_skew (hJ y) _
  have hPP (y : M) (s : V y) : P y (P y s) = P y s := by
    rw [hP y (P y s), hP y s]
    simp only [inner_add_right, real_inner_smul_right, huu, hJuu, huJu, hJuu']
    simp
  have hPadj (s t : V x) : ⟪P x s, t⟫ = ⟪s, P x t⟫ := by
    rw [hP, hP, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm s (u x),
      real_inner_comm s (J x (u x))]
    ring
  have hPφ (y : M) :
      P y ((f • u + g • fun y ↦ J y (u y)) y) = (f • u + g • fun y ↦ J y (u y)) y := by
    simp only [Pi.add_apply, Pi.smul_apply', hP y, inner_add_right, real_inner_smul_right, huu,
      hJuu, huJu, hJuu']
    simp
  have key := norm_roughLaplacian_projected_sub_smul_le_canonical (leviCivitaConnection I M) hPs
    hPP hφ hβ hPφ hPβ x hPadj heq hP₁ hP₂ hK hρ
  rw [roughLaplacian_projected_addOneForm_unitSectionConnection_smul_add_smul hcov b hJ hJJ hu₁ hP
    hPs hJs hu hcomm hf hg x] at key
  -- In the orthonormal frame `(u, J u)` the norm of `p u + q J u` is that of `p + i q`.
  have hnorm (p q : ℝ) : ‖p • u x + q • J x (u x)‖ = ‖(p : ℂ) + q * Complex.I‖ := by
    rw [Complex.norm_add_mul_I, ← Real.sqrt_sq (norm_nonneg _),
      TauCeti.norm_smul_add_smul_apply_sq_of_skew_of_sq_neg_id (hJ x) (hJJ x), hu₁, one_pow,
      mul_one]
  have hφx : ‖(f • u + g • fun y ↦ J y (u y)) x‖ = ‖α x‖ := by
    rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply', hnorm, Complex.re_add_im]
  have hL (p q c : ℝ) : (p : ℂ) + q * Complex.I - c • α x =
      ((p - c * f x : ℝ) : ℂ) + ((q - c * g x : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [f, g]
  rw [hφx] at key
  rw [hL, ← hnorm]
  refine Eq.trans_le ?_ key
  congr 1
  simp only [Pi.add_apply, Pi.smul_apply']
  module

end TauCeti.SeibergWitten
