/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Label
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Trivial
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic

/-!
# Rigidity of the projected Seiberg–Witten equations on the trivial line

Let `(M, g, j)` be a compact Riemannian four-manifold with an orthogonal almost complex structure
whose Kähler form `ω` is closed, `V → M` a Euclidean bundle with a metric connection `∇` and a
parallel skew complex structure `J`, and `u` a unit section with `∇*∇ u + R u = 0` for a bounded
bundle map `R` commuting with `J` on `u`. A real one-form `θ` twists `∇` by `θ ⊗ J`, and the trivial
complex line by `i θ`, so that the twisted derivative of `α : M → ℂ` is `∇_θ α = dα + i θ α`.

Consider a spinor `χ = f u + g J u + β`, with `β` orthogonal to `u` and `J u`, and write
`α = f + i g`. The three equations that the Seiberg–Witten equations with parameter `r` impose on
`(θ, α, β)`, as hypotheses at every point, are

* the Weitzenböck equation
  `∇_θ*∇_θ χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`;
* the Dirac equation, through its consequence `|∂bar_θ α| ≤ |∇_θ β|`;
* the curvature equation contracted with `ω`: `⟨ω, -dθ⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`.

If also `|α|² ≤ 1 + K₁ / r` and `r` is large, with a bound that depends only on `|∇u|`, `|R|`, `K₁`
and the dimension, then the solution is the vacuum: `β = 0`, `|α| = 1` and `∇_θ α = 0`
(`TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_roughLaplacian_add_eq_zero`).

This is the case of the trivial line in the rigidity theorem for a Hermitian line of nonpositive
area, `TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_bilinear`. The bilinear maps are the action
`s ⊗ z = Re z s + Im z J s` of the complex numbers on `V`, which is parallel for `∇` on the first
factor, `d + i θ` on the second and `∇ + θ ⊗ J` on the product, because `J` is parallel. The
curvature `-dθ` of the trivial line is exact, so its pairing with `[ω]` vanishes.

## Main results

* `TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_roughLaplacian_add_eq_zero`: rigidity on the
  trivial line.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle CovariantDerivative Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {cov : _root_.CovariantDerivative I F V}
  {J R : Π x : M, V x →L[ℝ] V x}
  {u β : Π x : M, V x} {f g : M → ℝ} {r c₀ c K K₁ : ℝ}

/-- The connection `d + i θ` on the trivial complex line. -/
local notation "∇ₗ[" θ "]" =>
  CovariantDerivative.addOneForm (CovariantDerivative.trivial (I := I) (M := M) ℂ)
    (smulRightOneForm θ (Trivial.complexStructure M))

variable (J) in
/-- The action `(s, z) ↦ Re z s + Im z J s` of the complex numbers on the fibres of `V`, as a
family of real bilinear maps from `V` and the trivial complex line to `V`. -/
private def complexAction (x : M) : V x →ₗ[ℝ] Trivial M ℂ x →ₗ[ℝ] V x :=
  (LinearMap.lsmul ℝ (V x)).flip.compl₂ Complex.reLm +
    ((LinearMap.lsmul ℝ (V x)).flip.compl₂ Complex.imLm).comp (J x).toLinearMap

omit [TopologicalSpace M] in
/-- The complex action in terms of real and imaginary parts. -/
private theorem complexAction_apply (x : M) (s : V x) (z : ℂ) :
    complexAction J x s z = z.re • s + z.im • J x s := rfl

/-- The complex action is smooth when `J` is. -/
private theorem contMDiff_complexAction
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    {s : Π x : M, V x} {t : Π x : M, Trivial M ℂ x} (hs : CMDiff ∞ (T% s))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ (E := Trivial M ℂ) y (t y)) :
    CMDiff ∞ (T% fun y ↦ complexAction J y (s y) (t y)) := by
  have ht' := (Trivial.contMDiff_mk_iff.1 ht).2
  exact ((Complex.reCLM.contDiff.contMDiff.comp ht').smul_section hs).add_section
    ((Complex.imCLM.contDiff.contMDiff.comp ht').smul_section (hJs.clm_bundle_apply hs))

variable [IsManifold I ∞ M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  (θ : SmoothForm I M ℝ 1)

/-- **The Leibniz rule for the complex action.** For a parallel complex structure `J`,
`(∇ + θ ⊗ J) (s ⊗ z) = ∇s ⊗ z + s ⊗ (d + i θ) z`. -/
private theorem covariantDerivative_complexAction
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJpar : cov.hom cov J = 0) (hJJ : ∀ x (s : V x), J x (J x s) = -s)
    {s : Π x : M, V x} {t : Π x : M, Trivial M ℂ x} (hs : CMDiff ∞ (T% s))
    (ht : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ (E := Trivial M ℂ) y (t y))
    (x : M) (v : TangentSpace I x) :
    cov.addOneForm (smulRightOneForm θ J) (fun y ↦ complexAction J y (s y) (t y)) x v =
      complexAction J x (cov s x v) (t x) + complexAction J x (s x) ((∇ₗ[θ]) t x v) := by
  have ht' : ContMDiff I 𝓘(ℝ, ℂ) ∞ t := (Trivial.contMDiff_mk_iff.1 ht).2
  have hre : MDiffAt (fun y ↦ (t y).re) x :=
    (Complex.reCLM.contDiff.contMDiff.comp ht' x).mdifferentiableAt (by simp)
  have him : MDiffAt (fun y ↦ (t y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.comp ht' x).mdifferentiableAt (by simp)
  have hs₁ := (hs x).mdifferentiableAt (by simp)
  have hJs₁ := (hJs.clm_bundle_apply hs x).mdifferentiableAt (by simp)
  have hsum : (fun y ↦ complexAction J y (s y) (t y)) =
      (fun y ↦ (t y).re) • s + (fun y ↦ (t y).im) • fun y ↦ J y (s y) := rfl
  rw [trivial_addOneForm_smulRightOneForm_complexStructure_apply_eq_mk θ
      ((ht' x).mdifferentiableAt (by simp)), addOneForm_smulRightOneForm_apply, hsum,
    cov.isCovariantDerivativeOnUniv.add (hre.smul_section hs₁) (him.smul_section hJs₁),
    add_apply, cov.isCovariantDerivativeOnUniv.leibniz_apply hs₁ hre,
    cov.isCovariantDerivativeOnUniv.leibniz_apply hJs₁ him,
    covariantDerivative_clm_apply_of_hom_eq_zero cov cov ((hJs x).mdifferentiableAt (by simp)) hs₁
      (congrFun hJpar x)]
  simp only [complexAction_apply, map_add, map_smul, hJJ]
  module

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffCovariantDerivative cov ∞]

/-- **Rigidity of the projected Seiberg–Witten equations on the trivial line.** Let `(M, g, j)` be a
compact Riemannian four-manifold with an orthogonal almost complex structure, compatible with the
orientation `o`, whose Kähler form `ω` is closed. Let `∇` be a metric connection on `V`, `J` a
parallel skew complex structure of `V`, and `u` a unit section with `∇*∇ u + R u = 0`, where `R`
commutes with `J` on `u`, `|∇u| ≤ c₀` and `|R| ≤ K`. For a real one-form `θ` let `∇_θ` be the
connections `∇ + θ ⊗ J` on `V` and `d + i θ` on the trivial complex line.

Let `f`, `g` be smooth functions and `β` a smooth section of `V` orthogonal to `u` and `J u`, and
write `α = f + i g`, `χ = f u + g J u + β`. Suppose that

* `|α|² ≤ 1 + K₁ / r`;
* `∇_θ*∇_θ χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`;
* `|∂bar_θ α| ≤ |∇_θ β|`;
* `⟨ω, -dθ⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

and that `r` is large against `c ≥ 2 dim(M) c₀ + K, dim(M)` and `K₁`. Then `β = 0`, `|α| = 1` and
`∇_θ α = 0` everywhere. -/
theorem eq_zero_and_norm_eq_one_of_roughLaplacian_add_eq_zero
    (o : Manifold.Orientation I M (Fin (2 + 2))) {j : SmoothAlmostComplexStructure I M}
    (hjo : j.IsCompatibleOrientation o)
    (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
    (hcov : cov.IsMetricCompatible)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJpar : cov.hom cov J = 0) (hJskew : ∀ y (s t : V y), ⟪J y s, t⟫ = -⟪s, J y t⟫)
    (hJJ : ∀ x (s : V x), J x (J x s) = -s)
    (hu : CMDiff ∞ (T% u)) (hu₁ : ∀ x, ‖u x‖ = 1)
    (hRJ : ∀ x, R x (J x (u x)) = J x (R x (u x)))
    (hcan : ∀ x, cov.roughLaplacian (leviCivitaConnection I M) u x + R x (u x) = 0)
    (hc₀ : ∀ x, ‖cov u x‖ ≤ c₀) (hR : ∀ x, ‖R x‖ ≤ K)
    (hc : 2 * finrank ℝ E * c₀ + K ≤ c) (hcE : finrank ℝ E ≤ c)
    (hK₁ : 0 ≤ K₁) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K₁) ≤ r)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hβ : CMDiff ∞ (T% β))
    (huβ : ∀ x, ⟪u x, β x⟫ = 0) (hJuβ : ∀ x, ⟪J x (u x), β x⟫ = 0)
    (hsup : ∀ x, f x ^ 2 + g x ^ 2 ≤ 1 + K₁ / r)
    (heq : ∀ x,
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M)
          (f • u + g • (fun y ↦ J y (u y)) + β) x +
        (r / 4 * (‖f x • u x + g x • J x (u x) + β x‖ ^ 2 - 1)) •
          (f x • u x + g x • J x (u x) + β x) + (r / 2) • β x +
        R x (f x • u x + g x • J x (u x) + β x) = 0)
    (hdirac : ∀ x, ‖(∇ₗ[θ]).covariantDBar (Trivial.complexStructure M) j
        (fun y ↦ (⟨f y, g y⟩ : ℂ)) x‖ ≤
      √((cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative β β x))
    (hcurv : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (-mextDeriv θ.val x) / 2 =
      r / 8 * (1 - (f x ^ 2 + g x ^ 2) + ‖β x‖ ^ 2)) (x : M) :
    β x = 0 ∧ f x ^ 2 + g x ^ 2 = 1 ∧ (∇ₗ[θ]) (fun y ↦ (⟨f y, g y⟩ : ℂ)) x = 0 := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have hα : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ (⟨f y, g y⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hf.prodMk_space hg)
  have hαn (y : M) : ‖(⟨f y, g y⟩ : ℂ)‖ ^ 2 = f y ^ 2 + g y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  -- The action is complex multiplication, so `|s ⊗ z| = |s| |z|`.
  have hTn (y : M) (s : V y) (z : ℂ) : ‖complexAction J y s z‖ = ‖s‖ * ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), complexAction_apply,
      norm_smul_add_smul_apply_sq_of_skew_of_sq_neg_id (hJskew y) (hJJ y), mul_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  -- `F = -dθ` is exact, so its pairing with `[ω]` vanishes.
  set G : SmoothForm I M ℝ 2 := mextDerivₗ I 1 (-θ)
  have hGe : G ∈ exactForms I M 2 := by rw [exactForms_succ]; exact ⟨_, rfl⟩
  have hGv : G.val = -mextDeriv θ.val := by ext1 y; simp [G, mextDerivₗ_apply]
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_and_norm_eq_one_of_bilinear (T := complexAction J)
    (R := R) (u := u) (β := β) (α := fun y ↦ (⟨f y, g y⟩ : ℂ))
    (contMDiff_complexAction hJs) (covariantDerivative_complexAction θ hJs hJpar hJJ)
    (isHermitianLine_trivial_addOneForm_smulRightOneForm θ)
    (by rw [lineCurvatureForm_trivial_addOneForm_smulRightOneForm, hGv]) o hjo hω
    (hcov.addOneForm_smulRightOneForm θ hJskew) hu (Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, hα⟩)
    hβ (fun y s z ↦ (hTn y s z).le) (fun y z ↦ by rw [hTn, hu₁, one_mul])
    (fun y z ↦ by simp [complexAction_apply, inner_add_left, real_inner_smul_left, huβ, hJuβ])
    hc₀ hR hc hcE hK₁ hrK
    (fun y ↦ by
      have h := hcan y
      rw [add_eq_zero_iff_eq_neg] at h
      simp [complexAction_apply, h, hRJ])
    (fun y ↦ by rw [hαn]; exact hsup y) heq hdirac (fun y ↦ by rw [hαn, hGv]; exact hcurv y)
    (by rw [(deRhamCohomology.mk_eq_zero_iff I 2 _).2 hGe]; simp) x
  exact ⟨h₁, by rw [← hαn, h₂, one_pow], h₃⟩

end TauCeti.SeibergWitten
