/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.CanonicalPair
public import TauCeti.Analysis.PDE.SeibergWitten.VacuumRigidity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Trivial
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler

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

The curvature `-dθ` of the trivial line is exact, so its pairing with `[ω]` vanishes, and the
rigidity theorem
`TauCeti.SeibergWitten.`
`norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos`
applies. Its hypotheses are the differential inequality for `|β|²`, which is
`neg_laplaceBeltrami_norm_sq_div_two_add_le_complement_of_roughLaplacian_add_eq_zero`, and the
Kähler identity `∫ |∇_θ α|² = 2 ∫ |∂bar_θ α|² + ∫ ⟨ω, -dθ⟩ |α|²`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle CovariantDerivative Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (θ : SmoothForm I M ℝ 1) {J R : Π x : M, V x →L[ℝ] V x}
  {u β : Π x : M, V x} {f g : M → ℝ} {r c₀ c K K₁ : ℝ}

/-- The connection `d + i θ` on the trivial complex line. -/
local notation "∇ₗ[" θ "]" =>
  CovariantDerivative.addOneForm (CovariantDerivative.trivial (I := I) (M := M) ℂ)
    (smulRightOneForm θ (Trivial.complexStructure M))

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Hilbert–Schmidt norm of a real linear map is at most `c` times its operator norm, for `c` at
least the dimension of the source. -/
private theorem sqrt_hilbertSchmidtInner_self_le (hcE : finrank ℝ E ≤ c) {x : M}
    (D : TangentSpace I x →L[ℝ] ℂ) : √(D.hilbertSchmidtInner D) ≤ c * ‖D‖ := by
  have hc : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have hn : (finrank ℝ E : ℝ) ≤ c ^ 2 := by
    have : (finrank ℝ E : ℝ) ≤ (finrank ℝ E : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    nlinarith
  refine Real.sqrt_le_iff.2 ⟨by have := hc.trans hcE; positivity, ?_⟩
  rw [ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm, mul_pow]
  exact D.sq_hilbertSchmidtNorm_le_finrank_mul_sq_norm.trans (by gcongr; exact hn)

omit [∀ x, InnerProductSpace ℝ (V x)] in
/-- **Rigidity of the vacuum on the trivial line**: the large-parameter rigidity theorem for the
connection `d + i θ` on the trivial complex line, whose curvature is exact. -/
private theorem norm_eq_zero_and_norm_eq_one_of_trivial
    (o : Manifold.Orientation I M (Fin (2 + 2))) {j : SmoothAlmostComplexStructure I M}
    (hjo : j.IsCompatibleOrientation o)
    (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
    (hcE : finrank ℝ E ≤ c) (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK₁ : 0 ≤ K₁)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K₁) ≤ r) {α : M → ℂ} (hα : ContMDiff I 𝓘(ℝ, ℂ) ∞ α)
    (hβ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2) {Dβ : M → ℝ} (hDβ : Continuous Dβ)
    (hsup : ∀ x, ‖α x‖ ^ 2 ≤ 1 + K₁ / r)
    (hW : ∀ x, -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + Dβ x ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
        c * ‖β x‖ * (‖(∇ₗ[θ]) α x‖ + ‖β x‖))
    (hdirac : ∀ x, ‖(∇ₗ[θ]).covariantDBar (Trivial.complexStructure M) j α x‖ ≤ Dβ x)
    (hcurv : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (-mextDeriv θ.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2)) (x : M) :
    ‖β x‖ = 0 ∧ ‖α x‖ = 1 ∧ (∇ₗ[θ]) α x = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hαs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y ↦ TotalSpace.mk' ℂ (E := Trivial M ℂ) y (α y)) :=
    Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, hα⟩
  have hc0 : 0 ≤ c := (Nat.cast_nonneg _).trans hcE
  have hω' := (SmoothForm.isClosed_def _).1 hω
  -- `F = -dθ` is exact, so its pairing with `[ω]` vanishes.
  set G : SmoothForm I M ℝ 2 := mextDerivₗ I 1 (-θ)
  have hGe : G ∈ exactForms I M 2 := by rw [exactForms_succ]; exact ⟨_, rfl⟩
  have hG : G ∈ closedForms I M 2 := exactForms_le_closedForms I 2 hGe
  have hGv (y : M) : G.val y = -mextDeriv θ.val y := by simp [G, mextDerivₗ_apply]
  have hG₀ : deRhamCohomology.mk I 2 ⟨G, hG⟩ = 0 := (deRhamCohomology.mk_eq_zero_iff I 2 _).2 hGe
  -- The Kähler identity `∫ |∇_θ α|² = 2 ∫ |∂bar_θ α|² + ∫ ⟨ω, -dθ⟩ |α|²`.
  have hkahler := (isHermitianLine_trivial_addOneForm_smulRightOneForm θ
    ).integral_innerCovariantDerivative_add_integral_eq_two_mul_integral o hjo
      (Subtype.ext (by rw [mextDerivₗ_apply]; exact hω')) hαs
  rw [lineCurvatureForm_trivial_addOneForm_smulRightOneForm] at hkahler
  have hsq {a : ℝ} (ha : 0 ≤ a) : ‖√a‖ ^ 2 = a := by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha]
  have key := norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos
    (α := α) (β := β) (Dα := fun x ↦ √((∇ₗ[θ]).innerCovariantDerivative α α x)) (Dβ := Dβ)
    (Dbar := fun x ↦ √(((∇ₗ[θ]).covariantDBar (Trivial.complexStructure M) j α x
      ).hilbertSchmidtInner ((∇ₗ[θ]).covariantDBar (Trivial.complexStructure M) j α x)))
    (F := G) (c := c) o hr8 hcr hK₁ hrK (hα.continuous.norm.pow 2) hβ ?_ (hDβ.norm.pow 2) hsup
    (fun y ↦ ?_) (fun y ↦ ?_) ((mem_compactlySupportedClosedForms I).2
      ⟨(mem_compactlySupportedForms I).2 (HasCompactSupport.of_compactSpace _),
        (mem_closedForms I _).2 hω'⟩)
    (SmoothForm.mem_selfDualForms.2 hjo.hodgeStar_kahlerTwoForm) hG
    (fun y ↦ by rw [hGv]; exact hcurv y) ?_ (by rw [hG₀]; simp)
  · obtain ⟨h₁, -, h₂, h₃⟩ := key.1 x
    rw [norm_eq_zero, Real.sqrt_eq_zero (innerCovariantDerivative_self_nonneg _ α x)] at h₁
    exact ⟨h₂, h₃, (innerCovariantDerivative_self_eq_zero_iff _ α x).1 h₁⟩
  · simp only [norm_sqrt_innerCovariantDerivative_self_sq]
    exact ((∇ₗ[θ]).contMDiff_innerCovariantDerivative hαs hαs).continuous
  · rw [Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (hW y).trans ?_
    gcongr
    exact norm_le_sqrt_innerCovariantDerivative _ _ _
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (sqrt_hilbertSchmidtInner_self_le hcE _).trans ?_
    gcongr
    exact (hdirac y).trans ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _)))
  · simp only [norm_sqrt_innerCovariantDerivative_self_sq,
      hsq (ContinuousLinearMap.hilbertSchmidtInner_self_nonneg _), hGv, map_neg, neg_mul,
      MeasureTheory.integral_neg]
    linarith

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

and that `r` is large against `c ≥ 4 dim(M) c₀ + K, dim(M)` and `K₁`. Then `β = 0`, `|α| = 1` and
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
    (hc : 4 * finrank ℝ E * c₀ + K ≤ c) (hcE : finrank ℝ E ≤ c)
    (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK₁ : 0 ≤ K₁) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K₁) ≤ r)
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
  have hL (y : M) (w : TangentSpace I y) : (∇ₗ[θ]) (fun y ↦ (⟨f y, g y⟩ : ℂ)) y w =
      ⟨mvfderiv I f y w - θ.val y ![w] * g y, mvfderiv I g y w + θ.val y ![w] * f y⟩ := by
    have hd := (hα y).mdifferentiableAt (by simp)
    have h₁ : mvfderiv I f y w = _ := Complex.reCLM.mvfderiv_comp_apply hd w
    have h₂ : mvfderiv I g y w = _ := Complex.imCLM.mvfderiv_comp_apply hd w
    rw [trivial_addOneForm_smulRightOneForm_complexStructure_apply, h₁, h₂]
    apply Complex.ext <;> simp
    ring
  have hW (y : M) :=
    (neg_laplaceBeltrami_norm_sq_div_two_add_le_complement_of_roughLaplacian_add_eq_zero
      θ hcov hJs hJpar hJskew hu hf hg hβ (hJJ y) (hRJ y) (hu₁ y) (huβ y) (hJuβ y) (hc₀ y) (hR y)
      (hcan y) (heq y) (hL y)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by positivity))
  obtain ⟨h₁, h₂, h₃⟩ := norm_eq_zero_and_norm_eq_one_of_trivial θ o hjo hω hcE hr8 hcr hK₁ hrK hα
    (β := β) (by simpa only [real_inner_self_eq_norm_sq] using
      (ContMDiff.inner_bundle hβ hβ).of_le (by simp))
    (contMDiff_innerCovariantDerivative (cov.addOneForm (smulRightOneForm θ J)) hβ hβ
      ).continuous.sqrt
    (fun y ↦ by rw [hαn]; exact hsup y)
    (fun y ↦ by
      rw [Real.sq_sqrt (innerCovariantDerivative_self_nonneg _ β y), hαn]; exact hW y)
    hdirac (fun y ↦ by rw [hαn]; exact hcurv y) x
  exact ⟨norm_eq_zero.1 h₁, by rw [← hαn, h₂, one_pow], h₃⟩

end TauCeti.SeibergWitten
