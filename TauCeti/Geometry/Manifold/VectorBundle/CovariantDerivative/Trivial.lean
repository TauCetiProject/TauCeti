/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The canonical connection on a trivial bundle

Ordinary differentiation gives a connection on the trivial bundle `M × F`. It commutes with
constant continuous linear maps `L : F → G` (`CovariantDerivative.trivial_comp_apply`), so, for
instance, multiplication by `i` is parallel on `M × ℂ`. Combining it with a tangent connection
through `CovariantDerivative.hom` gives the induced connection on fixed-coefficient covector
fields. This allows comparison of covariant differentiation with the ordinary exterior
derivative, without choosing a frame for the tangent bundle.

On the trivial line bundle, every connection is `d + ω` for the connection form `ω = ∇ 1`
(`CovariantDerivative.apply_eq_mvfderiv_add_smul_one`). On a Riemannian manifold, the connection
`d + ⟪Y, ·⟫` (`CovariantDerivative.trivialAddInner`) has connection form metric-dual to a vector
field `Y`; it is compatible with the standard fibre metric only for `Y = 0`
(`CovariantDerivative.isMetricCompatible_trivialAddInner_iff`), where it is the flat connection
`d`, which is metric for any inner product on the fibre
(`CovariantDerivative.isMetricCompatible_trivial`). On the trivial complex line, a connection
compatible with the real fibre metric commutes with multiplication by `i`
(`CovariantDerivative.IsMetricCompatible.apply_I_smul`), and is therefore compatible with the
standard Hermitian metric, `d⟪σ, τ⟫_ℂ = ⟪∇σ, τ⟫_ℂ + ⟪σ, ∇τ⟫_ℂ`
(`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_complex`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 4
  (connections on trivial bundles and induced connections).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The canonical connection on the trivial bundle: its covariant derivative is the ordinary
manifold derivative, with values read in the fixed coefficient space. -/
def trivial : CovariantDerivative I F (Bundle.Trivial M F) where
  toFun := mvfderiv I
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ τ x hσ hτ _
      rw [Trivial.mdifferentiableAt_section_iff] at hσ hτ
      exact mvfderiv_add hσ hτ
    leibniz := by
      intro σ f x hσ hf _
      rw [Trivial.mdifferentiableAt_section_iff] at hσ
      exact mvfderiv_smul hf hσ }

/-- The canonical trivial-bundle connection evaluates as ordinary differentiation. -/
@[simp]
theorem trivial_apply (σ : M → F) (x : M) :
    trivial (I := I) F σ x = mvfderiv I σ x := (rfl)

variable {F} in
/-- **The flat connection commutes with constant linear maps.** For a section `t : M → F` of
`M × F` differentiable at `x` and a fixed continuous linear map `L : F → G`, the flat connections
`d` of `M × F` and `M × G` satisfy `d (L ∘ t) = L (d t)` at `x`. For `F = G = ℂ` over `ℝ` and `L`
multiplication by `i`, this says that the complex structure of `M × ℂ` is parallel. -/
theorem trivial_comp_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {t : Π x : M, Bundle.Trivial M F x} {x : M}
    (ht : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F (E := Bundle.Trivial M F) y (t y)) x)
    (L : F →L[𝕜] G) (v : TangentSpace I x) :
    trivial G (L ∘ t) x v = L (trivial F t x v) := by
  rw [Bundle.Trivial.mdifferentiableAt_section_iff] at ht
  simpa only [trivial_apply] using L.mvfderiv_comp_apply ht v

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}

/-- The canonical connection on a real trivial bundle is `C^n` on every open set: it sends
sections which are `C^(n + 1)` there to derivatives which are `C^n` there. Unlike
`CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen`, this needs no Hausdorff
hypothesis, since the derivative of a section at a point only depends on the section near it. -/
theorem contMDiffCovariantDerivativeOn_trivial {u : Set M} (hu : IsOpen u) :
    ContMDiffCovariantDerivativeOn F n (trivial (I := I) (M := M) F).toFun u where
  contMDiff {σ} hσ x hx := by
    have hf : ContMDiffAt I 𝓘(ℝ, F) (n + 1) σ x := by
      simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using hσ.contMDiffAt (hu.mem_nhds hx)
    exact hf.contMDiffAt_totalSpaceMk_mvfderiv.contMDiffWithinAt

/-- The canonical connection on a real trivial bundle is `C^n` at every regularity order. -/
instance : ContMDiffCovariantDerivative (trivial (I := I) (M := M) F) n where
  contMDiff := contMDiffCovariantDerivativeOn_trivial isOpen_univ

end CovariantDerivative

namespace CovariantDerivative

/-! ### Connections on the trivial line bundle -/

section TrivialLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Connections on the trivial line.** Every connection on the trivial line bundle is
`d + ω` with the connection form `ω = ∇ 1`: on a section `σ` differentiable at `x`,
`∇ σ x = dσ_x + σ x ∇ 1 x`. -/
theorem apply_eq_mvfderiv_add_smul_one (cov : CovariantDerivative I ℝ (Bundle.Trivial M ℝ))
    {σ : M → ℝ} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ) σ x) :
    cov σ x = mvfderiv I σ x + σ x • cov (1 : M → ℝ) x := by
  have h := cov.isCovariantDerivativeOnUniv.leibniz (σ := (1 : M → ℝ))
    (Trivial.mdifferentiableAt_mk_const 1) hσ
  rw [Trivial.smul_one] at h
  rw [h, add_comm]
  congr 1
  ext v
  simp only [ContinuousLinearMap.smulRight_apply, Pi.one_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact mul_one _

/-- The canonical connection `d` on a trivial bundle whose fibre is a finite-dimensional real
inner product space is compatible with the constant fibre metric:
`d⟪σ, τ⟫ = ⟪dσ, τ⟫ + ⟪σ, dτ⟫`. -/
theorem isMetricCompatible_trivial [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    (trivial (I := I) (M := M) F).IsMetricCompatible := by
  rw [isMetricCompatible_iff]
  rintro x X σ τ - hσ hτ
  simpa only [trivial_apply] using TauCeti.mvfderiv_inner_apply (𝕜 := ℝ)
    (Trivial.mdifferentiableAt_section_iff.1 hσ) (Trivial.mdifferentiableAt_section_iff.1 hτ) (X x)

/-- **Metric connections on the trivial complex line commute with `i`.** A connection on the
trivial line `M × ℂ` which is compatible with the standard real fibre metric `Re (conj z w)`
satisfies `∇ (i σ) = i ∇ σ` on sections differentiable at the point: its connection form, the
value of `∇` on constant sections, is skew-adjoint on the real plane `ℂ`, hence multiplication by
an imaginary number. -/
theorem IsMetricCompatible.apply_I_smul
    {cov : CovariantDerivative I ℂ (Bundle.Trivial M ℂ)} (hcov : cov.IsMetricCompatible)
    {σ : M → ℂ} {x : M} (hσ : MDifferentiableAt I 𝓘(ℝ, ℂ) σ x) (v : TangentSpace I x) :
    cov (Complex.I • σ) x v = Complex.I • cov σ x v := by
  -- Metric compatibility for constant sections: the connection form is skew-adjoint, so it acts
  -- on the constant section `i` as `i` times its action on the constant section `1`.
  have hconst (c d : ℂ) :
      inner ℝ (cov (fun _ ↦ c) x v) d + inner ℝ c (cov (fun _ ↦ d) x v) = 0 :=
    hcov.inner_apply_add_inner_apply_eq_zero_of_eventuallyEq_const
      (Trivial.mdifferentiableAt_mk_const c) (Trivial.mdifferentiableAt_mk_const d)
      (c := inner ℝ c d) Filter.EventuallyEq.rfl v
  have h11 := hconst 1 1
  have hII := hconst Complex.I Complex.I
  have h1I := hconst 1 Complex.I
  simp only [Complex.inner] at h11 hII h1I
  have hB : cov (fun _ ↦ Complex.I) x v = Complex.I * cov (fun _ ↦ 1) x v := by
    apply Complex.ext <;> simp at h11 hII h1I ⊢ <;> linarith
  -- Decompose `σ = re σ • 1 + im σ • i` and `i σ = -im σ • 1 + re σ • i`, and apply the Leibniz
  -- rule.
  have hre : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (σ y).re) x :=
    Complex.reCLM.mdifferentiableAt.comp x hσ
  have him : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (σ y).im) x :=
    Complex.imCLM.mdifferentiableAt.comp x hσ
  have hdec : (σ : Π y : M, Trivial M ℂ y) = (fun y ↦ (σ y).re) • (fun _ ↦ (1 : ℂ)) +
      (fun y ↦ (σ y).im) • (fun _ ↦ Complex.I) := by
    funext y; simp
  have hdecI : (Complex.I • σ : Π y : M, Trivial M ℂ y) =
      (-fun y ↦ (σ y).im) • (fun _ ↦ (1 : ℂ)) + (fun y ↦ (σ y).re) • (fun _ ↦ Complex.I) := by
    funext y; apply Complex.ext <;> simp
  have hc := cov.isCovariantDerivativeOnUniv
  rw [hdecI]
  conv_rhs => rw [hdec]
  rw [hc.add (hre.smul_section (Trivial.mdifferentiableAt_mk_const 1))
      (him.smul_section (Trivial.mdifferentiableAt_mk_const _)),
    hc.add (him.neg.smul_section (Trivial.mdifferentiableAt_mk_const 1))
      (hre.smul_section (Trivial.mdifferentiableAt_mk_const _)),
    hc.leibniz (Trivial.mdifferentiableAt_mk_const _) hre,
    hc.leibniz (Trivial.mdifferentiableAt_mk_const _) him,
    hc.leibniz (Trivial.mdifferentiableAt_mk_const _) him.neg,
    hc.leibniz (Trivial.mdifferentiableAt_mk_const _) hre]
  simp only [Pi.neg_apply, mvfderiv_neg, add_apply, smul_apply, neg_apply, neg_smul,
    ContinuousLinearMap.smulRight_apply, Complex.real_smul, smul_eq_mul, mul_one, hB]
  -- The two sides differ by a multiple of `i ^ 2 + 1`.
  linear_combination
    (-((σ x).im * cov (fun _ ↦ 1) x v + mvfderiv I (fun y ↦ (σ y).im) x v)) * Complex.I_sq

/-- **Hermitian connections on the trivial complex line.** A connection on the trivial line
`M × ℂ` which is compatible with the standard real fibre metric `Re (conj z w)` is compatible with
the standard Hermitian metric `conj z w`: `d⟪σ, τ⟫_ℂ = ⟪∇σ, τ⟫_ℂ + ⟪σ, ∇τ⟫_ℂ`. The real part of
this identity is metric compatibility, and its imaginary part is metric compatibility for the pair
`(i σ, τ)`, since `∇` commutes with `i` (`CovariantDerivative.IsMetricCompatible.apply_I_smul`). -/
theorem IsMetricCompatible.mvfderiv_inner_complex
    {cov : CovariantDerivative I ℂ (Bundle.Trivial M ℂ)} (hcov : cov.IsMetricCompatible)
    {σ τ : M → ℂ} {x : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, ℂ) σ x) (hτ : MDifferentiableAt I 𝓘(ℝ, ℂ) τ x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
      inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v) := by
  have hIσ : MDifferentiableAt I 𝓘(ℝ, ℂ) (Complex.I • σ) x :=
    (mdifferentiableAt_const (c := Complex.I)).mul hσ
  -- Metric compatibility for the pairs `(σ, τ)` and `(i σ, τ)`, along the constant field `v`.
  have h₁ := hcov.mvfderiv_inner_eq (fun _ ↦ v)
    (Trivial.mdifferentiableAt_section_iff.2 hσ) (Trivial.mdifferentiableAt_section_iff.2 hτ)
  have h₂ := hcov.mvfderiv_inner_eq (fun _ ↦ v)
    (Trivial.mdifferentiableAt_section_iff.2 hIσ) (Trivial.mdifferentiableAt_section_iff.2 hτ)
  beta_reduce at h₁ h₂
  rw [TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hσ hτ] at h₁
  rw [TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hIσ hτ, hcov.apply_I_smul hσ,
    TauCeti.mvfderiv_const_smul_field] at h₂
  rw [TauCeti.mvfderiv_inner_apply (𝕜 := ℂ) hσ hτ]
  -- Compare real and imaginary parts: `Re ⟪z, w⟫_ℂ = ⟪z, w⟫_ℝ` and `Im ⟪z, w⟫_ℂ = ⟪i z, w⟫_ℝ`.
  apply Complex.ext
  · simp only [TauCeti.inner_real_eq_re_inner ℂ, RCLike.re_to_complex] at h₁
    simpa only [Complex.add_re] using h₁
  · simp only [Pi.smul_apply, smul_apply,
      ← TauCeti.im_inner_eq_real_inner_I_smul] at h₂
    simpa only [Complex.add_im] using h₂

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The connection `d + ⟪Y, ·⟫` on the trivial line bundle, whose connection form is the one-form
metric-dual to the vector field `Y`: `∇ σ = dσ + σ ⟪Y, ·⟫`
(`CovariantDerivative.trivialAddInner_apply`). Every connection on the trivial line agrees with
one of these on differentiable sections (`CovariantDerivative.apply_eq_mvfderiv_add_smul_one`). -/
def trivialAddInner (Y : Π x : M, TangentSpace I x) :
    CovariantDerivative I ℝ (Bundle.Trivial M ℝ) :=
  (trivial ℝ).addOneForm fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (Y x))

@[simp]
theorem trivialAddInner_apply (Y : Π x : M, TangentSpace I x) (σ : M → ℝ) (x : M) :
    trivialAddInner Y σ x = mvfderiv I σ x + σ x • innerSL ℝ (Y x) := by
  rw [trivialAddInner, addOneForm_apply, trivial_apply,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- For `Y = 0`, `d + ⟪Y, ·⟫` is the flat connection `d`. -/
@[simp]
theorem trivialAddInner_zero : trivialAddInner (0 : Π x : M, TangentSpace I x) = trivial ℝ := by
  ext σ x : 3
  rw [trivialAddInner_apply, trivial_apply, Pi.zero_apply, map_zero, smul_zero, add_zero]

/-- The connection form of `d + ⟪Y, ·⟫` is `⟪Y, ·⟫`. -/
theorem trivialAddInner_one (Y : Π x : M, TangentSpace I x) (x : M) :
    trivialAddInner Y (1 : M → ℝ) x = innerSL ℝ (Y x) := by
  rw [trivialAddInner_apply, Pi.one_def, mvfderiv_const, zero_add]
  simp

variable [IsManifold I ∞ M]

/-- The connection `d + ⟪Y, ·⟫` is compatible with the standard fibre metric of the trivial line
bundle exactly when `Y = 0`: on a line, the only skew-adjoint connection form is zero. -/
theorem isMetricCompatible_trivialAddInner_iff (Y : Π x : M, TangentSpace I x) :
    (trivialAddInner Y).IsMetricCompatible ↔ Y = 0 := by
  rw [isMetricCompatible_iff]
  constructor
  · intro h
    funext x
    refine ext_inner_left ℝ fun v ↦ ?_
    have hv := h (X := FiberBundle.extend E v) (FiberBundle.mdifferentiableAt_extend I E v)
      (σ := (1 : M → ℝ)) (τ := (1 : M → ℝ)) (Trivial.mdifferentiableAt_mk_const 1)
      (Trivial.mdifferentiableAt_mk_const 1)
    simp only [trivialAddInner_one, innerSL_apply_apply, FiberBundle.extend_apply_self,
      Pi.one_apply, Real.inner_apply, mul_one, one_mul] at hv
    rw [mvfderiv_const, zero_apply] at hv
    rw [Pi.zero_apply, inner_zero_right, real_inner_comm]
    linarith
  · rintro rfl
    rw [trivialAddInner_zero, ← isMetricCompatible_iff]
    exact isMetricCompatible_trivial

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The connection `d + ⟪Y, ·⟫` is smooth for a smooth vector field `Y`. -/
instance (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffCovariantDerivative (trivialAddInner (Y : Π x : M, TangentSpace I x)) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hf : ContMDiff I 𝓘(ℝ) (∞ + 1) σ := (Trivial.contMDiff_mk_iff.1 hσ).2
    have hY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (innerSL ℝ (Y x))) :=
      fun x ↦ ContMDiffWithinAt.innerSL_bundle (I := I) (F := E)
        (V := fun x : M ↦ TangentSpace I x) (Y.contMDiff x)
    have h := hf.contMDiff_totalSpaceMk_mvfderiv.add_section
      ((hf.of_le (by simp)).smul_section hY)
    convert h using 3 with x
    rw [trivialAddInner_apply, Pi.add_apply, Pi.smul_apply']

end TrivialLine

end CovariantDerivative
