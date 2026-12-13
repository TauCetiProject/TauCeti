/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
import TauCeti.Dynamics.HyperbolicSet.Conjugacy
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# Hyperbolicity does not depend on the metric

Let `Λ` carry a hyperbolic splitting of a `C¹` diffeomorphism `f`, with constants `C` and `λ`,
for the norms `|·|` of the installed Riemannian metric on the tangent bundle, and let `g` be a
second Riemannian metric, with norms `|v|_g = √(g_x(v, v))`, such that `|v|_g ≤ K₁|v|` and
`|v| ≤ K₂|v|_g` on the tangent spaces over `Λ`. If `f⁻¹` maps `Λ` into itself, the same subspaces
form a hyperbolic splitting for `g` with constants `CK₁K₂` and `λ`
(`TauCeti.HyperbolicSplitting.changeMetric`). The same holds for a hyperbolic splitting of a flow
over an invariant set, with constants `CK₁K₂` and `κ`
(`TauCeti.FlowHyperbolicSplitting.changeMetric`).

Two continuous Riemannian metrics on the tangent bundle are uniformly equivalent over a compact set
(`Bundle.RiemannianMetric.exists_sqrt_inner_le_mul_norm_and_norm_le_mul_sqrt_inner`), so a
hyperbolic set of a flow for one continuous Riemannian metric is a hyperbolic set for every other
one, with the same splitting (`TauCeti.IsFlowHyperbolicSet.of_riemannianMetric`). For a
diffeomorphism this is the case of the identity conjugacy in
`TauCeti.IsHyperbolicSet.image_of_semiconj` (`TauCeti.IsHyperbolicSet.of_riemannianMetric`). The
same holds for Anosov diffeomorphisms and Anosov flows.

The second metric `g` is a bare `Bundle.RiemannianMetric`, installed with
`letI : RiemannianBundle _ := ⟨g⟩` in the conclusions.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- A bound `|w| ≤ C c |v|` for the installed norms gives `|w|_g ≤ C K₁ K₂ c |v|_g` for the norms
`|·|_g` of a second metric `g`, when `|w|_g ≤ K₁|w|` and `|v| ≤ K₂|v|_g`. -/
private theorem norm_le_of_norm_le (g : RiemannianMetric (TangentSpace I : M → Type _))
    {x y : M} {v : TangentSpace I x} {w : TangentSpace I y} {C c K₁ K₂ : ℝ} (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hK₁ : 0 ≤ K₁) (h₁ : Real.sqrt (g.inner y w w) ≤ K₁ * ‖w‖)
    (h₂ : ‖v‖ ≤ K₂ * Real.sqrt (g.inner x v v)) (h : ‖w‖ ≤ C * c * ‖v‖) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩; ‖w‖) ≤
      C * K₁ * K₂ * c * (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩; ‖v‖) := by
  rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g]
  calc _ ≤ K₁ * ‖w‖ := h₁
    _ ≤ K₁ * (C * c * (K₂ * Real.sqrt (g.inner x v v))) := by gcongr; exact h.trans (by gcongr)
    _ = C * K₁ * K₂ * c * Real.sqrt (g.inner x v v) := by ring

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- A hyperbolic splitting for the installed Riemannian metric is a hyperbolic splitting for a
second metric `g`, with the same subspaces and rate and with constant `CK₁K₂`, when
`|v|_g ≤ K₁|v|` and `|v| ≤ K₂|v|_g` on the tangent spaces over `Λ`, where
`|v|_g = √(g_x(v, v))`, and `f⁻¹` maps `Λ` into itself. -/
def changeMetric (S : HyperbolicSplitting I f Λ) (hsymm : MapsTo f.symm Λ Λ)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂)
    (h₁ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ K₁ * ‖v‖)
    (h₂ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖v‖ ≤ K₂ * Real.sqrt (g.inner x v v)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    HyperbolicSplitting I f Λ :=
  -- The structure is built with `@` so that the fields of `S` are read with the installed metric.
  @HyperbolicSplitting.mk _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ (S.C * K₁ * K₂) S.rate S.stable S.unstable
    S.mapsTo (by have := S.C_pos; positivity) S.rate_pos S.rate_lt_one S.isCompl S.map_stable
    S.map_unstable
  (fun x n v hv ↦ norm_le_of_norm_le g S.C_pos.le (pow_nonneg S.rate_pos.le n) hK₁.le
    (h₁ _ (S.mapsTo.iterate n x.property) _) (h₂ x x.property v) (S.norm_stable_le x n v hv))
  (fun x n v hv ↦ norm_le_of_norm_le g S.C_pos.le (pow_nonneg S.rate_pos.le n) hK₁.le
    (h₁ _ (hsymm.iterate n x.property) _) (h₂ x x.property v) (S.norm_unstable_le x n v hv))

section changeMetric

variable (S : HyperbolicSplitting I f Λ) (hsymm : MapsTo f.symm Λ Λ)
  (g : RiemannianMetric (TangentSpace I : M → Type _)) {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
  (h₁ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ K₁ * ‖v‖)
  (h₂ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖v‖ ≤ K₂ * Real.sqrt (g.inner x v v))

/-- The splitting for the second metric has the constant `CK₁K₂`. -/
@[simp]
theorem changeMetric_C :
    @HyperbolicSplitting.C _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.changeMetric hsymm g hK₁ hK₂ h₁ h₂) = S.C * K₁ * K₂ := by
  rfl

/-- The splitting for the second metric has the rate of `S`. -/
@[simp]
theorem changeMetric_rate :
    @HyperbolicSplitting.rate _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.changeMetric hsymm g hK₁ hK₂ h₁ h₂) = S.rate := by
  rfl

/-- The splitting for the second metric has the stable subspaces of `S`. -/
@[simp]
theorem changeMetric_stable :
    @HyperbolicSplitting.stable _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.changeMetric hsymm g hK₁ hK₂ h₁ h₂) = S.stable := by
  rfl

/-- The splitting for the second metric has the unstable subspaces of `S`. -/
@[simp]
theorem changeMetric_unstable :
    @HyperbolicSplitting.unstable _ _ _ _ _ I _ _ _ ⟨g⟩ f Λ
      (S.changeMetric hsymm g hK₁ hK₂ h₁ h₂) = S.unstable := by
  rfl

end changeMetric

end HyperbolicSplitting

namespace FlowHyperbolicSplitting

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  {φ : Flow ℝ M} {Λ : Set M}

/-- A hyperbolic splitting of a flow over an invariant set `Λ`, for the installed continuous
Riemannian metric, is a hyperbolic splitting for a second continuous metric `g`, with the same
subspaces and rate and with constant `CK₁K₂`, when `|v|_g ≤ K₁|v|` and `|v| ≤ K₂|v|_g` on the
tangent spaces over `Λ`, where `|v|_g = √(g_x(v, v))`. -/
def changeMetric (S : FlowHyperbolicSplitting I φ Λ) (hinv : IsInvariant φ Λ)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _))
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h₁ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ K₁ * ‖v‖)
    (h₂ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖v‖ ≤ K₂ * Real.sqrt (g.inner x v v)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    haveI := hg
    FlowHyperbolicSplitting I φ Λ :=
  -- The structure is built with `@` so that the fields of `S` are read with the installed metric.
  @FlowHyperbolicSplitting.mk _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ (S.C * K₁ * K₂) S.rate S.stable
    S.unstable (by have := S.C_pos; positivity) S.rate_pos S.stable_eq_bot S.unstable_eq_bot
    S.disjoint_span_generator S.isCompl S.map_stable S.map_unstable
  (fun x hx t ht v hv ↦ norm_le_of_norm_le g S.C_pos.le (Real.exp_pos _).le hK₁.le
    (h₁ _ (hinv t hx) _) (h₂ x hx v) (S.norm_stable_le x hx t ht v hv))
  (fun x hx t ht v hv ↦ norm_le_of_norm_le g S.C_pos.le (Real.exp_pos _).le hK₁.le
    (h₁ _ (hinv (-t) hx) _) (h₂ x hx v) (S.norm_unstable_le x hx t ht v hv))

section changeMetric

variable (S : FlowHyperbolicSplitting I φ Λ) (hinv : IsInvariant φ Λ)
  (g : RiemannianMetric (TangentSpace I : M → Type _))
  (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    IsContinuousRiemannianBundle E (TangentSpace I : M → Type _))
  {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
  (h₁ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, Real.sqrt (g.inner x v v) ≤ K₁ * ‖v‖)
  (h₂ : ∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖v‖ ≤ K₂ * Real.sqrt (g.inner x v v))

/-- The splitting for the second metric has the constant `CK₁K₂`. -/
@[simp]
theorem changeMetric_C :
    @FlowHyperbolicSplitting.C _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.changeMetric hinv g hg hK₁ hK₂ h₁ h₂) = S.C * K₁ * K₂ := by
  rfl

/-- The splitting for the second metric has the rate of `S`. -/
@[simp]
theorem changeMetric_rate :
    @FlowHyperbolicSplitting.rate _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.changeMetric hinv g hg hK₁ hK₂ h₁ h₂) = S.rate := by
  rfl

/-- The splitting for the second metric has the stable subspaces of `S`. -/
@[simp]
theorem changeMetric_stable :
    @FlowHyperbolicSplitting.stable _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.changeMetric hinv g hg hK₁ hK₂ h₁ h₂) = S.stable := by
  rfl

/-- The splitting for the second metric has the unstable subspaces of `S`. -/
@[simp]
theorem changeMetric_unstable :
    @FlowHyperbolicSplitting.unstable _ _ _ _ _ I _ _ _ ⟨g⟩ _ hg φ Λ
      (S.changeMetric hinv g hg hK₁ hK₂ h₁ h₂) = S.unstable := by
  rfl

end changeMetric

end FlowHyperbolicSplitting

variable [IsManifold I 1 M]

/-- **Hyperbolicity does not depend on the metric.** A hyperbolic set of a diffeomorphism for the
installed continuous Riemannian metric is a hyperbolic set for every other continuous Riemannian
metric `g`. -/
theorem IsHyperbolicSet.of_riemannianMetric {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}
    (h : IsHyperbolicSet I f Λ) (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    IsHyperbolicSet I f Λ := by
  -- The identity conjugates `f` to itself. The source and target carry different metrics, so the
  -- instances are passed explicitly: the installed metric on the source and `⟨g⟩` on the target.
  have := h.isContinuousRiemannianBundle
  simpa using @IsHyperbolicSet.image_of_semiconj _ _ _ _ _ _ _ _ _ I _ _ _ _ _ I _ _
    (Diffeomorph.refl I M 1) Λ _ _ _ ⟨g⟩ hg f f h fun _ ↦ rfl

/-- **Being Anosov does not depend on the metric.** An Anosov diffeomorphism for the installed
continuous Riemannian metric is Anosov for every other continuous Riemannian metric `g`. -/
theorem IsAnosov.of_riemannianMetric {f : M ≃ₘ^1⟮I, I⟯ M} (h : IsAnosov I f)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    IsAnosov I f := by
  have hA := h.isHyperbolicSet.of_riemannianMetric g hg
  -- `h` is stated for the installed metric, so it is used before `⟨g⟩` becomes the local instance.
  have := h.compactSpace
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  exact isAnosov_iff.2 ⟨inferInstance, hA⟩

variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] {φ : Flow ℝ M}
  {Λ : Set M}

/-- **Hyperbolicity for flows does not depend on the metric.** A hyperbolic set of a flow for the
installed continuous Riemannian metric is a hyperbolic set for every other continuous Riemannian
metric `g`. -/
theorem IsFlowHyperbolicSet.of_riemannianMetric (h : IsFlowHyperbolicSet I φ Λ)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    haveI := hg
    IsFlowHyperbolicSet I φ Λ := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hK⟩ :=
    g.exists_sqrt_inner_le_mul_norm_and_norm_le_mul_sqrt_inner hg h.isCompact
  have S := h.nonempty_flowHyperbolicSplitting.some.changeMetric h.isInvariant g hg hK₁ hK₂
    (fun x hx v ↦ (hK x hx v).1) fun x hx v ↦ (hK x hx v).2
  -- `h` is stated for the installed metric, so its consequences are extracted before `⟨g⟩`
  -- becomes the local instance; their statements do not involve the metric.
  have hd := h.contMDiff
  have hc := h.isCompact
  have hinv := h.isInvariant
  have hX : ∀ x ∈ Λ, φ.generator I x ≠ 0 := fun _ hx ↦ h.generator_ne_zero hx
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have := hg
  exact S.isFlowHyperbolicSet hd hc hinv hX

/-- **Being an Anosov flow does not depend on the metric.** An Anosov flow for the installed
continuous Riemannian metric is Anosov for every other continuous Riemannian metric `g`. -/
theorem IsAnosovFlow.of_riemannianMetric (h : IsAnosovFlow I φ)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    haveI := hg
    IsAnosovFlow I φ := by
  have hA := h.isFlowHyperbolicSet.of_riemannianMetric g hg
  -- `h` is stated for the installed metric, so it is used before `⟨g⟩` becomes the local instance.
  have := h.compactSpace
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have := hg
  exact isAnosovFlow_iff.2 ⟨inferInstance, hA⟩

end TauCeti
