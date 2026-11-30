/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Dynamics.HyperbolicSet.Flow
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
(`TauCeti.exists_sqrt_inner_le_mul_norm_and_norm_le_mul_sqrt_inner`), so a hyperbolic set for one
continuous Riemannian metric is a hyperbolic set for every other one, with the same splitting
(`TauCeti.IsHyperbolicSet.of_riemannianMetric`, `TauCeti.IsFlowHyperbolicSet.of_riemannianMetric`),
and the same holds for Anosov diffeomorphisms and Anosov flows.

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

/-- A Riemannian metric on the tangent bundle whose installed inner products vary continuously,
as a continuous Riemannian metric. -/
private def toContinuousRiemannianMetric [IsManifold I 1 M]
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)) :
    ContinuousRiemannianMetric E (TangentSpace I : M → Type _) where
  inner := g.inner
  symm := g.symm
  pos := g.pos
  isVonNBounded := g.isVonNBounded
  continuous := by
    obtain ⟨φ, hφc, hφ⟩ := hg.exists_continuous
    convert hφc using 3 with x
    ext v w
    exact hφ x v w

/-- Over a compact set, the norms of one continuous Riemannian metric on the tangent bundle are
bounded by a multiple of the norms of another. -/
private theorem exists_sqrt_inner_le_mul_sqrt_inner [IsManifold I 1 M]
    (g₁ g₂ : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) {K : Set M}
    (hK : IsCompact K) :
    ∃ A > 0, ∀ x ∈ K, ∀ v : TangentSpace I x,
      Real.sqrt (g₁.inner x v v) ≤ A * Real.sqrt (g₂.inner x v v) := by
  obtain ⟨A, hA, h⟩ := g₁.exists_norm_le_mul_norm g₂ hK
  refine ⟨A, hA, fun x hx v ↦ ?_⟩
  have hv := h x hx v
  rwa [RiemannianMetric.norm_eq_sqrt_inner, RiemannianMetric.norm_eq_sqrt_inner,
    ContinuousRiemannianMetric.toRiemannianMetric_inner,
    ContinuousRiemannianMetric.toRiemannianMetric_inner] at hv

variable [RiemannianBundle (TangentSpace I : M → Type _)]

/-- **Uniform equivalence of two continuous metrics on the tangent bundle.** Over a compact set,
the norms `|v|_g = √(g_x(v, v))` of a continuous Riemannian metric `g` on the tangent bundle and
the norms `|v|` of the installed continuous Riemannian metric bound each other: `|v|_g ≤ A|v|`
and `|v| ≤ B|v|_g` for some `A, B > 0`. -/
theorem exists_sqrt_inner_le_mul_norm_and_norm_le_mul_sqrt_inner [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _))
    {K : Set M} (hK : IsCompact K) :
    ∃ A > 0, ∃ B > 0, ∀ x ∈ K, ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x v v) ≤ A * ‖v‖ ∧ ‖v‖ ≤ B * Real.sqrt (g.inner x v v) := by
  let g₀ := RiemannianBundle.g (E := (TangentSpace I : M → Type _))
  let G := toContinuousRiemannianMetric g hg
  let G₀ := toContinuousRiemannianMetric g₀ inferInstance
  have hn (x : M) (v : TangentSpace I x) : ‖v‖ = Real.sqrt (g₀.inner x v v) :=
    RiemannianMetric.norm_eq_sqrt_inner g₀ x v
  obtain ⟨A, hA, hGA⟩ := exists_sqrt_inner_le_mul_sqrt_inner G G₀ hK
  obtain ⟨B, hB, hGB⟩ := exists_sqrt_inner_le_mul_sqrt_inner G₀ G hK
  refine ⟨A, hA, B, hB, fun x hx v ↦ ⟨?_, ?_⟩⟩ <;> rw [hn]
  exacts [hGA x hx v, hGB x hx v]

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- A hyperbolic splitting for the installed Riemannian metric is a hyperbolic splitting for a
second metric `g`, with the same subspaces and rate and with constant `CK₁K₂`, when
`|v|_g ≤ K₁|v|` and `|v| ≤ K₂|v|_g` on the tangent spaces over `Λ`, where
`|v|_g = √(g_x(v, v))`, and `f⁻¹` maps `Λ` into itself. -/
@[expose]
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
  (fun x n v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g]
    have := S.C_pos; have := S.rate_pos
    calc _ ≤ K₁ * _ := h₁ _ (S.mapsTo.iterate n x.property) _
      _ ≤ K₁ * (S.C * S.rate ^ n * (K₂ * Real.sqrt (g.inner x v v))) := by
        gcongr
        exact (S.norm_stable_le x n v hv).trans (by gcongr; exact h₂ x x.property v)
      _ = S.C * K₁ * K₂ * S.rate ^ n * Real.sqrt (g.inner x v v) := by ring)
  (fun x n v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g]
    have := S.C_pos; have := S.rate_pos
    calc _ ≤ K₁ * _ := h₁ _ (hsymm.iterate n x.property) _
      _ ≤ K₁ * (S.C * S.rate ^ n * (K₂ * Real.sqrt (g.inner x v v))) := by
        gcongr
        exact (S.norm_unstable_le x n v hv).trans (by gcongr; exact h₂ x x.property v)
      _ = S.C * K₁ * K₂ * S.rate ^ n * Real.sqrt (g.inner x v v) := by ring)

end HyperbolicSplitting

namespace FlowHyperbolicSplitting

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  {φ : Flow ℝ M} {Λ : Set M}

/-- A hyperbolic splitting of a flow over an invariant set `Λ`, for the installed continuous
Riemannian metric, is a hyperbolic splitting for a second continuous metric `g`, with the same
subspaces and rate and with constant `CK₁K₂`, when `|v|_g ≤ K₁|v|` and `|v| ≤ K₂|v|_g` on the
tangent spaces over `Λ`, where `|v|_g = √(g_x(v, v))`. -/
@[expose]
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
  (fun x hx t ht v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g]
    have := S.C_pos
    calc _ ≤ K₁ * _ := h₁ _ (hinv t hx) _
      _ ≤ K₁ * (S.C * Real.exp (-(S.rate * t)) * (K₂ * Real.sqrt (g.inner x v v))) := by
        gcongr
        exact (S.norm_stable_le x hx t ht v hv).trans (by gcongr; exact h₂ x hx v)
      _ = S.C * K₁ * K₂ * Real.exp (-(S.rate * t)) * Real.sqrt (g.inner x v v) := by ring)
  (fun x hx t ht v hv ↦ by
    rw [RiemannianMetric.norm_eq_sqrt_inner g, RiemannianMetric.norm_eq_sqrt_inner g]
    have := S.C_pos
    calc _ ≤ K₁ * _ := h₁ _ (hinv (-t) hx) _
      _ ≤ K₁ * (S.C * Real.exp (-(S.rate * t)) * (K₂ * Real.sqrt (g.inner x v v))) := by
        gcongr
        exact (S.norm_unstable_le x hx t ht v hv).trans (by gcongr; exact h₂ x hx v)
      _ = S.C * K₁ * K₂ * Real.exp (-(S.rate * t)) * Real.sqrt (g.inner x v v) := by ring)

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
  have := h.isContinuousRiemannianBundle
  obtain ⟨K₁, hK₁, K₂, hK₂, hK⟩ :=
    exists_sqrt_inner_le_mul_norm_and_norm_le_mul_sqrt_inner g hg h.isCompact
  have hsymm : MapsTo f.symm Λ Λ := by
    intro x hx
    rw [← h.image_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [f.symm_apply_apply]
  have S := h.nonempty_hyperbolicSplitting.some.changeMetric hsymm g hK₁ hK₂
    (fun x hx v ↦ (hK x hx v).1) fun x hx v ↦ (hK x hx v).2
  have hc := h.isCompact
  have himage := h.image_eq
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have := hg
  exact .mk hc himage S

/-- **Being Anosov does not depend on the metric.** An Anosov diffeomorphism for the installed
continuous Riemannian metric is Anosov for every other continuous Riemannian metric `g`. -/
theorem IsAnosov.of_riemannianMetric {f : M ≃ₘ^1⟮I, I⟯ M} (h : IsAnosov I f)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    IsAnosov I f := by
  have hA := h.isHyperbolicSet.of_riemannianMetric g hg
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
    exists_sqrt_inner_le_mul_norm_and_norm_le_mul_sqrt_inner g hg h.isCompact
  have S := h.nonempty_flowHyperbolicSplitting.some.changeMetric h.isInvariant g hg hK₁ hK₂
    (fun x hx v ↦ (hK x hx v).1) fun x hx v ↦ (hK x hx v).2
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
  have := h.compactSpace
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have := hg
  exact isAnosovFlow_iff.2 ⟨inferInstance, hA⟩

end TauCeti
