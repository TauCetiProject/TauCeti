/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Frame
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.InnerDerivative

/-!
# Chern connections and products of Hermitian bundles

Let `V`, `W` and `U` be Hermitian complex vector bundles over a manifold with an almost complex
structure `j`, with Chern connections `∇ⱽ`, `∇ᵂ` and `∇ᵁ` of operators `Dⱽ`, `Dᵂ` and `Dᵁ`
(`TauCeti.IsChernConnection`). Let `m x : V x × W x → U x` be a product which
multiplies the metrics, `⟪m(a, b), m(a', b')⟫ = ⟪a, a'⟫ ⟪b, b'⟫`, whose values span the fibres of
`U`, and for which the operators satisfy the product rule. The model is the tensor product
`U = V ⊗ W` with `m(a, b) = a ⊗ b`. Then the Chern connections satisfy the product rule,

`∇ᵁ (m(s, t)) = m(∇ⱽ s, t) + m(s, ∇ᵂ t)`

(`TauCeti.IsChernConnection.apply_bilinear`), since both sides have the same Hermitian products with
the values of `m`, by the formula `⟪τ, ∇σ⟫ = ∂⟪τ, σ⟫ - ⟪D τ, σ⟫ + ⟪τ, D σ⟫` for a Chern connection
and the product rule for `∂` on functions.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle FiberBundle Module Set
open scoped ContDiff Manifold Topology InnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [IsContMDiffRiemannianBundle I 1 F V] [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, InnerProductSpace ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [IsContMDiffRiemannianBundle I 1 G W] [ContMDiffVectorBundle 1 G W I]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace ℂ K] [IsScalarTower ℝ ℂ K]
  [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, NormedAddCommGroup (U x)]
  [∀ x, InnerProductSpace ℝ (U x)] [∀ x, InnerProductSpace ℂ (U x)]
  [∀ x, IsScalarTower ℝ ℂ (U x)] [FiberBundle K U] [VectorBundle ℝ K U] [VectorBundle ℂ K U]
  [IsContMDiffRiemannianBundle I 1 K U] [ContMDiffVectorBundle 1 K U I]
  {covV : CovariantDerivative I F V} {covW : CovariantDerivative I G W}
  {covU : CovariantDerivative I K U}
  {DV : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {DW : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}
  {DU : (Π x : M, U x) → Π x : M, TangentSpace I x →L[ℝ] U x}

/-- **The product rule for Chern connections.** Let `m x : V x × W x → U x` be maps which preserve
differentiability of sections at `x`, multiply the Hermitian metrics near `x`, and whose values at
`x` span the fibre `U x`. If the operators satisfy the product rule
`Dᵁ (m(a, b)) = m(Dⱽ a, b) + m(a, Dᵂ b)` at `x`, then so do their Chern connections. -/
theorem IsChernConnection.apply_bilinear (hU : IsChernConnection j DU covU)
    (hV : IsChernConnection j DV covV) (hW : IsChernConnection j DW covW)
    {m : Π x : M, V x → W x → U x} {x : M}
    (hm : ∀ ⦃a : Π y : M, V y⦄ ⦃b : Π y : M, W y⦄, MDiffAt (T% a) x → MDiffAt (T% b) x →
      MDiffAt (T% fun y ↦ m y (a y) (b y)) x)
    (hinner : ∀ᶠ y in 𝓝 x, ∀ (a a' : V y) (b b' : W y),
      ⟪m y a b, m y a' b'⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ)
    (hspan : Submodule.span ℂ (range fun p : V x × W x ↦ m x p.1 p.2) = ⊤)
    (hD : ∀ ⦃a : Π y : M, V y⦄ ⦃b : Π y : M, W y⦄, MDiffAt (T% a) x → MDiffAt (T% b) x →
      ∀ v : TangentSpace I x, DU (fun y ↦ m y (a y) (b y)) x v =
        m x (DV a x v) (b x) + m x (a x) (DW b x v))
    {s : Π y : M, V y} {t : Π y : M, W y} (hs : MDiffAt (T% s) x) (ht : MDiffAt (T% t) x)
    (v : TangentSpace I x) :
    covU (fun y ↦ m y (s y) (t y)) x v =
      m x (covV s x v) (t x) + m x (s x) (covW t x v) := by
  -- It suffices to compare the products with the values of `m`, which span the fibre.
  have hdense : Dense (Submodule.span ℂ (range fun p : V x × W x ↦ m x p.1 p.2) : Set (U x)) := by
    rw [hspan]
    exact dense_univ
  refine hdense.eq_of_inner_right_of_span ?_
  rintro _ ⟨⟨a₀, b₀⟩, rfl⟩
  -- Extend the two vectors to sections `a` and `b` differentiable at `x`.
  obtain ⟨a, ha, rfl⟩ : ∃ a : Π y : M, V y, MDiffAt (T% a) x ∧ a x = a₀ :=
    ⟨_, mdifferentiableAt_extend I F a₀, extend_apply_self ..⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : Π y : M, W y, MDiffAt (T% b) x ∧ b x = b₀ :=
    ⟨_, mdifferentiableAt_extend I G b₀, extend_apply_self ..⟩
  have hdel : j.delFunction (fun y ↦ ⟪m y (a y) (b y), m y (s y) (t y)⟫_ℂ) x v =
      ⟪a x, s x⟫_ℂ * j.delFunction (fun y ↦ ⟪b y, t y⟫_ℂ) x v +
        j.delFunction (fun y ↦ ⟪a y, s y⟫_ℂ) x v * ⟪b x, t x⟫_ℂ := by
    have hev : (fun y ↦ ⟪m y (a y) (b y), m y (s y) (t y)⟫_ℂ) =ᶠ[𝓝 x]
        (fun y ↦ ⟪a y, s y⟫_ℂ) • fun y ↦ ⟪b y, t y⟫_ℂ :=
      hinner.mono fun y hy ↦ hy ..
    rw [hev.delFunction_eq, j.delFunction_smul (MDifferentiableAt.inner_bundle_complex ha hs)
      (MDifferentiableAt.inner_bundle_complex hb ht)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have h := hU.inner_complex_apply (hm ha hb) (hm hs ht) v
  rw [h, hdel, hD ha hb, hD hs ht]
  simp only [inner_add_left, inner_add_right, hinner.self_of_nhds, hV.inner_complex_apply ha hs,
    hW.inner_complex_apply hb ht]
  ring

end TauCeti
