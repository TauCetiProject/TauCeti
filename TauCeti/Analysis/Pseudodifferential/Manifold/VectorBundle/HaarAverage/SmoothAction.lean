/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Invariant
public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction

/-!
# Equivariant quantization for smooth isometric actions of compact Lie groups

Let a compact Lie group `G` act smoothly on a `σ`-compact manifold `M`, and by fibrewise linear
isometries, smoothly in trivializations (`TauCeti.IsometricBundleAction.IsContMDiff`), on complex
vector bundles `E → M` and `F → M`. This file shows that every homogeneous symbol from `E` to `F`
that the actions intertwine is the principal symbol of a classical pseudodifferential operator
`Γ(E) → Γ(F)` that commutes with `G`: the Haar average of any quantization.

This is `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`, which takes the action as
a homomorphism to the diffeomorphism group, two smooth families of fibre maps and an operation on
smooth sections, for the data determined by a smooth isometric action.

## Main results

* `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_of_isContMDiff`: an equivariant
  homogeneous symbol is the principal symbol of an equivariant classical operator.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §5,
  (5.5)–(5.6), pp. 516–517 (averaging over a compact group).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [NeZero n]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [T2Space G] [LieGroup IG ∞ G] [CompactSpace G] [MulAction G M]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G} {m : ℝ}

/-- **Equivariant quantization for a smooth isometric action.** Let a compact Lie group `G` act
smoothly on the `σ`-compact manifold `M`, and by smooth isometric actions `Φ` on `E` and `Ψ` on `F`.
Let `s` be a smooth homogeneous symbol of degree `m` from `E` to `F` with
`Ψ g x (s(g⁻¹ x, ξ ∘ dg) u) = s(x, ξ) (Φ g x u)`. Then `s` is the principal symbol of a classical
pseudodifferential operator `Q` of order `m` that commutes with `G`: if `v = g · u` for smooth
sections `u`, `v` of `E`, then `Q v = g · Q u`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_of_isContMDiff [SigmaCompactSpace M]
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hsG : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E (g⁻¹ • x)),
      Ψ g x (s (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
        (g • · : M → M) (g⁻¹ • x))) u) = s x ξ (Φ g x u)) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
      sectionClassicalPrincipalSymbol m Q = s ∧
      ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ x, v x = Φ g x (u (g⁻¹ • x))) → ∀ x, Q v x = Ψ g x (Q u (g⁻¹ • x)) := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  -- Move smooth sections of `E` by `g⁻¹`.
  choose σ hσ using fun g u ↦ hΦ.exists_contMDiffSection_apply_eq g⁻¹ u
  -- The averaging theorem is stated for a homomorphism `ρ` to the diffeomorphism group. For
  -- `ρ = Diffeomorph.smulMonoidHom _ ∞ G M`, by definition `ρ g` is the map `g • ·` and
  -- `(ρ g).symm x` is `g⁻¹ • x`, so the hypotheses on the action of `G` have the form it asks for.
  -- This relies on the exposed bodies of `Diffeomorph.smulMonoidHom` and `Diffeomorph.constSmul`.
  exact exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq (IG := IG)
    (ρ := Diffeomorph.smulMonoidHom 𝓘(ℝ, CoordinateSpace n) ∞ G M)
    (Φ := fun g x ↦ (Ψ g x).toContinuousLinearMap)
    (Ψ := fun g x ↦ ((Φ.linearIsometryEquiv g x).symm.toContinuousLinearEquiv :
      E x →L[ℂ] E (g⁻¹ • x)))
    (contMDiff_inv_smul IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (IsometricBundleAction.isContMDiff_iff.1 hΨ) hΦ.contMDiffOn_linearIsometryEquiv_symm
    (fun g u x ↦ (hσ g u _).trans (Φ.linearIsometryEquiv_symm_apply_section g u x).symm)
    (fun _ _ _ ↦ rfl) hσ hs fun g x ξ w ↦ (hsG g x ξ _).trans
      (congrArg (s x ξ) (Φ.apply_linearIsometryEquiv_symm_apply g x w))

end TauCeti
