/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.CovectorNorm
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent

/-!
# Invariant positive homogeneous functions on the cotangent bundle

Let a compact Lie group `G` act smoothly on a manifold `M` modelled on `ℝⁿ`. Its elements act on
the cotangent bundle, `g` carrying the covector `ξ ∘ dg` at `g⁻¹x` to the covector `ξ` at `x`, for
`dg` the differential at `g⁻¹x` of the translation by `g`. This file shows that for every real
`r ≠ 0` there is a function on the cotangent bundle, smooth away from the zero section, positively
homogeneous of degree `r` and positive at nonzero covectors, which is invariant under this action
(`TauCeti.exists_mem_homogeneousCotangentSymbols_invariant`): the power `|ξ| ^ r` of the length of
covectors for a `G`-invariant Riemannian metric, with value `0` at the zero covectors.

Such functions are the weights with which symbols of equivariant operators are cut off and
normalized. The conic cutoff `χ(q₁ / (q₁ + q₂))` on a product `M₁ × M₂`
(`TauCeti.conicCutoffFstCotangentSymbol`) is invariant under a product of groups acting on the
factors when `q₁` and `q₂` are invariant, and then the external product of two equivariant symbols
cut off by it is equivariant.

## Main results

* `TauCeti.exists_mem_homogeneousCotangentSymbols_invariant`: a smooth action of a compact Lie
  group leaves invariant some positive homogeneous function of any given nonzero degree on the
  cotangent bundle.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5 (invariant metrics for equivariant operators) and §9 (external products).
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972),
  Chapter VI, §2 (invariant Riemannian metrics).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H']

/-- **Invariant positive homogeneous functions on the cotangent bundle.** Let a compact group `G`
that is a smooth manifold act smoothly on a σ-compact Hausdorff manifold `M` modelled on `ℝⁿ`, and
let `r ≠ 0`. There is a function `q` on the cotangent bundle of `M`, smooth away from the zero
section and `0` on it, positively homogeneous of degree `r` and positive at nonzero covectors, with
`q(g⁻¹x, ξ ∘ dg) = q(x, ξ)` for all `g ∈ G` and every covector `ξ` at `x`. -/
theorem exists_mem_homogeneousCotangentSymbols_invariant (J : ModelWithCorners ℝ E' H')
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ChartedSpace H' G] [IsManifold J ∞ G] [MulAction G M]
    [ContMDiffSMul J 𝓘(ℝ, CoordinateSpace n) ∞ G M] {r : ℝ} (hr : r ≠ 0) :
    ∃ q : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
      (fun x ξ ↦ (q x ξ : ℂ)) ∈ homogeneousCotangentSymbols n M r ∧
      (∀ x ξ, ξ ≠ 0 → 0 < q x ξ) ∧
      ∀ (g : G) x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        q (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
          (g • · : M → M) (g⁻¹ • x))) = q x ξ := by
  have := ContMDiffSMul.contMDiffConstSMul J (I' := 𝓘(ℝ, CoordinateSpace n)) (G := G) (M := M)
    (n := ∞)
  refine of_forall_riemannianBundle_inner_mfderiv (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) J G ?_
  intro _ _ hG
  refine ⟨fun _ ξ ↦ ‖ξ‖ ^ r, norm_rpow_mem_homogeneousCotangentSymbols hr,
    fun _ ξ hξ ↦ Real.rpow_pos_of_pos ((norm_pos_iff (a := ξ)).2 hξ) r, fun g x ξ ↦ ?_⟩
  have hinv := (Diffeomorph.constSmul 𝓘(ℝ, CoordinateSpace n) ∞ g).isInvertible_mfderiv
    (by simp) (x := g⁻¹ • x)
  rw [Diffeomorph.coe_constSmul] at hinv
  exact congrArg (· ^ r) (CotangentBundle.norm_comp_mfderiv_of_isInvertible (smul_inv_smul g x)
    hinv (hG g _) ξ)

end TauCeti
