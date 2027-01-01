/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Pseudoholomorphic embeddings with the same image

Two `C^n` embeddings with the same image differ by a `C^n` diffeomorphism `φ` of their sources
(`Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq`). If `n ≠ 0` and both embeddings are
pseudoholomorphic, then so is `φ`, because the Cauchy–Riemann equation lifts through an immersion
(`TauCeti.IsPseudoholomorphicAt.of_comp`). So whatever is invariant under pseudoholomorphic
reparametrization depends only on the image of an embedded pseudoholomorphic curve.

## Main results

* `TauCeti.SmoothEmbedding.exists_diffeomorph_isPseudoholomorphic_of_range_eq`: pseudoholomorphic
  embeddings with the same image are reparametrizations of each other.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.1.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E E₀ V H H₀ H' M M' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace H₀] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I₀ : ModelWithCorners ℝ E₀ H₀} {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H₀ M'] [IsManifold I₀ ∞ M']
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {n : ℕ∞ω} {f : SmoothEmbedding I I' n M X} {g : SmoothEmbedding I₀ I' n M' X}
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I₀ M'}
  {J : SmoothAlmostComplexStructure I' X}

/-- **Pseudoholomorphic embeddings with the same image differ by a pseudoholomorphic
diffeomorphism** of their sources, of the same regularity `C^n`, `n ≠ 0`, as the embeddings. -/
theorem exists_diffeomorph_isPseudoholomorphic_of_range_eq (hn : n ≠ 0)
    (hf : IsPseudoholomorphic j J f) (hg : IsPseudoholomorphic j' J g) (h : range f = range g) :
    ∃ φ : M' ≃ₘ^n⟮I₀, I⟯ M, f ∘ φ = g ∧ IsPseudoholomorphic j' j φ := by
  obtain ⟨φ, hφ⟩ := g.isSmoothEmbedding_toFun.exists_diffeomorph_of_range_eq
    f.isSmoothEmbedding_toFun h.symm
  have hcomp : f ∘ φ = g := funext hφ
  refine ⟨φ, hcomp, isPseudoholomorphic_iff.2 fun x ↦
    IsPseudoholomorphicAt.of_comp (v := f) ?_ (hf.isPseudoholomorphicAt (φ x))
      (f.isImmersion.mfderiv_injective hn (φ x)) (φ.contMDiff.mdifferentiable hn x)⟩
  rw [hcomp]
  exact hg.isPseudoholomorphicAt x

end TauCeti.SmoothEmbedding
