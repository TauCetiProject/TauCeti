/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Family

/-!
# Diffeotopies along paths in smooth families of diffeomorphisms

Let `f p : M ≃ₘ^n⟮J, J⟯ M`, `p ∈ P`, be a family of `C^n` diffeomorphisms, `1 ≤ n`, of a
boundaryless manifold `M`, which is jointly `C^n` in `(p, x)`, over a boundaryless parameter
manifold `P` (both modelled on complete spaces), and let `γ : [0, 1] → P` be
a `C^n` path starting at a parameter where `f` is the identity. Then the motion
`(t, x) ↦ f (γ t) x` is a diffeotopy of `M` (`TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff`).

The point is the inverse: a diffeotopy is a level-preserving diffeomorphism of `[0, 1] × M`, and
its inverse `(t, y) ↦ (f (γ t))⁻¹ y` is jointly smooth because the inverses of a jointly smooth
family of diffeomorphisms form a jointly smooth family (`Diffeomorph.contMDiff_symm_family`).
Smoothness of each slice `(f (γ t))⁻¹` separately would not be enough. Paths in a family of
diffeomorphisms produced by the inverse function theorem, for instance by
`TauCeti.eventually_exists_diffeomorph_coe_eq` over an open set of parameters, thereby become
diffeotopies.

## Main results

* `TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff`: a path in a jointly smooth family of
  diffeomorphisms, starting at the identity, is a diffeotopy.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 8, §8.1 (isotopies and diffeotopies).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

namespace Diffeotopy

variable {E H M E' H' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] {n : ℕ∞ω}
  [IsManifold I' n P] [IsManifold J n M] [BoundarylessManifold I' P] [BoundarylessManifold J M]

/-- **A path in a smooth family of diffeomorphisms is a diffeotopy.** Let `M` and the parameter
manifold `P` be boundaryless, modelled on complete spaces, and let `f p`, `p ∈ P`, be
diffeomorphisms of `M` such that `(p, x) ↦ f p x` is `C^n`, `1 ≤ n`, and let `γ : [0, 1] → P` be a
`C^n` path with `f (γ 0)` the identity. Then there is a `C^n` diffeotopy of `M` whose motion is
`(t, x) ↦ f (γ t) x`. -/
theorem exists_apply_eq_of_contMDiff (f : P → M ≃ₘ^n⟮J, J⟯ M)
    (hf : ContMDiff (I'.prod J) J n fun z : P × M ↦ f z.1 z.2) (hn : 1 ≤ n)
    {γ : unitInterval → P} (hγ : ContMDiff (𝓡∂ 1) I' n γ) (hγ₀ : ∀ x, f (γ 0) x = x) :
    ∃ Φ : Diffeotopy J n M, ∀ p, Φ p = f (γ p.1) p.2 := by
  -- The level-preserving map and its inverse are the family and its inverse family along `γ`.
  have hpath : ContMDiff ((𝓡∂ 1).prod J) (I'.prod J) n fun p : unitInterval × M ↦ (γ p.1, p.2) :=
    (hγ.comp contMDiff_fst).prodMk contMDiff_snd
  let e : (unitInterval × M) ≃ₘ^n⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯ unitInterval × M :=
    { toEquiv := Equiv.prodCongrRight fun t ↦ (f (γ t)).toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (hf.comp hpath)
      contMDiff_invFun :=
        contMDiff_fst.prodMk ((Diffeomorph.contMDiff_symm_family hf hn).comp hpath) }
  exact ⟨⟨e, fun _ ↦ rfl, hγ₀⟩, fun _ ↦ rfl⟩

end Diffeotopy

end TauCeti
