/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.Complex.MaximumPrinciple.Infinity

/-!
# Pseudoholomorphic curves with holomorphic projection lie in the strip

Let `S` be a Riemann surface, for instance the interior of a compact Riemann surface with boundary
and boundary punctures, and let `M` be a manifold. In Lipshitz's cylindrical reformulation of
Heegaard Floer homology the curves are maps `u : S → (ℝ × ℝ) × Σ`, pseudoholomorphic for an almost
complex structure `J` on `(ℝ × ℝ) × Σ` whose projection to the plane `ℝ × ℝ`, with coordinates
`(s, t)` and its standard structure, is pseudoholomorphic. The analytic setup works in the
boundaryless manifold `(ℝ × ℝ) × Σ`, while the curves are meant to lie in
`W = [0, 1]_s × ℝ_t × Σ`. Their boundary is mapped into the cylinders `α × {1} × ℝ` and
`β × {0} × ℝ`, and their ends are asymptotic to chords `x × [0, 1] × {±∞}`. This file shows that
these boundary and end conditions force the whole curve into `W`.

The projection `w = π ∘ u` is a pseudoholomorphic map to the plane, so that `s ∘ w + i (t ∘ w)`
is a holomorphic function on `S` (`TauCeti.isPseudoholomorphic_equivRealProdCLM_symm`), with real
part the `s`-coordinate of `u`. The boundary and the punctures of the source are at infinity of its
interior `S`, and the boundary and end conditions say that `s ∘ u` lies in `[0, 1]` at infinity:
for every `ε > 0` it lies in `[-ε, 1 + ε]` outside a compact subset of `S`. If no connected
component of `S` is compact, which holds as soon as every component of the source has nonempty
boundary, the maximum principle at infinity
(`MDifferentiable.re_mem_Icc_of_forall_eventually_cocompact`) gives `s ∘ u ∈ [0, 1]` everywhere
(`TauCeti.IsPseudoholomorphic.range_subset_Icc_prod_univ_prod_univ`). The strong maximum principle
puts `s ∘ u` in the open interval `(0, 1)` on every connected component on which it is not
constant (`TauCeti.IsPseudoholomorphic.fst_fst_mem_Ioo_of_mem_connectedComponent`). The statements
are for an arbitrary interval `[a, b]` in place of `[0, 1]`.

For Lipshitz's almost complex structures, `J ∂ₛ = ∂ₜ` and `J` preserves the tangent planes of `Σ`,
which is exactly when the projection to the plane is pseudoholomorphic
(`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_fst_iff_of_apply_stripTangent`). Only
the holomorphy of the projection is used here.

## Main results

* `TauCeti.IsPseudoholomorphic.fst_mem_Icc_of_forall_eventually_cocompact`,
  `TauCeti.IsPseudoholomorphic.fst_mem_Ioo_of_mem_connectedComponent`: for a pseudoholomorphic
  map to the plane, bounds on the first coordinate at infinity hold everywhere, strictly off
  components on which it is constant.
* `TauCeti.IsPseudoholomorphic.range_subset_Icc_prod_univ_prod_univ`: a pseudoholomorphic curve in
  `(ℝ × ℝ) × M` with holomorphic projection to the plane, whose `s`-coordinate lies in `[a, b]` at
  infinity, lies in the strip `[a, b] × ℝ × M`.
* `TauCeti.IsPseudoholomorphic.fst_fst_mem_Ioo_of_mem_connectedComponent`: it lies in the open
  strip `(a, b) × ℝ × M` on every component on which its `s`-coordinate is not constant.

## References

* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. 10 (2006),
  955–1097, arXiv:math/0502404, Sections 1 and 3.
-/

public section

open Filter Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.IsPseudoholomorphic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

section Plane

variable {w : S → ℝ × ℝ}
  (hw : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S)
    (AlmostComplexStructure.product ℝ).constSmooth w)
  (hS : ∀ x : S, ¬IsCompact (connectedComponent x)) {a b : ℝ}
  (hab : ∀ ε > 0, ∀ᶠ x in cocompact S, (w x).1 ∈ Icc (a - ε) (b + ε))
include hw hS hab

omit hS hab in
/-- The map `x ↦ w₁ x + i w₂ x`, for a pseudoholomorphic map `w` to the plane, is holomorphic. -/
private theorem mdifferentiable_equivRealProdCLM_symm_comp :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x ↦ Complex.equivRealProdCLM.symm (w x) :=
  isPseudoholomorphic_ofComplexManifold_iff.1
    (isPseudoholomorphic_equivRealProdCLM_symm.comp hw)

/-- **Pseudoholomorphic maps to the plane obey the maximum principle at infinity.** Let `w` be a
pseudoholomorphic map from a Riemann surface `S`, none of whose connected components is compact, to
the plane `ℝ × ℝ` with its standard structure. If for every `ε > 0` the first coordinate of `w`
lies in `[a - ε, b + ε]` outside a compact subset of `S`, then it lies in `[a, b]` everywhere. -/
theorem fst_mem_Icc_of_forall_eventually_cocompact (x : S) : (w x).1 ∈ Icc a b := by
  simpa using MDifferentiable.re_mem_Icc_of_forall_eventually_cocompact
    (mdifferentiable_equivRealProdCLM_symm_comp hw) hS (by simpa using hab) x

/-- **Pseudoholomorphic maps to the plane obey the strong maximum principle at infinity.** Under
the hypotheses of `TauCeti.IsPseudoholomorphic.fst_mem_Icc_of_forall_eventually_cocompact`, the
first coordinate of `w` lies in the open interval `(a, b)` at every point `x` whose connected
component contains a point `y` where the first coordinate of `w` takes a different value. -/
theorem fst_mem_Ioo_of_mem_connectedComponent {x y : S} (hy : y ∈ connectedComponent x)
    (hne : (w y).1 ≠ (w x).1) : (w x).1 ∈ Ioo a b := by
  simpa using MDifferentiable.re_mem_Ioo_of_mem_connectedComponent
    (mdifferentiable_equivRealProdCLM_symm_comp hw) hS (by simpa using hab) hy
    (by simpa using hne)

end Plane

section Cylinder

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℝ × ℝ).prod I) ((ℝ × ℝ) × M)} {u : S → (ℝ × ℝ) × M}
  (hπ : IsPseudoholomorphic J (AlmostComplexStructure.product ℝ).constSmooth Prod.fst)
  (hu : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J u)
  (hS : ∀ x : S, ¬IsCompact (connectedComponent x)) {a b : ℝ}
  (hab : ∀ ε > 0, ∀ᶠ x in cocompact S, (u x).1.1 ∈ Icc (a - ε) (b + ε))
include hπ hu hS hab

/-- **Curves with holomorphic projection lie in the strip.** Let `J` be an almost complex structure
on `(ℝ × ℝ) × M` whose projection to the plane, with its standard structure, is pseudoholomorphic,
and let `u` be a `J`-holomorphic map from a Riemann surface `S`, none of whose connected components
is compact. If for every `ε > 0` the `s`-coordinate of `u` lies in `[a - ε, b + ε]` outside a
compact subset of `S`, then `u` takes values in the strip `[a, b] × ℝ × M`. -/
theorem range_subset_Icc_prod_univ_prod_univ : range u ⊆ (Icc a b ×ˢ univ) ×ˢ univ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨fst_mem_Icc_of_forall_eventually_cocompact (hπ.comp hu) hS hab x, mem_univ _⟩,
    mem_univ _⟩

/-- **Curves with holomorphic projection lie in the open strip off `s`-constant components.**
Under the hypotheses of `TauCeti.IsPseudoholomorphic.range_subset_Icc_prod_univ_prod_univ`, the
`s`-coordinate of `u` lies in the open interval `(a, b)` at every point `x` whose connected
component contains a point `y` where the `s`-coordinate of `u` takes a different value. -/
theorem fst_fst_mem_Ioo_of_mem_connectedComponent {x y : S} (hy : y ∈ connectedComponent x)
    (hne : (u y).1.1 ≠ (u x).1.1) : (u x).1.1 ∈ Ioo a b :=
  fst_mem_Ioo_of_mem_connectedComponent (hπ.comp hu) hS hab hy hne

end Cylinder

end TauCeti.IsPseudoholomorphic
