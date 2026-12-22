/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

/-!
# The virtual dimension of a multiple cover

A nonconstant closed pseudoholomorphic curve `u` factors as `u = v ∘ f` through a simple curve
`v` and a finite holomorphic map `f` of some degree `d`. The unmarked virtual dimension
`D(g, c) = (m - 3)(2 - 2 g) + 2 c` of a closed curve of genus `g` and first Chern number `c` in a
target of complex dimension `m` (`TauCeti.unmarkedVirtualDimension`) relates those of `u` and
`v`: by Riemann–Hurwitz, `D(v ∘ f) = deg f · D(v) - (m - 3) R(f)` when the Chern number of
`v ∘ f` is `deg f` times that of `v`, where `R(f)` is the ramification degree of `f`.

The Chern number of the composite is a parameter here: the statement is the arithmetic identity
for the genera related by Riemann–Hurwitz.

## Main results

* `TauCeti.unmarkedVirtualDimension`: the unmarked virtual dimension `(m - 3)(2 - 2 g) + 2 c`.
* `FiniteHolomorphicMap.unmarkedVirtualDimension_eq_degree_mul_unmarkedVirtualDimension_sub`:
  the unmarked virtual dimension of a multiple cover.
* `TauCeti.exists_comp_finiteHolomorphicMap_ne`: a multiple cover of a nonconstant curve is
  nonconstant.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.5 (simple curves and multiple covers).
-/

public section

open scoped Manifold

universe u

namespace TauCeti

/-- The unmarked virtual dimension `(m - 3)(2 - 2 g) + 2 c` of a closed pseudoholomorphic curve of
genus `g` and first Chern number `c` in a target of complex dimension `m`. -/
def unmarkedVirtualDimension (m : ℤ) (g : ℕ) (c : ℤ) : ℤ :=
  (m - 3) * (2 - 2 * g) + 2 * c

/-- The defining formula of `TauCeti.unmarkedVirtualDimension`. -/
theorem unmarkedVirtualDimension_def (m : ℤ) (g : ℕ) (c : ℤ) :
    unmarkedVirtualDimension m g c = (m - 3) * (2 - 2 * g) + 2 * c := by
  rw [unmarkedVirtualDimension]

namespace RiemannSurface

namespace FiniteHolomorphicMap

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y]
  [FiniteCWType Y] (f : FiniteHolomorphicMap X Y)

/-- **The unmarked virtual dimension of a multiple cover.** Let `f : X → Y` be a finite
holomorphic map of compact connected Riemann surfaces. Then
`D(genus X, deg f · c) = deg f · D(genus Y, c) - (m - 3) R(f)` for every integer `c`, where `D` is
`TauCeti.unmarkedVirtualDimension m`. For a curve `v` on `Y` with Chern number `c` whose composite
`v ∘ f` has Chern number `deg f · c`, this is `D(v ∘ f) = deg f · D(v) - (m - 3) R(f)`. -/
theorem unmarkedVirtualDimension_eq_degree_mul_unmarkedVirtualDimension_sub [ConnectedSpace X]
    (m c : ℤ) :
    unmarkedVirtualDimension m (genus X) (degree f * c) =
      degree f * unmarkedVirtualDimension m (genus Y) c - (m - 3) * ramificationDegree f := by
  rw [unmarkedVirtualDimension_def, unmarkedVirtualDimension_def]
  linear_combination (3 - m) * riemannHurwitz f

end FiniteHolomorphicMap

end RiemannSurface

section Nonconstant

open RiemannSurface
open scoped ContDiff

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [PreconnectedSpace S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T] [CompactSpace T]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- A nonconstant curve composed with a finite holomorphic map onto its domain is nonconstant. -/
theorem exists_comp_finiteHolomorphicMap_ne {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (φ : FiniteHolomorphicMap T S) :
    ∃ x₁ x₂, u.comp (realContMDiffMap φ φ.holomorphic) x₁ ≠
      u.comp (realContMDiffMap φ φ.holomorphic) x₂ := by
  obtain ⟨x₁, x₂, h⟩ := hne
  obtain ⟨y₁, rfl⟩ := φ.surjective x₁
  obtain ⟨y₂, rfl⟩ := φ.surjective x₂
  refine ⟨y₁, y₂, ?_⟩
  simpa only [ContMDiffMap.comp_apply, coe_realContMDiffMap] using h

end Nonconstant

end TauCeti
