/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Topology.Instances.Shrink

/-!
# Topological genus and Riemann–Hurwitz

A compact connected Hausdorff Riemann surface has Euler characteristic `2 - 2 · genus X`.
Its complex charts give it the canonical homological orientation
(`TauCeti.complexHomologicalOrientation`). Poincaré duality then gives the Euler number through
`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`. For a surface in an arbitrary
universe, the proof transports the identity along the homeomorphism to its model in `Type`.

For a finite holomorphic map, substituting these Euler numbers into the branched-cover formula
`χ(X) = deg f · χ(Y) - R(f)` gives `2 genus X - 2 = deg f · (2 genus Y - 2) + R(f)`.
The Euler-characteristic formula uses the finite CW type of the target punctured at the branch
values, supplied by `FiniteHolomorphicMap.finiteCWType_compl_branchValues`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (orientation and Poincaré duality).
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, Theorem 17.14.
* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II §4.
-/

public section

open scoped Manifold ContDiff

universe u

namespace TauCeti.RiemannSurface

/-- **Compact Riemann surfaces come from `Type`.** A compact connected Riemann surface in any
universe is biholomorphic to one in `Type` with the same Euler characteristic: `Shrink.{0} M`
with the pulled-back charts. This lets results for surfaces in `Type` apply in every universe. -/
theorem exists_eulerChar_eq_nonempty_diffeomorph (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [T2Space M] [ConnectedSpace M] :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : ChartedSpace ℂ M₀) (_ : IsManifold 𝓘(ℂ) 1 M₀)
      (_ : CompactSpace M₀) (_ : T2Space M₀) (_ : ConnectedSpace M₀),
      eulerChar M₀ = eulerChar M ∧ Nonempty (M₀ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) := by
  have := ChartedSpace.small_of_lindelof.{0} ℂ M
  let e : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let : ChartedSpace ℂ (Shrink.{0} M) := e.symm.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) 1 (Shrink.{0} M) := e.symm.pullback_isManifold 𝓘(ℂ) 1
  have : ConnectedSpace (Shrink.{0} M) := e.surjective.connectedSpace e.continuous
  -- `ULift` does not change Euler characteristics.
  have hχ : eulerChar (Shrink.{0} M) = eulerChar M :=
    ((e.trans Homeomorph.ulift.symm).eulerChar_eq.trans (eulerChar_ulift _)).symm
  exact ⟨Shrink.{0} M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hχ, ⟨e.symm.pullbackDiffeomorph 𝓘(ℂ) ∞⟩⟩

/-- **The Euler number of a compact Riemann surface.** A compact connected Hausdorff Riemann
surface `X` has Euler characteristic `χ(X) = 2 - 2 · genus X`; equivalently, `χ(X)` is even and
at most `2` (Miranda, Chapter II §4; Forster, §17). -/
theorem eulerChar_eq_two_sub_two_mul_genus (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    eulerChar X = 2 - 2 * (genus X : ℤ) := by
  obtain ⟨X₀, _, _, _, _, _, _, hχ, _⟩ := exists_eulerChar_eq_nonempty_diffeomorph X
  rw [eulerChar_eq_two_sub_two_mul_genus_iff, ← hχ, ← eulerChar_eq_two_sub_two_mul_genus_iff]
  exact (complexHomologicalOrientation X₀).eulerChar_eq_two_sub_two_mul_genus
    Complex.finrank_real_complex

/-- **Genus zero gives Euler characteristic two.** A compact connected Hausdorff Riemann surface of
genus `0`, in any universe, has `χ(X) = 2`. -/
theorem eulerChar_eq_two_of_genus_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] (h : genus X = 0) :
    eulerChar X = 2 := by
  simp [eulerChar_eq_two_sub_two_mul_genus, h]

/-- **The Riemann–Hurwitz formula.** For a finite holomorphic map `f : X → Y` of compact connected
Hausdorff Riemann surfaces, `2 genus X - 2 = deg f · (2 genus Y - 2) + R(f)`, where
`R(f) = ∑ₓ (eₓ - 1)` is the ramification degree (Forster, Theorem 17.14; Miranda, Chapter II
§4). `Y` is compact and nonempty as the image of `X`. -/
theorem riemannHurwitz {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [PreconnectedSpace Y]
    (f : FiniteHolomorphicMap X Y) :
    2 * (genus X : ℤ) - 2 =
      degree f * (2 * (@genus Y _ f.finiteCWType_codomain : ℤ) - 2) + ramificationDegree f := by
  have := f.compactSpace_codomain
  have : ConnectedSpace Y := { toNonempty := ⟨f (Classical.arbitrary X)⟩ }
  exact f.two_mul_genus_sub_two_eq_of_eulerChar_eq (eulerChar_eq_two_sub_two_mul_genus X)
    (eulerChar_eq_two_sub_two_mul_genus Y)

end TauCeti.RiemannSurface
