/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Suspension
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import TauCeti.AlgebraicTopology.Homotopy.Freudenthal
import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# The Freudenthal suspension theorem for spheres

Let `Sⁿ` be the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, pointed at its north pole, and
`n ≥ 1`. The suspension homomorphism `E : π_q(Sⁿ) → π_{q+1}(Sⁿ⁺¹)`
(`TauCeti.sphereSuspensionHom`), which sends the class of the collapse `Iⁿ → Sⁿ` to the class of the
collapse `Iⁿ⁺¹ → Sⁿ⁺¹`, is an isomorphism for `1 ≤ q ≤ 2n - 2` and is surjective for `q = 2n - 1`
(`TauCeti.bijective_sphereSuspensionHom`, `TauCeti.surjective_sphereSuspensionHom`).

This is the Freudenthal suspension theorem for the CW structure on `Sⁿ` with one `0`-cell and one
`n`-cell: the map of meridians `Sⁿ → Ω(ΣSⁿ)` is `(2n - 1)`-connected
(`TauCeti.ReducedSuspension.isNConnected_meridian_sphere`). The range is sharp: `π₃(S²) → π₄(S³)`,
in degree `2n - 1` for `n = 2`, is the surjection `ℤ → ℤ/2`.

## Main results

* `TauCeti.ReducedSuspension.isNConnected_meridian_sphere`: the map of meridians `Sⁿ → Ω(ΣSⁿ)` is
  `(2n - 1)`-connected.
* `TauCeti.bijective_sphereSuspensionHom`, `TauCeti.surjective_sphereSuspensionHom`: **the
  Freudenthal suspension theorem for spheres**.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Corollary 4.24.
* H. Freudenthal, *Über die Klassen der Sphärenabbildungen I*, Compositio Math. 5 (1938), 299–314.
-/

public section

noncomputable section

open Metric Topology.Homotopy

namespace TauCeti

variable {n m : ℕ}

/-- **The meridians of a sphere are highly connected**: for `n ≥ 1` the map of meridians
`Sⁿ → Ω(ΣSⁿ)`, `y ↦ (s ↦ [y, s])`, is `(2n - 1)`-connected. Here `Sⁿ` is the unit sphere of
`EuclideanSpace ℝ ι` for any `ι` with `n + 1` elements, with any basepoint `x`. -/
theorem ReducedSuspension.isNConnected_meridian_sphere {ι : Type*} [Fintype ι]
    (h : Fintype.card ι = n + 1) (x : sphere (0 : EuclideanSpace ℝ ι) 1) (hn : 1 ≤ n) :
    (meridian : C(sphere (0 : EuclideanSpace ℝ ι) 1,
      Path (basepoint : ReducedSuspension _ x) basepoint)).IsNConnected (2 * n - 1) := by
  -- The CW structure on the sphere has its `0`-cell at a chosen pole: move it to `x`.
  obtain ⟨e, he⟩ := Sphere.exists_homeomorph_apply_eq (spherePolePoint h) x
  let _ := sphereSpaceCWComplex h
  exact (e.isNConnected_meridian_iff he).1 <|
    isNConnected_meridian_of_cwComplex (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) hn

variable [NeZero n]

/-- **The Freudenthal suspension theorem for spheres**, surjectivity: the suspension homomorphism
`E : πₘ₊₁(Sⁿ) → πₘ₊₂(Sⁿ⁺¹)` is surjective for `m + 1 ≤ 2n - 1`. -/
theorem surjective_sphereSuspensionHom (h : m + 2 ≤ 2 * n) :
    Function.Surjective (sphereSuspensionHom n m) := by
  rw [sphereSuspensionHom_eq_mapHom_comp_suspension]
  exact (HomotopyGroup.homeomorphEquivOfEq (cubeSphereReducedSuspensionHomeomorph n)
    (cubeSphereReducedSuspensionHomeomorph_basepoint)).surjective.comp <|
    HomotopyGroup.surjective_suspension
      (ReducedSuspension.isNConnected_meridian_sphere (Fintype.card_fin _) _ NeZero.one_le)
      (by omega)

/-- **The Freudenthal suspension theorem for spheres**: the suspension homomorphism
`E : πₘ₊₁(Sⁿ) → πₘ₊₂(Sⁿ⁺¹)` is bijective for `m + 1 ≤ 2n - 2`. -/
theorem bijective_sphereSuspensionHom (h : m + 3 ≤ 2 * n) :
    Function.Bijective (sphereSuspensionHom n m) := by
  refine ⟨?_, surjective_sphereSuspensionHom (by omega)⟩
  rw [sphereSuspensionHom_eq_mapHom_comp_suspension]
  exact (HomotopyGroup.homeomorphEquivOfEq (cubeSphereReducedSuspensionHomeomorph n)
    (cubeSphereReducedSuspensionHomeomorph_basepoint)).injective.comp <|
    HomotopyGroup.injective_suspension
      (ReducedSuspension.isNConnected_meridian_sphere (Fintype.card_fin _) _ NeZero.one_le)
      (by omega)

end TauCeti
