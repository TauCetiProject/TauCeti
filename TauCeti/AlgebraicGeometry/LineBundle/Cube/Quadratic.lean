/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw

/-!
# Pullback of a symmetric class with trivial cube is quadratic

Let `c` be a line-bundle class on a commutative group scheme `G` over `S` whose cube class is
trivial and which is symmetric, `ι^* c = c` for the inversion `ι` of `G`. For every scheme `T` over
`S`, the normalised pullback `x ↦ x^* c − 0^* c` is then a quadratic map from the group `G(T)` to
the Picard group of `T`: triviality of the cube class says that its polarisation, the pairing
`⟨x, y⟩_c`, is biadditive, and symmetry gives `(n x)^* c − 0^* c = n² (x^* c − 0^* c)`. No
assumption on the `2`-torsion of the Picard group of `T` is needed, whereas the parallelogram law
alone, which `c` satisfies, does not in general make its polarisation biadditive.

On an abelian variety every line-bundle class has trivial cube class and is trivial along the zero
section, so `f ↦ f^* c` is a quadratic map on the group of homomorphisms into it, for every
symmetric class `c`.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.normalizedPullbackQuadraticMap`: the
  normalised pullback of a symmetric class with trivial cube as a `QuadraticMap ℤ`.

## References

* D. Mumford, *Abelian Varieties*, §6, Corollaries 2 and 3.
* J. S. Milne, *Abelian Varieties* (2008), Corollaries 5.2–5.4.
-/

public section

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G]
  {c : LineBundleClass G.left}

/-- **Pullback of a symmetric class with trivial cube is quadratic.** For a symmetric class `c`
with trivial cube class on a commutative group scheme `G`, the normalised pullback
`x ↦ x^* c − 0^* c` as a quadratic map from the group of `T`-points of `G` to the Picard group of
`T`. Its polarisation is the pairing of `c` (`LineBundleClass.polar_normalizedPullback`). -/
noncomputable def normalizedPullbackQuadraticMap (hc : cubeClass c = 1)
    (hsym : pullback ι[G].left c = c) (T : Over S) :
    _root_.QuadraticMap ℤ (Additive (T ⟶ G)) (Additive (LineBundleClass T.left)) :=
  have hpar := (parallelogramLaw_of_cubeClass_eq_one hc hsym).normalizedPullback_parallelogram T
  .ofPolar (normalizedPullback c T)
    (QuadraticMap.map_zsmul_of_parallelogram (normalizedPullback_zero c T) hpar)
    (fun x y z ↦ by
      obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
      obtain ⟨y, rfl⟩ := Additive.ofMul.surjective y
      obtain ⟨z, rfl⟩ := Additive.ofMul.surjective z
      simp only [← ofMul_mul, polar_normalizedPullback, pairing_mul_left_of_cubeClass_eq_one hc])
    (QuadraticMap.polar_zsmul_left_of_parallelogram hpar (normalizedPullback_zero c T))

/-- The quadratic map of a symmetric class with trivial cube is the normalised pullback. -/
@[simp]
lemma coe_normalizedPullbackQuadraticMap (hc : cubeClass c = 1) (hsym : pullback ι[G].left c = c)
    (T : Over S) : ⇑(normalizedPullbackQuadraticMap hc hsym T) = normalizedPullback c T :=
  (rfl)

end TauCeti.AlgebraicGeometry.LineBundleClass
