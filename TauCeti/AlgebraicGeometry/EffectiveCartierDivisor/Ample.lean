/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Copyright (c) 2026 The QPainleve contributors. All rights reserved. -/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.Components
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension

/-!
# Ampleness on effective Cartier divisors

An effective Cartier divisor on a scheme of dimension at most two has dimension at most one. Over
a field `k`, a line bundle of positive degree on every integral closed curve of the ambient scheme
that is proper over `k` restricts to an ample line bundle on every effective Cartier divisor that
is proper over `k`; the ambient scheme itself need not be proper
(`IdealSheafData.IsEffectiveCartier.isAmple_pullback_subschemeι_of_intersectionNumber_pos`).
This is the step of the Nakai–Moishezon criterion that passes from positivity on curves to
ampleness on a divisor in a multiple of the given class.

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), file
`QPainleve/AlgebraicGeometry/Curves/Degree/Components.lean`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, proof of Theorem V.1.10.
* [O. Debarre, *Introduction to Mori Theory*, proof of Theorem 4.1](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/M22.pdf),
  for the use of the degree criterion in
  `IdealSheafData.IsEffectiveCartier.isAmple_pullback_subschemeι_of_intersectionNumber_pos`.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

open TauCeti.AlgebraicGeometry

/-- **Ampleness on effective Cartier divisors of a surface.** Let `X` be a scheme of dimension at
most two over a field `k`, and `a` a line-bundle class of positive degree on every integral closed
curve of `X` that is proper over `k`. Then the restriction of `a` to every effective Cartier
divisor of `X` that is proper over `k` is ample. -/
theorem isAmple_pullback_subschemeι_of_intersectionNumber_pos
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {I : X.IdealSheafData} [IsProper (I.subscheme ↘ Spec (.of k))] (hI : I.IsEffectiveCartier)
    (hX : topologicalKrullDim X ≤ 2) (a : LineBundleClass X)
    (ha : ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
      (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
        topologicalKrullDim C = 1 → 0 < LineBundleClass.intersectionNumber k i a) :
    (LineBundleClass.pullback I.subschemeι a).IsAmple := by
  refine (LineBundleClass.isAmple_iff_intersectionNumber_pos_of_topologicalKrullDim_le_one
    (k := k) _ (hI.topologicalKrullDim_subscheme_le (d := 1) hX)).mpr
    fun C _ _ i _ hi hC ↦ ?_
  have : IsProper (C ↘ Spec (.of k)) := by rw [hi]; infer_instance
  rw [LineBundleClass.intersectionNumber_pullback]
  exact ha C (i ≫ I.subschemeι) (by rw [hi, I.over_eq_subschemeι_comp, Category.assoc]) hC

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
