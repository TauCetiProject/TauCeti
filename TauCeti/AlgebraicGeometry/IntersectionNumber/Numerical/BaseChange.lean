/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-!
# Numerical intersection numbers and extension of the ground field

The numerical intersection number of line-bundle classes with a quasi-coherent module on a
quasi-compact quasi-separated scheme over a field, for instance on a proper one, is an alternating
sum of Euler characteristics of twists of the module, and flat base change of cohomology preserves
each of them. Hence it does not change under extension of the ground field. No bound on the
dimension is needed.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_pullback_of_isPullback`: the number
  `(∏ᵢ aᵢ · M)` for a quasi-coherent module `M`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_pullback_of_isPullback`: the
  number `(∏ᵢ aᵢ)`, the case `M = 𝒪_X`.

## References

* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {ι : Type*} [Fintype ι] {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [CompactSpace X] [QuasiSeparatedSpace X]

include H in
/-- **Extension of the ground field** preserves the numerical intersection numbers with a
quasi-coherent module on a quasi-compact quasi-separated scheme, for instance a proper one. -/
theorem AlgebraicGeometry.Scheme.Modules.eulerIntersectionNumber_pullback_of_isPullback
    (M : X.Modules) [M.IsQuasicoherent] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber K ((pullback g).obj M) (fun i ↦ LineBundleClass.pullback g (a i)) =
      eulerIntersectionNumber k M a := by
  simp_rw [eulerIntersectionNumber_eq_sum, ← LineBundleClass.pullbackHom_apply, ← map_prod,
    LineBundleClass.pullbackHom_apply, twistedEulerChar_pullback_of_isPullback H]

include H in
/-- **Extension of the ground field** preserves numerical intersection numbers on a quasi-compact
quasi-separated scheme, for instance a proper one. -/
theorem TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_pullback_of_isPullback
    (a : ι → LineBundleClass X) :
    eulerIntersectionNumber K (fun i ↦ pullback g (a i)) = eulerIntersectionNumber k a := by
  rw [eulerIntersectionNumber_def, eulerIntersectionNumber_def,
    ← Scheme.Modules.eulerIntersectionNumber_congr (InvertibleSheaf.pullbackTrivialObjIso g),
    Scheme.Modules.eulerIntersectionNumber_pullback_of_isPullback H]
