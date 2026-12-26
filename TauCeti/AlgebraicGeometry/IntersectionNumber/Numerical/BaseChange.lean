/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-!
# Numerical intersection numbers and extension of the ground field

The numerical intersection number of line-bundle classes on a quasi-compact quasi-separated scheme
over a field, for instance on a proper one, is an alternating sum of Euler characteristics of line
bundles, and flat base change of cohomology preserves each of them. Hence it does not change under
extension of the ground field. No bound on the dimension is needed.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerIntersectionNumber_pullback_of_isPullback`.

## References

* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
/-- **Extension of the ground field** preserves the Euler characteristic of a line-bundle class on a
quasi-compact quasi-separated scheme, for instance a proper one. -/
theorem twistedEulerChar_trivial_pullback_of_isPullback [CompactSpace X] [QuasiSeparatedSpace X]
    (a : LineBundleClass X) :
    Scheme.Modules.twistedEulerChar K (InvertibleSheaf.trivial Y).obj (pullback g a) =
      Scheme.Modules.twistedEulerChar k (InvertibleSheaf.trivial X).obj a := by
  -- `Y` is affine over `X`, so it is quasi-compact and quasi-separated too.
  have hg : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g
  obtain ⟨m, hm⟩ := Scheme.Modules.exists_subsingleton_cohomology X
  obtain ⟨n, hn⟩ := Scheme.Modules.exists_subsingleton_cohomology Y
  rw [Scheme.Modules.twistedEulerChar_trivial_eq_eulerCharBelow k (n := max m n)
      fun L i hi ↦ hm L.obj i ((le_max_left m n).trans hi),
    Scheme.Modules.twistedEulerChar_trivial_eq_eulerCharBelow K (n := max m n)
      fun L i hi ↦ hn L.obj i ((le_max_right m n).trans hi),
    eulerCharBelow_pullback H]

include H in
/-- **Extension of the ground field** preserves numerical intersection numbers on a quasi-compact
quasi-separated scheme, for instance a proper one. -/
theorem eulerIntersectionNumber_pullback_of_isPullback {ι : Type*} [Fintype ι] [CompactSpace X]
    [QuasiSeparatedSpace X] (a : ι → LineBundleClass X) :
    eulerIntersectionNumber K (fun i ↦ pullback g (a i)) = eulerIntersectionNumber k a := by
  simp_rw [eulerIntersectionNumber_eq_sum, ← pullbackHom_apply, ← map_prod, pullbackHom_apply,
    twistedEulerChar_trivial_pullback_of_isPullback H]

end TauCeti.AlgebraicGeometry.LineBundleClass
