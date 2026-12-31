/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Equality in the tangent bundle from an injective derivative

Tangent vectors at two points `x` and `y` of a manifold which are only propositionally equal have
different types, and are compared as points of the tangent bundle. They agree there if the
derivative `mvfderiv I f x` of a vector-valued map is injective and sends them to the same vector
(`TauCeti.tangentBundle_mk_eq_of_mvfderiv_eq`). For `f` an extended chart, this is equality of the
coordinates of the two vectors.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Two tangent vectors at equal points are equal in the tangent bundle if a map with injective
derivative at this point sends them to the same vector. -/
theorem tangentBundle_mk_eq_of_mvfderiv_eq {f : M → F} {x y : M} (h : y = x)
    {w : TangentSpace I y} {v : TangentSpace I x} (hinj : Function.Injective (mvfderiv I f x))
    (hwv : mvfderiv I f y w = mvfderiv I f x v) :
    (⟨y, w⟩ : TangentBundle I M) = ⟨x, v⟩ := by
  subst h
  rw [hinj hwv]

end TauCeti
