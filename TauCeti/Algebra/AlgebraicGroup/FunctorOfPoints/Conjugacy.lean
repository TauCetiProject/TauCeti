/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Specializing a conjugator over an algebraically closed extension

Let an affine group of finite type over a field `k` act by conjugation.
For any algebraically closed extension `K` of `k`, a point over a nonzero
`k`-algebra specializes to a `K`-point. One specialization preserves every
conjugacy equation between `k`-points after extending scalars to `K`.

Only the image of the coordinate algebra at the given point needs a map to
`K`. The coefficient algebra may be arbitrarily large. For example, when
comparing two identifications of a torus, a single conjugator over `K`
works for all of its `k`-points.
-/

public section

open AlgHom

namespace WithConv

/-- A point over a nonzero algebra specializes to a point over any algebraically closed
extension of the base field, preserving all conjugacy equations on base field points.
Containment of kernels means that every regular function vanishing at the given point
still vanishes at the specialization. -/
theorem exists_specialization_conj {k K H R : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] [Semiring H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommSemiring R] [Algebra k R] [Nontrivial R]
    (g : WithConv (H →ₐ[k] R)) :
    ∃ q : WithConv (H →ₐ[k] K),
      RingHom.ker g.ofConv.toRingHom ≤ RingHom.ker q.ofConv.toRingHom ∧
      ∀ x y : WithConv (H →ₐ[k] k),
        g * mapValue (Algebra.ofId k R) x * g⁻¹ = mapValue (Algebra.ofId k R) y →
          q * mapValue (Algebra.ofId k K) x * q⁻¹ = mapValue (Algebra.ofId k K) y := by
  let := (algebraMap k R).commSemiringToCommRing
  let S := g.ofConv.range
  let s : WithConv (H →ₐ[k] S) := toConv g.ofConv.rangeRestrict
  have : Algebra.FiniteType k S :=
    .of_surjective g.ofConv.rangeRestrict g.ofConv.rangeRestrict_surjective
  obtain ⟨e, _⟩ := TauCeti.exists_algHom_apply_ne_zero_of_not_isNilpotent
    (k := k) (A := S) (K := K) (x := 1) not_isNilpotent_one
  refine ⟨mapValue e s, ?_, fun x y h ↦ ?_⟩
  · rw [mapValue_apply]
    exact (AlgHom.ker_rangeRestrict g.ofConv).ge.trans
      ((Ideal.ker_le_comap _).trans_eq (AlgHom.comap_ker e g.ofConv.rangeRestrict))
  · have hs : s * mapValue (Algebra.ofId k S) x * s⁻¹ = mapValue (Algebra.ofId k S) y := by
      apply mapValue_injective (φ := S.val) Subtype.val_injective
      have hg : mapValue S.val s = g := by
        rw [mapValue_apply]
        exact congrArg toConv g.ofConv.val_comp_rangeRestrict
      simpa only [map_mul, map_inv, hg, mapValue_mapValue_ofId] using h
    simpa only [map_mul, map_inv, mapValue_mapValue_ofId] using congrArg (mapValue e) hs

end WithConv
