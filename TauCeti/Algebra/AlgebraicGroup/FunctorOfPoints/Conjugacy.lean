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
# Specializing a conjugator to a rational point

For an affine group of finite type over an algebraically closed field, a
conjugator over a nonzero extension algebra specializes to a rational point.
One specialization preserves every conjugacy equation between rational points
of the group. In particular a single rational conjugator works on all points of
a torus when comparing two identifications of its character lattice.

Only the image of the coordinate algebra at the given point needs a map back
to the ground field. The coefficient algebra may be arbitrarily large.
-/

public section

open WithConv

namespace AlgHom

/-- A point over a nonzero algebra has a rational specialization preserving
all its conjugacy equations on rational points. Containment of kernels means
that every regular function vanishing at the given point still vanishes at
the specialization. -/
theorem exists_specialization_conj {k H R : Type*} [Field k] [IsAlgClosed k] [Semiring H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [CommSemiring R] [Algebra k R] [Nontrivial R]
    (g : WithConv (H →ₐ[k] R)) :
    ∃ q : WithConv (H →ₐ[k] k),
      RingHom.ker g.ofConv.toRingHom ≤ RingHom.ker q.ofConv.toRingHom ∧
      ∀ x y : WithConv (H →ₐ[k] k),
        g * mapValue (Algebra.ofId k R) x * g⁻¹ = mapValue (Algebra.ofId k R) y →
          q * x * q⁻¹ = y := by
  let := (algebraMap k R).commSemiringToCommRing
  let S := g.ofConv.range
  let s : WithConv (H →ₐ[k] S) := toConv g.ofConv.rangeRestrict
  have : Algebra.FiniteType k S :=
    .of_surjective g.ofConv.rangeRestrict g.ofConv.rangeRestrict_surjective
  obtain ⟨e, _⟩ := TauCeti.exists_algHom_apply_ne_zero_of_not_isNilpotent
    (k := k) (A := S) (K := k) (x := 1) not_isNilpotent_one
  refine ⟨mapValue e s, ?_, fun x y h ↦ ?_⟩
  · intro z hz
    have hs : s.ofConv z = 0 := Subtype.ext (RingHom.mem_ker.mp hz)
    apply RingHom.mem_ker.mpr
    rw [mapValue_apply]
    exact (congrArg e hs).trans (map_zero e)
  · have hs : s * mapValue (Algebra.ofId k S) x * s⁻¹ = mapValue (Algebra.ofId k S) y := by
      apply mapValue_injective (φ := S.val) Subtype.val_injective
      have hg : mapValue S.val s = g := by
        rw [mapValue_apply]
        exact congrArg toConv g.ofConv.val_comp_rangeRestrict
      simpa only [map_mul, map_inv, hg, mapValue_mapValue_ofId] using h
    simpa only [map_mul, map_inv, mapValue_mapValue_ofId, Algebra.ofId_self, mapValue_id,
      MonoidHom.id_apply] using congrArg (mapValue e) hs

end AlgHom
