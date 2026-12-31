/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Group.Conj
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

If `k` is itself algebraically closed, then conjugacy of `k`-points does not depend on the
coefficient algebra.

## Main results

* `WithConv.exists_subalgebra_mapValue_val_eq`: a point over a nonzero algebra is defined over a
  subalgebra that has a homomorphism to `K`.
* `WithConv.exists_specialization_conj`: the specialization of a conjugator.
* `TauCeti.HopfAlgebra.isConj_mapValue_ofId_iff`: in a group of finite type over an algebraically
  closed field, elements that are conjugate over some nonzero algebra are conjugate.
* `TauCeti.HopfAlgebra.conjClasses_map_mapValue_ofId_injective`: so the map to the conjugacy classes
  over a nonzero algebra is injective.
-/

public section

open AlgHom

namespace WithConv

/-- Let `H` be a bialgebra of finite type over a field `k`, and let `K` be an algebraically closed
extension of `k`. A point of `Spec H` over a nonzero `k`-algebra is defined over a subalgebra that
has a homomorphism to `K`. No antipode is needed. -/
theorem exists_subalgebra_mapValue_val_eq {k H R : Type*} (K : Type*) [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Semiring H] [Bialgebra k H] [Algebra.FiniteType k H]
    [CommSemiring R] [Algebra k R] [Nontrivial R] (g : WithConv (H →ₐ[k] R)) :
    ∃ (S : Subalgebra k R) (s : WithConv (H →ₐ[k] S)), mapValue S.val s = g ∧
      Nonempty (S →ₐ[k] K) := by
  let := (algebraMap k R).commSemiringToCommRing
  have : Algebra.FiniteType k g.ofConv.range := .of_surjective g.ofConv.rangeRestrict
    g.ofConv.rangeRestrict_surjective
  refine ⟨g.ofConv.range, toConv g.ofConv.rangeRestrict, ?_, TauCeti.nonempty_algHom⟩
  rw [mapValue_apply]
  exact congrArg toConv g.ofConv.val_comp_rangeRestrict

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
  obtain ⟨S, s, rfl, ⟨e⟩⟩ := exists_subalgebra_mapValue_val_eq K g
  refine ⟨mapValue e s, fun h hh ↦ ?_, fun x y h ↦ ?_⟩
  · have hs : s.ofConv h = 0 := Subtype.val_injective (by simpa [RingHom.mem_ker] using hh)
    simp [RingHom.mem_ker, hs]
  · have hs : s * mapValue (Algebra.ofId k S) x * s⁻¹ = mapValue (Algebra.ofId k S) y := by
      apply mapValue_injective (φ := S.val) Subtype.val_injective
      simpa only [map_mul, map_inv, mapValue_mapValue_ofId] using h
    simpa only [map_mul, map_inv, mapValue_mapValue_ofId] using congrArg (mapValue e) hs

end WithConv

namespace TauCeti.HopfAlgebra

open WithConv

universe u v w

/-- **Descent of conjugacy to an algebraically closed field.** Let `G = Spec H` be of finite type
over an algebraically closed field `K`. Two elements of `G(K)` are conjugate over some nonzero
`K`-algebra exactly when they are conjugate in `G(K)`. -/
theorem isConj_mapValue_ofId_iff {K : Type u} {H : Type v} [Field K] [IsAlgClosed K]
    [Semiring H] [_root_.HopfAlgebra K H] [Algebra.FiniteType K H] {g g' : WithConv (H →ₐ[K] K)}
    (A : Type w) [CommSemiring A] [Nontrivial A] [Algebra K A] :
    IsConj (AlgHom.mapValue (Algebra.ofId K A) g) (AlgHom.mapValue (Algebra.ofId K A) g') ↔
      IsConj g g' := by
  refine ⟨fun h ↦ ?_, MonoidHom.map_isConj _⟩
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  obtain ⟨y, -, hy⟩ := exists_specialization_conj (K := K) x
  exact isConj_iff.2 ⟨y, by simpa [Algebra.ofId_self, AlgHom.mapValue_id] using hy g g' hx⟩

/-- **The conjugacy classes over an algebraically closed field inject into those over an
extension.** Let `G = Spec H` be of finite type over an algebraically closed field `K`, and let `A`
be a nonzero `K`-algebra. Then the map from the conjugacy classes of `G(K)` to those of `G(A)` is
injective. -/
theorem conjClasses_map_mapValue_ofId_injective {K : Type u} {H : Type v} [Field K] [IsAlgClosed K]
    [Semiring H] [_root_.HopfAlgebra K H] [Algebra.FiniteType K H] (A : Type w) [CommSemiring A]
    [Nontrivial A] [Algebra K A] :
    Function.Injective (ConjClasses.map (AlgHom.mapValue (H := H) (Algebra.ofId K A))) :=
  ConjClasses.map_injective_iff.mpr fun _ _ ↦ (isConj_mapValue_ofId_iff A).mp

end TauCeti.HopfAlgebra
