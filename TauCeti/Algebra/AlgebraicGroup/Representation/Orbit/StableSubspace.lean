/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom

/-!
# Conjugacy in a subspace stable under a closed subgroup

Let `G` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, let `M` be a representation of `G`, and let `K` be a closed subgroup of `G` with Lie algebra
`𝔨`. Suppose that `K(k)` preserves a subspace `V` of `M`. If `v ∈ V` satisfies `V ⊆ 𝔨 • v`, then `V`
is finite-dimensional and the `K`-orbit of `v` is open in `V`. Two nonempty open subsets of `V`
meet, so any two such vectors are conjugate under `K(k)`.

## Main results

* `TauCeti.Comodule.exists_mem_quotientPointsSubgroup_basePointsRepresentation_eq`: the conjugacy
  of two vectors `v` and `w` of `V` with `V ⊆ 𝔨 • v` and `V ⊆ 𝔨 • w`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §7.c.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032, §4, for the use of this argument.
-/

public section

open WithConv

namespace TauCeti.Comodule

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **Vectors of a stable subspace with surjective orbit differentials are conjugate.** Let `J` be
the ideal of a closed subgroup `K` of `G`, and let `V` be a subspace of a representation of `G` that
`K(k)` preserves. If the Lie algebra of `K` carries each of the vectors `v` and `w` of `V` onto a
space containing `V`, then a rational point of `K` carries `v` to `w`. -/
theorem exists_mem_quotientPointsSubgroup_basePointsRepresentation_eq (J : HopfIdeal k H)
    (V : Submodule k M)
    (hV : ∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k k),
      ∀ m ∈ V, basePointsRepresentation (H := H) M g m ∈ V)
    {v w : M} (hv : v ∈ V) (hw : w ∈ V)
    (hdv : ∀ z ∈ V, ∃ d ∈ J.lieSubalgebra (B := k), differential (R := k) (H := H) (M := M) d v = z)
    (hdw : ∀ z ∈ V, ∃ d ∈ J.lieSubalgebra (B := k),
      differential (R := k) (H := H) (M := M) d w = z) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k k),
      basePointsRepresentation (H := H) M g v = w := by
  let π : H →ₐc[k] H ⧸ J.toIdeal := Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal
  let _ : Comodule k (H ⧸ J.toIdeal) M := Corestrict π.toCoalgHom
  have := HopfAlgebra.isReduced_of_charZero k (H ⧸ J.toIdeal)
  have hπ (g : WithConv (H ⧸ J.toIdeal →ₐ[k] k)) : BialgHom.mapDomain π g ∈
      CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k k) :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).2 fun a ha ↦ by
      rw [BialgHom.mapDomain_apply_apply, Bialgebra.Quotient.mkBialgHom_apply,
        Ideal.Quotient.eq_zero_iff_mem.2 (HopfIdeal.mem_toIdeal.2 ha), map_zero]
  -- The group `K` is reduced, so `V` is a representation of `K`.
  let S : Subcomodule k (H ⧸ J.toIdeal) M := .ofBasePointsStable V fun g m hm ↦ by
    rw [basePointsRepresentation_corestrict π g]
    exact hV _ (hπ g) m hm
  have hS {m : M} : m ∈ S ↔ m ∈ V := Subcomodule.mem_ofBasePointsStable _ _
  have hrange {m : M} (hm : m ∈ S) (hd : ∀ z ∈ V, ∃ d ∈ J.lieSubalgebra (B := k),
      differential (R := k) (H := H) (M := M) d m = z) :
      LinearMap.range ((differential (R := k) (H := H ⧸ J.toIdeal) (M := S)).toLinearMap.flip
        ⟨m, hm⟩) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun z ↦ ?_
    obtain ⟨d, hdJ, hdz⟩ := hd z (hS.1 z.property)
    refine ⟨(J.quotientLieEquiv (B := k)).symm ⟨d, hdJ⟩, Subtype.ext ?_⟩
    rw [LinearMap.flip_apply, LieHom.coe_toLinearMap, ← Subcomodule.subtype_apply,
      Hom.map_differential, Subcomodule.subtype_apply, differential_corestrict,
      ← HopfIdeal.quotientLieHom_apply, HopfIdeal.quotientLieHom_quotientLieEquiv_symm, hdz]
  have : Module.Finite k S := .of_surjective _ (LinearMap.range_eq_top.1 (hrange (hS.2 hv) hdv))
  obtain ⟨g, hg⟩ := exists_basePointsRepresentation_eq_of_range_eq_top _ _
    (hrange (hS.2 hv) hdv) (hrange (hS.2 hw) hdw)
  refine ⟨BialgHom.mapDomain π g, hπ g, ?_⟩
  rw [← basePointsRepresentation_corestrict π g]
  simpa using congrArg Subtype.val hg

end TauCeti.Comodule
