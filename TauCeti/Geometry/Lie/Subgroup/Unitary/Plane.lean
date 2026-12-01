/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# The orthogonal group of a plane and its coadjoint orbits

Let `V` be a two-dimensional real inner product space, with orthogonal group
`O(V) = unitary (V →L[ℝ] V)`, a compact Lie group, and special orthogonal group
`SO(V) = TauCeti.specialOrthogonalGroup V`. This file shows that `SO(V)` is a maximal torus of
`O(V)` and computes the coadjoint orbits of `O(V)`. They show that Kostant's convexity theorem for
projected coadjoint orbits needs the group to be connected.

* **The maximal torus.** For an orientation of `V`, the rotations `θ ↦ R_θ` parametrize `SO(V)`
  (`Orientation.range_rotation_eq_specialOrthogonalGroup`). So `SO(V)` is connected and
  commutative, and as a closed subgroup of the compact group `O(V)` it is a torus. It is a
  maximal torus: a torus containing it is connected and contains `1`, so it lies in the clopen
  subgroup `SO(V)`
  (`TauCeti.isMaximalTorus_specialOrthogonalGroup_of_finrank_eq_two`). Its Weyl group
  `N(SO(V)) / SO(V)` is `O(V) / SO(V)`, of order two
  (`TauCeti.natCard_normalizerQuotient_specialOrthogonalGroup`), and a reflection acts on the Lie
  algebra `𝔬(V)` by `-1` (`TauCeti.adjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`).
* **Coadjoint orbits.** Since `O(V)` acts on the dual `𝔬(V)*` of its Lie algebra by the
  determinant (`TauCeti.coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`), the
  coadjoint orbit of `ν` is `{ν, -ν}`
  (`TauCeti.range_coadjointRepresentation_unitary_of_finrank_eq_two`), and its projection to the
  dual of a subspace `t` of `𝔬(V)` is `{ν|_t, -ν|_t}`
  (`TauCeti.range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`). The orbit of
  `ν` under `SO(V)` is the point `ν`
  (`TauCeti.range_coadjointRepresentation_unitary_specialOrthogonalGroup_of_finrank_eq_two`).

For a compact connected Lie group `K` with maximal torus `T` and Weyl group `W`, Kostant's theorem
says that the projection of the coadjoint orbit of `ν ∈ 𝔱*` to `𝔱*` is the convex hull of the
projected Weyl orbit `W · ν`
(`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull`).
For the disconnected group `K = O(V)`, with `T = SO(V)`, an open subgroup whose Lie algebra is
therefore all of `𝔬(V)`, the Weyl group acts by `±1` and `W · ν = {ν, -ν}`. This is also the
coadjoint orbit, which is its own projection, while the convex hull is the segment `[-ν, ν]`
(`TauCeti.convexHull_range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`). So for
`ν ≠ 0` the projected orbit is not convex
(`TauCeti.convex_range_domRestrict_coadjointRepresentation_unitary_iff_of_finrank_eq_two`), and
Kostant's equality fails. Only the equality of convex hulls, which holds for every compact group
(`TauCeti.Lie.convexHull_range_domRestrict_coadjointRepresentation`), survives. For the connected
group `SO(V)` both sides are the point `ν`.

## Main results

* `TauCeti.isMaximalTorus_specialOrthogonalGroup_of_finrank_eq_two`: `SO(V)` is a maximal torus
  of `O(V)`.
* `TauCeti.range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`: the projected
  coadjoint orbits of `O(V)` are the pairs `{ν|_t, -ν|_t}`.
* `TauCeti.convexHull_range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two`: their
  convex hulls are the segments `[-ν|_t, ν|_t]`.
* `TauCeti.convex_range_domRestrict_coadjointRepresentation_unitary_iff_of_finrank_eq_two`: they
  are convex only when `ν|_t = 0`.

## References

* B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Annales scientifiques
  de l'École Normale Supérieure 6 (1973), 413–455.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1 (convexity of torus moment maps, applied to a coadjoint orbit).
-/

public section

noncomputable section

open Module Set

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The maximal torus -/

section Torus

variable [CompleteSpace V]

section Rotation

variable [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- **The rotations of an oriented plane are its special orthogonal transformations.** -/
theorem _root_.Orientation.range_rotation_eq_specialOrthogonalGroup :
    range (fun θ : Real.Angle ↦ Unitary.linearIsometryEquiv.symm (o.rotation θ)) =
      specialOrthogonalGroup V := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ (Fact.out : finrank ℝ V = 2)
  ext g
  simp only [mem_range, SetLike.mem_coe, mem_specialOrthogonalGroup_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    rw [Unitary.det_coe_symm_linearIsometryEquiv, o.linearEquiv_det_rotation, Units.val_one]
  · intro hg
    obtain ⟨θ, hθ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos
      (f := Unitary.linearIsometryEquiv g) (by
        rw [← LinearEquiv.coe_det, ← Unitary.det_coe_symm_linearIsometryEquiv,
          MulEquiv.symm_apply_apply, hg]
        exact one_pos)
    exact ⟨θ, by rw [← hθ, MulEquiv.symm_apply_apply]⟩

end Rotation

variable (hV : finrank ℝ V = 2)
include hV

/-- In a plane, the special orthogonal group is connected: it is the continuous image of `ℝ`
under `t ↦ R_t`. -/
theorem isConnected_specialOrthogonalGroup_of_finrank_eq_two :
    IsConnected (specialOrthogonalGroup V : Set (unitary (V →L[ℝ] V))) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have : Fact (finrank ℝ V = 2) := ⟨hV⟩
  let o : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hV).orientation
  rw [← o.range_rotation_eq_specialOrthogonalGroup]
  have hsurj : Function.Surjective ((↑) : ℝ → Real.Angle) := QuotientAddGroup.mk_surjective
  rw [← hsurj.range_comp]
  refine isConnected_range (Continuous.subtype_mk ?_ _)
  -- The rotation by the angle `t` is `cos t • id + sin t • J`.
  have h : Continuous (fun t : ℝ ↦ ((Unitary.linearIsometryEquiv.symm (o.rotation t) :
      unitary (V →L[ℝ] V)) : V →L[ℝ] V)) := by
    have h' : (fun t : ℝ ↦ ((Unitary.linearIsometryEquiv.symm (o.rotation t) :
      unitary (V →L[ℝ] V)) : V →L[ℝ] V)) = fun t ↦
        Real.cos t • ContinuousLinearMap.id ℝ V +
          Real.sin t • ((o.rightAngleRotation.toContinuousLinearEquiv : V ≃L[ℝ] V) :
            V →L[ℝ] V) := by
      ext t x
      simp [o.rotation_apply]
    rw [h']
    fun_prop
  exact h

/-- In a plane, the special orthogonal group is commutative: rotations compose by adding their
angles. -/
theorem isMulCommutative_specialOrthogonalGroup_of_finrank_eq_two :
    IsMulCommutative (specialOrthogonalGroup V) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have : Fact (finrank ℝ V = 2) := ⟨hV⟩
  let o : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hV).orientation
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  obtain ⟨α, hα⟩ : (a : unitary (V →L[ℝ] V)) ∈ range fun θ : Real.Angle ↦
      Unitary.linearIsometryEquiv.symm (o.rotation θ) := by
    rw [o.range_rotation_eq_specialOrthogonalGroup]
    exact a.property
  obtain ⟨β, hβ⟩ : (b : unitary (V →L[ℝ] V)) ∈ range fun θ : Real.Angle ↦
      Unitary.linearIsometryEquiv.symm (o.rotation θ) := by
    rw [o.range_rotation_eq_specialOrthogonalGroup]
    exact b.property
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hα, ← hβ, ← map_mul, ← map_mul,
    LinearIsometryEquiv.mul_def, LinearIsometryEquiv.mul_def, o.rotation_trans,
    o.rotation_trans, add_comm]

/-- **`SO(2)` is a maximal torus of `O(2)`.** In a plane, the special orthogonal group is a
compact connected commutative subgroup of the orthogonal group, and it contains every torus
containing it: a torus is connected and contains `1`, so it lies in the clopen subgroup `SO(V)`. -/
theorem isMaximalTorus_specialOrthogonalGroup_of_finrank_eq_two :
    Lie.IsMaximalTorus (specialOrthogonalGroup V) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have hT : Lie.IsTorus (specialOrthogonalGroup V) :=
    ⟨isClosed_specialOrthogonalGroup.isCompact,
      isConnected_specialOrthogonalGroup_of_finrank_eq_two hV,
      isMulCommutative_specialOrthogonalGroup_of_finrank_eq_two hV⟩
  refine Lie.isMaximalTorus_iff.2 ⟨hT, fun T' hT' _ ↦ ?_⟩
  exact hT'.isConnected.isPreconnected.subset_isClopen isClopen_specialOrthogonalGroup
    ⟨1, T'.one_mem, (specialOrthogonalGroup V).one_mem⟩

end Torus

/-! ### Coadjoint orbits -/

section Orbit

variable [FiniteDimensional ℝ V] (hV : finrank ℝ V = 2)
include hV

/-- **The coadjoint orbits of `O(2)`.** In a plane, the coadjoint orbit of `ν ∈ 𝔬(V)*` under
`O(V)` is `{ν, -ν}`: rotations fix `ν` and reflections send it to `-ν`. -/
theorem range_coadjointRepresentation_unitary_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    range (fun g : unitary (V →L[ℝ] V) ↦
      Lie.coadjointRepresentation ℝ (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν) =
      {ν, -ν} := by
  ext μ
  simp only [mem_range, mem_insert_iff, mem_singleton_iff,
    coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two hV]
  constructor
  · rintro ⟨g, rfl⟩
    rcases Unitary.det_eq_one_or_eq_neg_one g with h | h
    · exact Or.inl (by rw [h, one_smul])
    · exact Or.inr (LinearMap.ext fun ξ ↦ by simp [h])
  · rintro (rfl | rfl)
    · exact ⟨1, by rw [← Unitary.detMonoidHom_apply, map_one, one_smul]⟩
    · obtain ⟨r, hr⟩ := Unitary.exists_det_eq_neg_one (V := V) (by omega)
      exact ⟨r, LinearMap.ext fun ξ ↦ by simp [hr]⟩

/-- **The projected coadjoint orbits of `O(2)`.** In a plane, the projection of the coadjoint
orbit of `ν` to the dual of a subspace `t` of `𝔬(V)` is `{ν|_t, -ν|_t}`. For `t` the Lie algebra
of the maximal torus `SO(V)`, which is all of `𝔬(V)`, this is the projection in Kostant's
convexity theorem. -/
theorem range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))))
    (t : Submodule ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    range (fun g : unitary (V →L[ℝ] V) ↦ (Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν).domRestrict t) =
      {ν.domRestrict t, -ν.domRestrict t} := by
  have hneg : (-ν).domRestrict t = -ν.domRestrict t := LinearMap.ext fun ξ ↦ by simp
  rw [range_comp' (fun μ : Dual ℝ _ ↦ μ.domRestrict t),
    range_coadjointRepresentation_unitary_of_finrank_eq_two hV, image_pair, hneg]

/-- **The convex hulls of the projected coadjoint orbits of `O(2)`.** In a plane, the convex hull
of the projection of the coadjoint orbit of `ν` to the dual of a subspace `t` of `𝔬(V)` is the
segment `[-ν|_t, ν|_t]`. For a compact group this is the convex hull of the projected Weyl orbit
(`TauCeti.Lie.convexHull_range_domRestrict_coadjointRepresentation`). -/
theorem convexHull_range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))))
    (t : Submodule ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    convexHull ℝ (range fun g : unitary (V →L[ℝ] V) ↦ (Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν).domRestrict t) =
      segment ℝ (-ν.domRestrict t) (ν.domRestrict t) := by
  rw [range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two hV, convexHull_pair,
    segment_symm]

/-- **Kostant's convexity theorem fails for `O(2)`.** In a plane, the projection of the coadjoint
orbit of `ν` under the disconnected group `O(V)` to the dual of a subspace `t` of `𝔬(V)` is convex
only when `ν` vanishes on `t`: otherwise it is the pair `{ν|_t, -ν|_t}`, which omits the midpoint
`0` of its convex hull. For `t` the Lie algebra of the maximal torus `SO(V)`, the projected orbit
is therefore not the convex hull of the projected Weyl orbit, as it is for compact connected
groups (`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull`). -/
theorem convex_range_domRestrict_coadjointRepresentation_unitary_iff_of_finrank_eq_two
    {ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))}
    {t : Submodule ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))} :
    Convex ℝ (range fun g : unitary (V →L[ℝ] V) ↦ (Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν).domRestrict t) ↔
      ν.domRestrict t = 0 := by
  rw [range_domRestrict_coadjointRepresentation_unitary_of_finrank_eq_two hV]
  refine ⟨fun hc ↦ ?_, fun h ↦ by simp [h]⟩
  -- The midpoint `0` of `ν|_t` and `-ν|_t` lies in the convex set `{ν|_t, -ν|_t}`.
  have h0 := hc (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_neg, add_neg_cancel, mem_insert_iff, mem_singleton_iff] at h0
  rcases h0 with h | h
  · exact h.symm
  · exact neg_eq_zero.1 h.symm

/-- **The coadjoint orbits of `SO(2)` are points.** In a plane, the rotations fix every
`ν ∈ 𝔬(V)*`, so the orbit of `ν` under the connected group `SO(V)` is `{ν}`, which is convex, in
accordance with Kostant's theorem. -/
theorem range_coadjointRepresentation_unitary_specialOrthogonalGroup_of_finrank_eq_two
    (ν : Dual ℝ (GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))) :
    range (fun g : specialOrthogonalGroup V ↦ Lie.coadjointRepresentation ℝ
      (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) g ν) = {ν} := by
  ext μ
  simp only [mem_range, mem_singleton_iff,
    coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two hV]
  refine ⟨?_, fun h ↦ ⟨1, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    rw [mem_specialOrthogonalGroup_iff.1 g.property, one_smul]
  · rw [h, OneMemClass.coe_one, ← Unitary.detMonoidHom_apply, map_one, one_smul]

end Orbit

end TauCeti
