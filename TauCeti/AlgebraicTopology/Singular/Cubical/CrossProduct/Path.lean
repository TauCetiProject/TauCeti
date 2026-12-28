/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Assoc

/-!
# The boundary of the cubical cross product with a path

A path `γ` of `X` is a singular `1`-cube, with boundary `γ 1 - γ 0`. By the Leibniz rule, the
boundary of the cross product `γ × d` with a normalized cubical chain `d` of `Y` is the slice of `d`
at `γ 1`, minus the slice at `γ 0`, minus `γ × ∂d`. When `∂d` comes from a space `A` over `Y`, as
for a relative cycle, the last term comes from `X × A`
(`TauCeti.NormalizedCubicalChain.exists_boundary_cast_crossProduct_path_eq`).

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti.NormalizedCubicalChain

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  (R : Type*) [CommRing R]

/-- **The boundary of the cross product of a path with a relative cycle.** If the boundary of a
chain `d` of `Y` comes from `A`, the boundary of the cross product of a path `γ` of `X` with `d` is
the slice of `d` at the end of `γ`, minus the slice at its start, minus the image of a chain of
`X × A`. -/
theorem exists_boundary_cast_crossProduct_path_eq (j : C(A, Y)) (γ : C(I, X)) {n : ℕ}
    (d : NormalizedCubicalChain Y R n)
    (hd : ∀ m (h : n = m + 1), ∃ a, map R j m a = boundary Y R m (cast R h d)) :
    ∃ w : NormalizedCubicalChain (X × A) R n,
      boundary (X × Y) R n (cast R (Nat.add_comm 1 n) (crossProduct X Y R 1 n
          (ofCube X R (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩)) d)) =
        map R (.prodMk (.const Y (γ 1)) (.id Y)) n d -
          map R (.prodMk (.const Y (γ 0)) (.id Y)) n d -
            map R ((ContinuousMap.id X).prodMap j) n w := by
  set c : SingularCube X 1 := γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩
  have hc : boundary X R 0 (ofCube X R c) =
      ofCube X R (SingularCube.point (γ 1)) - ofCube X R (SingularCube.point (γ 0)) := by
    rw [boundary_ofCube]
    simp [SingularCube.face_eq_point, c]
  obtain _ | m := n
  · refine ⟨0, ?_⟩
    have h := boundary_crossProduct_zero_right R (ofCube X R c) d
    rw [hc, map_sub, LinearMap.sub_apply] at h
    rw [map_zero (map R ((ContinuousMap.id X).prodMap j) 0), sub_zero, ← crossProduct_point_left,
      ← crossProduct_point_left, cast_rfl, cast_rfl, cast_rfl]
    exact h
  · obtain ⟨a, ha⟩ := hd m rfl
    refine ⟨cast R (Nat.add_comm 1 m) (crossProduct X A R 1 m (ofCube X R c) a), ?_⟩
    have h := boundary_crossProduct R (p := 0) (ofCube X R c) d
    rw [hc, map_sub, LinearMap.sub_apply] at h
    have h' := congrArg (cast R (by omega : 0 + m + 1 = m + 1)) h
    rw [← boundary_cast, NormalizedCubicalChain.cast_cast, map_add, map_sub] at h'
    refine h'.trans ?_
    rw [← crossProduct_point_left, ← crossProduct_point_left, map_cast, map_crossProduct, map_id,
      LinearMap.id_apply, ha, cast_rfl]
    simp [sub_eq_add_neg]

end TauCeti.NormalizedCubicalChain
