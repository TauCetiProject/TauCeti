/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Order.Group.Action.Flag
public import TauCeti.LinearAlgebra.Basis.CompleteFlag
import TauCeti.LinearAlgebra.Basis.Triangular
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit

/-!
# The action of `GL(V)` on complete flags

Let `V` be a vector space over a division ring `K` with a basis `b` indexed by `Fin n`. The
automorphisms of `V` act on its complete flags, the maximal chains of subspaces, by taking images.
An automorphism `g` carries the flag `b.toFlag` of `b` to the flag of the basis `g b`. Hence the
orbit of `b.toFlag` consists of the flags of all bases of `V` indexed by `Fin n`, and its stabilizer
consists of the automorphisms whose matrix in the basis `b` is upper triangular.

## Main results

* `Module.Basis.units_smul_toFlag`: `g • b.toFlag` is the flag of the basis `g b`.
* `Module.Basis.mem_orbit_units_toFlag_iff`: the orbit of `b.toFlag` under `GL(V)` consists of the
  flags of bases.
* `Module.Basis.mem_stabilizer_units_toFlag_iff_repr`: `g` stabilizes `b.toFlag` exactly when the
  coordinates of `g (b j)` in `b` vanish after the `j`-th.
* `Module.Basis.mem_stabilizer_units_toFlag_iff`: over a field, `g` stabilizes `b.toFlag` exactly
  when its matrix in the basis `b` is upper triangular.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10.
-/

public section

open MulAction
open scoped Pointwise

namespace Module.Basis

variable {n : ℕ}

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (b : Basis (Fin n) K V)

/-- An automorphism carries the complete flag of a basis to the complete flag of the image of the
basis. -/
theorem units_smul_toFlag (g : (Module.End K V)ˣ) :
    g • b.toFlag = (b.map (LinearMap.GeneralLinearGroup.toLinearEquiv g)).toFlag := by
  ext p
  simp only [Flag.coe_pointwise_smul, toFlag_carrier, Set.mem_smul_set,
    Set.mem_range, exists_exists_eq_and, flag_map, Submodule.units_smul_eq_map_toLinearEquiv]

/-- **The orbit of the complete flag of a basis** under `GL(V)` consists of the complete flags of
the bases of `V` indexed by `Fin n`. -/
theorem mem_orbit_units_toFlag_iff {Φ : Flag (Submodule K V)} :
    Φ ∈ orbit (Module.End K V)ˣ b.toFlag ↔ ∃ e : Basis (Fin n) K V, e.toFlag = Φ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (b.units_smul_toFlag g).symm⟩
  · rintro ⟨e, rfl⟩
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (b.equiv e (Equiv.refl _)), ?_⟩
    refine (b.units_smul_toFlag _).trans (congrArg toFlag (eq_of_apply_eq fun i ↦ ?_))
    simp

/-- An automorphism `g` stabilizes the complete flag of `b` exactly when, for every `j`, the
coordinates of `g (b j)` in the basis `b` vanish after the `j`-th. -/
theorem mem_stabilizer_units_toFlag_iff_repr {g : (Module.End K V)ˣ} :
    g ∈ stabilizer (Module.End K V)ˣ b.toFlag ↔
      ∀ j i, j < i → b.repr ((g : Module.End K V) (b j)) i = 0 := by
  rw [mem_stabilizer_iff, units_smul_toFlag, toFlag_eq_toFlag_iff, flag_eq_flag_iff]
  simp

end DivisionRing

/-- **The stabilizer of the complete flag of a basis** `b` in `GL(V)` consists of the automorphisms
whose matrix in the basis `b` is upper triangular. -/
theorem mem_stabilizer_units_toFlag_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis (Fin n) K V) {g : (Module.End K V)ˣ} :
    g ∈ stabilizer (Module.End K V)ˣ b.toFlag ↔
      (LinearMap.toMatrix b b (g : Module.End K V)).IsUpperTriangular := by
  rw [mem_stabilizer_units_toFlag_iff_repr, forall_comm]
  simp only [Matrix.IsUpperTriangular, Matrix.BlockTriangular, LinearMap.toMatrix_apply, id]

end Module.Basis
