/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Centralizer
public import TauCeti.Geometry.Lie.Subgroup.Radical.Conjugation
public import TauCeti.Topology.Algebra.Group.Units.Conjugation
import TauCeti.LinearAlgebra.Eigenspace.Separation
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Unipotent action modulo the radical

Let `H` normalize `N`. The subgroup `centralizerModRadical H N` acts trivially
on the Lie algebra of `N` modulo the solvable radical of the Lie algebra
of `H`. Thus the action of a product `u * c` agrees there with that of `u`.
A common dimension bound extends unipotence to the closure of the product.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Proposition 8.2(c),
  pp. 377–378. We use the weight calculation in the real case.
-/

public section

open Set Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N U : Subgroup Aˣ} {u c g : Aˣ} {x : A}

private theorem pow_conjLinear_mul_sub_mem_linearLieSubalgebraRadical
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) (hu : u ∈ H) (hc : c ∈ centralizerModRadical H N)
    (hx : x ∈ N.linearLieSubalgebra) (n : ℕ) :
    ((Units.conjLinear ℝ (u * c) - 1) ^ n) x -
      ((Units.conjLinear ℝ u - 1) ^ n) x ∈ linearLieSubalgebraRadical H := by
  have hs (m : ℕ) : ((Units.conjLinear ℝ u - 1) ^ m) x ∈ N.linearLieSubalgebra := by
    have hm (y : A) (hy : y ∈ N.linearLieSubalgebra.toSubmodule) :
        Units.conjLinear ℝ u y ∈ N.linearLieSubalgebra.toSubmodule := by
      rw [Units.conjLinear_apply, Units.inv_eq_val_inv]
      exact Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (hn hu) hy
    simpa only [one_smul, LieSubalgebra.mem_toSubmodule] using
      Module.End.pow_sub_smul_one_mem hm 1 m x hx
  induction n with
  | zero => simp
  | succ n ih =>
    let a := ((Units.conjLinear ℝ (u * c) - 1) ^ n) x
    let b := ((Units.conjLinear ℝ u - 1) ^ n) x
    have h1 : Units.conjLinear ℝ (u * c) (a - b) ∈ linearLieSubalgebraRadical H := by
      simp only [Units.conjLinear_apply, Units.inv_eq_val_inv]
      exact conj_mem_linearLieSubalgebraRadical
        (Subgroup.le_normalizer (H.mul_mem hu (centralizerModRadical_le H N hc))) ih
    have h2 : Units.conjLinear ℝ u (Units.conjLinear ℝ c b - b) ∈ linearLieSubalgebraRadical H := by
      simp only [Units.conjLinear_apply, Units.inv_eq_val_inv]
      exact conj_mem_linearLieSubalgebraRadical
        (Subgroup.le_normalizer hu) ((mem_centralizerModRadical_iff.mp hc).2 _ (hs n))
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    have he : Units.conjLinear ℝ (u * c) a - a - (Units.conjLinear ℝ u b - b) =
        Units.conjLinear ℝ (u * c) (a - b) +
          Units.conjLinear ℝ u (Units.conjLinear ℝ c b - b) - (a - b) := by
      simp only [map_mul, mul_apply_eq_comp, map_sub]
      abel
    rw [he]
    exact (linearLieSubalgebraRadical H).sub_mem ((linearLieSubalgebraRadical H).add_mem h1 h2) ih

/-- The closure of the product of `U` with `centralizerModRadical H N`
acts unipotently on the Lie algebra of `N` modulo the radical of the Lie algebra of `H`. -/
theorem pow_conjLinear_sub_one_mem_linearLieSubalgebraRadical_of_mem_topologicalClosure_sup
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) (hu : U ≤ H)
    (hp : ∀ u ∈ U, IsNilpotent (Units.conjLinear ℝ u - 1))
    (hg : g ∈ (U ⊔ centralizerModRadical H N).topologicalClosure)
    (hx : x ∈ N.linearLieSubalgebra) :
    ((Units.conjLinear ℝ g - 1) ^ finrank ℝ A) x ∈ linearLieSubalgebraRadical H := by
  let f (a : Aˣ) := ((Units.conjLinear ℝ a - 1) ^ finrank ℝ A) x
  have hc : IsClosed (f ⁻¹' (linearLieSubalgebraRadical H : Set A)) :=
    (linearLieSubalgebraRadical H).isClosed_of_finiteDimensional.preimage
      (TauCeti.continuous_pow_conjLinear_sub_one ℝ x _)
  refine closure_minimal (s := (↑(U ⊔ centralizerModRadical H N) : Set Aˣ)) ?_ hc hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (hu.trans (le_normalizer_centralizerModRadical hn))]
  rintro _ ⟨u, hum, c, hcm, rfl⟩
  have he := (Units.conjLinear ℝ u - 1).aeval_self_charpoly
  rw [(hp u hum).charpoly_eq_X_pow_finrank, map_pow,
    Polynomial.aeval_X] at he
  have hr := pow_conjLinear_mul_sub_mem_linearLieSubalgebraRadical hn (hu hum) hcm hx (finrank ℝ A)
  rwa [he, LinearMap.zero_apply, sub_zero] at hr

/-- For an element of the product closure in the identity component,
every eigenvector in the Lie algebra of `N` with eigenvalue different
from one belongs to `[𝔥, rad 𝔥]`. -/
theorem mem_linearLieSubalgebraBracketRadical_of_conjLinear_eq_smul_of_mem_topologicalClosure_sup
    (hH : IsClosed (H : Set Aˣ)) (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) (hu : U ≤ H)
    (hp : ∀ u ∈ U, IsNilpotent (Units.conjLinear ℝ u - 1))
    (hg : g ∈ (U ⊔ centralizerModRadical H N).topologicalClosure)
    (hg' : g ∈ H.ambientConnectedComponentOfOne) (hx : x ∈ N.linearLieSubalgebra)
    {r : ℝ} (hr : r ≠ 1) (hw : Units.conjLinear ℝ g x = r • x) :
    x ∈ linearLieSubalgebraBracketRadical H := by
  have hd : r • x - x = (r - 1) • x := by rw [sub_smul, one_smul]
  have he (n : ℕ) : ((Units.conjLinear ℝ g - 1) ^ n) x = (r - 1) ^ n • x := by
    simpa only [one_smul] using
      Module.End.pow_sub_smul_one_apply_of_apply_eq_smul (μ := 1) hw n
  have hh : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h := pow_conjLinear_sub_one_mem_linearLieSubalgebraRadical_of_mem_topologicalClosure_sup
    hn hu hp hg hx
  rw [he] at h
  have hx' := ((linearLieSubalgebraRadical H).smul_mem_iff (pow_ne_zero _ hh)).mp h
  have h' := conj_sub_mem_linearLieSubalgebraBracketRadical hH hg' hx'
  have heq : g.val * x * ↑(g⁻¹) = r • x := by
    simpa only [Units.conjLinear_apply, Units.inv_eq_val_inv] using hw
  rw [heq, hd] at h'
  exact ((linearLieSubalgebraBracketRadical H).smul_mem_iff hh).mp h'

end Subgroup
