/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Separating bilinear maps and torsion

A module carrying a map that is linear and separating in its first argument, with values in a
torsion-free module, is itself torsion-free: if `r` is regular and `r • x₁ = r • x₂`, then
`r • B (x₁ - x₂) y = B (r • x₁ - r • x₂) y = 0` forces `B (x₁ - x₂) y = 0` for every `y`, so
`x₁ = x₂`. For instance, an abelian group carrying a nondegenerate integral bilinear form is
torsion-free, hence flat over `ℤ`.

## Main results

* `LinearMap.SeparatingLeft.isTorsionFree`: a module with a left-separating map, linear in its
  first argument and semilinear in its second, into a torsion-free module is torsion-free.
* `LinearMap.SeparatingLeft.isTorsion`: a pairing with zero left radical into a torsion module,
  with finitely generated right module, makes the left module torsion.
* `LinearMap.BilinForm.isTorsionFree_of_pos`: a positive definite form makes the module
  torsion-free.
-/

public section

namespace LinearMap

variable {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [AddCommGroup M] [Module R M]
  [AddCommMonoid N] [Module S N] [AddCommGroup P] [Module R P] [Module.IsTorsionFree R P]
  {I : S →+* R}

/-- A module carrying a map that is linear in its first argument, semilinear in its second and
separates points in its first argument, with values in a torsion-free module, is torsion-free. -/
theorem SeparatingLeft.isTorsionFree {B : M →ₗ[R] N →ₛₗ[I] P} (hB : B.SeparatingLeft) :
    Module.IsTorsionFree R M where
  isSMulRegular _ hr x₁ x₂ h := sub_eq_zero.1 <| hB _ fun y ↦ hr.smul_eq_zero_iff_right.1 <| by
    rw [← map_smul₂, smul_sub, sub_eq_zero.2 h, map_zero₂]

end LinearMap

namespace LinearMap

variable {R M N Q : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q]

/-- **Zero left radical into a torsion module.** Let `N` be a finitely generated `R`-module and `Q`
a torsion `R`-module. If `b : M →ₗ[R] N →ₗ[R] Q` has zero left radical, then `M` is torsion. -/
theorem SeparatingLeft.isTorsion [Module.Finite R N] {b : M →ₗ[R] N →ₗ[R] Q}
    (hQ : Module.IsTorsion R Q) (hb : b.SeparatingLeft) : Module.IsTorsion R M := by
  intro x
  obtain ⟨d, hd, hd0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (hQ.of_injective (range (b x)).injective_subtype)
  refine ⟨⟨d, hd0⟩, hb _ fun n ↦ ?_⟩
  have h := congr(Subtype.val $((Submodule.mem_annihilator.mp hd) ⟨b x n, n, rfl⟩
    Submodule.mem_top))
  simpa using h

end LinearMap

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **A positive definite form makes the module torsion-free.** If `B x x > 0` for every nonzero
`x`, then the form is left-separating, so the module is torsion-free by
`LinearMap.SeparatingLeft.isTorsionFree`. -/
theorem isTorsionFree_of_pos [LinearOrder R] {B : LinearMap.BilinForm R M}
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) : Module.IsTorsionFree R M :=
  SeparatingLeft.isTorsionFree (B := B) fun x hx ↦ by
    by_contra h
    exact (hpos x h).ne' (hx x)

end LinearMap.BilinForm
