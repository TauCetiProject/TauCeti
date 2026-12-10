/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Inflation of functions from a subgroup along a homomorphism

Given a subgroup `K ≤ G`, a homomorphism `red : K →* N`, and a function `F : N → α` into a type
with zero, `K.inflateSubgroup red F : G → α` pulls `F` back along `red` on `K` and extends by `0`
outside `K`. The resulting function is supported on `K` and is left- and right-invariant under
multiplication by elements of `red.ker`.

## Main definitions and results

* `Subgroup.inflateSubgroup`: inflation of `F : N → α` along `red : K →* N`, zero outside `K`.
* `Subgroup.inflateSubgroup_of_mem`, `Subgroup.inflateSubgroup_of_notMem`: evaluation inside and
  outside `K`.
* `Subgroup.support_inflateSubgroup_subset`: the support of `K.inflateSubgroup red F` is contained
  in `K`.
* `Subgroup.inflateSubgroup_mul_left_of_mem_ker`,
  `Subgroup.inflateSubgroup_mul_right_of_mem_ker`: bi-invariance under `red.ker`.
* `Subgroup.inflateSubgroup_coe_mul`, `Subgroup.inflateSubgroup_mul_coe`: left and right
  covariance when `F` is a homomorphism.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` (`New.inflateConj`), generalized from `GL_n` over
local fields to arbitrary groups and homomorphisms.
-/

public section

namespace Subgroup

variable {G N α : Type*} [Group G] [Group N] [Zero α] (K : Subgroup G) (red : K →* N) (F : N → α)

/-- Inflate a function `F : N → α` along `red : K →* N` to `G`, extending by `0` outside `K`. -/
noncomputable def inflateSubgroup : G → α :=
  Function.extend (Subtype.val : K → G) (fun k ↦ F (red k)) 0

variable {K red F}

/-- On `g ∈ K`, `K.inflateSubgroup red F g = F (red ⟨g, hg⟩)`. -/
@[simp]
theorem inflateSubgroup_of_mem {g : G} (hg : g ∈ K) :
    K.inflateSubgroup red F g = F (red ⟨g, hg⟩) :=
  Subtype.val_injective.extend_apply (fun k ↦ F (red k)) 0 ⟨g, hg⟩

/-- Outside `K`, `K.inflateSubgroup red F g = 0`. -/
@[simp]
theorem inflateSubgroup_of_notMem {g : G} (hg : g ∉ K) : K.inflateSubgroup red F g = 0 :=
  Function.extend_apply' (fun k ↦ F (red k)) (0 : G → α) g fun ⟨k, hk⟩ ↦ hg (hk ▸ k.property)

/-- The support of `K.inflateSubgroup red F` is contained in `K`. -/
theorem support_inflateSubgroup_subset : Function.support (K.inflateSubgroup red F) ⊆ (K : Set G) :=
  fun _ hg ↦ by_contra fun hnot ↦ hg (inflateSubgroup_of_notMem hnot)

-- Equivariance on the subgroup extends off it because the transformation fixes zero.
private theorem inflateSubgroup_coe_mul_of_equivariant (k : K) (f : α → α) (hf : f 0 = 0)
    (hF : ∀ v : K, F (red (k * v)) = f (F (red v))) (g : G) :
    K.inflateSubgroup red F (k * g) = f (K.inflateSubgroup red F g) := by
  by_cases hg : g ∈ K
  · let v : K := ⟨g, hg⟩
    rw [← K.coe_mul k v, inflateSubgroup_of_mem (k * v).property, inflateSubgroup_of_mem hg]
    exact hF v
  · have hkg : (k : G) * g ∉ K := mt (K.mul_mem_cancel_left k.property).mp hg
    simp [hg, hkg, hf]

private theorem inflateSubgroup_mul_coe_of_equivariant (k : K) (f : α → α) (hf : f 0 = 0)
    (hF : ∀ v : K, F (red (v * k)) = f (F (red v))) (g : G) :
    K.inflateSubgroup red F (g * k) = f (K.inflateSubgroup red F g) := by
  by_cases hg : g ∈ K
  · let v : K := ⟨g, hg⟩
    rw [← K.coe_mul v k, inflateSubgroup_of_mem (v * k).property, inflateSubgroup_of_mem hg]
    exact hF v
  · have hgk : g * (k : G) ∉ K := mt (K.mul_mem_cancel_right k.property).mp hg
    simp [hg, hgk, hf]

/-- Left multiplication by `k ∈ red.ker` leaves `K.inflateSubgroup red F` unchanged. -/
theorem inflateSubgroup_mul_left_of_mem_ker {k : K} (hk : k ∈ red.ker) (g : G) :
    K.inflateSubgroup red F (k * g) = K.inflateSubgroup red F g :=
  inflateSubgroup_coe_mul_of_equivariant k id rfl (fun v ↦ by simp [MonoidHom.mem_ker.mp hk]) g

/-- Right multiplication by `k ∈ red.ker` leaves `K.inflateSubgroup red F` unchanged. -/
theorem inflateSubgroup_mul_right_of_mem_ker {k : K} (hk : k ∈ red.ker) (g : G) :
    K.inflateSubgroup red F (g * k) = K.inflateSubgroup red F g :=
  inflateSubgroup_mul_coe_of_equivariant k id rfl (fun v ↦ by simp [MonoidHom.mem_ker.mp hk]) g

variable (K)

section MonoidHom

variable {M : Type*} [MonoidWithZero M] (χ : N →* M)

/-- Multiplication on the left by a subgroup element acts through the composite homomorphism. -/
theorem inflateSubgroup_coe_mul (u : K) (g : G) :
    K.inflateSubgroup red χ ((u : G) * g) = χ (red u) * K.inflateSubgroup red χ g :=
  inflateSubgroup_coe_mul_of_equivariant u (χ (red u) * ·) (mul_zero _) (fun v ↦ by simp) g

/-- Multiplication on the right by a subgroup element acts through the composite homomorphism. -/
theorem inflateSubgroup_mul_coe (g : G) (u : K) :
    K.inflateSubgroup red χ (g * (u : G)) = K.inflateSubgroup red χ g * χ (red u) :=
  inflateSubgroup_mul_coe_of_equivariant u (· * χ (red u)) (zero_mul _) (fun v ↦ by simp) g

/-- The inflation of a homomorphism to a nontrivial codomain is nonzero exactly on the subgroup. -/
@[simp] theorem inflateSubgroup_ne_zero_iff [Nontrivial M] (g : G) :
    K.inflateSubgroup red χ g ≠ 0 ↔ g ∈ K := by
  by_cases hg : g ∈ K
  · rw [inflateSubgroup_of_mem hg]
    simp [hg, ((Group.isUnit (red ⟨g, hg⟩)).map χ).ne_zero]
  · simp [hg]

end MonoidHom

/-- Conjugating by a subgroup element leaves the inflation unchanged when the values of the
homomorphism commute. -/
theorem inflateSubgroup_conj {A : Type*} [CommMonoidWithZero A] (χ : N →* A) (u : K) (g : G) :
    K.inflateSubgroup red χ ((u : G) * g * (u : G)⁻¹) = K.inflateSubgroup red χ g := by
  have hu : χ (red u) * χ (red u⁻¹) = 1 := by
    simpa only [map_mul, map_one] using congrArg (fun v ↦ χ (red v)) (mul_inv_cancel u)
  rw [← Subgroup.coe_inv, K.inflateSubgroup_mul_coe χ, K.inflateSubgroup_coe_mul χ, mul_right_comm]
  simp only [hu, one_mul]

end Subgroup
