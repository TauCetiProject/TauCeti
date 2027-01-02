/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup

/-!
# Basic facts about representations of groups

For a representation `ρ` of a group `G`, every `ρ g` is bijective
(`Representation.apply_bijective`), so it sends only `0` to `0`
(`Representation.apply_eq_zero_iff`): `ρ g v ≠ 0` for `v ≠ 0` (`Representation.apply_ne_zero`).
It also preserves and reflects membership in every orbit of the induced action
(`Representation.apply_mem_orbit_iff`).
On an eigenvector of `ρ g` with unit eigenvalue `z`, the integer powers `ρ (g ^ n)` act by `z ^ n`
(`Representation.zpow_apply_of_mem_eigenspace`).

For a unit `z`, the generalized eigenspaces of `ρ g⁻¹` for `z⁻¹` are those of `ρ g` for `z`
(`Representation.genEigenspace_inv`). So, for the eigenvalues given by a character of `G`, a joint
generalized eigenspace of a set of elements is also one of their inverses
(`Representation.biInf_genEigenspace_union_inv`).

For commuting elements `g` and `h` of a monoid, the operators `ρ g - 1` and `ρ h - 1` commute
(`Representation.commute_sub_one`).
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- Applying the operator of a group element preserves and reflects membership in any
orbit of the action induced by the representation. -/
@[simp]
theorem apply_mem_orbit_iff (x : V) (g : G) (y : V) :
    letI := MulAction.compHom V ρ
    ρ g y ∈ MulAction.orbit G x ↔ y ∈ MulAction.orbit G x := by
  let := MulAction.compHom V ρ
  have h : g • y = ρ g y :=
    (MulAction.compHom_smul_def ρ g y).trans (Module.End.smul_def _ _)
  rw [← h, MulAction.smul_mem_orbit_iff]

/-- **`ρ g` sends only `0` to `0`**, as it is bijective. -/
@[simp]
theorem apply_eq_zero_iff (g : G) {v : V} : ρ g v = 0 ↔ v = 0 :=
  map_eq_zero_iff (ρ g) (ρ.apply_bijective g).injective

/-- `ρ g v ≠ 0` for `v ≠ 0`. -/
theorem apply_ne_zero (g : G) {v : V} (hv : v ≠ 0) : ρ g v ≠ 0 :=
  (ρ.apply_eq_zero_iff g).not.mpr hv

/-- On a faithful module, a scalar multiplying a group operator can be recovered from
the scaled operator. -/
theorem apply_smul_left_injective {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [FaithfulSMul R M] (ρ : Representation R G M) (g : G) :
    Function.Injective fun a : R ↦ a • ρ g := by
  intro a b h
  refine FaithfulSMul.eq_of_smul_eq_smul fun x : M ↦ ?_
  simpa only [LinearMap.smul_apply, self_inv_apply] using LinearMap.congr_fun h (ρ g⁻¹ x)

/-- The restriction of a representation to a subgroup is trivial exactly when the subgroup
lies in the kernel. -/
theorem comp_subtype_eq_trivial_iff (P : Subgroup G) :
    ρ.comp P.subtype = trivial k P V ↔ P ≤ ρ.ker := by
  rw [trivial, ← MonoidHom.range_le_ker_iff, Subgroup.range_subtype]

/-- For commuting elements `g` and `h` of a monoid, the operators `ρ g - 1` and `ρ h - 1` of a
representation `ρ` commute. -/
theorem commute_sub_one {k G V : Type*} [Semiring k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {g h : G} (hgh : Commute g h) : Commute (ρ g - 1) (ρ h - 1) :=
  ((hgh.map ρ).sub_left (.one_left _)).sub_right (.one_right _)

section Eigenspace

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  (ρ : Representation R G M)

/-- In a representation `ρ` of a group, the integer powers of `g` act on an eigenvector of `ρ g`
with unit eigenvalue `z` by the powers of `z`. -/
theorem zpow_apply_of_mem_eigenspace {g : G} {z : Rˣ} {m : M}
    (hm : m ∈ Module.End.eigenspace (ρ g) (z : R)) (n : ℤ) :
    ρ (g ^ n) m = ((z ^ n : Rˣ) : R) • m := by
  have hg : ρ g m = (z : R) • m := Module.End.mem_eigenspace_iff.mp hm
  have hinv : ρ g⁻¹ m = ((z⁻¹ : Rˣ) : R) • m := by
    simpa [hg, smul_smul] using congrArg (((z⁻¹ : Rˣ) : R) • ·) (ρ.inv_self_apply g m)
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    simp only [zpow_add_one, map_mul, mul_apply_eq_comp, hg, map_smul, ih, smul_smul,
      Units.val_mul, mul_comm]
  | pred n ih =>
    simp only [zpow_sub_one, map_mul, mul_apply_eq_comp, hinv, map_smul, ih, smul_smul,
      Units.val_mul, mul_comm]

/-- For a unit `z` of `R`, the generalized eigenspace of `ρ g⁻¹` for `z⁻¹` is that of `ρ g` for
`z`. -/
theorem genEigenspace_inv (g : G) (z : Rˣ) (k : ℕ∞) :
    Module.End.genEigenspace (ρ g⁻¹) (z⁻¹ : Rˣ) k = Module.End.genEigenspace (ρ g) z k := by
  simpa only [← map_inv, MonoidHom.coe_toHomUnits] using
    LinearMap.GeneralLinearGroup.genEigenspace_inv_units (MonoidHom.toHomUnits ρ g) z k

open scoped Pointwise in
/-- For a character `c` of a group `G`, the joint generalized eigenspace of the `ρ g` for `g` in a
set `s`, with the eigenvalues `c g`, does not change when the inverses of the elements of `s` are
added to `s`. -/
theorem biInf_genEigenspace_union_inv (c : G →* R) (s : Set G) (k : ℕ∞) :
    ⨅ g ∈ s ∪ s⁻¹, Module.End.genEigenspace (ρ g) (c g) k =
      ⨅ g ∈ s, Module.End.genEigenspace (ρ g) (c g) k := by
  have h (g : G) : Module.End.genEigenspace (ρ g⁻¹) (c g⁻¹) k =
      Module.End.genEigenspace (ρ g) (c g) k := by
    simpa only [← map_inv, MonoidHom.coe_toHomUnits] using
      ρ.genEigenspace_inv g (MonoidHom.toHomUnits c g) k
  rw [iInf_union, ← Set.image_inv_eq_inv, iInf_image]
  simp only [h, inf_idem]

end Eigenspace

end Representation

end
