/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact

/-!
# Maximal compact subgroups via a proper matrix representation

Suppose a group admits a proper homomorphism to a real or complex
general linear group. Every compact subgroup is then contained in
a maximal compact subgroup. In particular this applies to closed
matrix groups at infinite places of a number field.

Among the compact subgroups containing the given one, minimize the
space of invariant forms. A change of basis provides an invariant
positive definite form. The preimage of its stabilizer is compact
by properness, and any larger compact subgroup preserves the same
form by minimality.
-/

public section

noncomputable section

open Matrix Topology
open scoped Pointwise MatrixGroups

namespace Matrix.GeneralLinearGroup

private theorem mem_unitary_conj_iff {R : Type*} [Monoid R] [StarMul R] (c x : Rˣ) :
    MulAut.conj c x ∈ unitarySubgroup Rˣ ↔
      star x.val * (star c.val * c.val) * x.val = star c.val * c.val := by
  rw [mem_unitarySubgroup_iff, (Group.isUnit (MulAut.conj c x)).mem_unitary_iff_star_mul_self,
    MulAut.conj_apply, star_mul, star_mul, star_inv, mul_assoc (star c)⁻¹,
    inv_mul_eq_iff_eq_mul, mul_one, ← mul_assoc _ (c * x), mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc]
  exact ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The space of sesquilinear forms fixed by the subgroup. -/
private def invariantMatrices {R : Type*} [CommSemiring R] [Star R]
    (f : G →* GL ι R) (K : Subgroup G) :
    Submodule R (Matrix ι ι R) where
  carrier := {A | ∀ g ∈ K, star (f g).val * A * (f g).val = A}
  zero_mem' g _ := by rw [mul_zero, zero_mul]
  add_mem' {x y} hx hy g hg := by rw [mul_add, add_mul, hx g hg, hy g hg]
  smul_mem' c x hx g hg := by rw [mul_smul_comm, smul_mul_assoc, hx g hg]

variable {𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace G] (f : G →* GL ι 𝕜)

/-- Every compact subgroup lies in a maximal compact subgroup if the group
admits a proper homomorphism into a real or complex general linear group. -/
theorem _root_.MonoidHom.exists_le_maximal_isCompact (hf : IsProperMap f)
    {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    ∃ L : Subgroup G, K ≤ L ∧ Maximal (fun U : Subgroup G ↦ IsCompact (U : Set G)) L := by
  let P (U : Subgroup G) := IsCompact (U : Set G) ∧ K ≤ U
  obtain ⟨U, hU, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT P (invariantMatrices f) ⟨K, hK, le_rfl⟩
  have hc : IsCompact ((U.map f : Subgroup (GL ι 𝕜)) : Set (GL ι 𝕜)) :=
    Subgroup.isCompact_map hU.1 f hf.continuous
  obtain ⟨c, hc⟩ := exists_conj_smul_le_unitarySubgroup hc
  let L := (unitarySubgroup (GL ι 𝕜)).comap ((MulAut.conj c).toMonoidHom.comp f)
  have hUL : U ≤ L := fun g hg ↦ hc <|
    (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨f g, ⟨g, hg, rfl⟩, rfl⟩
  have hL : IsCompact (L : Set G) := by
    have h : IsProperMap (fun g ↦ c * f g * c⁻¹) :=
      ((Homeomorph.mulRight c⁻¹).isProperMap.comp (Homeomorph.mulLeft c).isProperMap).comp hf
    exact h.isCompact_preimage isCompact_unitarySubgroup
  refine ⟨L, hU.2.trans hUL, hL, ?_⟩
  intro V hV hLV
  have hUV := hUL.trans hLV
  have hsub : invariantMatrices f V ≤ invariantMatrices f U :=
    fun _ h g hg ↦ h g (hUV hg)
  have hinv : star c.val * c.val ∈ invariantMatrices f U :=
    fun g hg ↦ (mem_unitary_conj_iff c (f g)).mp (hUL hg)
  have hfix := hmin ⟨hV, hU.2.trans hUV⟩ hsub hinv
  exact fun g hg ↦ (mem_unitary_conj_iff c (f g)).mpr (hfix g hg)

end Matrix.GeneralLinearGroup
