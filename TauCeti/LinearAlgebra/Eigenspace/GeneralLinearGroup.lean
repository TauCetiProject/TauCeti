/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.CharP.Reduced
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Eigenvalues of linear automorphisms

The eigenvalues and generalized eigenspaces of the inverse of a linear automorphism are the
inverses of its eigenvalues and the same generalized eigenspaces at the inverted scalar, and
transport along a linear equivalence preserves eigenvalues.

## Main declarations

* `LinearMap.GeneralLinearGroup.hasEigenvalue_inv_iff`: `μ` is an eigenvalue of `g⁻¹` exactly
  when `μ⁻¹` is an eigenvalue of `g`.
* `LinearMap.GeneralLinearGroup.genEigenspace_inv`: the generalized `μ⁻¹`-eigenspace of `g⁻¹`
  equals the generalized `μ`-eigenspace of `g`.
* `LinearMap.GeneralLinearGroup.iSup_maxGenEigenspace_inv`: the span of the maximal generalized
  eigenspaces of `g⁻¹` equals that of `g`.
* `LinearMap.GeneralLinearGroup.hasEigenvalue_congrLinearEquiv_iff`: transport along a linear
  equivalence preserves eigenvalues.
* `LinearMap.GeneralLinearGroup.exists_ne_zero_fixed_of_stable_line`: an automorphism
  whose `p`th power is the identity fixes a nonzero vector on each stable line in
  characteristic `p`.
* `MonoidHom.zpow_apply_of_mem_eigenspace`: in a linear representation of a group, the integer
  powers of `g` act on an eigenvector of `g` with unit eigenvalue `z` by the powers of `z`.
-/

public section

namespace LinearMap.GeneralLinearGroup

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- `μ` is an eigenvalue of the inverse of `g` exactly when `μ⁻¹` is an eigenvalue of `g`. -/
@[simp]
theorem hasEigenvalue_inv_iff (g : GeneralLinearGroup K V) (μ : Kˣ) :
    Module.End.HasEigenvalue ((g⁻¹ : GeneralLinearGroup K V) : End K V) μ ↔
      Module.End.HasEigenvalue (g : End K V) (μ⁻¹ : Kˣ) := by
  -- An eigenvector of `g` for `μ⁻¹` is an eigenvector of `g⁻¹` for `μ`, and conversely.
  suffices key : ∀ (g : GeneralLinearGroup K V) (μ : Kˣ),
      Module.End.HasEigenvalue (g : End K V) (μ⁻¹ : Kˣ) →
        Module.End.HasEigenvalue ((g⁻¹ : GeneralLinearGroup K V) : End K V) μ by
    refine ⟨fun h ↦ ?_, key g μ⟩
    simpa using key g⁻¹ μ⁻¹ (by simpa using h)
  intro g μ h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
  have h1 : ((g⁻¹ : GeneralLinearGroup K V) : End K V) ((g : End K V) v) = v := by
    rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
  rw [hv.apply_eq_smul, map_smul] at h1
  calc ((g⁻¹ : GeneralLinearGroup K V) : End K V) v
      = (μ : K) • ((μ⁻¹ : Kˣ) : K) • ((g⁻¹ : GeneralLinearGroup K V) : End K V) v := by
        rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    _ = (μ : K) • v := by rw [h1]

/-- Transport along a linear equivalence preserves eigenvalues. -/
theorem hasEigenvalue_congrLinearEquiv_iff (e : V ≃ₗ[K] W) (g : GeneralLinearGroup K V)
    (μ : K) :
    Module.End.HasEigenvalue (congrLinearEquiv e g : End K W) μ ↔
      Module.End.HasEigenvalue (g : End K V) μ :=
  (TauCeti.hasEigenvalue_iff_of_intertwine (e := e) (g := (congrLinearEquiv e g : End K W))
    (fun x ↦ by simp) μ).symm

/-- The generalized `μ⁻¹`-eigenspace of the inverse `g⁻¹` of a linear automorphism equals the
generalized `μ`-eigenspace of `g`. -/
theorem genEigenspace_inv (g : GeneralLinearGroup K V) (μ : K) (k : ℕ∞) :
    Module.End.genEigenspace ((g⁻¹ : GeneralLinearGroup K V) : End K V) μ⁻¹ k =
      Module.End.genEigenspace (g : End K V) μ k := by
  suffices key : ∀ (g : GeneralLinearGroup K V) (μ : K),
      Module.End.genEigenspace (g : End K V) μ k ≤
        Module.End.genEigenspace ((g⁻¹ : GeneralLinearGroup K V) : End K V) μ⁻¹ k from
    le_antisymm (by simpa using key g⁻¹ μ⁻¹) (key g μ)
  intro g μ v hv
  rcases eq_or_ne v 0 with rfl | hv₀
  · exact zero_mem _
  have hμ₀ : μ ≠ 0 := by
    rintro rfl
    have hbot := Module.End.maxGenEigenspace_zero_eq_bot_of_injective
      (F := (g : End K V)) g.toLinearEquiv.injective
    exact hv₀ ((Submodule.mem_bot K).mp
      (hbot ▸ (Module.End.genEigenspace (g : End K V) 0).monotone le_top hv))
  obtain ⟨l, hl, hv⟩ := Module.End.mem_genEigenspace.mp hv
  refine Module.End.mem_genEigenspace.mpr ⟨l, hl, ?_⟩
  set f : End K V := (g : End K V)
  set f' : End K V := ((g⁻¹ : GeneralLinearGroup K V) : End K V)
  have hfg : f' * f = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hgf : f * f' = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : f' * (f - μ • 1) = 1 - μ • f' := by rw [mul_sub, hfg, mul_smul_comm, mul_one]
  have h2 : (f - μ • 1) * f' = 1 - μ • f' := by rw [sub_mul, hgf, smul_mul_assoc, one_mul]
  have hcomm : Commute ((-(μ⁻¹)) • f') (f - μ • 1) := by
    rw [commute_iff_eq, smul_mul_assoc, mul_smul_comm, h1, h2]
  have hfac : f' - μ⁻¹ • (1 : End K V) = ((-(μ⁻¹)) • f') * (f - μ • 1) := by
    rw [smul_mul_assoc, h1, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hμ₀]
    module
  rw [LinearMap.mem_ker] at hv ⊢
  rw [hfac, hcomm.mul_pow, mul_apply_eq_comp, hv, map_zero]

/-- The span of the maximal generalized eigenspaces of `g⁻¹` equals that of `g`. -/
theorem iSup_maxGenEigenspace_inv (g : GeneralLinearGroup K V) :
    ⨆ μ, Module.End.maxGenEigenspace ((g⁻¹ : GeneralLinearGroup K V) : End K V) μ =
      ⨆ μ, Module.End.maxGenEigenspace (g : End K V) μ := by
  rw [← (Equiv.inv K).iSup_comp]
  simp [Module.End.maxGenEigenspace, genEigenspace_inv]

/-- On a stable line over a field of prime characteristic `p`, an automorphism
whose `p`th power is the identity fixes a nonzero vector. -/
theorem exists_ne_zero_fixed_of_stable_line {p : ℕ} [Fact p.Prime] [CharP K p]
    (g : GeneralLinearGroup K V) (hg : g ^ p = 1) (L : Submodule K V)
    (hL : Module.finrank K L = 1) (hs : L.map g.val ≤ L) :
    ∃ v ∈ L, v ≠ 0 ∧ g.val v = v := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hL
  obtain ⟨c, hc⟩ := hspan ⟨g.val v, hs ⟨v, v.prop, rfl⟩⟩
  have hv' : (v : V) ≠ 0 := Subtype.coe_ne_coe.mpr hv
  have he : Module.End.HasEigenvector g.val c (v : V) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hc.symm), hv'⟩
  have hg' : g.val ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, hg, Units.val_one]
  have hc1 : c = 1 := by
    apply frobenius_inj K p
    rw [map_one, _root_.frobenius_def]
    exact Module.End.pow_eq_one_of_hasEigenvalue hg' (Module.End.hasEigenvalue_of_hasEigenvector he)
  exact ⟨v, v.prop, hv', by simpa only [hc1, one_smul] using he.apply_eq_smul⟩

end LinearMap.GeneralLinearGroup

namespace MonoidHom

variable {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]

/-- In a linear representation `ρ` of a group, the integer powers of `g` act on an eigenvector of
`ρ g` with unit eigenvalue `z` by the powers of `z`. -/
theorem zpow_apply_of_mem_eigenspace (ρ : G →* Module.End R M) {g : G} {z : Rˣ} {m : M}
    (hm : m ∈ (ρ g).eigenspace (z : R)) (n : ℤ) :
    ρ (g ^ n) m = ((z ^ n : Rˣ) : R) • m := by
  have hg : ρ g m = (z : R) • m := Module.End.mem_eigenspace_iff.mp hm
  have hinv : ρ g⁻¹ m = ((z⁻¹ : Rˣ) : R) • m := by
    have h : ρ g⁻¹ (ρ g m) = m := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [hg, map_smul] at h
    calc ρ g⁻¹ m = ((z⁻¹ : Rˣ) : R) • ((z : R) • ρ g⁻¹ m) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((z⁻¹ : Rˣ) : R) • m := by rw [h]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, map_mul, mul_apply_eq_comp, hg, map_smul, ih, smul_smul, zpow_add_one,
      Units.val_mul, mul_comm]
  | pred n ih =>
    rw [zpow_sub_one, map_mul, mul_apply_eq_comp, hinv, map_smul, ih, smul_smul, zpow_sub_one,
      Units.val_mul, mul_comm]

end MonoidHom
