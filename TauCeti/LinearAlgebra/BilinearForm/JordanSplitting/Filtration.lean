/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Basic
public import TauCeti.LinearAlgebra.BilinearForm.PairingFiltration
public import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Jordan constituents of the pairing filtration

Write `Aᵢ` for `pairingFiltration` and `Xᵢ` for `filtrationRadical`.
Both lattices are intrinsic. In a Jordan splitting, `Aᵢ` takes the whole constituent at
each scale `j ≥ i`, and the multiple by `π ^ (i - j)` at every lower scale. The adjacent
levels recover `Xᵢ = Aᵢ₊₁ + π Aᵢ₋₁`. Consequently only the constituent
at scale `i` contributes to `Aᵢ / Xᵢ`, even though `Aᵢ` itself has full rank.

The equivalence `IsJordanSplitting.constituentQuotientEquiv` allows computations in
this quotient using any Jordan splitting. The proof of the filtration formula follows
the component argument of `IsJordanSplitting.mem_biSup_sup_smul_top`, retaining the
full divisibility of each component.

## References

* Sungmun Cho, *Group schemes and local densities of quadratic lattices in residue
  characteristic 2*, [§2.3 and Remark 2.8](https://arxiv.org/abs/1210.7625v3).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open scoped Pointwise

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {B : BilinForm R M} {π : R} {N : ℕ → Submodule R M}

/-- The same splitting works for the transposed form. -/
theorem IsJordanSplitting.flip (h : B.IsJordanSplitting π N) :
    B.flip.IsJordanSplitting π N := by
  refine ⟨h.isInternal, fun i j hij x hx y hy ↦ h.apply_eq_zero j i hij.symm y hy x hx, ?_⟩
  intro i
  obtain ⟨C, hC, hperf⟩ := isModular_def.mp (h.isModular i)
  refine isModular_def.mpr ⟨C.flip, ?_, hperf.flip⟩
  ext x y
  simpa only [LinearMap.smul_apply, flip_apply, restrict_apply, domRestrict_apply] using
    LinearMap.congr_fun (LinearMap.congr_fun hC y) x

/-- The scale-`j` constituent belongs to level `j`. -/
theorem IsJordanSplitting.le_pairingFiltration (h : B.IsJordanSplitting π N) (j : ℕ) :
    N j ≤ B.pairingFiltration π j := by
  intro x hx
  simpa only [mem_pairingFiltration, Int.toNat_natCast] using h.pow_dvd_apply hx

end Semiring

section Jordan

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : BilinForm R M} {π : R} {N : ℕ → Submodule R M}

/-- In a Jordan splitting, every constituent below level `i` must be multiplied by the
missing power of `π`. The higher constituents enter without rescaling. -/
theorem IsJordanSplitting.pairingFiltration_eq_iSup (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (i : ℤ) :
    B.pairingFiltration π i = ⨆ j, π ^ (i.toNat - j) • N j := by
  classical
  refine le_antisymm ?_ (iSup_le fun j x hx ↦ ?_)
  · intro x hx
    obtain ⟨f, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' N x).mp
      (h.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)
    refine Submodule.dfinsuppSum_mem _ _ _ fun j _ ↦ le_iSup (fun k ↦ π ^ (i.toNat - k) • N k) j ?_
    by_cases hj : i.toNat ≤ j
    · simp [Nat.sub_eq_zero_of_le hj]
    obtain ⟨z, hz⟩ := (h.isModular j).exists_eq_smul_of_forall_dvd (pow_mem hπ j)
      (pow_mem hπ (i.toNat - j)) (x := f j) fun y ↦ by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : j ≤ i.toNat), restrict_apply,
          domRestrict_apply, ← h.apply_dfinsuppSum f j y]
        exact (B.mem_pairingFiltration π i).mp hx y
    rw [hz, Submodule.coe_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ z.property
  · obtain ⟨x, hx', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
    refine (B.mem_pairingFiltration π i).mpr fun y ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact dvd_trans (b := π ^ (i.toNat - j) * π ^ j)
      (by rw [← pow_add]; exact pow_dvd_pow π (by omega))
      (mul_dvd_mul_left _ (h.pow_dvd_apply hx' y))

/-- In the presence of a Jordan splitting the left and right filtrations coincide. -/
theorem IsJordanSplitting.pairingFiltration_flip (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (i : ℤ) :
    B.flip.pairingFiltration π i = B.pairingFiltration π i := by
  rw [h.flip.pairingFiltration_eq_iSup hπ, h.pairingFiltration_eq_iSup hπ]

/-- Inside the matching constituent the radical consists exactly of multiples of `π`. -/
theorem IsJordanSplitting.inf_filtrationRadical_eq_smul (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (j : ℕ) :
    N j ⊓ B.filtrationRadical π j = π • N j := by
  refine le_antisymm ?_ (le_inf ((N j).smul_le_self_of_tower π)
    ((smul_mono_right π (h.le_pairingFiltration j)).trans
      (B.smul_pairingFiltration_le_filtrationRadical π j)))
  intro x hx
  obtain ⟨hxN, hxX⟩ := Submodule.mem_inf.mp hx
  have hd := ((B.mem_filtrationRadical π j).mp hxX).2
  obtain ⟨z, hz⟩ := (h.isModular j).exists_eq_smul_of_forall_dvd
    (pow_mem hπ j) hπ (x := ⟨x, hxN⟩) fun y ↦ by
      simpa [pow_succ] using hd y (h.le_pairingFiltration j y.property)
  exact (Submodule.mem_smul_pointwise_iff_exists ..).mpr
    ⟨z, z.property, by simpa using congrArg Subtype.val hz.symm⟩

/-- The adjacent levels, with the lower one multiplied by `π`, lie in the radical. -/
private theorem IsJordanSplitting.sup_smul_le_filtrationRadical (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (i : ℤ) :
    B.pairingFiltration π (i + 1) ⊔ π • B.pairingFiltration π (i - 1) ≤
      B.filtrationRadical π i := by
  refine sup_le (B.pairingFiltration_add_one_le_filtrationRadical π i) ?_
  intro x hx
  have hxA := B.smul_pairingFiltration_le π (i - 1) hx
  rw [sub_add_cancel] at hxA
  refine (B.mem_filtrationRadical π i).mpr ⟨hxA, fun y hy ↦ ?_⟩
  obtain ⟨z, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
  rw [← h.pairingFiltration_flip hπ] at hy
  have hy' := B.flip.smul_pairingFiltration_le π i
    (Submodule.smul_mem_pointwise_smul _ _ _ hy)
  simpa only [flip_apply, map_smul, LinearMap.smul_apply] using
    (B.flip.mem_pairingFiltration π _).mp hy' z

/-- The central constituent and the two adjacent levels generate the filtration lattice. -/
private theorem IsJordanSplitting.pairingFiltration_eq_sup (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (i : ℕ) :
    B.pairingFiltration π i = N i ⊔
      (B.pairingFiltration π (i + 1) ⊔ π • B.pairingFiltration π (i - 1)) := by
  refine le_antisymm ?_ (sup_le (h.le_pairingFiltration i)
    ((h.sup_smul_le_filtrationRadical hπ i).trans (B.filtrationRadical_le π i)))
  rw [h.pairingFiltration_eq_iSup hπ]
  refine iSup_le fun j ↦ ?_
  rcases lt_trichotomy j i with hj | rfl | hj
  · refine le_sup_of_le_right (le_sup_of_le_right ?_)
    rw [show (i : ℤ).toNat - j = ((i : ℤ) - 1).toNat - j + 1 by omega, pow_succ',
      mul_smul, h.pairingFiltration_eq_iSup hπ]
    exact smul_mono_right π (le_iSup (fun k ↦ π ^ (((i : ℤ) - 1).toNat - k) • N k) j)
  · simp
  · refine le_sup_of_le_right (le_sup_of_le_left ?_)
    rw [Nat.sub_eq_zero_of_le (by omega : (i : ℤ).toNat ≤ j), pow_zero, one_smul]
    exact (h.le_pairingFiltration j).trans (B.pairingFiltration_antitone π (by omega))

/-- The radical is the sum of the next filtration level and `π` times the previous one. -/
theorem IsJordanSplitting.filtrationRadical_eq_sup_smul (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (i : ℤ) :
    B.filtrationRadical π i =
      B.pairingFiltration π (i + 1) ⊔ π • B.pairingFiltration π (i - 1) := by
  have hle := h.sup_smul_le_filtrationRadical hπ i
  refine le_antisymm ?_ hle
  rcases lt_or_ge i 0 with hi | hi
  · rw [B.pairingFiltration_eq_top_of_nonpos π _ (by omega), top_sup_eq]
    exact le_top
  lift i to ℕ using hi
  calc
    _ = B.filtrationRadical π i ⊓ B.pairingFiltration π i :=
      (inf_eq_left.mpr (B.filtrationRadical_le π i)).symm
    _ = π • N i ⊔ (B.pairingFiltration π (i + 1) ⊔ π • B.pairingFiltration π (i - 1)) := by
      rw [h.pairingFiltration_eq_sup hπ i, ← inf_sup_assoc_of_le _ hle, inf_comm,
        h.inf_filtrationRadical_eq_smul hπ]
    _ ≤ _ := sup_le (le_sup_of_le_right (smul_mono_right π
      ((h.le_pairingFiltration i).trans (B.pairingFiltration_antitone π (by omega))))) le_rfl

/-- The constituent at level `i` surjects onto the quotient by the radical. -/
theorem IsJordanSplitting.sup_filtrationRadical_eq_pairingFiltration
    (h : B.IsJordanSplitting π N) (hπ : π ∈ nonZeroDivisors R) (i : ℕ) :
    N i ⊔ B.filtrationRadical π i = B.pairingFiltration π i := by
  rw [h.filtrationRadical_eq_sup_smul hπ, h.pairingFiltration_eq_sup hπ i]

/-- Inclusion identifies the reduction of the scale-`i` constituent with the intrinsic
quotient of the filtration lattice by the radical of its residue pairing. -/
noncomputable def IsJordanSplitting.constituentQuotientEquiv (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (i : ℕ) :
    (N i ⧸ π • (⊤ : Submodule R (N i))) ≃ₗ[R]
      (B.pairingFiltration π i ⧸
        (B.filtrationRadical π i).submoduleOf (B.pairingFiltration π i)) := by
  let f := Submodule.inclusion (h.le_pairingFiltration i)
  let X := (B.filtrationRadical π i).submoduleOf (B.pairingFiltration π i)
  have hsup : LinearMap.range f ⊔ X = ⊤ := by
    rw [Submodule.range_inclusion]
    exact (Submodule.submoduleOf_sup_of_le (h.le_pairingFiltration i)
      (B.filtrationRadical_le π i)).symm.trans
        (Submodule.submoduleOf_eq_top.mpr (h.sup_filtrationRadical_eq_pairingFiltration hπ i).ge)
  have hker : π • (⊤ : Submodule R (N i)) = X.comap f := by
    ext x
    have hx := SetLike.ext_iff.mp (h.inf_filtrationRadical_eq_smul hπ i) (x : M)
    simp only [Submodule.mem_inf, x.property, true_and] at hx
    rw [Submodule.mem_comap, Submodule.mem_submoduleOf, Submodule.coe_inclusion, hx]
    simp [Submodule.mem_smul_pointwise_iff_exists, Subtype.ext_iff]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (f.quotientComapEquivOfSupEqTop X hsup)

@[simp]
theorem IsJordanSplitting.constituentQuotientEquiv_apply_mk (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (i : ℕ) (x : N i) :
    h.constituentQuotientEquiv hπ i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.inclusion (h.le_pairingFiltration i) x) := by
  simp only [constituentQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotientComapEquivOfSupEqTop_mk]

@[simp]
theorem IsJordanSplitting.constituentQuotientEquiv_symm_apply_mk
    (h : B.IsJordanSplitting π N) (hπ : π ∈ nonZeroDivisors R) (i : ℕ) (x : N i) :
    (h.constituentQuotientEquiv hπ i).symm
      (Submodule.Quotient.mk (Submodule.inclusion (h.le_pairingFiltration i) x)) =
        Submodule.Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (h.constituentQuotientEquiv_apply_mk hπ i x).symm

end Jordan

end LinearMap.BilinForm
