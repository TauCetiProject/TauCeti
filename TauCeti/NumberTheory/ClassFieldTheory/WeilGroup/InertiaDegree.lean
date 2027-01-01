/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

/-!
# The residue degree of a homomorphism from the Weil group

Let `K` be a nonarchimedean local field with Weil group `W_K` and let `f : W_K → G` be a group
homomorphism. The degrees of the elements of the kernel of `f` are a subgroup `n ℤ` of `ℤ`, and
`MonoidHom.weilInertiaDegree f` is the number `n`. If the kernel of `f` is the Weil group of a
finite extension `L` of `K`, for example if `f` is the restriction `W_K → Gal(L/K)`, then `n` is the
residue degree `TauCeti.inertiaDegree K L` of `L/K`. So `n` is the residue degree of the extension
cut out by `f`. If no element of the kernel has a nonzero degree, then `n = 0`.

An action of `W_K` through a finite quotient is trivial on an element of degree `n`, and `n` is the
smallest positive degree with this property. This is used to replace an equation that involves the
action by an equation that does not.

## Main definitions

* `MonoidHom.weilInertiaDegree`: the residue degree of a homomorphism.

## Main results

* `MonoidHom.exists_apply_eq_one_and_toAdd_weilDegree_eq_iff`: the degrees of the
  elements of the kernel are the multiples of the residue degree.
* `MonoidHom.weilInertiaDegree_eq_of_forall_iff_dvd`: this property characterises the
  residue degree.
* `MonoidHom.weilInertiaDegree_ne_zero`: the residue degree is not zero if the
  homomorphism has finite image.
* `AlgHom.weilInertiaDegree_eq_inertiaDegree` and
  `AlgHom.weilInertiaDegree_weilRestrict`: if the kernel is the Weil group of `L`,
  and in particular for the restriction `W_K → Gal(L/K)`, it is the residue degree of `L/K`.
* `MonoidHom.weilInertiaDegree_eq_orderOf`: for an unramified homomorphism it is the
  order of the image of a Frobenius element.
-/

public section

open ValuativeRel

namespace TauCeti.ClassFieldTheory

universe u v

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {G G' : Type*} [Group G] [Group G']

/-- The **residue degree** of a homomorphism `f` from the Weil group of `K`: the index in `ℤ` of the
group of the degrees of the elements of the kernel of `f`. If the kernel is the Weil group of a
finite extension `L` of `K`, this is the residue degree of `L/K`. It is `0` if the index is
infinite. -/
noncomputable def _root_.MonoidHom.weilInertiaDegree (f : WeilGroup K →* G) : ℕ :=
  (f.ker.map (weilDegree K)).index

theorem _root_.MonoidHom.weilInertiaDegree_def (f : WeilGroup K →* G) :
    f.weilInertiaDegree = (f.ker.map (weilDegree K)).index :=
  (rfl)

/-- **The degrees of the elements of the kernel** of `f` are the multiples of the residue degree of
`f`. -/
theorem _root_.MonoidHom.exists_apply_eq_one_and_toAdd_weilDegree_eq_iff (f : WeilGroup K →* G)
    {m : ℤ} : (∃ w, f w = 1 ∧ (weilDegree K w).toAdd = m) ↔ (f.weilInertiaDegree : ℤ) ∣ m := by
  have h1 : Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) = ⊤ :=
    (MulEquiv.refl _).zpowers_eq_top_of_apply_eq_ofAdd_one (MulEquiv.refl_apply _)
  rw [MonoidHom.weilInertiaDegree_def, ← (f.ker.map (weilDegree K)).zpow_mem_iff_index_dvd h1]
  simp only [← ofAdd_zsmul, smul_eq_mul, mul_one, Subgroup.mem_map, MonoidHom.mem_ker,
    ← Equiv.eq_symm_apply, Multiplicative.toAdd_symm_eq]

/-- The kernel of `f` has an element whose degree is the residue degree of `f`. -/
theorem _root_.MonoidHom.exists_apply_eq_one_and_weilDegree_eq (f : WeilGroup K →* G) :
    ∃ w, f w = 1 ∧ weilDegree K w = .ofAdd (f.weilInertiaDegree : ℤ) := by
  simpa only [← Equiv.eq_symm_apply, Multiplicative.toAdd_symm_eq] using
    f.exists_apply_eq_one_and_toAdd_weilDegree_eq_iff.mpr dvd_rfl

/-- The degree of an element of the kernel of `f` is a multiple of the residue degree of `f`. -/
theorem _root_.MonoidHom.weilInertiaDegree_dvd_toAdd_weilDegree {f : WeilGroup K →* G}
    {w : WeilGroup K} (hw : f w = 1) : (f.weilInertiaDegree : ℤ) ∣ (weilDegree K w).toAdd :=
  f.exists_apply_eq_one_and_toAdd_weilDegree_eq_iff.mp ⟨w, hw, rfl⟩

/-- The residue degree of `f` is the number `n` such that the degrees of the elements of the kernel
are the multiples of `n`. -/
theorem _root_.MonoidHom.weilInertiaDegree_eq_of_forall_iff_dvd {f : WeilGroup K →* G} {n : ℕ}
    (h : ∀ m : ℤ, (∃ w, f w = 1 ∧ (weilDegree K w).toAdd = m) ↔ (n : ℤ) ∣ m) :
    f.weilInertiaDegree = n := by
  simp only [MonoidHom.exists_apply_eq_one_and_toAdd_weilDegree_eq_iff] at h
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp ((h n).mpr dvd_rfl))
    (Int.natCast_dvd_natCast.mp ((h _).mp dvd_rfl))

/-- A homomorphism with finite image has a nonzero residue degree. -/
theorem _root_.MonoidHom.weilInertiaDegree_ne_zero (f : WeilGroup K →* G) [Finite f.range] :
    f.weilInertiaDegree ≠ 0 :=
  ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero
    (f.ker.index_map_dvd (surjective_weilDegree K))

/-- The residue degree of `g` divides the residue degree of `f` if the kernel of `f` is contained in
the kernel of `g`. -/
theorem _root_.MonoidHom.weilInertiaDegree_dvd_of_ker_le {f : WeilGroup K →* G}
    {g : WeilGroup K →* G'} (h : f.ker ≤ g.ker) : g.weilInertiaDegree ∣ f.weilInertiaDegree :=
  Subgroup.index_dvd_of_le (Subgroup.map_mono h)

/-- The trivial homomorphism has residue degree one. -/
@[simp]
theorem _root_.MonoidHom.weilInertiaDegree_one : (1 : WeilGroup K →* G).weilInertiaDegree = 1 := by
  rw [MonoidHom.weilInertiaDegree_def, MonoidHom.ker_one, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr (surjective_weilDegree K), Subgroup.index_top]

/-- **The residue degree of an unramified homomorphism** is the order of the image of a Frobenius
element. -/
theorem _root_.MonoidHom.weilInertiaDegree_eq_orderOf {f : WeilGroup K →* G}
    (hf : ∀ σ, f (inertiaToWeil K σ) = 1) {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1) :
    f.weilInertiaDegree = orderOf (f Φ) := by
  refine MonoidHom.weilInertiaDegree_eq_of_forall_iff_dvd fun m ↦ ?_
  rw [orderOf_dvd_iff_zpow_eq_one]
  refine ⟨?_, fun h ↦ ⟨Φ ^ m, by rw [map_zpow, h], by simp [hΦ]⟩⟩
  rintro ⟨w, hw, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_eq_inertiaToWeil_mul_zpow hΦ w
  rwa [hσ, map_mul, hf, one_mul, map_zpow] at hw

section Extension

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : Type v} [Field L] [Algebra K L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- **The residue degree of an extension.** If the kernel of `f` is the Weil group of a finite
extension `L` of `K`, then the residue degree of `f` is the residue degree of `L/K`. -/
theorem _root_.AlgHom.weilInertiaDegree_eq_inertiaDegree {f : WeilGroup K →* G}
    (hf : f.ker = (weilTransfer K L ι).range) : f.weilInertiaDegree = inertiaDegree K L := by
  refine MonoidHom.weilInertiaDegree_eq_of_forall_iff_dvd fun m ↦ ?_
  simp only [← MonoidHom.mem_ker, hf, MonoidHom.mem_range, exists_exists_eq_and,
    toAdd_weilDegree_weilTransfer]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨_, hw.symm⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := surjective_weilDegree L (.ofAdd n)
  exact ⟨w, by rw [hw, toAdd_ofAdd, hn]⟩

/-- Let `L/K` be a finite normal extension of local fields. The residue degree of the restriction
`W_K → Gal(L/K)` is the residue degree of `L/K`. -/
@[simp]
theorem _root_.AlgHom.weilInertiaDegree_weilRestrict [Normal K L] :
    (weilRestrict K L ι).weilInertiaDegree = inertiaDegree K L :=
  ι.weilInertiaDegree_eq_inertiaDegree (range_weilTransfer_eq_ker_weilRestrict K L ι).symm

end Extension

end TauCeti.ClassFieldTheory
