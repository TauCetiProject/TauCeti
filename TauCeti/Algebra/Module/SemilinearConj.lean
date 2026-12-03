/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Semilinear conjugation of linear maps and normalizer stability

Let a group `G` act semilinearly on `R`-modules `M` and `N` (`SMulDistribClass G R M` and
`SMulDistribClass G R N`, i.e., `g • (r • x) = (g • r) • (g • x)`). Unlike Mathlib's
`LinearMap.conjugate` (which assumes `R`-linear actions via `SMulCommClass`), here `G` twists
scalars in `R`, as for Galois actions on `A_inf`-modules and `B_dR`-valued functionals.

For `f : M →ₗ[R] N` and `g : G`, `f.semilinearConj g` sends `x ↦ g • f (g⁻¹ • x)` and remains
`R`-linear. When `g` normalizes a subset `H ⊆ G` and preserves `S ⊆ M`, conjugation preserves
`H`-equivariance on `S`, yielding normalizer stability of equivariant-functional filtration
conditions and of `Submodule.saturation`.

## Main definitions

* `LinearMap.semilinearConj`: the `R`-linear conjugate `x ↦ g • f (g⁻¹ • x)` of `f : M →ₗ[R] N`.

## Main results

* `LinearMap.semilinearConj_one`, `LinearMap.semilinearConj_mul`,
  `LinearMap.semilinearConj_inv_semilinearConj`, `LinearMap.semilinearConj_semilinearConj_inv`,
  `LinearMap.semilinearConj_eq_self_iff`: group-action and equivariance properties.
* `LinearMap.semilinearConj_smul_eq_of_conj_mem`,
  `LinearMap.semilinearConj_inv_smul_eq_of_conj_mem`,
  `LinearMap.semilinearConj_smul_eq_of_mem_normalizer`: normalizer preservation of
  `H`-equivariance on `S`.
* `LinearMap.apply_comm_smul_mem_of_semilinearConj_inv`,
  `LinearMap.apply_comm_smul_mem_of_normalizer`: normalizer stability of functional-cut
  filtration conditions under a commuting operator `T`.
* `Submodule.smul_mem_saturation_of_dvd`, `Submodule.smul_mem_saturation_powers_of_dvd`: stability
  of `Submodule.saturation` under semilinear actions preserving a submonoid up to divisibility.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean` (`conjForm_mem_forms` and `smul_mem_kisinAinf`).
-/

public section

namespace LinearMap

section Basic

variable {G R M N : Type*} [Group G] [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [MulAction G R] [DistribMulAction G M] [DistribMulAction G N]
  [SMulDistribClass G R M] [SMulDistribClass G R N]

/-- The conjugate `x ↦ g • f (g⁻¹ • x)` of an `R`-linear map `f : M →ₗ[R] N` by an element `g : G`
acting semilinearly on `M` and `N`. -/
def semilinearConj (f : M →ₗ[R] N) (g : G) : M →ₗ[R] N where
  toFun x := g • f (g⁻¹ • x)
  map_add' x y := by rw [smul_add, map_add, smul_add]
  map_smul' r x := by
    rw [smul_distrib_smul, map_smul, smul_distrib_smul, smul_inv_smul, RingHom.id_apply]

@[simp]
theorem semilinearConj_apply (f : M →ₗ[R] N) (g : G) (x : M) :
    f.semilinearConj g x = g • f (g⁻¹ • x) := by rfl

@[simp]
theorem semilinearConj_one (f : M →ₗ[R] N) : f.semilinearConj (1 : G) = f := by ext x; simp

theorem semilinearConj_mul (f : M →ₗ[R] N) (g₁ g₂ : G) :
    f.semilinearConj (g₁ * g₂) = (f.semilinearConj g₂).semilinearConj g₁ := by
  ext x; simp [mul_smul]

@[simp]
theorem semilinearConj_inv_semilinearConj (f : M →ₗ[R] N) (g : G) :
    (f.semilinearConj g).semilinearConj g⁻¹ = f := by
  rw [← semilinearConj_mul, inv_mul_cancel, semilinearConj_one]

@[simp]
theorem semilinearConj_semilinearConj_inv (f : M →ₗ[R] N) (g : G) :
    (f.semilinearConj g⁻¹).semilinearConj g = f := by
  rw [← semilinearConj_mul, mul_inv_cancel, semilinearConj_one]

/-- A linear map `f` is fixed by semilinear conjugation by `g` if and only if `f` is
`g`-equivariant. -/
theorem semilinearConj_eq_self_iff (f : M →ₗ[R] N) (g : G) :
    f.semilinearConj g = f ↔ ∀ x : M, f (g • x) = g • f x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · simpa [semilinearConj_apply] using (LinearMap.congr_fun h (g • x)).symm
  · ext x; rw [semilinearConj_apply, ← h (g⁻¹ • x), smul_inv_smul]

/-- If `g⁻¹ H g ⊆ H` and `g⁻¹ • S ⊆ S`, then semilinear conjugation by `g` preserves
`H`-equivariance on `S`. -/
theorem semilinearConj_smul_eq_of_conj_mem {H : Set G} {S : Set M} {g : G} {f : M →ₗ[R] N}
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (hS : ∀ x ∈ S, g⁻¹ • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g (h • x) = h • f.semilinearConj g x := by
  have hconj := hf (g⁻¹ • x) (hS x hx) (g⁻¹ * h * g) (hg h hh)
  have hlhs : g⁻¹ • (h • x) = (g⁻¹ * h * g) • (g⁻¹ • x) := by simp [mul_smul]
  rw [semilinearConj_apply, semilinearConj_apply, hlhs, hconj, ← mul_smul, ← mul_assoc,
    mul_inv_cancel_left, mul_smul]

/-- If `g H g⁻¹ ⊆ H` and `g • S ⊆ S`, then semilinear conjugation by `g⁻¹` (`x ↦ g⁻¹ • f (g • x)`)
preserves `H`-equivariance on `S`. -/
theorem semilinearConj_inv_smul_eq_of_conj_mem {H : Set G} {S : Set M} {g : G} {f : M →ₗ[R] N}
    (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hS : ∀ x ∈ S, g • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g⁻¹ (h • x) = h • f.semilinearConj g⁻¹ x :=
  semilinearConj_smul_eq_of_conj_mem (g := g⁻¹) (by simpa using hg) (by simpa using hS) hf hx hh

/-- Semilinear conjugation by an element of `Subgroup.normalizer H` preserving `S` under `g⁻¹`
preserves `H`-equivariance on `S`. -/
theorem semilinearConj_smul_eq_of_mem_normalizer {H : Set G} {S : Set M} {g : G}
    {f : M →ₗ[R] N} (hg : g ∈ Subgroup.normalizer H) (hS : ∀ x ∈ S, g⁻¹ • x ∈ S)
    (hf : ∀ x ∈ S, ∀ h ∈ H, f (h • x) = h • f x) {x : M} (hx : x ∈ S) {h : G} (hh : h ∈ H) :
    f.semilinearConj g (h • x) = h • f.semilinearConj g x :=
  semilinearConj_smul_eq_of_conj_mem
    (fun k hk ↦ (Subgroup.mem_set_normalizer_iff''.mp hg k).mp hk) hS hf hx hh

/-- If a family `ℱ` of `R`-linear maps is closed under `semilinearConj g⁻¹`, `W ⊆ N` is
`g`-stable, and `g • T x = T (g • x)`, then `∀ f ∈ ℱ, f (T x) ∈ W` implies
`∀ f ∈ ℱ, f (T (g • x)) ∈ W`. -/
theorem apply_comm_smul_mem_of_semilinearConj_inv {ℱ : Set (M →ₗ[R] N)} {W : Set N} {T : M → M}
    {g : G} {x : M} (hℱ : ∀ f ∈ ℱ, f.semilinearConj g⁻¹ ∈ ℱ) (hW : ∀ y ∈ W, g • y ∈ W)
    (hT : g • T x = T (g • x)) (hx : ∀ f ∈ ℱ, f (T x) ∈ W) {f : M →ₗ[R] N} (hf : f ∈ ℱ) :
    f (T (g • x)) ∈ W := by
  simpa [semilinearConj_apply, hT] using hW _ (hx (f.semilinearConj g⁻¹) (hℱ f hf))

/-- If `g H g⁻¹ ⊆ H`, `g` preserves `S ⊆ M` and `W ⊆ N`, and `g • T x = T (g • x)`, then
membership of `f (T x)` in `W` for all `H`-equivariant `R`-linear maps `f` on `S` is preserved
when replacing `x` by `g • x`. -/
theorem apply_comm_smul_mem_of_normalizer {H : Set G} {S : Set M} {W : Set N} {T : M → M}
    {g : G} {x : M} (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hS : ∀ y ∈ S, g • y ∈ S)
    (hW : ∀ y ∈ W, g • y ∈ W) (hT : g • T x = T (g • x))
    (hx : ∀ f : M →ₗ[R] N, (∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y) → f (T x) ∈ W)
    {f : M →ₗ[R] N} (hf : ∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y) :
    f (T (g • x)) ∈ W :=
  apply_comm_smul_mem_of_semilinearConj_inv
    (ℱ := {f : M →ₗ[R] N | ∀ y ∈ S, ∀ h ∈ H, f (h • y) = h • f y})
    (fun _ hf' _ hy _ hh ↦ semilinearConj_inv_smul_eq_of_conj_mem hg hS hf' hy hh)
    hW hT hx hf

end Basic

end LinearMap

namespace Submodule

/-- If a semilinear action by `g` preserves a submodule `P` and sends every element of a submonoid
`K` to a divisor of some element of `K`, then `g` preserves `P.saturation K`. -/
theorem smul_mem_saturation_of_dvd {G R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [SMul G R] [SMul G M] [SMulDistribClass G R M] {P : Submodule R M} {K : Submonoid R} {g : G}
    (hP : ∀ y ∈ P, g • y ∈ P) (hK : ∀ r ∈ K, ∃ s ∈ K, g • r ∣ s) {x : M}
    (hx : x ∈ P.saturation K) : g • x ∈ P.saturation K := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨s, hs, hdvd⟩ := hK r hr
  have hmem : (g • r) • (g • x) ∈ P := by rw [← smul_distrib_smul]; exact hP _ hrx
  exact mem_saturation_of_smul_mem hdvd hs (mem_saturation_of_mem hmem)

/-- Specialization of `Submodule.smul_mem_saturation_of_dvd` to `Submonoid.powers r`: if `g` acts
as a multiplicative semilinear map preserving `P` and `g • r ∣ r`, then `g` preserves
`P.saturation (Submonoid.powers r)`. -/
theorem smul_mem_saturation_powers_of_dvd {G R M : Type*} [Monoid G] [CommSemiring R]
    [AddCommMonoid M] [Module R M] [MulDistribMulAction G R] [SMul G M] [SMulDistribClass G R M]
    {P : Submodule R M} {r : R} {g : G} (hP : ∀ y ∈ P, g • y ∈ P) (hr : g • r ∣ r) {x : M}
    (hx : x ∈ P.saturation (Submonoid.powers r)) :
    g • x ∈ P.saturation (Submonoid.powers r) := by
  refine smul_mem_saturation_of_dvd hP (fun a ha ↦ ?_) hx
  obtain ⟨n, rfl⟩ := ha
  exact ⟨r ^ n, ⟨n, rfl⟩, by rw [smul_pow']; exact pow_dvd_pow_of_dvd hr n⟩

end Submodule
