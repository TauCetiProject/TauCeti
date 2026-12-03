/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.IntegralDomain

/-!
# Eigenspace projectors for finite-order endomorphisms over roots of unity

Given a finite group `ι` whose cardinality is invertible in a commutative ring `R`, a homomorphism
`χ : ι →* Rˣ`, and an endomorphism `T : Module.End R M`, `T.cyclicEigenProj χ i` is the averaging
operator `(|ι| : R)⁻¹ • ∑ k < |ι|, ((χ i⁻¹ : R) • T) ^ k`. When `T ^ |ι| = 1`, it is an idempotent
projector onto `T.eigenspace (χ i)`. Over an integral domain with injective `χ`, `ι` is cyclic, the
projectors are pairwise orthogonal and sum to `1`, and the eigenspaces span `M`.

## Attribution

Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean> at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
file `src/Lib/PadicHodge/Kisin/Modules.lean` (`letterOp`, `letterPart`, `letterProj`,
`letterProj_mem_letterPart`, `mem_letterPart_iff_letterProj`, `sum_letterProj`,
`Hom.wittMap_letterProj`, `smul_letterProj`, `gal_smul_letterProj`), generalized from
`W(C^♭) ⊗ L` and Teichmüller lifts of `(𝔽_{p^f})ˣ` to arbitrary modules over commutative rings.
-/

public section

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [Group ι] [Invertible (Fintype.card ι : R)]

/-- The averaging operator `(|ι| : R)⁻¹ • ∑ k < |ι|, ((χ i⁻¹ : R) • T) ^ k` associated to
`χ : ι →* Rˣ` and `i : ι`. When `T ^ |ι| = 1`, this projects `M` onto `T.eigenspace (χ i)`. -/
def cyclicEigenProj (T : Module.End R M) (χ : ι →* Rˣ) (i : ι) : Module.End R M :=
  (⅟(Fintype.card ι : R)) • ∑ k ∈ Finset.range (Fintype.card ι), ((χ i⁻¹ : R) • T) ^ k

/-- When `T ^ |ι| = 1`, `T.cyclicEigenProj χ i` maps every vector into `T.eigenspace (χ i)`. -/
theorem cyclicEigenProj_apply_mem_eigenspace {T : Module.End R M} (hT : T ^ Fintype.card ι = 1)
    (χ : ι →* Rˣ) (i : ι) (x : M) :
    T.cyclicEigenProj χ i x ∈ T.eigenspace (χ i : R) := by
  have hpow : (((χ i⁻¹ : R) • T) ^ Fintype.card ι) = 1 := by
    rw [smul_pow, hT, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one,
      Units.val_one, one_smul]
  have hmul : (((χ i⁻¹ : R) • T) - 1) * T.cyclicEigenProj χ i = 0 := by
    rw [cyclicEigenProj, mul_smul_comm, mul_geom_sum, hpow, sub_self, smul_zero]
  have hfix : (χ i⁻¹ : R) • T (T.cyclicEigenProj χ i x) = T.cyclicEigenProj χ i x :=
    sub_eq_zero.mp (LinearMap.congr_fun hmul x)
  rw [mem_eigenspace_iff]
  calc
    T (T.cyclicEigenProj χ i x) = (χ i : R) • ((χ i⁻¹ : R) • T (T.cyclicEigenProj χ i x)) := by
      rw [smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_smul]
    _ = (χ i : R) • T.cyclicEigenProj χ i x := by rw [hfix]

/-- When `T ^ |ι| = 1`, `x ∈ T.eigenspace (χ i)` iff `T.cyclicEigenProj χ i x = x`. -/
theorem mem_eigenspace_iff_cyclicEigenProj_eq {T : Module.End R M} (hT : T ^ Fintype.card ι = 1)
    (χ : ι →* Rˣ) (i : ι) {x : M} :
    x ∈ T.eigenspace (χ i : R) ↔ T.cyclicEigenProj χ i x = x := by
  constructor
  · intro hx
    have hstep : ((χ i⁻¹ : R) • T) x = x := by
      rw [LinearMap.smul_apply, mem_eigenspace_iff.mp hx, smul_smul, ← Units.val_mul, ← map_mul,
        inv_mul_cancel, map_one, Units.val_one, one_smul]
    have hpow (k : ℕ) : (((χ i⁻¹ : R) • T) ^ k) x = x := by
      rw [pow_apply_eq_iterate]
      exact Function.iterate_fixed hstep k
    simp only [cyclicEigenProj, LinearMap.smul_apply, LinearMap.sum_apply, hpow, Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul R, invOf_smul_smul]
  · intro hfix
    simpa [hfix] using cyclicEigenProj_apply_mem_eigenspace hT χ i x

/-- When `T ^ |ι| = 1`, `T.cyclicEigenProj χ i` is idempotent. -/
theorem cyclicEigenProj_mul_self {T : Module.End R M} (hT : T ^ Fintype.card ι = 1)
    (χ : ι →* Rˣ) (i : ι) :
    T.cyclicEigenProj χ i * T.cyclicEigenProj χ i = T.cyclicEigenProj χ i :=
  LinearMap.ext fun x ↦
    (mem_eigenspace_iff_cyclicEigenProj_eq hT χ i).mp
      (cyclicEigenProj_apply_mem_eigenspace hT χ i x)

/-- Over an integral domain with injective `χ : ι →* Rˣ`, `T.cyclicEigenProj χ i` annihilates
`T.eigenspace (χ j)` for `j ≠ i`. -/
theorem cyclicEigenProj_apply_of_mem_eigenspace_ne [IsDomain R] {T : Module.End R M}
    {χ : ι →* Rˣ} (hχ : Function.Injective χ) {i j : ι} (hij : i ≠ j) {x : M}
    (hx : x ∈ T.eigenspace (χ j : R)) :
    T.cyclicEigenProj χ i x = 0 := by
  have hstep : ((χ i⁻¹ : R) • T) x = (χ (i⁻¹ * j) : R) • x := by
    rw [LinearMap.smul_apply, mem_eigenspace_iff.mp hx, smul_smul, ← Units.val_mul, ← map_mul]
  have hpow (k : ℕ) : (((χ i⁻¹ : R) • T) ^ k) x = (χ (i⁻¹ * j) : R) ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, hstep, LinearMap.map_smul, ih, smul_smul, pow_succ']
  have hgeom : (∑ k ∈ Finset.range (Fintype.card ι), (χ (i⁻¹ * j) : R) ^ k) = 0 := by
    have hne : (χ (i⁻¹ * j) : R) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h1 ↦ hij (inv_mul_eq_one.mp (hχ (Units.ext (by simpa using h1))))
    apply mul_left_cancel₀ hne
    rw [mul_zero, mul_geom_sum, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one,
      Units.val_one, sub_self]
  simp only [cyclicEigenProj, LinearMap.smul_apply, LinearMap.sum_apply, hpow, ← Finset.sum_smul,
    hgeom, zero_smul, smul_zero]

/-- Over an integral domain with injective `χ : ι →* Rˣ` and `T ^ |ι| = 1`, distinct projectors
are orthogonal. -/
theorem cyclicEigenProj_mul_eq_zero [IsDomain R] {T : Module.End R M}
    (hT : T ^ Fintype.card ι = 1) {χ : ι →* Rˣ} (hχ : Function.Injective χ) {i j : ι}
    (hij : i ≠ j) :
    T.cyclicEigenProj χ i * T.cyclicEigenProj χ j = 0 :=
  LinearMap.ext fun x ↦
    cyclicEigenProj_apply_of_mem_eigenspace_ne hχ hij
      (cyclicEigenProj_apply_mem_eigenspace hT χ j x)

/-- Over an integral domain with injective `χ : ι →* Rˣ`, the projectors `T.cyclicEigenProj χ i`
sum to `1`. -/
theorem sum_cyclicEigenProj [IsDomain R] (T : Module.End R M) {χ : ι →* Rˣ}
    (hχ : Function.Injective χ) :
    ∑ i : ι, T.cyclicEigenProj χ i = 1 := by
  have : IsCyclic ι :=
    isCyclic_of_injective_ringHom ((Units.coeHom R).comp χ) (Units.val_injective.comp hχ)
  have h_orth (k : ℕ) (hk0 : k ≠ 0) (hk : k < Fintype.card ι) :
      ∑ i : ι, (χ i⁻¹ : R) ^ k = 0 := by
    rw [Fintype.sum_equiv (Equiv.inv ι) (fun i ↦ (χ i⁻¹ : R) ^ k) (fun i ↦ (χ i : R) ^ k)
      (fun _ ↦ by simp)]
    let ψ : ι →* R := ((Units.coeHom R).comp χ) ^ k
    have hψ : ψ ≠ 1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ι)
      have hgk : g ^ k ≠ 1 :=
        pow_ne_one_of_lt_orderOf hk0 (by simpa [orderOf_eq_card_of_forall_mem_zpowers hg] using hk)
      exact fun h1 ↦ hgk (hχ (Units.ext (by simpa [ψ, map_pow] using DFunLike.congr_fun h1 g)))
    simpa [ψ] using sum_hom_units_eq_zero ψ hψ
  simp_rw [cyclicEigenProj, smul_pow]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [← Nat.cast_smul_eq_nsmul R]
  · intro k hk hk0
    rw [← Finset.sum_smul, h_orth k hk0 (Finset.mem_range.mp hk), zero_smul]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr Fintype.card_pos) h0

/-- Over an integral domain with injective `χ : ι →* Rˣ`, if `T ^ |ι| = 1` then the eigenspaces
`T.eigenspace (χ i)` span `M`. -/
theorem iSup_eigenspace_eq_top_of_pow_eq_one [IsDomain R] {T : Module.End R M}
    (hT : T ^ Fintype.card ι = 1) {χ : ι →* Rˣ} (hχ : Function.Injective χ) :
    ⨆ i : ι, T.eigenspace (χ i : R) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hsum : ∑ i : ι, T.cyclicEigenProj χ i x = x := by
    simpa using LinearMap.congr_fun (sum_cyclicEigenProj T hχ) x
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i (cyclicEigenProj_apply_mem_eigenspace hT χ i x)

/-- Semilinear equivariance of `cyclicEigenProj`: if `f : M →ₛₗ[σ] M'` intertwines `T` and `T'`
and `σ (χ i⁻¹) = χ' i'⁻¹`, then `f` intertwines `T.cyclicEigenProj χ i` and
`T'.cyclicEigenProj χ' i'`. -/
theorem map_cyclicEigenProj {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    [Invertible (Fintype.card ι : R')] {σ : R →+* R'} (f : M →ₛₗ[σ] M')
    {T : Module.End R M} {T' : Module.End R' M'} (hcomm : ∀ x, f (T x) = T' (f x))
    {χ : ι →* Rˣ} {χ' : ι →* R'ˣ} {i i' : ι} (hσ : σ (χ i⁻¹ : R) = (χ' i'⁻¹ : R')) (x : M) :
    f (T.cyclicEigenProj χ i x) = T'.cyclicEigenProj χ' i' (f x) := by
  have hstep (y : M) : f (((χ i⁻¹ : R) • T) y) = ((χ' i'⁻¹ : R') • T') (f y) := by
    rw [LinearMap.smul_apply, map_smulₛₗ, hσ, hcomm, LinearMap.smul_apply]
  have hpow (k : ℕ) (y : M) :
      f ((((χ i⁻¹ : R) • T) ^ k) y) = (((χ' i'⁻¹ : R') • T') ^ k) (f y) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, hstep, ih, pow_succ', mul_apply_eq_comp]
  have hinv : σ (⅟(Fintype.card ι : R)) = ⅟(Fintype.card ι : R') :=
    (invOf_eq_left_inv (by rw [← map_natCast σ, ← map_mul, invOf_mul_self, map_one])).symm
  simp only [cyclicEigenProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smulₛₗ, map_sum,
    hpow, hinv]

end Module.End
