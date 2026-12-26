/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.Idempotents.RootOfOne
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Eigenspace projectors for finite-order endomorphisms over roots of unity

Given a natural number `n` invertible in a commutative ring `R`, a unit `ζ : Rˣ`, and an
endomorphism `T : Module.End R M`, `T.cyclicEigenProj n ζ` is the averaging operator
`(n : R)⁻¹ • ∑ k < n, (↑ζ⁻¹ • T) ^ k`. When `T ^ n = 1` and `ζ ^ n = 1`, it is an idempotent
projector with range `T.eigenspace (ζ : R)`, and over a ring without zero divisors it annihilates
`T.eigenspace (μ : R)` for every other `n`-th root of unity `μ ≠ ζ` (so distinct projectors are
pairwise orthogonal). Over an integral domain, if `ζ` is a primitive `n`-th root of unity then the
projectors `T.cyclicEigenProj n (ζ ^ j)` for `j < n` sum to `1`; if moreover `T ^ n = 1`, the
eigenspaces `T.eigenspace (ζ ^ j)` span `M`.

As corollaries, for a finite group `ι` with `|ι|` invertible in an integral domain `R` and an
injective homomorphism `χ : ι →* Rˣ`, `ι` is cyclic and the projectors
`T.cyclicEigenProj |ι| (χ i)` sum to `1`; if moreover `T ^ |ι| = 1`, the eigenspaces
`T.eigenspace (χ i)` span `M`.

## Main definitions

* `Module.End.kerPowSubOne`: the subspace fixed by a power of an endomorphism.
* `Module.End.cyclicEigenProj`: the averaging operator `(n : R)⁻¹ • ∑ k < n, (↑ζ⁻¹ • T) ^ k`.

## Main results

* `Module.End.cyclicEigenProj_def`: unfolding formula for `cyclicEigenProj`.
* `Module.End.cyclicEigenProj_apply_mem_eigenspace`,
  `Module.End.cyclicEigenProj_apply_of_mem_eigenspace`,
  `Module.End.cyclicEigenProj_apply_eq_self_iff`,
  `Module.End.range_cyclicEigenProj`,
  `Module.End.isIdempotentElem_cyclicEigenProj`,
  `Module.End.cyclicEigenProj_mul_self`: when `T ^ n = 1` and `ζ ^ n = 1`,
  `T.cyclicEigenProj n ζ` is an idempotent projector onto `T.eigenspace (ζ : R)`.
* `Module.End.cyclicEigenProj_apply_of_mem_eigenspace_ne`,
  `Module.End.cyclicEigenProj_mul_eq_zero`: over a ring without zero divisors, distinct `n`-th
  root projectors annihilate each other's eigenspaces and (when `T ^ n = 1`) multiply to `0`.
* `Module.End.sum_cyclicEigenProj`, `Module.End.iSup_eigenspace_pow_eq_top_of_pow_eq_one`:
  partition of unity and spanning of eigenspaces for a primitive `n`-th root of unity.
* `Module.End.map_cyclicEigenProj`: semilinear equivariance under an intertwining semilinear map.
* `Module.End.sum_cyclicEigenProj_units`,
  `Module.End.iSup_eigenspace_units_eq_top_of_pow_eq_one`: corollaries indexed by an injective
  homomorphism `χ : ι →* Rˣ` from a finite group `ι`.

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

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The subspace of vectors fixed by the `m`th power of an endomorphism. -/
def kerPowSubOne (T : Module.End R M) (m : ℕ) : Submodule R M :=
  (T ^ m).eigenspace 1

/-- Membership in the fixed subspace is the pointwise equation `(T ^ m) x = x`. -/
@[simp]
theorem mem_kerPowSubOne_iff {T : Module.End R M} {m : ℕ} {x : M} :
    x ∈ T.kerPowSubOne m ↔ (T ^ m) x = x := by
  simp only [kerPowSubOne, mem_eigenspace_iff, one_smul]

/-- The original endomorphism preserves the subspace fixed by its power. -/
theorem apply_mem_kerPowSubOne {T : Module.End R M} {m : ℕ} {x : M}
    (hx : x ∈ T.kerPowSubOne m) : T x ∈ T.kerPowSubOne m := by
  rw [mem_kerPowSubOne_iff] at hx ⊢
  calc
    (T ^ m) (T x) = T ((T ^ m) x) :=
      LinearMap.congr_fun ((Commute.refl T).pow_left m).eq x
    _ = T x := by rw [hx]

/-- If `ξ ^ m = 1`, every vector with eigenvalue `ξ ^ n` is fixed by `T ^ m`. -/
theorem mem_kerPowSubOne_of_apply_eq_smul {T : Module.End R M} {ξ : R} {m n : ℕ} {x : M}
    (hξ : ξ ^ m = 1) (hx : T x = ξ ^ n • x) :
    x ∈ T.kerPowSubOne m := by
  rw [mem_kerPowSubOne_iff, pow_apply_of_eq_smul hx m, ← pow_mul, mul_comm n m, pow_mul,
    hξ, one_pow, one_smul]

/-- The averaging operator `(n : R)⁻¹ • ∑ k < n, (↑ζ⁻¹ • T) ^ k` associated to a natural
number `n` invertible in `R` and a unit `ζ : Rˣ`. When `T ^ n = 1` and `ζ ^ n = 1`, this projects
`M` onto `T.eigenspace (ζ : R)`. -/
def cyclicEigenProj (T : Module.End R M) (n : ℕ) [Invertible (n : R)] (ζ : Rˣ) :
    Module.End R M :=
  (⅟(n : R)) • ∑ k ∈ Finset.range n, ((↑ζ⁻¹ : R) • T) ^ k

/-- Unfolding formula for `Module.End.cyclicEigenProj`. -/
theorem cyclicEigenProj_def (T : Module.End R M) (n : ℕ) [Invertible (n : R)] (ζ : Rˣ) :
    T.cyclicEigenProj n ζ = (⅟(n : R)) • ∑ k ∈ Finset.range n, ((↑ζ⁻¹ : R) • T) ^ k :=
  (rfl)

/-- The cyclic projector sends any vector fixed by `T ^ n` to the `ζ` eigenspace. -/
theorem cyclicEigenProj_apply_mem_eigenspace_of_pow_apply_eq_self
    {T : Module.End R M} {n : ℕ} [Invertible (n : R)] {ζ : Rˣ} {x : M}
    (hx : (T ^ n) x = x) (hζ : ζ ^ n = 1) :
    T.cyclicEigenProj n ζ x ∈ T.eigenspace (ζ : R) := by
  have hpow : (((↑ζ⁻¹ : R) • T) ^ n) x = x := by
    have hunit : (ζ⁻¹ : Rˣ) ^ n = 1 := by rw [inv_pow, hζ, inv_one]
    have hscalar : (↑ζ⁻¹ : R) ^ n = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hunit
    rw [smul_pow, LinearMap.smul_apply, hx, hscalar, one_smul]
  have hmul : ((((↑ζ⁻¹ : R) • T) - 1) * T.cyclicEigenProj n ζ) x = 0 := by
    rw [cyclicEigenProj_def, mul_smul_comm, mul_geom_sum, LinearMap.smul_apply,
      LinearMap.sub_apply, hpow, one_apply_eq_self, sub_self, smul_zero]
  have hfix : (↑ζ⁻¹ : R) • T (T.cyclicEigenProj n ζ x) = T.cyclicEigenProj n ζ x :=
    sub_eq_zero.mp hmul
  rw [mem_eigenspace_iff]
  calc
    T (T.cyclicEigenProj n ζ x) = (ζ : R) • ((↑ζ⁻¹ : R) • T (T.cyclicEigenProj n ζ x)) := by
      rw [smul_smul, Units.mul_inv, one_smul]
    _ = (ζ : R) • T.cyclicEigenProj n ζ x := by rw [hfix]

/-- When `T ^ n = 1` and `ζ ^ n = 1`, `T.cyclicEigenProj n ζ` maps every vector into
`T.eigenspace (ζ : R)`. -/
theorem cyclicEigenProj_apply_mem_eigenspace {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) (x : M) :
    T.cyclicEigenProj n ζ x ∈ T.eigenspace (ζ : R) :=
  cyclicEigenProj_apply_mem_eigenspace_of_pow_apply_eq_self
    (by rw [hT, one_apply_eq_self]) hζ

/-- `T.cyclicEigenProj n ζ` fixes every vector in `T.eigenspace (ζ : R)`. -/
@[simp]
theorem cyclicEigenProj_apply_of_mem_eigenspace {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} {x : M} (hx : x ∈ T.eigenspace (ζ : R)) :
    T.cyclicEigenProj n ζ x = x := by
  have hstep : ((↑ζ⁻¹ : R) • T) x = (1 : R) • x := by
    rw [LinearMap.smul_apply, mem_eigenspace_iff.mp hx, smul_smul, Units.inv_mul]
  have hpow (k : ℕ) : (((↑ζ⁻¹ : R) • T) ^ k) x = x := by
    simpa using pow_apply_of_eq_smul hstep k
  simp only [cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply, hpow,
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R, invOf_smul_smul]

/-- Among vectors fixed by `T ^ n`, the projector fixes exactly the vectors in its eigenspace. -/
theorem cyclicEigenProj_apply_eq_self_iff_of_pow_apply_eq_self
    {T : Module.End R M} {n : ℕ} [Invertible (n : R)] {ζ : Rˣ} {x : M}
    (hx : (T ^ n) x = x) (hζ : ζ ^ n = 1) :
    T.cyclicEigenProj n ζ x = x ↔ x ∈ T.eigenspace (ζ : R) :=
  ⟨fun hfix ↦ hfix ▸ cyclicEigenProj_apply_mem_eigenspace_of_pow_apply_eq_self hx hζ,
    cyclicEigenProj_apply_of_mem_eigenspace⟩

/-- The cyclic projector is pointwise idempotent on vectors fixed by `T ^ n`. -/
theorem cyclicEigenProj_apply_idem_of_pow_apply_eq_self
    {T : Module.End R M} {n : ℕ} [Invertible (n : R)] {ζ : Rˣ} {x : M}
    (hx : (T ^ n) x = x) (hζ : ζ ^ n = 1) :
    T.cyclicEigenProj n ζ (T.cyclicEigenProj n ζ x) = T.cyclicEigenProj n ζ x :=
  cyclicEigenProj_apply_of_mem_eigenspace
    (cyclicEigenProj_apply_mem_eigenspace_of_pow_apply_eq_self hx hζ)

/-- When `T ^ n = 1` and `ζ ^ n = 1`, `T.cyclicEigenProj n ζ x = x` iff
`x ∈ T.eigenspace (ζ : R)`. -/
theorem cyclicEigenProj_apply_eq_self_iff {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) {x : M} :
    T.cyclicEigenProj n ζ x = x ↔ x ∈ T.eigenspace (ζ : R) :=
  cyclicEigenProj_apply_eq_self_iff_of_pow_apply_eq_self (by rw [hT, one_apply_eq_self]) hζ

/-- When `T ^ n = 1` and `ζ ^ n = 1`, the range of `T.cyclicEigenProj n ζ` is
`T.eigenspace (ζ : R)`. -/
theorem range_cyclicEigenProj {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) :
    LinearMap.range (T.cyclicEigenProj n ζ) = T.eigenspace (ζ : R) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ cyclicEigenProj_apply_mem_eigenspace hT hζ y,
    fun hx ↦ ⟨x, cyclicEigenProj_apply_of_mem_eigenspace hx⟩⟩

/-- When `T ^ n = 1` and `ζ ^ n = 1`, `T.cyclicEigenProj n ζ` is idempotent. -/
theorem isIdempotentElem_cyclicEigenProj {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) :
    IsIdempotentElem (T.cyclicEigenProj n ζ) :=
  LinearMap.ext fun x ↦
    cyclicEigenProj_apply_idem_of_pow_apply_eq_self (by rw [hT, one_apply_eq_self]) hζ

/-- When `T ^ n = 1` and `ζ ^ n = 1`, `T.cyclicEigenProj n ζ` satisfies `e * e = e`. -/
@[simp]
theorem cyclicEigenProj_mul_self {T : Module.End R M} {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) :
    T.cyclicEigenProj n ζ * T.cyclicEigenProj n ζ = T.cyclicEigenProj n ζ :=
  (isIdempotentElem_cyclicEigenProj hT hζ).eq

/-- Over a ring without zero divisors, if `ζ` and `μ` are distinct `n`-th roots of unity in `Rˣ`,
then `T.cyclicEigenProj n ζ` annihilates `T.eigenspace (μ : R)`. -/
theorem cyclicEigenProj_apply_of_mem_eigenspace_ne [NoZeroDivisors R] {T : Module.End R M}
    {n : ℕ} [Invertible (n : R)] {ζ μ : Rˣ} (hζ : ζ ^ n = 1) (hμ : μ ^ n = 1) (hne : ζ ≠ μ)
    {x : M} (hx : x ∈ T.eigenspace (μ : R)) :
    T.cyclicEigenProj n ζ x = 0 := by
  have hstep : ((↑ζ⁻¹ : R) • T) x = ((ζ⁻¹ * μ : Rˣ) : R) • x := by
    rw [LinearMap.smul_apply, mem_eigenspace_iff.mp hx, smul_smul, Units.val_mul]
  have hpow (k : ℕ) : (((↑ζ⁻¹ : R) • T) ^ k) x = ((ζ⁻¹ * μ : Rˣ) : R) ^ k • x :=
    pow_apply_of_eq_smul hstep k
  have hne1 : ((ζ⁻¹ * μ : Rˣ) : R) ≠ 1 := fun h1 ↦
    hne (inv_mul_eq_one.mp (Units.ext (by simpa using h1)))
  have hpow1 : ((ζ⁻¹ * μ : Rˣ) : R) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, mul_pow, inv_pow, hζ, hμ, inv_one, one_mul, Units.val_one]
  have hgeom : ∑ k ∈ Finset.range n, ((ζ⁻¹ * μ : Rˣ) : R) ^ k = 0 :=
    (TauCeti.geom_sum_eq_zero_iff_pow_eq_one hne1 n).mpr hpow1
  simp only [cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply, hpow,
    ← Finset.sum_smul, hgeom, zero_smul, smul_zero]

/-- Over a ring without zero divisors, if `T ^ n = 1` and `ζ, μ` are distinct `n`-th roots of unity
in `Rˣ`, then `T.cyclicEigenProj n ζ` and `T.cyclicEigenProj n μ` are orthogonal. -/
@[simp]
theorem cyclicEigenProj_mul_eq_zero [NoZeroDivisors R] {T : Module.End R M} {n : ℕ}
    [Invertible (n : R)] {ζ μ : Rˣ} (hT : T ^ n = 1) (hζ : ζ ^ n = 1) (hμ : μ ^ n = 1)
    (hne : ζ ≠ μ) :
    T.cyclicEigenProj n ζ * T.cyclicEigenProj n μ = 0 :=
  LinearMap.ext fun x ↦
    cyclicEigenProj_apply_of_mem_eigenspace_ne hζ hμ hne
      (cyclicEigenProj_apply_mem_eigenspace hT hμ x)

/-- Over an integral domain with a primitive `n`-th root of unity `ζ : Rˣ` and `n` invertible,
the projectors `T.cyclicEigenProj n (ζ ^ j)` for `j < n` sum to `1`. -/
theorem sum_cyclicEigenProj [IsDomain R] (T : Module.End R M) {n : ℕ} [Invertible (n : R)]
    {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) n) :
    ∑ j ∈ Finset.range n, T.cyclicEigenProj n (ζ ^ j) = 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦
    Invertible.ne_zero (n : R) (by simp [hn0])
  have hζ_inv : IsPrimitiveRoot (↑ζ⁻¹ : R) n :=
    ((hζ.of_map_of_injective (f := Units.coeHom R) Units.val_injective).inv).map_of_injective
      (f := Units.coeHom R) Units.val_injective
  have h_orth (k : ℕ) (hk0 : k ≠ 0) (hk : k < n) :
      ∑ j ∈ Finset.range n, (↑(ζ ^ j)⁻¹ : R) ^ k = 0 := by
    have hterm (j : ℕ) : (↑(ζ ^ j)⁻¹ : R) ^ k = ((↑ζ⁻¹ : R) ^ k) ^ j := by
      rw [← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul]
    simp_rw [hterm, ← Fin.sum_univ_eq_sum_range]
    rw [hζ_inv.sum_pow_pow_eq k,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk)]
  simp_rw [cyclicEigenProj_def, smul_pow]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [← Nat.cast_smul_eq_nsmul R]
  · intro k hk hk0
    rw [← Finset.sum_smul, h_orth k hk0 (Finset.mem_range.mp hk), zero_smul]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr hn) h0

/-- Over an integral domain with a primitive `n`-th root of unity `ζ : Rˣ` and `n` invertible,
if `T ^ n = 1` then the eigenspaces `T.eigenspace (ζ ^ j)` for `j < n` span `M`.
See also `Module.End.iSup_eigenspace_eq_top_of_pow_eq_one` in
`TauCeti/LinearAlgebra/Eigenspace/Split.lean` for the field version over all scalars. -/
theorem iSup_eigenspace_pow_eq_top_of_pow_eq_one [IsDomain R] {T : Module.End R M} {n : ℕ}
    [Invertible (n : R)] {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) n) (hT : T ^ n = 1) :
    ⨆ j : Fin n, T.eigenspace ((ζ : R) ^ (j : ℕ)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hsum : ∑ j ∈ Finset.range n, T.cyclicEigenProj n (ζ ^ j) x = x := by
    simpa using LinearMap.congr_fun (sum_cyclicEigenProj T hζ) x
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ?_
  have hpow : (ζ ^ (j : ℕ)) ^ n = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow, Units.val_one]
  simpa [Units.val_pow_eq_pow_val] using cyclicEigenProj_apply_mem_eigenspace hT hpow x

/-- Semilinear equivariance of `cyclicEigenProj`: if `f : M →ₛₗ[σ] M'` intertwines `T` and `T'`
and `σ (ζ : R) = (ζ' : R')`, then `f` intertwines `T.cyclicEigenProj n ζ` and
`T'.cyclicEigenProj n ζ'`. -/
theorem map_cyclicEigenProj {R' M' : Type*} [CommRing R'] [AddCommGroup M'] [Module R' M']
    {n : ℕ} [Invertible (n : R)] [Invertible (n : R')] {σ : R →+* R'} (f : M →ₛₗ[σ] M')
    {T : Module.End R M} {T' : Module.End R' M'} (hcomm : ∀ x, f (T x) = T' (f x))
    {ζ : Rˣ} {ζ' : R'ˣ} (hσ : σ (ζ : R) = (ζ' : R')) (x : M) :
    f (T.cyclicEigenProj n ζ x) = T'.cyclicEigenProj n ζ' (f x) := by
  have hσinv : σ (↑ζ⁻¹ : R) = (↑ζ'⁻¹ : R') := by
    have hζmap : Units.map σ.toMonoidHom ζ = ζ' := Units.ext hσ
    simpa [Units.coe_map_inv] using congrArg (fun u : R'ˣ ↦ (↑u⁻¹ : R')) hζmap
  have hcomp : f.comp ((↑ζ⁻¹ : R) • T) = ((↑ζ'⁻¹ : R') • T').comp f :=
    LinearMap.ext fun y ↦ by
      simp [LinearMap.comp_apply, map_smulₛₗ, hσinv, hcomm]
  have hinv : σ (⅟(n : R)) = ⅟(n : R') := by
    let : Invertible (σ (n : R)) := (map_natCast σ n).symm ▸ ‹Invertible (n : R')›
    rw [map_invOf σ (n : R)]
    simp only [map_natCast]
  simp only [cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply, map_smulₛₗ,
    map_sum, ← pow_apply_of_comp_eq hcomp, hinv]

/-- Over an integral domain with injective `χ : ι →* Rˣ` and `|ι|` invertible, the projectors
`T.cyclicEigenProj |ι| (χ i)` sum to `1`. -/
theorem sum_cyclicEigenProj_units [IsDomain R] {ι : Type*} [Fintype ι] [Group ι]
    [Invertible (Fintype.card ι : R)] (T : Module.End R M) {χ : ι →* Rˣ}
    (hχ : Function.Injective χ) :
    ∑ i : ι, T.cyclicEigenProj (Fintype.card ι) (χ i) = 1 := by
  have : IsCyclic ι :=
    isCyclic_of_injective_ringHom ((Units.coeHom R).comp χ) (Units.val_injective.comp hχ)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ι)
  have hord : orderOf g = Fintype.card ι := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hζ : IsPrimitiveRoot (χ g : R) (Fintype.card ι) := by
    rw [← hord, ← orderOf_injective χ hχ g,
      ← orderOf_injective (Units.coeHom R) Units.val_injective]
    exact IsPrimitiveRoot.orderOf (χ g : R)
  have hinj : Function.Injective (fun j : Fin (Fintype.card ι) ↦ g ^ (j : ℕ)) := by
    intro j₁ j₂ hj
    exact Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hord]; exact j₁.isLt)
      (by rw [Set.mem_Iio, hord]; exact j₂.isLt) hj)
  let e : Fin (Fintype.card ι) ≃ ι :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)
  rw [← Equiv.sum_comp e]
  simpa [e, map_pow, ← Fin.sum_univ_eq_sum_range] using sum_cyclicEigenProj T hζ

/-- Over an integral domain with injective `χ : ι →* Rˣ` and `|ι|` invertible, if `T ^ |ι| = 1`
then the eigenspaces `T.eigenspace (χ i)` span `M`.
See also `Module.End.iSup_eigenspace_eq_top_of_pow_eq_one` in
`TauCeti/LinearAlgebra/Eigenspace/Split.lean` for the field version over all scalars. -/
theorem iSup_eigenspace_units_eq_top_of_pow_eq_one [IsDomain R] {ι : Type*} [Fintype ι]
    [Group ι] [Invertible (Fintype.card ι : R)] {T : Module.End R M}
    (hT : T ^ Fintype.card ι = 1) {χ : ι →* Rˣ} (hχ : Function.Injective χ) :
    ⨆ i : ι, T.eigenspace (χ i : R) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hsum : ∑ i : ι, T.cyclicEigenProj (Fintype.card ι) (χ i) x = x := by
    simpa using LinearMap.congr_fun (sum_cyclicEigenProj_units T hχ) x
  rw [← hsum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
  exact cyclicEigenProj_apply_mem_eigenspace hT
    (by rw [← map_pow, pow_card_eq_one, map_one]) x

end Module.End
