/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Basic

import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.IntegralRay
import Mathlib.Tactic.Linarith

/-!
# Ray multipliers and primitive normals of a skew lattice datum

For a nonzero vector `n` in the lattice `N` of a `TauCeti.SkewLatticeDatum`, the ray
`ℝ_{>0} n` meets the finite-index sublattice `N°` in the positive integer multiples of a unique
primitive element of `N°`, called `SkewLatticeDatum.rayGenerator d n`. The positive rational
multiplier `SkewLatticeDatum.rayMultiplier d n` (`κ(n)`) satisfies
`κ(n) • (1 ⊗ₜ n) = 1 ⊗ₜ (rayGenerator d n)` in `ℚ ⊗[ℤ] N`.

When `n` is primitive in `N`, `κ(n)` is the least positive integer `k` with `k • n ∈ N°`, so
`κ(n) ∈ ℕ_{>0}`. For any positive rational rescaling `t n ∈ N`, `κ(t n) = κ(n) / t`. When
`n ∈ N_uf`, the pairing `{-, κ(n) n}` takes integer values on all of `N`, giving the integral
primitive normal `SkewLatticeDatum.primitiveNormal d n : Module.Dual ℤ N`.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1.
* T. Nakanishi, *Cluster algebras and scattering diagrams*, MSJ Memoirs 41, Mathematical
  Society of Japan, 2023, §§1–3.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SkewLatticeDatum

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]

/-- The order of the class of `p` in the finite quotient `N ⧸ N°`. -/
private abbrev dualQuotientOrder (d : SkewLatticeDatum N) (p : N) : ℕ :=
  addOrderOf (Submodule.Quotient.mk p : N ⧸ d.dualSublattice)

private theorem dualQuotientOrder_pos (d : SkewLatticeDatum N) (p : N) :
    0 < dualQuotientOrder d p := by
  let : Finite (N ⧸ d.dualSublattice) :=
    inferInstanceAs (Finite (N ⧸ d.dualSublattice.toAddSubgroup))
  exact addOrderOf_pos (Submodule.Quotient.mk p : N ⧸ d.dualSublattice)

private theorem nsmul_mem_dualSublattice_iff_dvd (d : SkewLatticeDatum N) (p : N) (k : ℕ) :
    k • p ∈ d.dualSublattice ↔ dualQuotientOrder d p ∣ k := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  change k • p ∈ d.dualSublattice ↔ k • d.dualSublattice.mkQ p = 0
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private theorem dualQuotientOrder_smul_mem (d : SkewLatticeDatum N) (p : N) :
    dualQuotientOrder d p • p ∈ d.dualSublattice :=
  (nsmul_mem_dualSublattice_iff_dvd d p _).mpr dvd_rfl

section RayDefinitions

variable (d : SkewLatticeDatum N)

/-- The positive rational multiplier `κ(n)` such that `ℝ_{>0} n ∩ N° = ℕ_{>0} κ(n) n`,
extended by `0` at `n = 0`. -/
def rayMultiplier (n : N) : ℚ :=
  letI := Classical.propDecidable
  if hn : n = 0 then 0
  else
    let h := exists_eq_nsmul_isPrimitive hn
    (dualQuotientOrder d h.choose_spec.choose : ℚ) / (h.choose : ℚ)

/-- The primitive generator of `ℝ_{>0} n ∩ N°` in `N°`, extended by `0` at `n = 0`. -/
def rayGenerator (n : N) : d.dualSublattice :=
  letI := Classical.propDecidable
  if hn : n = 0 then 0
  else
    let h := exists_eq_nsmul_isPrimitive hn
    ⟨dualQuotientOrder d h.choose_spec.choose • h.choose_spec.choose,
      dualQuotientOrder_smul_mem d _⟩

/-- Computing `rayGenerator` and `rayMultiplier` from any decomposition `n = c • p` with
`0 < c` and `IsPrimitive p`. -/
private theorem ray_eq_of_isPrimitive_smul {n p : N} {c : ℕ} (hc : 0 < c) (hp : IsPrimitive p)
    (hnp : n = c • p) :
    (d.rayGenerator n : N) = dualQuotientOrder d p • p ∧
      d.rayMultiplier n = (dualQuotientOrder d p : ℚ) / (c : ℚ) := by
  classical
  have hn : n ≠ 0 := by
    intro h0
    have hcz : (c : ℤ) • p = (0 : ℤ) • p := by rw [natCast_zsmul, ← hnp, h0, zero_smul]
    exact hc.ne' (Int.natCast_eq_zero.mp (hp.zsmul_left_injective hcz))
  have spec := (exists_eq_nsmul_isPrimitive hn).choose_spec.choose_spec
  set c' := (exists_eq_nsmul_isPrimitive hn).choose
  set p' := (exists_eq_nsmul_isPrimitive hn).choose_spec.choose
  have : HasUniqueDiv N := .of_isTorsionFree ℤ N
  have hpp' : p' = p := spec.2.1.eq_of_pos_zsmul_eq hp (Int.natCast_pos.mpr spec.1)
    (Int.natCast_pos.mpr hc) (by rw [natCast_zsmul, natCast_zsmul, ← spec.2.2, hnp])
  have hcc' : c' = c := by
    have hmul : (c' : ℤ) • p' = (c : ℤ) • p := by
      rw [natCast_zsmul, natCast_zsmul, ← spec.2.2, hnp]
    rw [hpp'] at hmul
    exact Int.natCast_inj.mp (hp.zsmul_left_injective hmul)
  unfold rayGenerator rayMultiplier
  simp only [hn, ↓reduceDIte]
  exact ⟨by rw [show (exists_eq_nsmul_isPrimitive hn).choose_spec.choose = p from hpp'],
    by rw [show (exists_eq_nsmul_isPrimitive hn).choose_spec.choose = p from hpp',
      show (exists_eq_nsmul_isPrimitive hn).choose = c from hcc']⟩

/-- At `n = 0`, `rayMultiplier` is `0`. -/
@[simp]
theorem rayMultiplier_zero : d.rayMultiplier 0 = 0 := by
  unfold rayMultiplier
  simp only [↓reduceDIte]

/-- At `n = 0`, `rayGenerator` is `0`. -/
@[simp]
theorem rayGenerator_zero : d.rayGenerator 0 = 0 := by
  unfold rayGenerator
  simp only [↓reduceDIte]

/-- For nonzero `n`, `κ(n) > 0`. -/
theorem rayMultiplier_pos {n : N} (hn : n ≠ 0) : 0 < d.rayMultiplier n := by
  obtain ⟨c, p, hc, hp, hnp⟩ := exists_eq_nsmul_isPrimitive hn
  rw [(d.ray_eq_of_isPrimitive_smul hc hp hnp).2]
  exact div_pos (Nat.cast_pos.mpr (dualQuotientOrder_pos d p)) (Nat.cast_pos.mpr hc)

/-- For nonzero `n`, `κ(n) ≠ 0`. -/
theorem rayMultiplier_ne_zero {n : N} (hn : n ≠ 0) : d.rayMultiplier n ≠ 0 :=
  (d.rayMultiplier_pos hn).ne'

/-- `rayGenerator n` is zero if and only if `n = 0`. -/
@[simp]
theorem rayGenerator_eq_zero_iff (n : N) : d.rayGenerator n = 0 ↔ n = 0 := by
  rw [← ZeroMemClass.coe_eq_zero]
  by_cases hn : n = 0
  · simp [hn]
  · refine ⟨fun h0 ↦ False.elim ?_, fun h ↦ absurd h hn⟩
    obtain ⟨c, p, hc, hp, hnp⟩ := exists_eq_nsmul_isPrimitive hn
    rw [(d.ray_eq_of_isPrimitive_smul hc hp hnp).1] at h0
    have hmul : (dualQuotientOrder d p : ℤ) • p = (0 : ℤ) • p := by
      simpa [natCast_zsmul] using h0
    exact (dualQuotientOrder_pos d p).ne'
      (Int.natCast_eq_zero.mp (hp.zsmul_left_injective hmul))

/-- There exist positive integers `a, b` with `b • rayGenerator d n = a • n` and `κ(n) = a / b`. -/
theorem exists_pos_nsmul_rayGenerator_eq {n : N} (hn : n ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • (d.rayGenerator n : N) = a • n ∧
      d.rayMultiplier n = (a : ℚ) / (b : ℚ) := by
  obtain ⟨c, p, hc, hp, hnp⟩ := exists_eq_nsmul_isPrimitive hn
  obtain ⟨hgen, hκ⟩ := d.ray_eq_of_isPrimitive_smul hc hp hnp
  refine ⟨dualQuotientOrder d p, c, dualQuotientOrder_pos d p, hc, ?_, hκ⟩
  rw [hgen, hnp, smul_smul, smul_smul, mul_comm]

/-- A vector `y ∈ N°` is a positive rational multiple of `n ≠ 0` if and only if `y` is a
positive natural multiple of `rayGenerator d n`. -/
theorem mem_dualSublattice_and_pos_smul_iff {n : N} (hn : n ≠ 0) (y : N) :
    (y ∈ d.dualSublattice ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • y = a • n) ↔
      ∃ t : ℕ, 0 < t ∧ y = t • (d.rayGenerator n : N) := by
  constructor
  · rintro ⟨hy, a, b, ha, _hb, hby⟩
    obtain ⟨c, p, hc, hp, hnp⟩ := exists_eq_nsmul_isPrimitive hn
    obtain ⟨hgen, _⟩ := d.ray_eq_of_isPrimitive_smul hc hp hnp
    have hby' : b • y = ((a * c : ℕ) : ℤ) • p := by
      rw [hby, hnp, smul_smul, natCast_zsmul]
    have : HasUniqueDiv N := .of_isTorsionFree ℤ N
    obtain ⟨k_int, hk_pos, hyk⟩ := hp.exists_pos_zsmul_of_nsmul_eq_zsmul
      (Int.natCast_pos.mpr (Nat.mul_pos ha hc)) hby'
    set k := k_int.toNat
    have hy_nat : y = k • p := by
      rw [hyk, ← natCast_zsmul, Int.toNat_of_nonneg hk_pos.le]
    obtain ⟨t, ht⟩ := (nsmul_mem_dualSublattice_iff_dvd d p k).mp (hy_nat ▸ hy)
    have hk_pos_nat : 0 < k := Int.lt_toNat.mpr hk_pos
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht; omega
    exact ⟨t, ht_pos, by rw [hgen, hy_nat, ht, mul_comm, mul_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, b, ha, hb, hgen, _⟩ := d.exists_pos_nsmul_rayGenerator_eq hn
    exact ⟨d.dualSublattice.nsmul_mem (d.rayGenerator n).property t,
      ⟨t * a, b, Nat.mul_pos ht ha, hb, by rw [smul_comm, hgen, mul_smul]⟩⟩

/-- Extending scalars to a characteristic-zero field, multiplication by `κ(n)` takes the
image of `n` to the image of its ray generator. -/
theorem rayMultiplier_smul_tmul {R : Type*} [Field R] [CharZero R] (n : N) :
    (d.rayMultiplier n : R) • (1 ⊗ₜ[ℤ] n : R ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] (d.rayGenerator n : N) := by
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨a, b, _, hb, hgen, hκ⟩ := d.exists_pos_nsmul_rayGenerator_eq hn
    have hbR : (b : R) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    apply smul_right_injective (R ⊗[ℤ] N) hbR
    dsimp only
    rw [smul_smul, hκ, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, mul_div_cancel₀ _ hbR]
    simpa only [map_nsmul, TensorProduct.mk_apply, Nat.cast_smul_eq_nsmul] using
      congrArg (TensorProduct.mk ℤ R N 1) hgen.symm

/-- The real ray `ℝ_{>0} n` meets `N°` in the positive integer multiples of `κ(n) n`
inside `ℝ ⊗[ℤ] N`. -/
theorem real_ray_inter_dualSublattice_iff {n : N} (hn : n ≠ 0) (v : ℝ ⊗[ℤ] N) :
    ((∃ y ∈ d.dualSublattice, (1 ⊗ₜ[ℤ] y : ℝ ⊗[ℤ] N) = v) ∧
      (∃ r : ℝ, 0 < r ∧ v = r • (1 ⊗ₜ[ℤ] n))) ↔
      ∃ t : ℕ, 0 < t ∧ v = (t : ℝ) • ((d.rayMultiplier n : ℝ) • (1 ⊗ₜ[ℤ] n)) := by
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hr⟩
    obtain ⟨t, ht, hy'⟩ := (d.mem_dualSublattice_and_pos_smul_iff hn y).mp
      ⟨hy, (TensorProduct.exists_pos_smul_one_tmul_iff hn).mp hr⟩
    refine ⟨t, ht, ?_⟩
    rw [d.rayMultiplier_smul_tmul, hy']
    exact (map_nsmul (TensorProduct.mk ℤ ℝ N 1) _ _).trans
      (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t • (d.rayGenerator n : N),
        d.dualSublattice.nsmul_mem (d.rayGenerator n).property t, ?_⟩,
        (t : ℝ) * (d.rayMultiplier n : ℝ),
        mul_pos (Nat.cast_pos.mpr ht) (Rat.cast_pos.mpr (d.rayMultiplier_pos hn)),
        (mul_smul _ _ _).symm⟩
    rw [d.rayMultiplier_smul_tmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul (TensorProduct.mk ℤ ℝ N 1) _ _

/-- The ray multiplier `κ(n)` is uniquely determined by `ℝ_{>0} n ∩ N° = ℕ_{>0} κ(n) n`
in `ℝ ⊗[ℤ] N`. -/
theorem eq_rayMultiplier_of_real_ray_inter {n : N} (hn : n ≠ 0) {q : ℚ} (hq : 0 < q)
    (h : ∀ v : ℝ ⊗[ℤ] N,
      ((∃ y ∈ d.dualSublattice, (1 ⊗ₜ[ℤ] y : ℝ ⊗[ℤ] N) = v) ∧
        (∃ r : ℝ, 0 < r ∧ v = r • (1 ⊗ₜ[ℤ] n))) ↔
        ∃ t : ℕ, 0 < t ∧ v = (t : ℝ) • ((q : ℝ) • (1 ⊗ₜ[ℤ] n))) :
    q = d.rayMultiplier n := by
  have hmem_q := (h ((q : ℝ) • (1 ⊗ₜ[ℤ] n))).mpr ⟨1, one_pos, by simp⟩
  obtain ⟨t₂, _, heq₂⟩ := (d.real_ray_inter_dualSublattice_iff hn ((q : ℝ) • (1 ⊗ₜ[ℤ] n))).mp hmem_q
  have hgen_mem :
      (∃ y ∈ d.dualSublattice, (1 ⊗ₜ[ℤ] y : ℝ ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] (d.rayGenerator n : N)) ∧
        ∃ r : ℝ, 0 < r ∧ (1 ⊗ₜ[ℤ] (d.rayGenerator n : N) : ℝ ⊗[ℤ] N) = r • (1 ⊗ₜ[ℤ] n) :=
    ⟨⟨_, (d.rayGenerator n).property, rfl⟩, (d.rayMultiplier n : ℝ),
      Rat.cast_pos.mpr (d.rayMultiplier_pos hn), (d.rayMultiplier_smul_tmul n).symm⟩
  obtain ⟨t₁, _, heq₁⟩ := (h (1 ⊗ₜ[ℤ] (d.rayGenerator n : N))).mp hgen_mem
  have hinj : Function.Injective (fun r : ℝ ↦ r • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N)) :=
    smul_left_injective ℝ (by
      simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using
        (Module.Flat.tensorProduct_mk_injective ℤ N ℝ).ne hn)
  have h1 : (d.rayMultiplier n : ℝ) = (t₁ : ℝ) * (q : ℝ) := by
    apply hinj
    dsimp only
    rw [d.rayMultiplier_smul_tmul, heq₁, smul_smul]
  have h2 : (q : ℝ) = (t₂ : ℝ) * (d.rayMultiplier n : ℝ) := by
    apply hinj
    dsimp only
    rw [heq₂, smul_smul]
  have hprod : (t₁ : ℝ) * (t₂ : ℝ) = 1 := by
    have hqpos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    nlinarith
  have ht₁_one : t₁ = 1 := by
    have hnat : t₁ * t₂ = 1 := by exact_mod_cast hprod
    exact Nat.dvd_one.mp ⟨t₂, hnat.symm⟩
  apply Rat.cast_injective (α := ℝ)
  rw [h1, ht₁_one, Nat.cast_one, one_mul]

/-- If `n` is primitive in `N`, then `κ(n)` is an integer (`den = 1`). -/
theorem rayMultiplier_den_eq_one_of_isPrimitive {n : N} (hp : IsPrimitive n) :
    (d.rayMultiplier n).den = 1 := by
  have h := (d.ray_eq_of_isPrimitive_smul one_pos hp (one_nsmul n).symm).2
  rw [h, Nat.cast_one, div_one]
  exact Rat.den_natCast _

/-- If `n` is primitive in `N`, then `rayGenerator d n = (κ(n).num) • n`. -/
theorem rayGenerator_eq_zsmul_of_isPrimitive {n : N} (hp : IsPrimitive n) :
    (d.rayGenerator n : N) = (d.rayMultiplier n).num • n := by
  obtain ⟨hgen, hκ⟩ := d.ray_eq_of_isPrimitive_smul one_pos hp (one_nsmul n).symm
  rw [Nat.cast_one, div_one] at hκ
  rw [hgen, hκ, Rat.num_natCast, natCast_zsmul]

/-- For primitive `n`, `κ(n)` is a positive natural number `k` and `rayGenerator d n = k • n`. -/
theorem exists_pos_nat_rayMultiplier_of_isPrimitive {n : N} (hp : IsPrimitive n) :
    ∃ k : ℕ, 0 < k ∧ d.rayMultiplier n = k ∧ (d.rayGenerator n : N) = k • n := by
  obtain ⟨hgen, hκ⟩ := d.ray_eq_of_isPrimitive_smul one_pos hp (one_nsmul n).symm
  rw [Nat.cast_one, div_one] at hκ
  exact ⟨dualQuotientOrder d n, dualQuotientOrder_pos d n, hκ, hgen⟩

/-- On a primitive vector `n`, `κ(n)` equals the least positive integer `k` with `k • n ∈ N°`. -/
theorem rayMultiplier_eq_of_isPrimitive {n : N} (hp : IsPrimitive n) {k : ℕ} (hk : 0 < k)
    (hmem : k • n ∈ d.dualSublattice)
    (hmin : ∀ m : ℕ, 0 < m → m • n ∈ d.dualSublattice → k ≤ m) :
    d.rayMultiplier n = k := by
  obtain ⟨m, hm_pos, hmκ, _⟩ := d.exists_pos_nat_rayMultiplier_of_isPrimitive hp
  obtain ⟨_, hκ_eq⟩ := d.ray_eq_of_isPrimitive_smul one_pos hp (one_nsmul n).symm
  rw [Nat.cast_one, div_one] at hκ_eq
  have hm_eq : m = dualQuotientOrder d n := Nat.cast_injective (hmκ.symm.trans hκ_eq)
  have h1 : k ≤ m := hmin m hm_pos (hm_eq ▸ dualQuotientOrder_smul_mem d n)
  have h2 : m ≤ k := hm_eq ▸ Nat.le_of_dvd hk ((nsmul_mem_dualSublattice_iff_dvd d n k).mp hmem)
  rw [hmκ, Nat.le_antisymm h2 h1]

/-- Equal positive multiples have the same `rayGenerator`. -/
theorem rayGenerator_eq_of_pos_nsmul_eq {m n : N} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a • m = b • n) : d.rayGenerator m = d.rayGenerator n := by
  by_cases hn : n = 0
  · subst hn
    have hm : m = 0 := by
      rw [smul_zero, ← natCast_zsmul] at h
      exact (smul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr ha.ne')
    simp [hm]
  · have hm : m ≠ 0 := by
      intro hm0
      rw [hm0, smul_zero, eq_comm, ← natCast_zsmul] at h
      exact hn ((smul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr hb.ne'))
    obtain ⟨c₁, p₁, hc₁, hp₁, hm_eq⟩ := exists_eq_nsmul_isPrimitive hm
    obtain ⟨c₂, p₂, hc₂, hp₂, hn_eq⟩ := exists_eq_nsmul_isPrimitive hn
    have : HasUniqueDiv N := .of_isTorsionFree ℤ N
    have hpp : p₁ = p₂ := hp₁.eq_of_pos_zsmul_eq hp₂
      (Int.natCast_pos.mpr (Nat.mul_pos ha hc₁)) (Int.natCast_pos.mpr (Nat.mul_pos hb hc₂))
      (by
        rw [Nat.cast_mul, mul_smul, natCast_zsmul, natCast_zsmul, ← hm_eq,
          Nat.cast_mul, mul_smul, natCast_zsmul, natCast_zsmul, ← hn_eq, h])
    ext1
    rw [(d.ray_eq_of_isPrimitive_smul hc₁ hp₁ hm_eq).1,
      (d.ray_eq_of_isPrimitive_smul hc₂ hp₂ hn_eq).1, hpp]

/-- Scaling law for `rayMultiplier` under `a • m = b • n` (`a, b > 0`). -/
theorem rayMultiplier_of_pos_nsmul_eq {m n : N} (hn : n ≠ 0) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a • m = b • n) : d.rayMultiplier m = (a : ℚ) / (b : ℚ) * d.rayMultiplier n := by
  let i := TensorProduct.mk ℤ ℚ N (1 : ℚ)
  have hQ : (a : ℚ) • i m = (b : ℚ) • i n := by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using congrArg i h
  have hgen (x : N) : d.rayMultiplier x • i x = i (d.rayGenerator x : N) :=
    d.rayMultiplier_smul_tmul x
  have hinj := smul_left_injective ℚ (M := ℚ ⊗[ℤ] N)
    (show i n ≠ 0 by simpa [i] using (Module.Flat.tensorProduct_mk_injective ℤ N ℚ).ne hn)
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')]
  apply hinj
  dsimp only
  rw [mul_smul, mul_smul, ← hQ, smul_comm (d.rayMultiplier m), hgen, hgen,
    d.rayGenerator_eq_of_pos_nsmul_eq ha hb h]

/-- For a positive natural multiplier `k > 0`, `κ(k • n) = κ(n) / k`. -/
theorem rayMultiplier_nsmul {n : N} (hn : n ≠ 0) {k : ℕ} (hk : 0 < k) :
    d.rayMultiplier (k • n) = d.rayMultiplier n / (k : ℚ) := by
  have h := d.rayMultiplier_of_pos_nsmul_eq hn one_pos hk (by rw [one_nsmul])
  rw [h, Nat.cast_one, one_div, inv_mul_eq_div]

/-- For a positive rational `t` with `1 ⊗ₜ m = t • (1 ⊗ₜ n)` in `ℚ ⊗[ℤ] N`, `κ(m) = κ(n) / t`. -/
theorem rayMultiplier_of_rat_smul_tmul {m n : N} (hn : n ≠ 0) {t : ℚ} (ht : 0 < t)
    (h : (1 ⊗ₜ[ℤ] m : ℚ ⊗[ℤ] N) = t • (1 ⊗ₜ[ℤ] n)) :
    d.rayMultiplier m = d.rayMultiplier n / t := by
  obtain ⟨a, b, ha, hb, hab⟩ := (TensorProduct.exists_pos_smul_one_tmul_iff hn).mp
    (show ∃ r : ℚ, 0 < r ∧ (1 ⊗ₜ[ℤ] m : ℚ ⊗[ℤ] N) = r • (1 ⊗ₜ[ℤ] n) from ⟨t, ht, h⟩)
  let i := TensorProduct.mk ℤ ℚ N (1 : ℚ)
  have hab' : (b : ℚ) • i m = (a : ℚ) • i n := by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using congrArg i hab
  have hinj := smul_left_injective ℚ (M := ℚ ⊗[ℤ] N)
    (show i n ≠ 0 by simpa [i] using (Module.Flat.tensorProduct_mk_injective ℤ N ℚ).ne hn)
  have ht_eq : (b : ℚ) * t = a := by
    apply hinj
    dsimp only
    rw [mul_smul, ← show i m = t • i n from h, hab']
  rw [d.rayMultiplier_of_pos_nsmul_eq hn hb ha hab, ← ht_eq]
  field_simp [ht.ne', hb.ne']

section PrimitiveNormal

/-- If `n ∈ N_uf`, then `rayGenerator d n` also lies in `N_uf`. -/
theorem rayGenerator_mem_unfrozen {n : N} (hn : n ∈ d.unfrozen) :
    (d.rayGenerator n : N) ∈ d.unfrozen := by
  by_cases hn0 : n = 0
  · simp [hn0]
  · obtain ⟨a, _, _, hb, hgen, _⟩ := d.exists_pos_nsmul_rayGenerator_eq hn0
    exact d.mem_unfrozen_of_nsmul_mem hb.ne' (hgen ▸ d.unfrozen.nsmul_mem hn a)

/-- `{x, rayGenerator d n} = κ(n) * {x, n}` for all `x, n ∈ N`. -/
theorem form_rayGenerator_eq_rayMultiplier_mul (x n : N) :
    d.form x (d.rayGenerator n : N) = d.rayMultiplier n * d.form x n := by
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨a, b, _, hb, hgen, hκ⟩ := d.exists_pos_nsmul_rayGenerator_eq hn
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    apply mul_left_cancel₀ hbQ
    calc (b : ℚ) * d.form x (d.rayGenerator n : N)
        = d.form x (b • (d.rayGenerator n : N)) := by rw [map_nsmul, nsmul_eq_mul]
      _ = d.form x (a • n) := by rw [hgen]
      _ = (a : ℚ) * d.form x n := by rw [map_nsmul, nsmul_eq_mul]
      _ = (b : ℚ) * (d.rayMultiplier n * d.form x n) := by
          rw [hκ, ← mul_assoc, mul_div_cancel₀ _ hbQ]

/-- For `n ∈ N_uf`, `{x, rayGenerator d n}` is an integer for every `x ∈ N`. -/
theorem form_rayGenerator_den_eq_one (x : N) {n : N} (hn : n ∈ d.unfrozen) :
    (d.form x (d.rayGenerator n : N)).den = 1 :=
  d.form_unfrozen_inf_dualSublattice_den_eq_one x
    ⟨d.rayGenerator_mem_unfrozen hn, (d.rayGenerator n).property⟩

/-- For `n ∈ N_uf`, `κ(n) * {x, n}` is an integer for every `x ∈ N`. -/
theorem rayMultiplier_mul_form_den_eq_one (x : N) {n : N} (hn : n ∈ d.unfrozen) :
    (d.rayMultiplier n * d.form x n).den = 1 := by
  rw [← d.form_rayGenerator_eq_rayMultiplier_mul]
  exact d.form_rayGenerator_den_eq_one x hn

/-- For `n ∈ N_uf`, the integral primitive normal `{-, κ(n) n} : Hom(N, ℤ)`. -/
def primitiveNormal (n : d.unfrozen) : Module.Dual ℤ N where
  toFun x := (d.form x (d.rayGenerator n.val : N)).num
  map_add' x₁ x₂ := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den_eq_one x₁ n.property),
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den_eq_one x₂ n.property),
      ← LinearMap.add_apply, ← map_add,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den_eq_one (x₁ + x₂) n.property)]
  map_smul' c x := by
    apply Int.cast_injective (α := ℚ)
    rw [RingHom.id_apply, smul_eq_mul, Int.cast_mul,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den_eq_one x n.property),
      ← zsmul_eq_mul, ← LinearMap.smul_apply, ← map_zsmul,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den_eq_one (c • x) n.property)]

/-- Evaluating `primitiveNormal d n` on `x` gives `{x, rayGenerator d n}`. -/
theorem intCast_primitiveNormal_eq_form_rayGenerator (n : d.unfrozen) (x : N) :
    (d.primitiveNormal n x : ℚ) = d.form x (d.rayGenerator n.val : N) :=
  Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den_eq_one x n.property)

/-- Evaluating `primitiveNormal d n` on `x` gives `κ(n) * {x, n}`. -/
@[simp]
theorem intCast_primitiveNormal_apply (n : d.unfrozen) (x : N) :
    (d.primitiveNormal n x : ℚ) = d.rayMultiplier n.val * d.form x n.val := by
  rw [d.intCast_primitiveNormal_eq_form_rayGenerator n x, d.form_rayGenerator_eq_rayMultiplier_mul]

/-- The image of `primitiveNormal d n` in `M°` pairs with `x` to give
`κ(n) ⟨x, directedNormal d n⟩`. -/
theorem pair_dualIncl_primitiveNormal (n : d.unfrozen) (x : N) :
    d.pair x (d.dualIncl (d.primitiveNormal n)) =
      d.rayMultiplier n.val * d.pair x (d.directedNormal n) := by
  rw [d.pair_dualIncl, d.intCast_primitiveNormal_apply, d.pair_directedNormal]

/-- `primitiveNormal d n` annihilates `n`. -/
@[simp]
theorem primitiveNormal_apply_self (n : d.unfrozen) : d.primitiveNormal n n.val = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [d.intCast_primitiveNormal_apply, d.form_self, mul_zero, Int.cast_zero]

end PrimitiveNormal

end RayDefinitions

section Invariance

variable {N₁ N₂ : Type*}
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]

private theorem Equiv.dualQuotientOrder_map {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
    (e : d₁.Equiv d₂) (p : N₁) :
    dualQuotientOrder d₂ (e p) = dualQuotientOrder d₁ p := by
  have he : d₁.dualSublattice.map e.toLinearEquiv.toLinearMap = d₂.dualSublattice := by
    ext x
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
    rw [Submodule.mem_map_equiv, e.toLinearEquiv.symm_apply_apply, e.map_dualSublattice_iff]
  let q := Submodule.Quotient.equiv d₁.dualSublattice d₂.dualSublattice e.toLinearEquiv he
  exact q.toAddEquiv.addOrderOf_eq (Submodule.Quotient.mk p)

/-- Isomorphisms of skew lattice data preserve `rayGenerator`. -/
theorem Equiv.rayGenerator_map {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
    (e : d₁.Equiv d₂) (n : N₁) :
    (d₂.rayGenerator (e n) : N₂) = e (d₁.rayGenerator n : N₁) := by
  by_cases hn : n = 0
  · subst hn
    have he0 : e 0 = 0 := by rw [← e.toLinearEquiv_apply, map_zero]
    rw [he0, d₂.rayGenerator_zero, d₁.rayGenerator_zero, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero, ← e.toLinearEquiv_apply, map_zero]
  · obtain ⟨c, p, hc, hp, hnp⟩ := exists_eq_nsmul_isPrimitive hn
    have hep : IsPrimitive (e p) := (e.toLinearEquiv.isPrimitive_iff).mpr hp
    have henp : e n = c • e p := by
      simp only [← e.toLinearEquiv_apply, hnp, map_nsmul]
    rw [(d₂.ray_eq_of_isPrimitive_smul hc hep henp).1,
      (d₁.ray_eq_of_isPrimitive_smul hc hp hnp).1, e.dualQuotientOrder_map]
    simp only [← e.toLinearEquiv_apply, map_nsmul]

/-- Isomorphisms of skew lattice data preserve `rayMultiplier`. -/
theorem Equiv.rayMultiplier_map {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
    (e : d₁.Equiv d₂) (n : N₁) : d₂.rayMultiplier (e n) = d₁.rayMultiplier n := by
  by_cases hn : n = 0
  · subst hn
    rw [← e.toLinearEquiv_apply, map_zero, d₂.rayMultiplier_zero, d₁.rayMultiplier_zero]
  · obtain ⟨c, p, hc, hp, hnp⟩ := exists_eq_nsmul_isPrimitive hn
    have hep : IsPrimitive (e p) := e.toLinearEquiv.isPrimitive_iff.mpr hp
    have henp : e n = c • e p := by
      simp only [← e.toLinearEquiv_apply, hnp, map_nsmul]
    rw [(d₂.ray_eq_of_isPrimitive_smul hc hep henp).2,
      (d₁.ray_eq_of_isPrimitive_smul hc hp hnp).2, e.dualQuotientOrder_map]

end Invariance

end TauCeti.SkewLatticeDatum
