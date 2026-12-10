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
import Mathlib.LinearAlgebra.TensorProduct.Basis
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

section

omit [Module.Finite ℤ N]

/-- Every nonzero vector in `N` is a positive natural multiple of a primitive vector. -/
private theorem exists_primitive_nat_smul {n : N} (hn : n ≠ 0) :
    ∃ (c : ℕ) (p : N), 0 < c ∧ IsPrimitive p ∧ n = c • p := by
  obtain ⟨a, p, ha, hp, hnp⟩ := exists_eq_zsmul_isPrimitive hn
  refine ⟨a.toNat, p, Int.lt_toNat.mpr ha, hp, ?_⟩
  rw [hnp, ← natCast_zsmul, Int.toNat_of_nonneg ha.le]

end

section

omit [Module.Finite ℤ N] [Module.Free ℤ N]

/-- Helper for `1 ⊗ₜ (k • x) = (k : R) • (1 ⊗ₜ x)` in `R ⊗[ℤ] N`. -/
private theorem ratCast_smul_tmul {R : Type*} [Field R] (k : ℕ) (x : N) :
    (k : R) • (1 ⊗ₜ[ℤ] x : R ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] (k • x) := by
  rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul, ← TensorProduct.tmul_smul, natCast_zsmul]

end

/-- The least positive integer `k` such that `k • p ∈ N°`. -/
private def leastDualMultiple (d : SkewLatticeDatum N) (p : N) : ℕ :=
  @Nat.find (fun k ↦ 0 < k ∧ k • p ∈ d.dualSublattice) (Classical.decPred _)
    ⟨d.dualSublattice.toAddSubgroup.index, d.index_pos, d.nsmul_index_mem p⟩

private theorem leastDualMultiple_pos (d : SkewLatticeDatum N) (p : N) :
    0 < leastDualMultiple d p :=
  (@Nat.find_spec (fun k ↦ 0 < k ∧ k • p ∈ d.dualSublattice) (Classical.decPred _) _).1

private theorem leastDualMultiple_smul_mem (d : SkewLatticeDatum N) (p : N) :
    leastDualMultiple d p • p ∈ d.dualSublattice :=
  (@Nat.find_spec (fun k ↦ 0 < k ∧ k • p ∈ d.dualSublattice) (Classical.decPred _) _).2

private theorem nsmul_mem_dualSublattice_iff_dvd (d : SkewLatticeDatum N) (p : N) (k : ℕ) :
    k • p ∈ d.dualSublattice ↔ leastDualMultiple d p ∣ k := by
  classical
  set m := leastDualMultiple d p
  refine ⟨fun hk ↦ ?_, ?_⟩
  · by_contra hndvd
    have hrem : k % m < m := Nat.mod_lt k (leastDualMultiple_pos d p)
    have hrem_pos : 0 < k % m := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hmem : (k % m) • p ∈ d.dualSublattice := by
      have hdiv : (k / m) • (m • p) ∈ d.dualSublattice :=
        d.dualSublattice.nsmul_mem (leastDualMultiple_smul_mem d p) (k / m)
      have hsub : k • p - (k / m) • (m • p) ∈ d.dualSublattice :=
        d.dualSublattice.sub_mem hk hdiv
      have heq : (k % m) • p = k • p - (k / m) • (m • p) := by
        rw [smul_smul, eq_sub_iff_add_eq, ← add_smul, add_comm (k % m),
          mul_comm (k / m) m, Nat.div_add_mod]
      rwa [heq]
    exact @Nat.find_min _ (Classical.decPred _) _ _ hrem ⟨hrem_pos, hmem⟩
  · rintro ⟨t, rfl⟩
    rw [mul_comm, mul_smul]
    exact d.dualSublattice.nsmul_mem (leastDualMultiple_smul_mem d p) t

section RayDefinitions

variable (d : SkewLatticeDatum N)

/-- The positive rational multiplier `κ(n)` such that `ℝ_{>0} n ∩ N° = ℕ_{>0} κ(n) n`,
extended by `0` at `n = 0`. -/
def rayMultiplier (n : N) : ℚ :=
  letI := Classical.propDecidable
  if hn : n = 0 then 0
  else
    let h := exists_primitive_nat_smul hn
    (leastDualMultiple d h.choose_spec.choose : ℚ) / (h.choose : ℚ)

/-- The primitive generator of `ℝ_{>0} n ∩ N°` in `N°`, extended by `0` at `n = 0`. -/
def rayGenerator (n : N) : d.dualSublattice :=
  letI := Classical.propDecidable
  if hn : n = 0 then 0
  else
    let h := exists_primitive_nat_smul hn
    ⟨leastDualMultiple d h.choose_spec.choose • h.choose_spec.choose,
      leastDualMultiple_smul_mem d _⟩

/-- Computing `rayGenerator` and `rayMultiplier` from any decomposition `n = c • p` with
`0 < c` and `IsPrimitive p`. -/
private theorem ray_eq_of_isPrimitive_smul {n p : N} {c : ℕ} (hc : 0 < c) (hp : IsPrimitive p)
    (hnp : n = c • p) :
    (d.rayGenerator n : N) = leastDualMultiple d p • p ∧
      d.rayMultiplier n = (leastDualMultiple d p : ℚ) / (c : ℚ) := by
  classical
  have hn : n ≠ 0 := by
    intro h0
    have hcz : (c : ℤ) • p = (0 : ℤ) • p := by rw [natCast_zsmul, ← hnp, h0, zero_smul]
    exact hc.ne' (Int.natCast_eq_zero.mp (hp.zsmul_left_injective hcz))
  have spec := (exists_primitive_nat_smul hn).choose_spec.choose_spec
  set c' := (exists_primitive_nat_smul hn).choose
  set p' := (exists_primitive_nat_smul hn).choose_spec.choose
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
  exact ⟨by rw [show (exists_primitive_nat_smul hn).choose_spec.choose = p from hpp'],
    by rw [show (exists_primitive_nat_smul hn).choose_spec.choose = p from hpp',
      show (exists_primitive_nat_smul hn).choose = c from hcc']⟩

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
  obtain ⟨c, p, hc, hp, hnp⟩ := exists_primitive_nat_smul hn
  rw [(d.ray_eq_of_isPrimitive_smul hc hp hnp).2]
  exact div_pos (Nat.cast_pos.mpr (leastDualMultiple_pos d p)) (Nat.cast_pos.mpr hc)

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
    obtain ⟨c, p, hc, hp, hnp⟩ := exists_primitive_nat_smul hn
    rw [(d.ray_eq_of_isPrimitive_smul hc hp hnp).1] at h0
    have hmul : (leastDualMultiple d p : ℤ) • p = (0 : ℤ) • p := by
      simpa [natCast_zsmul] using h0
    exact (leastDualMultiple_pos d p).ne'
      (Int.natCast_eq_zero.mp (hp.zsmul_left_injective hmul))

/-- There exist positive integers `a, b` with `b • rayGenerator d n = a • n` and `κ(n) = a / b`. -/
theorem exists_pos_nsmul_rayGenerator_eq {n : N} (hn : n ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • (d.rayGenerator n : N) = a • n ∧
      d.rayMultiplier n = (a : ℚ) / (b : ℚ) := by
  obtain ⟨c, p, hc, hp, hnp⟩ := exists_primitive_nat_smul hn
  obtain ⟨hgen, hκ⟩ := d.ray_eq_of_isPrimitive_smul hc hp hnp
  refine ⟨leastDualMultiple d p, c, leastDualMultiple_pos d p, hc, ?_, hκ⟩
  rw [hgen, hnp, smul_smul, smul_smul, mul_comm]

/-- A vector `y ∈ N°` is a positive rational multiple of `n ≠ 0` if and only if `y` is a
positive natural multiple of `rayGenerator d n`. -/
theorem mem_dualSublattice_and_pos_smul_iff {n : N} (hn : n ≠ 0) (y : N) :
    (y ∈ d.dualSublattice ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • y = a • n) ↔
      ∃ t : ℕ, 0 < t ∧ y = t • (d.rayGenerator n : N) := by
  constructor
  · rintro ⟨hy, a, b, ha, _hb, hby⟩
    obtain ⟨c, p, hc, hp, hnp⟩ := exists_primitive_nat_smul hn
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

/-- In `ℚ ⊗[ℤ] N`, `κ(n) • (1 ⊗ₜ n) = 1 ⊗ₜ (rayGenerator d n)`. -/
theorem rayMultiplier_smul_tmul (n : N) :
    d.rayMultiplier n • (1 ⊗ₜ[ℤ] n : ℚ ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] (d.rayGenerator n : N) := by
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨a, b, _, hb, hgen, hκ⟩ := d.exists_pos_nsmul_rayGenerator_eq hn
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    apply smul_right_injective (ℚ ⊗[ℤ] N) hbQ
    calc (b : ℚ) • (d.rayMultiplier n • (1 ⊗ₜ[ℤ] n : ℚ ⊗[ℤ] N))
        = (a : ℚ) • (1 ⊗ₜ[ℤ] n : ℚ ⊗[ℤ] N) := by rw [smul_smul, hκ, mul_div_cancel₀ _ hbQ]
      _ = 1 ⊗ₜ[ℤ] (a • n) := ratCast_smul_tmul a n
      _ = 1 ⊗ₜ[ℤ] (b • (d.rayGenerator n : N)) := by rw [hgen]
      _ = (b : ℚ) • (1 ⊗ₜ[ℤ] (d.rayGenerator n : N) : ℚ ⊗[ℤ] N) := (ratCast_smul_tmul b _).symm

/-- In `ℝ ⊗[ℤ] N`, `(d.rayMultiplier n : ℝ) • (1 ⊗ₜ n) = 1 ⊗ₜ (d.rayGenerator n)`. -/
private theorem real_rayMultiplier_smul_tmul (n : N) :
    (d.rayMultiplier n : ℝ) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] (d.rayGenerator n : N) := by
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨a, b, _, hb, hgen, hκ⟩ := d.exists_pos_nsmul_rayGenerator_eq hn
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    apply smul_right_injective (ℝ ⊗[ℤ] N) hbR
    have hκR : (b : ℝ) * (d.rayMultiplier n : ℝ) = (a : ℝ) := by
      have : (b : ℚ) * d.rayMultiplier n = (a : ℚ) := by
        rw [hκ, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')]
      exact_mod_cast this
    calc (b : ℝ) • ((d.rayMultiplier n : ℝ) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N))
        = (a : ℝ) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) := by rw [smul_smul, hκR]
      _ = 1 ⊗ₜ[ℤ] (a • n) := ratCast_smul_tmul a n
      _ = 1 ⊗ₜ[ℤ] (b • (d.rayGenerator n : N)) := by rw [hgen]
      _ = (b : ℝ) • (1 ⊗ₜ[ℤ] (d.rayGenerator n : N) : ℝ ⊗[ℤ] N) := (ratCast_smul_tmul b _).symm

/-- Scalar multiples of `1 ⊗ₜ n` in `ℝ ⊗[ℤ] N` determine the scalar when `n ≠ 0`. -/
private theorem real_smul_tmul_injective {n : N} (hn : n ≠ 0) :
    Function.Injective (fun r : ℝ ↦ r • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N)) := by
  let e := Module.Free.chooseBasis ℤ N
  have hn_coord : ∃ i₀, e.repr n i₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hn (e.repr.injective (Finsupp.ext fun i ↦ by simpa using h0 i))
  obtain ⟨i₀, hi₀⟩ := hn_coord
  intro r₁ r₂ h
  have h' := congrArg (fun z ↦ (e.baseChange ℝ).repr z i₀) h
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.baseChange_repr_tmul,
    smul_eq_mul, zsmul_eq_mul, mul_one] at h'
  exact mul_right_cancel₀ (Int.cast_ne_zero.mpr hi₀) h'

/-- Sign alignment helper for two integers with positive product. -/
private theorem int_mul_natAbs_eq_of_mul_pos {x y : ℤ} (hx : x ≠ 0)
    (h0 : 0 < (y : ℝ) * (x : ℝ)) :
    (x : ℝ) * (y.natAbs : ℝ) = (x.natAbs : ℝ) * (y : ℝ) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hyneg : y < 0 := by
      by_contra hge
      have hge' : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast not_lt.mp hge
      have hle : (x : ℝ) ≤ 0 := (Int.cast_lt_zero.mpr hneg).le
      linarith [mul_nonpos_of_nonneg_of_nonpos hge' hle]
    have h1 : (x.natAbs : ℝ) = -(x : ℝ) := by
      have : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos hneg.le
      rw [← Int.cast_natCast (R := ℝ), this, Int.cast_neg]
    have h2 : (y.natAbs : ℝ) = -(y : ℝ) := by
      have : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos hyneg.le
      rw [← Int.cast_natCast (R := ℝ), this, Int.cast_neg]
    rw [h1, h2]; ring
  · have hypos : 0 < y := by
      by_contra hle
      have hle' : (y : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hle
      have hge : 0 ≤ (x : ℝ) := (Int.cast_pos.mpr hpos).le
      linarith [mul_nonpos_of_nonpos_of_nonneg hle' hge]
    have h1 : (x.natAbs : ℝ) = (x : ℝ) := by
      have : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hpos.le
      rw [← Int.cast_natCast (R := ℝ), this]
    have h2 : (y.natAbs : ℝ) = (y : ℝ) := by
      have : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hypos.le
      rw [← Int.cast_natCast (R := ℝ), this]
    rw [h1, h2]

/-- Helper relating `b • x = a • y` to equality of `ℝ`-multiples in `ℝ ⊗[ℤ] N`. -/
private theorem real_ray_iff_pos_smul {n y : N} (hn : n ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ (1 ⊗ₜ[ℤ] y : ℝ ⊗[ℤ] N) = r • (1 ⊗ₜ[ℤ] n)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • y = a • n := by
  constructor
  · rintro ⟨r, hr, hry⟩
    let e := Module.Free.chooseBasis ℤ N
    have hcoord (i) : (e.repr y i : ℝ) = r * (e.repr n i : ℝ) := by
      simpa [Module.Basis.baseChange_repr_tmul, smul_eq_mul] using
        congrArg (fun z ↦ (e.baseChange ℝ).repr z i) hry
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, e.repr n i₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hn (e.repr.injective (Finsupp.ext fun i ↦ by simpa using h0 i))
    have hy₀ : e.repr y i₀ ≠ 0 := fun h0 ↦ by
      have h := hcoord i₀
      rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at h
      exact h.elim hr.ne' (Int.cast_ne_zero.mpr hi₀)
    have hsign := int_mul_natAbs_eq_of_mul_pos hi₀ (by
      rw [hcoord i₀, mul_assoc, ← sq]
      exact mul_pos hr (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi₀)))
    refine ⟨(e.repr y i₀).natAbs, (e.repr n i₀).natAbs,
      Int.natAbs_pos.mpr hy₀, Int.natAbs_pos.mpr hi₀, e.repr.injective (Finsupp.ext fun i ↦ ?_)⟩
    apply Int.cast_injective (α := ℝ)
    simp only [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast]
    refine mul_left_cancel₀ (Int.cast_ne_zero.mpr hi₀) ?_
    calc (e.repr n i₀ : ℝ) * (((e.repr n i₀).natAbs : ℝ) * (e.repr y i : ℝ))
        = ((e.repr n i₀).natAbs : ℝ) * (r * ((e.repr n i₀ : ℝ) * (e.repr n i : ℝ))) := by
            rw [hcoord i]; ring
      _ = (((e.repr n i₀).natAbs : ℝ) * (e.repr y i₀ : ℝ)) * (e.repr n i : ℝ) := by
            rw [hcoord i₀]; ring
      _ = (e.repr n i₀ : ℝ) * (((e.repr y i₀).natAbs : ℝ) * (e.repr n i : ℝ)) := by
            rw [← hsign]; ring
  · rintro ⟨a, b, _, hb, hby⟩
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    refine ⟨(a : ℝ) / (b : ℝ), by positivity, smul_right_injective (ℝ ⊗[ℤ] N) hbR ?_⟩
    calc (b : ℝ) • (1 ⊗ₜ[ℤ] y : ℝ ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] (b • y) := ratCast_smul_tmul b y
      _ = 1 ⊗ₜ[ℤ] (a • n) := by rw [hby]
      _ = (a : ℝ) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) := (ratCast_smul_tmul a n).symm
      _ = (b : ℝ) • (((a : ℝ) / (b : ℝ)) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N)) := by
          rw [smul_smul, mul_div_cancel₀ _ hbR]

/-- The real ray `ℝ_{>0} n` meets `N°` in the positive integer multiples of `κ(n) n`
inside `ℝ ⊗[ℤ] N`. -/
theorem real_ray_inter_dualSublattice_iff {n : N} (hn : n ≠ 0) (v : ℝ ⊗[ℤ] N) :
    ((∃ y ∈ d.dualSublattice, (1 ⊗ₜ[ℤ] y : ℝ ⊗[ℤ] N) = v) ∧
      (∃ r : ℝ, 0 < r ∧ v = r • (1 ⊗ₜ[ℤ] n))) ↔
      ∃ t : ℕ, 0 < t ∧ v = (t : ℝ) • ((d.rayMultiplier n : ℝ) • (1 ⊗ₜ[ℤ] n)) := by
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hr⟩
    obtain ⟨t, ht, hy'⟩ := (d.mem_dualSublattice_and_pos_smul_iff hn y).mp
      ⟨hy, (real_ray_iff_pos_smul hn).mp hr⟩
    refine ⟨t, ht, ?_⟩
    rw [hy', ← ratCast_smul_tmul t, d.real_rayMultiplier_smul_tmul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t • (d.rayGenerator n : N),
        d.dualSublattice.nsmul_mem (d.rayGenerator n).property t, ?_⟩,
        (t : ℝ) * (d.rayMultiplier n : ℝ),
        mul_pos (Nat.cast_pos.mpr ht) (Rat.cast_pos.mpr (d.rayMultiplier_pos hn)),
        (mul_smul _ _ _).symm⟩
    rw [← ratCast_smul_tmul t, d.real_rayMultiplier_smul_tmul]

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
      Rat.cast_pos.mpr (d.rayMultiplier_pos hn), (d.real_rayMultiplier_smul_tmul n).symm⟩
  obtain ⟨t₁, _, heq₁⟩ := (h (1 ⊗ₜ[ℤ] (d.rayGenerator n : N))).mp hgen_mem
  have h1 : (d.rayMultiplier n : ℝ) = (t₁ : ℝ) * (q : ℝ) := by
    apply real_smul_tmul_injective hn
    dsimp only
    rw [d.real_rayMultiplier_smul_tmul, heq₁, smul_smul]
  have h2 : (q : ℝ) = (t₂ : ℝ) * (d.rayMultiplier n : ℝ) := by
    apply real_smul_tmul_injective hn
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
  exact ⟨leastDualMultiple d n, leastDualMultiple_pos d n, hκ, hgen⟩

/-- On a primitive vector `n`, `κ(n)` equals the least positive integer `k` with `k • n ∈ N°`. -/
theorem rayMultiplier_eq_of_isPrimitive {n : N} (hp : IsPrimitive n) {k : ℕ} (hk : 0 < k)
    (hmem : k • n ∈ d.dualSublattice)
    (hmin : ∀ m : ℕ, 0 < m → m • n ∈ d.dualSublattice → k ≤ m) :
    d.rayMultiplier n = k := by
  obtain ⟨m, hm_pos, hmκ, _⟩ := d.exists_pos_nat_rayMultiplier_of_isPrimitive hp
  obtain ⟨_, hκ_eq⟩ := d.ray_eq_of_isPrimitive_smul one_pos hp (one_nsmul n).symm
  rw [Nat.cast_one, div_one] at hκ_eq
  have hm_eq : m = leastDualMultiple d n := Nat.cast_injective (hmκ.symm.trans hκ_eq)
  have h1 : k ≤ m := hmin m hm_pos (hm_eq ▸ leastDualMultiple_smul_mem d n)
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
    obtain ⟨c₁, p₁, hc₁, hp₁, hm_eq⟩ := exists_primitive_nat_smul hm
    obtain ⟨c₂, p₂, hc₂, hp₂, hn_eq⟩ := exists_primitive_nat_smul hn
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
  have hR : (a : ℝ) • (1 ⊗ₜ[ℤ] m : ℝ ⊗[ℤ] N) = (b : ℝ) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) := by
    rw [ratCast_smul_tmul a m, ratCast_smul_tmul b n, h]
  have hgen := congrArg Subtype.val (d.rayGenerator_eq_of_pos_nsmul_eq ha hb h)
  have hR' : ((d.rayMultiplier m : ℝ) * (b : ℝ)) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) =
      ((a : ℝ) * (d.rayMultiplier n : ℝ)) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) := by
    calc ((d.rayMultiplier m : ℝ) * (b : ℝ)) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N)
        = (d.rayMultiplier m : ℝ) • ((b : ℝ) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N)) := by rw [mul_smul]
      _ = (d.rayMultiplier m : ℝ) • ((a : ℝ) • (1 ⊗ₜ[ℤ] m : ℝ ⊗[ℤ] N)) := by rw [← hR]
      _ = (a : ℝ) • ((d.rayMultiplier m : ℝ) • (1 ⊗ₜ[ℤ] m : ℝ ⊗[ℤ] N)) := by rw [smul_comm]
      _ = (a : ℝ) • (1 ⊗ₜ[ℤ] (d.rayGenerator m : N)) := by rw [d.real_rayMultiplier_smul_tmul]
      _ = (a : ℝ) • (1 ⊗ₜ[ℤ] (d.rayGenerator n : N)) := by rw [hgen]
      _ = (a : ℝ) • ((d.rayMultiplier n : ℝ) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N)) := by
          rw [d.real_rayMultiplier_smul_tmul]
      _ = ((a : ℝ) * (d.rayMultiplier n : ℝ)) • (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) := by rw [mul_smul]
  have hEq : (d.rayMultiplier m : ℝ) * (b : ℝ) = (a : ℝ) * (d.rayMultiplier n : ℝ) :=
    real_smul_tmul_injective hn hR'
  apply Rat.cast_injective (α := ℝ)
  push_cast
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [div_mul_eq_mul_div, eq_div_iff hbR]
  exact hEq

/-- For a positive natural multiplier `k > 0`, `κ(k • n) = κ(n) / k`. -/
theorem rayMultiplier_nsmul {n : N} (hn : n ≠ 0) {k : ℕ} (hk : 0 < k) :
    d.rayMultiplier (k • n) = d.rayMultiplier n / (k : ℚ) := by
  have h := d.rayMultiplier_of_pos_nsmul_eq hn one_pos hk (by rw [one_nsmul])
  rw [h, Nat.cast_one, one_div, inv_mul_eq_div]

/-- For a positive rational `t` with `1 ⊗ₜ m = t • (1 ⊗ₜ n)` in `ℚ ⊗[ℤ] N`, `κ(m) = κ(n) / t`. -/
theorem rayMultiplier_of_rat_smul_tmul {m n : N} (hn : n ≠ 0) {t : ℚ} (ht : 0 < t)
    (h : (1 ⊗ₜ[ℤ] m : ℚ ⊗[ℤ] N) = t • (1 ⊗ₜ[ℤ] n)) :
    d.rayMultiplier m = d.rayMultiplier n / t := by
  set b := t.den
  have hb_pos : 0 < b := t.pos
  have hden : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hnum_pos : 0 < t.num := Rat.num_pos.mpr ht
  set a := t.num.toNat
  have ha_pos : 0 < a := Int.lt_toNat.mpr hnum_pos
  have ha_cast : (a : ℚ) = t.num := by
    rw [← Int.cast_natCast (R := ℚ) a, Int.toNat_of_nonneg hnum_pos.le]
  have ht_eq : t = (a : ℚ) / (b : ℚ) := by rw [ha_cast, Rat.num_div_den]
  have htmul : (1 ⊗ₜ[ℤ] (b • m) : ℚ ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] (a • n) := by
    calc (1 ⊗ₜ[ℤ] (b • m) : ℚ ⊗[ℤ] N)
        = (b : ℚ) • (1 ⊗ₜ[ℤ] m : ℚ ⊗[ℤ] N) := (ratCast_smul_tmul b m).symm
      _ = ((b : ℚ) * t) • (1 ⊗ₜ[ℤ] n : ℚ ⊗[ℤ] N) := by rw [h, smul_smul]
      _ = (a : ℚ) • (1 ⊗ₜ[ℤ] n : ℚ ⊗[ℤ] N) := by
          have hmul : (b : ℚ) * t = (a : ℚ) := by rw [ht_eq, mul_div_cancel₀ _ hden]
          rw [hmul]
      _ = 1 ⊗ₜ[ℤ] (a • n) := ratCast_smul_tmul a n
  have hN : b • m = a • n := by
    let e := Module.Free.chooseBasis ℤ N
    refine e.repr.injective (Finsupp.ext fun i ↦ Int.cast_injective (α := ℚ) ?_)
    have hi := congrArg (fun z ↦ (e.baseChange ℚ).repr z i) htmul
    simpa [Module.Basis.baseChange_repr_tmul] using hi
  rw [d.rayMultiplier_of_pos_nsmul_eq hn hb_pos ha_pos hN, ht_eq, div_div_eq_mul_div]
  ring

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
theorem form_rayGenerator_den (x : N) {n : N} (hn : n ∈ d.unfrozen) :
    (d.form x (d.rayGenerator n : N)).den = 1 :=
  d.form_unfrozen_inf_dualSublattice_den x
    ⟨d.rayGenerator_mem_unfrozen hn, (d.rayGenerator n).property⟩

/-- For `n ∈ N_uf`, `κ(n) * {x, n}` is an integer for every `x ∈ N`. -/
theorem rayMultiplier_mul_form_den (x : N) {n : N} (hn : n ∈ d.unfrozen) :
    (d.rayMultiplier n * d.form x n).den = 1 := by
  rw [← d.form_rayGenerator_eq_rayMultiplier_mul]
  exact d.form_rayGenerator_den x hn

/-- For `n ∈ N_uf`, the integral primitive normal `{-, κ(n) n} : Hom(N, ℤ)`. -/
def primitiveNormal (n : d.unfrozen) : Module.Dual ℤ N where
  toFun x := (d.form x (d.rayGenerator n.val : N)).num
  map_add' x₁ x₂ := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den x₁ n.property),
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den x₂ n.property),
      ← LinearMap.add_apply, ← map_add,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den (x₁ + x₂) n.property)]
  map_smul' c x := by
    apply Int.cast_injective (α := ℚ)
    rw [RingHom.id_apply, smul_eq_mul, Int.cast_mul,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den x n.property),
      ← zsmul_eq_mul, ← LinearMap.smul_apply, ← map_zsmul,
      Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den (c • x) n.property)]

/-- Evaluating `primitiveNormal d n` on `x` gives `{x, rayGenerator d n}`. -/
theorem intCast_primitiveNormal_eq_form_rayGenerator (n : d.unfrozen) (x : N) :
    (d.primitiveNormal n x : ℚ) = d.form x (d.rayGenerator n.val : N) :=
  Rat.intCast_num_of_den_eq_one (d.form_rayGenerator_den x n.property)

/-- Evaluating `primitiveNormal d n` on `x` gives `κ(n) * {x, n}`. -/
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

/-- Isomorphisms of skew lattice data preserve `rayGenerator`. -/
theorem Equiv.rayGenerator_map {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
    (e : d₁.Equiv d₂) (n : N₁) :
    (d₂.rayGenerator (e n) : N₂) = e (d₁.rayGenerator n : N₁) := by
  by_cases hn : n = 0
  · subst hn
    have he0 : e 0 = 0 := by rw [← e.toLinearEquiv_apply, map_zero]
    rw [he0, d₂.rayGenerator_zero, d₁.rayGenerator_zero, ZeroMemClass.coe_zero,
      ZeroMemClass.coe_zero, ← e.toLinearEquiv_apply, map_zero]
  · obtain ⟨c, p, hc, hp, hnp⟩ := exists_primitive_nat_smul hn
    have hep : IsPrimitive (e p) := (e.toLinearEquiv.isPrimitive_iff).mpr hp
    have henp : e n = c • e p := by
      simp only [← e.toLinearEquiv_apply, hnp, map_nsmul]
    have hm : leastDualMultiple d₂ (e p) = leastDualMultiple d₁ p := by
      have h1 : leastDualMultiple d₁ p ≤ leastDualMultiple d₂ (e p) := by
        apply Nat.le_of_dvd (leastDualMultiple_pos d₂ (e p))
        rw [← nsmul_mem_dualSublattice_iff_dvd, ← e.map_dualSublattice_iff]
        simpa only [← e.toLinearEquiv_apply, map_nsmul] using leastDualMultiple_smul_mem d₂ (e p)
      have h2 : leastDualMultiple d₂ (e p) ≤ leastDualMultiple d₁ p := by
        apply Nat.le_of_dvd (leastDualMultiple_pos d₁ p)
        rw [← nsmul_mem_dualSublattice_iff_dvd]
        have hmem : e (leastDualMultiple d₁ p • p) ∈ d₂.dualSublattice :=
          (e.map_dualSublattice_iff _).mpr (leastDualMultiple_smul_mem d₁ p)
        simpa only [← e.toLinearEquiv_apply, map_nsmul] using hmem
      exact le_antisymm h2 h1
    rw [(d₂.ray_eq_of_isPrimitive_smul hc hep henp).1,
      (d₁.ray_eq_of_isPrimitive_smul hc hp hnp).1, hm]
    simp only [← e.toLinearEquiv_apply, map_nsmul]

/-- Isomorphisms of skew lattice data preserve `rayMultiplier`. -/
theorem Equiv.rayMultiplier_map {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
    (e : d₁.Equiv d₂) (n : N₁) : d₂.rayMultiplier (e n) = d₁.rayMultiplier n := by
  by_cases hn : n = 0
  · subst hn
    rw [← e.toLinearEquiv_apply, map_zero, d₂.rayMultiplier_zero, d₁.rayMultiplier_zero]
  · obtain ⟨a, b, _, hb, hgen, hκ⟩ := d₁.exists_pos_nsmul_rayGenerator_eq hn
    have hgen₂ : b • (d₂.rayGenerator (e n) : N₂) = a • e n := by
      rw [e.rayGenerator_map]
      simp only [← e.toLinearEquiv_apply, ← map_nsmul, hgen]
    have hen : e n ≠ 0 := by
      intro h
      apply hn
      rw [← e.toLinearEquiv_apply] at h
      exact e.toLinearEquiv.injective (h.trans (map_zero _).symm)
    have hR : ((b : ℝ) * (d₂.rayMultiplier (e n) : ℝ)) • (1 ⊗ₜ[ℤ] e n : ℝ ⊗[ℤ] N₂) =
        (a : ℝ) • (1 ⊗ₜ[ℤ] e n : ℝ ⊗[ℤ] N₂) := by
      rw [mul_smul, d₂.real_rayMultiplier_smul_tmul, ratCast_smul_tmul b, hgen₂,
        ratCast_smul_tmul a]
    have hEq := real_smul_tmul_injective hen hR
    apply Rat.cast_injective (α := ℝ)
    rw [hκ]
    push_cast
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    exact eq_div_of_mul_eq hbR (by linarith)

end Invariance

end TauCeti.SkewLatticeDatum
