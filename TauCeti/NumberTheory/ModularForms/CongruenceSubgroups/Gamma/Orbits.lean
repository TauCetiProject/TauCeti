/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.Data.Int.Progression

/-!
# Orbits of `Γ(N)` on the lattice `ℤ²` and the orbit criterion

`SL(2, ℤ)` acts on the lattice `ℤ² = Fin 2 → ℤ` by multiplication of column vectors. This file
describes the orbits of the principal congruence subgroup `Γ(N)` on `ℤ²`, following
Sommerhäuser–Zhu [SZ, §§1.2–1.3].

The first description is arithmetic: two lattice points `v` and `w` lie in the same
`Γ(N)`-orbit exactly when they have the same `gcd` `t` of their two coordinates and `v / t` and
`w / t` are congruent modulo `N` (`CongruenceSubgroup.exists_mem_Gamma_smul_eq_iff`). For
primitive vectors this says that `Γ(N)` acts transitively on the primitive vectors of a given
reduction modulo `N` (`CongruenceSubgroup.exists_mem_Gamma_smul_eq_iff_of_isCoprime`).

The second description is the *orbit criterion*. Following [SZ, §1.3], call an equivalence
relation `R` on `ℤ²` a congruence relation of level `N`
(`TauCeti.ModularGroup.IsLatticeCongruence N R`) if `R v w` implies `R (g • v) (g • w)` for
every `g ∈ SL(2, ℤ)`, and `(m, l)` is related to `(m, k l)` whenever `k ≡ 1 (mod N)` and
`gcd(m, k l) = gcd(m, l)`. Then any two points of one `Γ(N)`-orbit are related by `R`
(`TauCeti.ModularGroup.IsLatticeCongruence.rel_smul`). Since the `Γ(N)`-orbit relation is itself
such a relation, it is the least one
(`TauCeti.ModularGroup.exists_mem_Gamma_smul_eq_iff_forall_isLatticeCongruence`).

This is how congruence properties are proved for modular representations built from
generalized Frobenius–Schur indicators, which are indexed by lattice points: indicator equality
is a relation of this kind, and the criterion shows that `Γ(N)` acts trivially on indicators
([NS10, §6], [SZ, §8]). Those indicators carry the *right* action of `SL(2, ℤ)` on row vectors
`(m, l) ↦ (m, l) γ`; `TauCeti.ModularGroup.IsLatticeCongruence.of_vecMul` and
`TauCeti.ModularGroup.IsLatticeCongruence.rel_vecMul` transport the criterion to that convention,
through the transpose, which maps `Γ(N)` onto itself
(`CongruenceSubgroup.transpose_mem_Gamma_iff`) but reverses products.

[SZ] imposes in addition that `R v (T ^ N • v)` for every `v`. The scaling condition already
implies this, because `T ^ N ∈ Γ(N)`, so it is not part of `IsLatticeCongruence`.

## Main definitions

* `TauCeti.ModularGroup.IsLatticeCongruence N R`: `R` is an `SL(2, ℤ)`-congruence relation on
  `ℤ²` relating `(m, l)` and `(m, k l)` for `k ≡ 1 (mod N)` with `gcd(m, k l) = gcd(m, l)`.

## Main results

* `CongruenceSubgroup.intCast_smul_apply_of_mem_Gamma`: `Γ(N)` acts trivially on `ℤ²` modulo `N`.
* `CongruenceSubgroup.exists_mem_Gamma_smul_eq_iff_of_isCoprime`: a primitive vector `v` is
  carried to `w` by `Γ(N)` iff `w` is primitive and congruent to `v` modulo `N`.
* `CongruenceSubgroup.exists_mem_Gamma_smul_eq_iff`: two lattice points are in the same
  `Γ(N)`-orbit iff they have the same `gcd` `t` and are congruent modulo `N` after division by
  `t` [SZ, Proposition 1.2]. The zero vector is included.
* `TauCeti.ModularGroup.IsLatticeCongruence.rel_smul`: the orbit criterion: a congruence
  relation of level `N` relates `v` and `γ • v` for every `γ ∈ Γ(N)`.
* `TauCeti.ModularGroup.isLatticeCongruence_exists_mem_Gamma_smul_eq`: the `Γ(N)`-orbit
  relation is a congruence relation of level `N`.
* `TauCeti.ModularGroup.exists_mem_Gamma_smul_eq_iff_forall_isLatticeCongruence`: the
  `Γ(N)`-orbit relation is the least congruence relation of level `N` [SZ, Theorem 1.3].
* `CongruenceSubgroup.transpose_mem_Gamma_iff`: `Γ(N)` is stable under transposition.
* `TauCeti.ModularGroup.IsLatticeCongruence.rel_vecMul`: the orbit criterion for the right action
  on row vectors.

## References

* [SZ] Y. Sommerhäuser and Y. Zhu, *Hopf algebras and congruence subgroups*, Memoirs of the AMS
  219 (2012), no. 1028; arXiv:0710.0705v2, §1.2 (Proposition and Corollary) and §1.3 (Lemma,
  Proposition and Theorem).
* [NS10] S.-H. Ng and P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur
  indicators*, Comm. Math. Phys. 300 (2010), 1–46, §6.
-/

public section

open Matrix ModularGroup
open scoped MatrixGroups

namespace CongruenceSubgroup

variable {N : ℕ}

/-- The coordinates of `g • v` for `g ∈ SL(2, ℤ)` acting on column vectors. -/
private lemma smul_apply (g : SL(2, ℤ)) (v : Fin 2 → ℤ) (i : Fin 2) :
    (g • v) i = g i 0 * v 0 + g i 1 * v 1 := by
  simp [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Acting by a matrix of `SL(2, ℤ)` is compatible with reduction modulo `N`. -/
private lemma intCast_smul_apply_eq {v w : Fin 2 → ℤ} (h : ∀ i, (v i : ZMod N) = w i)
    (g : SL(2, ℤ)) (i : Fin 2) : ((g • v) i : ZMod N) = (g • w) i := by
  simp only [smul_apply, Int.cast_add, Int.cast_mul, h]

/-- An element of `Γ(N)` acts trivially on `ℤ²` modulo `N`. -/
theorem intCast_smul_apply_of_mem_Gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N)
    (v : Fin 2 → ℤ) (i : Fin 2) : ((γ • v) i : ZMod N) = v i := by
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hγ
  fin_cases i <;> simp [smul_apply, h00, h01, h10, h11]

/-- **`Γ(N)`-orbits of primitive vectors.** For a primitive vector `v ∈ ℤ²`, some element of
`Γ(N)` maps `v` to `w` if and only if `w` is primitive and congruent to `v` modulo `N`. -/
theorem exists_mem_Gamma_smul_eq_iff_of_isCoprime {v w : Fin 2 → ℤ}
    (hv : IsCoprime (v 0) (v 1)) :
    (∃ γ ∈ Gamma N, γ • v = w) ↔ IsCoprime (w 0) (w 1) ∧ ∀ i, (v i : ZMod N) = w i := by
  refine ⟨?_, fun ⟨hw, hvw⟩ ↦ ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨hv.mulVecSL γ, fun i ↦ (intCast_smul_apply_of_mem_Gamma hγ v i).symm⟩
  -- move `v` to `(1, 0)` by a matrix `B` with first column `v`
  obtain ⟨B, hB0, hB1⟩ := hv.exists_SL2_col 0
  have hBv : B • ![1, 0] = v := by
    ext i
    fin_cases i <;> simp [smul_apply, hB0, hB1]
  set w' := B⁻¹ • w with hw'
  have hw'cop : IsCoprime (w' 0) (w' 1) := hw.mulVecSL B⁻¹
  have hw'red : ∀ i, (w' i : ZMod N) = (![1, 0] : Fin 2 → ℤ) i := fun i ↦ by
    rw [hw', ← intCast_smul_apply_eq hvw, ← hBv, inv_smul_smul]
  have h0 : (w' 0 : ZMod N) = 1 := by simpa using hw'red 0
  have h1 : (w' 1 : ZMod N) = 0 := by simpa using hw'red 1
  -- an element of `Γ(N)` with first column `w'`
  obtain ⟨x, y, hxy⟩ := hw'cop
  let γ' : SL(2, ℤ) := ⟨!![w' 0, y * (w' 0 - 1); w' 1, 1 - x * (w' 0 - 1)], by
    rw [Matrix.det_fin_two_of]
    linear_combination (1 - w' 0) * hxy⟩
  have hγ' : γ' ∈ Gamma N := Gamma_mem.mpr (by simp [γ', h0, h1])
  have hγ'e : γ' • ![1, 0] = w' := by
    ext i
    fin_cases i <;> rw [smul_apply] <;> simp [γ']
  refine ⟨B * γ' * B⁻¹, (Gamma_normal N).conj_mem _ hγ' B, ?_⟩
  rw [← hBv, mul_smul, mul_smul, inv_smul_smul, hγ'e, hw', smul_inv_smul]

/-- A lattice point is `gcd` of its coordinates times a vector of quotients. -/
private lemma eq_gcd_smul_div (v : Fin 2 → ℤ) :
    v = ((Int.gcd (v 0) (v 1) : ℕ) : ℤ) • fun i ↦ v i / Int.gcd (v 0) (v 1) := by
  ext i
  fin_cases i
  · simp [Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
  · simp [Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]

/-- The quotients of a lattice point by the `gcd` of its coordinates are coprime, unless the
point is zero. -/
private lemma isCoprime_div_gcd {v : Fin 2 → ℤ} (hv : Int.gcd (v 0) (v 1) ≠ 0) :
    IsCoprime (v 0 / Int.gcd (v 0) (v 1)) (v 1 / Int.gcd (v 0) (v 1)) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero hv))

/-- A lattice point whose coordinates have `gcd` zero is zero. -/
private lemma eq_zero_of_gcd_eq_zero {v : Fin 2 → ℤ} (hv : Int.gcd (v 0) (v 1) = 0) : v = 0 := by
  rw [eq_gcd_smul_div v, hv, Nat.cast_zero, zero_smul]

/-- **`Γ(N)`-orbits on `ℤ²`** [SZ, Proposition 1.2]. Two lattice points `v` and `w` lie in the
same `Γ(N)`-orbit if and only if their coordinates have the same `gcd` `t`, and `v / t` and
`w / t` are congruent modulo `N`. For the zero vector (`t = 0`) both sides say `w = 0`. -/
theorem exists_mem_Gamma_smul_eq_iff {v w : Fin 2 → ℤ} :
    (∃ γ ∈ Gamma N, γ • v = w) ↔ Int.gcd (v 0) (v 1) = Int.gcd (w 0) (w 1) ∧
      ∀ i, ((v i / Int.gcd (v 0) (v 1) : ℤ) : ZMod N) = ((w i / Int.gcd (w 0) (w 1) : ℤ) :) := by
  set t := Int.gcd (v 0) (v 1)
  set v₀ : Fin 2 → ℤ := fun i ↦ v i / t
  have hv : v = (t : ℤ) • v₀ := eq_gcd_smul_div v
  rcases eq_or_ne t 0 with ht0 | ht0
  · have hv0 : v = 0 := eq_zero_of_gcd_eq_zero ht0
    refine ⟨?_, fun ⟨hgcd, _⟩ ↦ ⟨1, one_mem _, ?_⟩⟩
    · rintro ⟨γ, -, rfl⟩
      simp [hv0, ht0]
    · rw [hv0, eq_zero_of_gcd_eq_zero (hgcd.symm.trans ht0), smul_zero]
  have hv₀ : IsCoprime (v₀ 0) (v₀ 1) := isCoprime_div_gcd ht0
  refine ⟨?_, fun ⟨hgcd, hred⟩ ↦ ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hγv : γ • v = (t : ℤ) • (γ • v₀) := by rw [hv, smul_comm]
    have hγv₀ : IsCoprime ((γ • v₀) 0) ((γ • v₀) 1) := hv₀.mulVecSL γ
    have hgcd : Int.gcd ((γ • v) 0) ((γ • v) 1) = t := by
      rw [hγv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
        Int.isCoprime_iff_gcd_eq_one.mp hγv₀, mul_one, Int.natAbs_natCast]
    refine ⟨hgcd.symm, fun i ↦ ?_⟩
    rw [hgcd, hγv, Pi.smul_apply, smul_eq_mul,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr ht0)]
    exact (intCast_smul_apply_of_mem_Gamma hγ v₀ i).symm
  · set w₀ : Fin 2 → ℤ := fun i ↦ w i / t
    have hw : w = (t : ℤ) • w₀ := by
      have h := eq_gcd_smul_div w
      rwa [← hgcd] at h
    have hw₀ : IsCoprime (w₀ 0) (w₀ 1) := by
      simp only [w₀, hgcd]
      exact isCoprime_div_gcd (hgcd ▸ ht0)
    obtain ⟨γ, hγ, hγv⟩ := (exists_mem_Gamma_smul_eq_iff_of_isCoprime hv₀).mpr
      ⟨hw₀, fun i ↦ by simpa only [v₀, w₀, ← hgcd] using hred i⟩
    exact ⟨γ, hγ, by rw [hv, smul_comm, hγv, ← hw]⟩

/-- `Γ(N)` is stable under transposition. -/
theorem transpose_mem_Gamma_iff {γ : SL(2, ℤ)} : γ.transpose ∈ Gamma N ↔ γ ∈ Gamma N := by
  rw [Gamma_mem, Gamma_mem, SpecialLinearGroup.coe_transpose]
  simp only [Matrix.transpose_apply]
  tauto

end CongruenceSubgroup

namespace TauCeti.ModularGroup

open CongruenceSubgroup

/-- A **congruence relation of level `N` on the lattice `ℤ²`**, after Sommerhäuser–Zhu
[SZ, §1.3]: an equivalence relation `R` on `ℤ² = Fin 2 → ℤ`, with `SL(2, ℤ)` acting on column
vectors, such that

* `R v w` implies `R (g • v) (g • w)` for every `g ∈ SL(2, ℤ)`, and
* `(m, l)` is related to `(m, k l)` whenever `k ≡ 1 (mod N)` and `gcd(m, k l) = gcd(m, l)`.

By the orbit criterion `TauCeti.ModularGroup.IsLatticeCongruence.rel_smul`, such a relation
relates any two points of one `Γ(N)`-orbit. [SZ] also asks that `R v (T ^ N • v)`; this follows
from the two conditions above, since `T ^ N ∈ Γ(N)`. -/
structure IsLatticeCongruence (N : ℕ) (R : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop) : Prop where
  /-- The relation is an equivalence relation. -/
  equivalence : Equivalence R
  /-- The relation is compatible with the action of `SL(2, ℤ)` on column vectors. -/
  smul {g : SL(2, ℤ)} {v w : Fin 2 → ℤ} : R v w → R (g • v) (g • w)
  /-- Scaling the second coordinate by `k ≡ 1 (mod N)` without changing the `gcd` of the
  coordinates stays in the same class. -/
  scale {m l k : ℤ} : (k : ZMod N) = 1 → Int.gcd m (k * l) = Int.gcd m l →
    R ![m, l] ![m, k * l]

namespace IsLatticeCongruence

variable {N : ℕ} {R : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop}

/-- The scaling condition of a congruence relation of level `N` holds in the first coordinate
too: `(m, l)` is related to `(k m, l)` whenever `k ≡ 1 (mod N)` and `gcd(k m, l) = gcd(m, l)`. -/
theorem scale_left (hR : IsLatticeCongruence N R) {m l k : ℤ} (hk : (k : ZMod N) = 1)
    (hgcd : Int.gcd (k * m) l = Int.gcd m l) : R ![m, l] ![k * m, l] := by
  have h := hR.smul (g := S) (hR.scale (m := l) (l := -m) hk (by
    rw [mul_neg, Int.gcd_neg, Int.gcd_neg, Int.gcd_comm, hgcd, Int.gcd_comm]))
  have hS : ∀ a b : ℤ, S • ![a, -b] = ![b, a] := fun a b ↦ by
    ext i
    fin_cases i <;> simp [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_S]
  rwa [hS, mul_neg, hS] at h

/-- The core of the orbit criterion: `(1, 1)` is related to every primitive vector congruent to
`(1, 1)` modulo `N`, through four scalings. -/
private lemma rel_one_one (hR : IsLatticeCongruence N R) {a b : ℤ} (hab : IsCoprime a b)
    (ha : (a : ZMod N) = 1) (hb : (b : ZMod N) = 1) : R ![1, 1] ![a, b] := by
  have trans : ∀ {x y z}, R x y → R y z → R x z := hR.equivalence.trans
  have symm : ∀ {x y}, R x y → R y x := hR.equivalence.symm
  rcases eq_or_ne b 0 with rfl | hb0
  · -- `(1, 1) ~ (1, 0) ~ (a, 0)`, where `a = ±1`
    have hua := Int.isUnit_iff_natAbs_eq.mp (isCoprime_zero_right.mp hab)
    refine trans (by simpa using hR.scale (m := 1) (l := 1) (k := 0) hb (by simp)) ?_
    simpa using hR.scale_left (m := 1) (l := 0) (k := a) ha (by simp [hua])
  rcases eq_or_ne a 0 with rfl | ha0
  · -- `(1, 1) ~ (0, 1) ~ (0, b)`, where `b = ±1`
    have hub := Int.isUnit_iff_natAbs_eq.mp (isCoprime_zero_left.mp hab)
    refine trans (by simpa using hR.scale_left (m := 1) (l := 1) (k := 0) ha (by simp)) ?_
    simpa using hR.scale (m := 0) (l := 1) (k := b) hb (by simp [hub])
  -- a nonzero `n ≡ 1 (mod N)` coprime to `b`
  obtain ⟨k, hk⟩ := (isCoprime_one_left : IsCoprime (1 : ℤ) N).exists_isCoprime_add_mul
    (m := 2 * b) (mul_ne_zero two_ne_zero hb0)
  set n := 1 + k * N
  have hn : (n : ZMod N) = 1 := by simp [n]
  have hn0 : n ≠ 0 := by
    rintro h
    rw [h, isCoprime_zero_left, Int.isUnit_iff] at hk
    omega
  have hnb : IsCoprime n b := hk.of_mul_right_right
  -- `M = n a ≡ 1 (mod N)` is nonzero and coprime to `b`
  set M := n * a
  have hM : (M : ZMod N) = 1 := by simp [M, hn, ha]
  have hMb : IsCoprime M b := hnb.mul_left hab
  -- a second `n₂ ≡ 1 (mod N)`, coprime to `M`
  obtain ⟨k₂, hk₂⟩ := (isCoprime_one_left : IsCoprime (1 : ℤ) N).exists_isCoprime_add_mul
    (m := M) (mul_ne_zero hn0 ha0)
  set n₂ := 1 + k₂ * N
  have hn₂ : (n₂ : ZMod N) = 1 := by simp [n₂]
  have hMn₂b : IsCoprime M (n₂ * b) := hk₂.symm.mul_right hMb
  -- `(1, 1) ~ (M, 1) ~ (M, n₂ b) ~ (M, b) ~ (a, b)`
  have s₁ : R ![1, 1] ![M, 1] := by
    simpa using hR.scale_left (m := 1) (l := 1) (k := M) hM (by simp)
  have s₂ : R ![M, 1] ![M, n₂ * b] := by
    simpa using hR.scale (m := M) (l := 1) (k := n₂ * b) (by simp [hn₂, hb])
      (by simpa using Int.isCoprime_iff_gcd_eq_one.mp hMn₂b)
  have s₃ : R ![M, b] ![M, n₂ * b] := hR.scale hn₂ (by
    rw [Int.isCoprime_iff_gcd_eq_one.mp hMn₂b, Int.isCoprime_iff_gcd_eq_one.mp hMb])
  have s₄ : R ![a, b] ![M, b] := hR.scale_left hn (by
    rw [Int.isCoprime_iff_gcd_eq_one.mp hMb, Int.isCoprime_iff_gcd_eq_one.mp hab])
  exact trans s₁ (trans s₂ (trans (symm s₃) (symm s₄)))

/-- The orbit criterion for primitive vectors. -/
private lemma rel_smul_of_isCoprime (hR : IsLatticeCongruence N R) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma N) {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) : R v (γ • v) := by
  -- a matrix `g` with `g • (1, 1) = v`
  obtain ⟨x, y, hxy⟩ := hv
  let g : SL(2, ℤ) := ⟨!![v 0 + y, -y; v 1 - x, x], by
    rw [Matrix.det_fin_two_of]
    linear_combination hxy⟩
  have hg : g • ![1, 1] = v := by
    ext i
    fin_cases i <;> rw [CongruenceSubgroup.smul_apply] <;> simp [g]
  -- conjugate `γ` back to `δ ∈ Γ(N)` and apply the core to `δ • (1, 1)`
  set δ := g⁻¹ * γ * g
  have hδ : δ ∈ Gamma N := by simpa [δ] using (Gamma_normal N).conj_mem _ hγ g⁻¹
  set u := δ • (![1, 1] : Fin 2 → ℤ)
  have hu : u = ![u 0, u 1] := by
    ext i
    fin_cases i <;> rfl
  have hred : ∀ i, (u i : ZMod N) = 1 := fun i ↦ by
    rw [intCast_smul_apply_of_mem_Gamma hδ]
    fin_cases i <;> simp
  have hucop : IsCoprime (u 0) (u 1) :=
    IsCoprime.mulVecSL (v := ![1, 1]) (by simpa using isCoprime_one_left) δ
  have h := hR.rel_one_one hucop (hred 0) (hred 1)
  rw [← hu] at h
  have h' := hR.smul (g := g) h
  rwa [hg, ← mul_smul, show g * δ = γ * g by simp [δ, mul_assoc], mul_smul, hg] at h'

/-- Pulling a congruence relation of level `N` back along scaling by `t` gives another one. -/
private lemma comap_smul (hR : IsLatticeCongruence N R) (t : ℤ) :
    IsLatticeCongruence N fun v w ↦ R (t • v) (t • w) where
  equivalence :=
    ⟨fun _ ↦ hR.equivalence.refl _, hR.equivalence.symm, hR.equivalence.trans⟩
  smul {g v w} h := by
    rw [smul_comm t g v, smul_comm t g w]
    exact hR.smul h
  scale {m l k} hk hgcd := by
    have h := hR.scale (m := t * m) (l := t * l) hk (by
      rw [mul_left_comm, Int.gcd_mul_left, Int.gcd_mul_left, hgcd])
    simpa [mul_left_comm] using h

/-- **The orbit criterion** [SZ, Theorem 1.3]. A congruence relation of level `N` on `ℤ²` relates
every lattice point `v` to `γ • v` for `γ ∈ Γ(N)`: each `Γ(N)`-orbit lies in one class. -/
theorem rel_smul (hR : IsLatticeCongruence N R) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N)
    (v : Fin 2 → ℤ) : R v (γ • v) := by
  set t := Int.gcd (v 0) (v 1)
  rcases eq_or_ne t 0 with ht | ht
  · rw [eq_zero_of_gcd_eq_zero ht, smul_zero]
    exact hR.equivalence.refl _
  -- reduce to the primitive vector `v / t`, for the relation pulled back along scaling by `t`
  have h := (hR.comap_smul t).rel_smul_of_isCoprime hγ (v := fun i ↦ v i / t)
    (isCoprime_div_gcd ht)
  rwa [smul_comm, ← eq_gcd_smul_div] at h

/-- A relation on row vectors `ℤ²` compatible with the *right* action `v ↦ v γ` of `SL(2, ℤ)` and
satisfying the scaling condition is a congruence relation of level `N`: the transpose turns the
right action on rows into the left action on columns. -/
theorem of_vecMul (hequiv : Equivalence R)
    (hsmul : ∀ (g : SL(2, ℤ)) {v w : Fin 2 → ℤ}, R v w → R (v ᵥ* (g : Matrix _ _ ℤ))
      (w ᵥ* (g : Matrix _ _ ℤ)))
    (hscale : ∀ {m l k : ℤ}, (k : ZMod N) = 1 → Int.gcd m (k * l) = Int.gcd m l →
      R ![m, l] ![m, k * l]) :
    IsLatticeCongruence N R where
  equivalence := hequiv
  smul {g v w} h := by
    simpa [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, ← Matrix.vecMul_transpose,
      SpecialLinearGroup.coe_transpose] using hsmul g.transpose h
  scale := hscale

/-- **The orbit criterion for row vectors.** A congruence relation of level `N` relates every row
vector `v` to `v γ` for `γ ∈ Γ(N)`. -/
theorem rel_vecMul (hR : IsLatticeCongruence N R) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N)
    (v : Fin 2 → ℤ) : R v (v ᵥ* (γ : Matrix _ _ ℤ)) := by
  simpa [SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, ← Matrix.vecMul_transpose,
    SpecialLinearGroup.coe_transpose] using
    hR.rel_smul (transpose_mem_Gamma_iff.mpr hγ) v

end IsLatticeCongruence

/-- The `Γ(N)`-orbit relation on `ℤ²` is a congruence relation of level `N`. -/
theorem isLatticeCongruence_exists_mem_Gamma_smul_eq (N : ℕ) :
    IsLatticeCongruence N fun v w ↦ ∃ γ ∈ Gamma N, γ • v = w where
  equivalence :=
    ⟨fun _ ↦ ⟨1, one_mem _, one_smul _ _⟩,
      fun ⟨γ, hγ, h⟩ ↦ ⟨γ⁻¹, inv_mem hγ, by rw [← h, inv_smul_smul]⟩,
      fun ⟨γ₁, hγ₁, h₁⟩ ⟨γ₂, hγ₂, h₂⟩ ↦ ⟨γ₂ * γ₁, mul_mem hγ₂ hγ₁, by rw [mul_smul, h₁, h₂]⟩⟩
  smul {g v w} := fun ⟨γ, hγ, h⟩ ↦
    ⟨g * γ * g⁻¹, (Gamma_normal N).conj_mem _ hγ g, by rw [mul_smul, mul_smul, inv_smul_smul, h]⟩
  scale {m l k} hk hgcd := by
    refine exists_mem_Gamma_smul_eq_iff.mpr ⟨by simpa using hgcd.symm, fun i ↦ ?_⟩
    fin_cases i
    · simp [hgcd]
    · have hdvd : (Int.gcd m l : ℤ) ∣ l := Int.gcd_dvd_right _ _
      simp [hgcd, Int.mul_ediv_assoc k hdvd, hk]

/-- **The `Γ(N)`-orbit relation is the least congruence relation of level `N`**
[SZ, Theorem 1.3]: two lattice points lie in the same `Γ(N)`-orbit if and only if every
congruence relation of level `N` on `ℤ²` relates them. -/
theorem exists_mem_Gamma_smul_eq_iff_forall_isLatticeCongruence {N : ℕ} {v w : Fin 2 → ℤ} :
    (∃ γ ∈ Gamma N, γ • v = w) ↔
      ∀ R : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop, IsLatticeCongruence N R → R v w := by
  refine ⟨fun ⟨γ, hγ, h⟩ R hR ↦ h ▸ hR.rel_smul hγ v, fun h ↦ ?_⟩
  exact h (fun v w ↦ ∃ γ ∈ Gamma N, γ • v = w)
    (isLatticeCongruence_exists_mem_Gamma_smul_eq N)

end TauCeti.ModularGroup
