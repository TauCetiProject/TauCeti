/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Unimodular
import TauCeti.NumberTheory.Modular.Generators
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Orbits of `Γ(N)` on the lattice `ℤ²` and the orbit criterion

`SL(2, ℤ)` acts on the lattice `ℤ² = Fin 2 → ℤ` by multiplication of column vectors. This file
describes the orbits of the principal congruence subgroup `Γ(N)` on `ℤ²`, following
Sommerhäuser–Zhu [SZ, §§1.2–1.3].

The first description is arithmetic: two lattice points `v` and `w` lie in the same
`Γ(N)`-orbit exactly when they have the same `gcd` `t` of their two coordinates and `v / t` and
`w / t` are congruent modulo `N` (`CongruenceSubgroup.exists_mem_Gamma_smul_eq_iff`). For
primitive vectors this says that `Γ(N)` acts transitively on the primitive vectors of a given
reduction modulo `N` (`IsCoprime.exists_mem_Gamma_smul_eq_iff`).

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
* `IsCoprime.exists_mem_Gamma_smul_eq_iff`: a primitive vector `v` is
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
* `TauCeti.ModularGroup.IsLatticeCongruence.comap_smul`: pulling a congruence relation of level
  `N` back along scaling by `t` gives another one.
* `TauCeti.ModularGroup.IsLatticeCongruence.vecMul`: a congruence relation of level `N` is
  compatible with the right action of `SL(2, ℤ)` on row vectors.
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

open Matrix ModularGroup EisensteinSeries
open scoped MatrixGroups

namespace CongruenceSubgroup

variable {N : ℕ}

/-- An element of `Γ(N)` acts trivially on `ℤ²` modulo `N`. -/
@[simp] theorem intCast_smul_apply_of_mem_Gamma {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N)
    (v : Fin 2 → ℤ) (i : Fin 2) : ((γ • v) i : ZMod N) = v i := by
  rw [SpecialLinearGroup.smul_def, smul_eq_mulVec]
  have h := (Int.castRingHom (ZMod N)).map_mulVec γ v i
  rwa [map_eq_one_of_mem_Gamma hγ, one_mulVec] at h

/-- **`Γ(N)`-orbits of primitive vectors.** For a primitive vector `v ∈ ℤ²`, some element of
`Γ(N)` maps `v` to `w` if and only if `w` is primitive and congruent to `v` modulo `N`. -/
theorem _root_.IsCoprime.exists_mem_Gamma_smul_eq_iff {v w : Fin 2 → ℤ}
    (hv : IsCoprime (v 0) (v 1)) :
    (∃ γ ∈ Gamma N, γ • v = w) ↔ IsCoprime (w 0) (w 1) ∧ ∀ i, (v i : ZMod N) = w i := by
  refine ⟨?_, fun ⟨hw, hvw⟩ ↦ ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨?_, fun i ↦ (intCast_smul_apply_of_mem_Gamma hγ v i).symm⟩
    rw [SpecialLinearGroup.smul_def, smul_eq_mulVec]
    exact hv.mulVecSL γ
  -- move `v` to `(1, 0)` by a matrix `B` with first column `v`
  obtain ⟨B, hB0, hB1⟩ := hv.exists_SL2_col 0
  have hBv : B • ![1, 0] = v := by
    rw [SpecialLinearGroup.smul_vecCons_one_zero, hB0, hB1]
    exact FinVec.etaExpand_eq v
  set w' := B⁻¹ • w with hw'
  have hw'cop : IsCoprime (w' 0) (w' 1) := by
    rw [hw', SpecialLinearGroup.smul_def, smul_eq_mulVec]
    exact hw.mulVecSL B⁻¹
  have hvw' : Int.castRingHom (ZMod N) ∘ w = Int.castRingHom (ZMod N) ∘ v :=
    funext fun j ↦ (hvw j).symm
  have hw'red : ∀ i, (w' i : ZMod N) = (![1, 0] : Fin 2 → ℤ) i := fun i ↦ by
    -- `B⁻¹ • v = (1, 0)`, and reduction modulo `N` commutes with the action of `B⁻¹`
    rw [hw', ← inv_smul_smul B ![1, 0], hBv]
    simp only [SpecialLinearGroup.smul_def, smul_eq_mulVec, ← Int.coe_castRingHom,
      RingHom.map_mulVec, hvw']
  have h0 : (w' 0 : ZMod N) = 1 := by simpa using hw'red 0
  have h1 : (w' 1 : ZMod N) = 0 := by simpa using hw'red 1
  -- an element of `Γ(N)` with first column `w'`
  obtain ⟨x, y, hxy⟩ := hw'cop
  let γ' : SL(2, ℤ) := ⟨!![w' 0, y * (w' 0 - 1); w' 1, 1 - x * (w' 0 - 1)], by
    rw [Matrix.det_fin_two_of]
    linear_combination (1 - w' 0) * hxy⟩
  have hγ' : γ' ∈ Gamma N := Gamma_mem.mpr (by simp [γ', h0, h1])
  have hγ'e : γ' • ![1, 0] = w' := by
    rw [SpecialLinearGroup.smul_vecCons_one_zero]
    exact FinVec.etaExpand_eq w'
  refine ⟨B * γ' * B⁻¹, (Gamma_normal N).conj_mem _ hγ' B, ?_⟩
  rw [← hBv, mul_smul, mul_smul, inv_smul_smul, hγ'e, hw', smul_inv_smul]

/-- The action of `g ∈ SL(2, ℤ)` on column vectors is the right action of its transpose on row
vectors. -/
private lemma smul_eq_vecMul_transpose (g : SL(2, ℤ)) (v : Fin 2 → ℤ) :
    g • v = v ᵥ* (g : Matrix _ _ ℤ)ᵀ := by
  rw [SpecialLinearGroup.smul_def, smul_eq_mulVec, vecMul_transpose]

/-- A lattice point is `gcd` of its coordinates times a vector of quotients. -/
private lemma eq_gcd_smul_div (v : Fin 2 → ℤ) :
    v = ((Int.gcd (v 0) (v 1) : ℕ) : ℤ) • fun i ↦ v i / Int.gcd (v 0) (v 1) := by
  -- Mathlib states this with `divIntMap`, the quotient `v / ↑r` by a constant function
  have h := gammaSet_eq_gcd_mul_divIntMap ((gammaSet_one_mem_iff _ v).mpr rfl)
  rw [natCast_zsmul]
  simpa only [divIntMap, Pi.div_def, Pi.natCast_apply, Int.cast_natCast] using h

/-- Dividing a nonzero lattice point by the `gcd` of its coordinates gives a primitive vector. -/
private lemma isCoprime_div_gcd (v : Fin 2 → ℤ) (hv : Int.gcd (v 0) (v 1) ≠ 0) :
    IsCoprime (v 0 / Int.gcd (v 0) (v 1)) (v 1 / Int.gcd (v 0) (v 1)) := by
  -- Mathlib states this for `v / ↑r`, the quotient by a constant function
  have : NeZero (Int.gcd (v 0) (v 1)) := ⟨hv⟩
  simpa only [Pi.div_apply, Pi.natCast_apply] using finGcdMap_div v rfl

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
  have hv₀ : IsCoprime (v₀ 0) (v₀ 1) := isCoprime_div_gcd v ht0
  refine ⟨?_, fun ⟨hgcd, hred⟩ ↦ ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hγv : γ • v = (t : ℤ) • (γ • v₀) := by rw [hv, smul_comm]
    have hgcd : Int.gcd ((γ • v) 0) ((γ • v) 1) = t := by
      have := NeZero.mk ht0
      rw [smul_eq_vecMul_transpose, ← SpecialLinearGroup.coe_transpose]
      exact vecMulSL_gcd rfl γ.transpose
    refine ⟨hgcd.symm, fun i ↦ ?_⟩
    rw [hgcd, hγv, Pi.smul_apply, smul_eq_mul,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr ht0)]
    exact (intCast_smul_apply_of_mem_Gamma hγ v₀ i).symm
  · set w₀ : Fin 2 → ℤ := fun i ↦ w i / t
    have hw : w = (t : ℤ) • w₀ := by
      have h := eq_gcd_smul_div w
      rwa [← hgcd] at h
    have hw₀ : IsCoprime (w₀ 0) (w₀ 1) := by
      simpa only [w₀, t, hgcd] using isCoprime_div_gcd w (hgcd ▸ ht0)
    obtain ⟨γ, hγ, hγv⟩ := hv₀.exists_mem_Gamma_smul_eq_iff.mpr
      ⟨hw₀, fun i ↦ by simpa only [v₀, w₀, ← hgcd] using hred i⟩
    exact ⟨γ, hγ, by rw [hv, smul_comm, hγv, ← hw]⟩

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
    simpa [Int.castRingHom_int] using TauCeti.ModularGroup.map_S_smul (![a, -b] : Fin 2 → ℤ)
  rwa [hS, mul_neg, hS] at h

/-- The core of the orbit criterion: `(1, 1)` is related to every primitive vector congruent to
`(1, 1)` modulo `N`, through two scalings `(1, 1) ~ (a, 1) ~ (a, b)`. -/
private lemma rel_one_one (hR : IsLatticeCongruence N R) {a b : ℤ} (hab : IsCoprime a b)
    (ha : (a : ZMod N) = 1) (hb : (b : ZMod N) = 1) : R ![1, 1] ![a, b] := by
  have s₁ : R ![1, 1] ![a, 1] := by
    simpa using hR.scale_left (m := 1) (l := 1) (k := a) ha (by simp)
  have s₂ : R ![a, 1] ![a, b] := by
    simpa using hR.scale (m := a) (l := 1) (k := b) hb
      (by simpa using Int.isCoprime_iff_gcd_eq_one.mp hab)
  exact hR.equivalence.trans s₁ s₂

/-- The orbit criterion for primitive vectors. -/
private lemma rel_smul_of_isCoprime (hR : IsLatticeCongruence N R) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma N) {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) : R v (γ • v) := by
  -- a matrix `g` with `g • (1, 1) = v`, from transitivity of `SL(2, ℤ) = Γ(1)` on primitive vectors
  obtain ⟨g, -, hg⟩ := (IsCoprime.exists_mem_Gamma_smul_eq_iff (N := 1) (v := ![1, 1])
    (by simpa using isCoprime_one_left)).mpr ⟨hv, fun _ ↦ Subsingleton.elim _ _⟩
  -- conjugate `γ` back to `δ ∈ Γ(N)` and apply the core to `δ • (1, 1)`
  set δ := g⁻¹ * γ * g
  have hδ : δ ∈ Gamma N := (Gamma_normal N).conj_mem' _ hγ g
  set u := δ • (![1, 1] : Fin 2 → ℤ)
  have hu : u = ![u 0, u 1] := (FinVec.etaExpand_eq u).symm
  obtain ⟨hucop, hred⟩ := (IsCoprime.exists_mem_Gamma_smul_eq_iff (N := N) (v := ![1, 1])
    (w := u) (by simpa using isCoprime_one_left)).mp ⟨δ, hδ, rfl⟩
  have h := hR.rel_one_one hucop (by simpa using (hred 0).symm) (by simpa using (hred 1).symm)
  rw [← hu] at h
  have h' := hR.smul (g := g) h
  rwa [hg, ← mul_smul, show g * δ = γ * g by simp [δ, mul_assoc], mul_smul, hg] at h'

/-- Pulling a congruence relation of level `N` back along scaling by `t` gives another one. -/
theorem comap_smul (hR : IsLatticeCongruence N R) (t : ℤ) :
    IsLatticeCongruence N fun v w ↦ R (t • v) (t • w) where
  equivalence := hR.equivalence.comap (t • ·)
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
    (isCoprime_div_gcd v ht)
  rwa [smul_comm, ← eq_gcd_smul_div] at h

/-- An equivalence relation on row vectors `ℤ²` compatible with the *right* action `v ↦ v γ` of
`SL(2, ℤ)` and satisfying the scaling condition is a congruence relation of level `N`: the
transpose turns the right action on rows into the left action on columns. -/
theorem of_vecMul (hequiv : Equivalence R)
    (hsmul : ∀ (g : SL(2, ℤ)) {v w : Fin 2 → ℤ}, R v w → R (v ᵥ* (g : Matrix _ _ ℤ))
      (w ᵥ* (g : Matrix _ _ ℤ)))
    (hscale : ∀ {m l k : ℤ}, (k : ZMod N) = 1 → Int.gcd m (k * l) = Int.gcd m l →
      R ![m, l] ![m, k * l]) :
    IsLatticeCongruence N R where
  equivalence := hequiv
  smul {g v w} h := by
    simpa only [smul_eq_vecMul_transpose, SpecialLinearGroup.coe_transpose] using
      hsmul g.transpose h
  scale := hscale

/-- A congruence relation of level `N` is compatible with the right action `v ↦ v g` of
`SL(2, ℤ)` on row vectors: the right action of `g` is the left action of its transpose. -/
theorem vecMul (hR : IsLatticeCongruence N R) (g : SL(2, ℤ)) {v w : Fin 2 → ℤ} (h : R v w) :
    R (v ᵥ* (g : Matrix _ _ ℤ)) (w ᵥ* (g : Matrix _ _ ℤ)) := by
  simpa only [smul_eq_vecMul_transpose, SpecialLinearGroup.coe_transpose, transpose_transpose] using
    hR.smul (g := g.transpose) h

/-- **The orbit criterion for row vectors.** A congruence relation of level `N` relates every row
vector `v` to `v γ` for `γ ∈ Γ(N)`. -/
theorem rel_vecMul (hR : IsLatticeCongruence N R) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N)
    (v : Fin 2 → ℤ) : R v (v ᵥ* (γ : Matrix _ _ ℤ)) := by
  simpa only [smul_eq_vecMul_transpose, SpecialLinearGroup.coe_transpose, transpose_transpose] using
    hR.rel_smul (transpose_mem_Gamma_iff.mpr hγ) v

end IsLatticeCongruence

/-- The `Γ(N)`-orbit relation on `ℤ²` is a congruence relation of level `N`. -/
theorem isLatticeCongruence_exists_mem_Gamma_smul_eq (N : ℕ) :
    IsLatticeCongruence N fun v w ↦ ∃ γ ∈ Gamma N, γ • v = w where
  equivalence := by
    simp_rw [MulAction.exists_mem_smul_eq_iff_orbit_eq]
    exact eq_equivalence.comap _
  smul {g v w} h := by
    have := Gamma_normal N
    rw [MulAction.exists_mem_smul_eq_iff_orbit_eq] at h ⊢
    rw [← MulAction.smul_orbit_eq_orbit_smul, ← MulAction.smul_orbit_eq_orbit_smul, h]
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
