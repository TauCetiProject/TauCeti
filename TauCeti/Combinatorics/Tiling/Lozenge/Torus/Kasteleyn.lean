/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import TauCeti.Data.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Twisted Kasteleyn matrices and the torus partition function

For `n₁, n₂ ≥ 1` the torus tilings are the plane tilings invariant under `L = n₁ℤ × n₂ℤ`
(`TauCeti.IsTorusTiling`). A torus lozenge is an `L`-orbit of plane edges; the three torus lozenges
at the white face `W(v)` are the orbits of `(v, 3)`, `(v, 1)` and `(v + e₁, 2)`, joining `W(v)` to
`B(v)`, `B(v − e₂)` and `B(v + e₁)` modulo `L`.

For an edge weight `w` and `a, b ∈ {0, 1}`, the twisted Kasteleyn matrix `K_{ab}` has rows the
white faces and columns the black faces of the fundamental domain `[0, n₁) × [0, n₂)`, both indexed
by `Fin n₁ × Fin n₂`. Its entry at `(W(u), B(u'))` is the sum of the signed weights of the torus
lozenges joining `W(u)` to `B(u')`: the weight `w(u, 3)` of the type-3 lozenge at the column `u`,
the weight `w(u, 1)` of the type-1 lozenge at the column `u − e₂`, multiplied by `(−1)^b` when it
crosses the horizontal seam (`u` in the first row), and the weight `w(u + e₁, 2)` of the type-2
lozenge at the column `u + e₁`, multiplied by `(−1)^a` when it crosses the vertical seam (`u` in
the last column). For `n₁ = 1` or `n₂ = 1` different lozenges share an entry, and on the `1 × 1`
torus all three do.

The definitions accept any `w : TriEdge → ℝ`, but `w` is meant to be `L`-periodic, so that it is a
weight on torus lozenges: only then is the entry `w(u + e₁, 2)` for `u` in the last column the
weight `w(u + e₁ − (n₁, 0), 2)` that the partition function gives the same lozenge at its
representative in the fundamental domain.

The torus partition function is the sum, over the torus tilings, of the product of `w` over their
edges `(v, k)` with `v` in the fundamental domain. A torus tiling is determined by those edges
(`TauCeti.IsTorusTiling.eq_of_inter_eq`), so there are finitely many torus tilings, the sum is
finite, and at `w ≡ 1` it counts the torus tilings.

The twisted translations of the torus are the signed shifts `S₁`, `S₂` of `Fin n₁ × Fin n₂`
by `e₁` and `e₂`, picking up the sign `(−1)^a`, respectively `(−1)^b`, when they wrap around the
seam: `(S₁ f)(u) = ±f(u + e₁)` and `(S₂ f)(u) = ±f(u + e₂)`. They commute, `S₂` is orthogonal,
and for type weights `(w₁, w₂, w₃)` the matrix `K_{ab}` is `w₃ + w₁ S₂ᵀ + w₂ S₁`; hence `K_{ab}`
commutes with both twisted translations.

## Main definitions

* `TauCeti.torusPoint u`: the point of the fundamental domain with coordinates
  `u : Fin n₁ × Fin n₂`.
* `TauCeti.torusIndex n₁ n₂ p`: the class of `p ∈ ℤ²` modulo `L` in `Fin n₁ × Fin n₂`, an
  additive homomorphism with kernel `L` (`TauCeti.torusIndex_eq_zero_iff`).
* `TauCeti.twistedKasteleyn n₁ n₂ w a b`: the twisted Kasteleyn matrix `K_{ab}`.
* `TauCeti.torusPartitionFunction n₁ n₂ w`: the torus partition function.
* `TauCeti.twistSign n c i`: the sign `(−1)^c` at the last index of `Fin n`, and `1` elsewhere.
* `TauCeti.twistedShiftFst n₁ n₂ a`, `TauCeti.twistedShiftSnd n₁ n₂ b`: the twisted translations
  `S₁`, `S₂`.

## Main statements

* `TauCeti.torusPartitionFunction_eq_sum`: the torus partition function is a finite sum of
  finite products of values of `w` on edges with initial vertex in the fundamental domain.
* `TauCeti.torusPartitionFunction_one`: at `w ≡ 1` it is the number of torus tilings.
* `TauCeti.torusPartitionFunction_pos`: for a positive weight it is positive.
* `TauCeti.twistedKasteleyn_typeWeight`: for type weights, `K_{ab} = w₃ + w₁ S₂ᵀ + w₂ S₁`.
* `TauCeti.commute_twistedShiftFst_twistedShiftSnd`, `TauCeti.twistedShiftFst_mul_transpose`,
  `TauCeti.twistedShiftSnd_mul_transpose`: the twisted translations commute and are orthogonal.
* `TauCeti.commute_twistedKasteleyn_twistedShiftFst`,
  `TauCeti.commute_twistedKasteleyn_twistedShiftSnd`: for type weights `K_{ab}` commutes with the
  twisted translations.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 3.9.
* R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997), Section 4.1.
-/

public section

namespace TauCeti

variable {n₁ n₂ : ℕ}

/-- The point of the fundamental domain `[0, n₁) × [0, n₂)` with coordinates `u`. -/
def torusPoint (u : Fin n₁ × Fin n₂) : ℤ × ℤ :=
  (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ))

theorem torusPoint_def (u : Fin n₁ × Fin n₂) :
    torusPoint u = (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) :=
  (rfl)

theorem torusPoint_mem_torusDomain (u : Fin n₁ × Fin n₂) :
    torusPoint u ∈ torusDomain n₁ n₂ := by
  simp [torusPoint_def]

/-! ### Reduction modulo `L` -/

section torusIndex

open Fin.CommRing

variable [NeZero n₁] [NeZero n₂]

variable (n₁ n₂) in
/-- The reduction of `p ∈ ℤ²` modulo `L = n₁ℤ × n₂ℤ` onto the fundamental domain
`Fin n₁ × Fin n₂`, as an additive homomorphism. -/
def torusIndex : ℤ × ℤ →+ Fin n₁ × Fin n₂ :=
  (Int.castAddHom (Fin n₁)).prodMap (Int.castAddHom (Fin n₂))

theorem torusIndex_def (p : ℤ × ℤ) : torusIndex n₁ n₂ p = ((p.1 : Fin n₁), (p.2 : Fin n₂)) :=
  (rfl)

@[simp] theorem torusIndex_torusPoint (u : Fin n₁ × Fin n₂) :
    torusIndex n₁ n₂ (torusPoint u) = u := by
  simp [torusIndex_def, torusPoint_def]

/-- The kernel of `torusIndex` is `L`. -/
theorem torusIndex_eq_zero_iff {p : ℤ × ℤ} :
    torusIndex n₁ n₂ p = 0 ↔ ∃ m₁ m₂ : ℤ, p = (m₁ * n₁, m₂ * n₂) := by
  rw [torusIndex_def, Prod.mk_eq_zero, CharP.intCast_eq_zero_iff (Fin n₁) n₁,
    CharP.intCast_eq_zero_iff (Fin n₂) n₂]
  constructor
  · rintro ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩⟩
    exact ⟨m₁, m₂, Prod.ext (h₁.trans (mul_comm _ _)) (h₂.trans (mul_comm _ _))⟩
  · rintro ⟨m₁, m₂, rfl⟩
    exact ⟨Dvd.intro_left m₁ rfl, Dvd.intro_left m₂ rfl⟩

@[simp] theorem torusIndex_mul_mul (m₁ m₂ : ℤ) :
    torusIndex n₁ n₂ ((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) = 0 :=
  torusIndex_eq_zero_iff.2 ⟨m₁, m₂, rfl⟩

/-- `p` and `q` have the same class exactly when they differ by an element of `L`. -/
theorem torusIndex_eq_torusIndex_iff {p q : ℤ × ℤ} :
    torusIndex n₁ n₂ p = torusIndex n₁ n₂ q ↔ ∃ m₁ m₂ : ℤ, p = (m₁ * n₁, m₂ * n₂) + q := by
  simp_rw [← sub_eq_zero (a := torusIndex n₁ n₂ p), ← map_sub, torusIndex_eq_zero_iff,
    sub_eq_iff_eq_add]

/-- A point of the fundamental domain is the representative of its class. -/
theorem torusPoint_torusIndex_of_mem {p : ℤ × ℤ} (hp : p ∈ torusDomain n₁ n₂) :
    torusPoint (torusIndex n₁ n₂ p) = p := by
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := mem_torusDomain.1 hp
  simp [torusPoint_def, torusIndex_def, Int.emod_eq_of_lt, *]

/-- Edges of a torus tiling at points with the same class are in it together. -/
theorem IsTorusTiling.mem_iff_of_torusIndex_eq {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M)
    {p q : ℤ × ℤ} (hpq : torusIndex n₁ n₂ p = torusIndex n₁ n₂ q) (k : Fin 3) :
    (⟨p, k⟩ : TriEdge) ∈ M ↔ (⟨q, k⟩ : TriEdge) ∈ M := by
  obtain ⟨m₁, m₂, rfl⟩ := torusIndex_eq_torusIndex_iff.1 hpq
  rw [← TriEdge.vadd_mk, h.vadd_mem_iff]

end torusIndex

/-- The twisted Kasteleyn matrix `K_{ab}` of the `n₁ × n₂` torus for the edge weight `w`: rows the
white faces, columns the black faces of the fundamental domain, both indexed by
`Fin n₁ × Fin n₂`. The row of `W(u)` receives the weight `w(u, 3)` at the column `u`, the weight
`w(u, 1)` at the column `u − e₂`, multiplied by `(−1)^b` for `u` in the first row, and the weight
`w(u + e₁, 2)` at the column `u + e₁`, multiplied by `(−1)^a` for `u` in the last column;
contributions at the same column are added. The weight `w` is meant to be `L`-periodic: for `u` in
the last column, `w(u + e₁, 2)` is then the weight of the torus lozenge `(u + e₁ − (n₁, 0), 2)`
that `torusPartitionFunction` uses; for other `w` the entry is `w` at the plane edge
`(u + e₁, 2)`. -/
def twistedKasteleyn (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (w : TriEdge → ℝ) (a b : Fin 2) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.of fun u u' =>
    (if u' = u then w ⟨torusPoint u, 2⟩ else 0) +
    (if u' = (u.1, u.2 - 1) then
      (if (u.2 : ℕ) = 0 then (-1) ^ (b : ℕ) else 1) * w ⟨torusPoint u, 0⟩ else 0) +
    (if u' = (u.1 + 1, u.2) then
      (if (u.1 : ℕ) + 1 = n₁ then (-1) ^ (a : ℕ) else 1) * w ⟨torusPoint u + (1, 0), 1⟩ else 0)

theorem twistedKasteleyn_apply [NeZero n₁] [NeZero n₂] (w : TriEdge → ℝ) (a b : Fin 2)
    (u u' : Fin n₁ × Fin n₂) :
    twistedKasteleyn n₁ n₂ w a b u u' =
      (if u' = u then w ⟨torusPoint u, 2⟩ else 0) +
      (if u' = (u.1, u.2 - 1) then
        (if (u.2 : ℕ) = 0 then (-1) ^ (b : ℕ) else 1) * w ⟨torusPoint u, 0⟩ else 0) +
      (if u' = (u.1 + 1, u.2) then
        (if (u.1 : ℕ) + 1 = n₁ then (-1) ^ (a : ℕ) else 1) * w ⟨torusPoint u + (1, 0), 1⟩
        else 0) :=
  (rfl)

/-- The entry of `K_{ab}` at a column that is none of `u`, `u − e₂`, `u + e₁` is `0`. -/
theorem twistedKasteleyn_apply_eq_zero [NeZero n₁] [NeZero n₂] (w : TriEdge → ℝ) (a b : Fin 2)
    {u u' : Fin n₁ × Fin n₂} (h₃ : u' ≠ u) (h₁ : u' ≠ (u.1, u.2 - 1))
    (h₂ : u' ≠ (u.1 + 1, u.2)) : twistedKasteleyn n₁ n₂ w a b u u' = 0 := by
  simp [twistedKasteleyn_apply, h₁, h₂, h₃]

open Classical in
/-- The torus partition function of the `n₁ × n₂` torus for the edge weight `w`: the sum, over the
torus tilings `M`, of the product of `w` over the edges of `M` with initial vertex in the
fundamental domain `[0, n₁) × [0, n₂)`. -/
noncomputable def torusPartitionFunction (n₁ n₂ : ℕ) (w : TriEdge → ℝ) : ℝ :=
  ∑ᶠ M ∈ {M : Set TriEdge | IsTorusTiling n₁ n₂ M}, ∏ᶠ e ∈ M ∩ {e | e.v ∈ torusDomain n₁ n₂}, w e

open Classical in
theorem torusPartitionFunction_def (n₁ n₂ : ℕ) (w : TriEdge → ℝ) :
    torusPartitionFunction n₁ n₂ w =
      ∑ᶠ M ∈ {M : Set TriEdge | IsTorusTiling n₁ n₂ M},
        ∏ᶠ e ∈ M ∩ {e | e.v ∈ torusDomain n₁ n₂}, w e :=
  (rfl)

/-- The product of `w` over the edges of `M` with initial vertex in the fundamental domain, as a
finite product. -/
theorem finprod_mem_inter_torusDomain_eq_prod {α : Type*} [CommMonoid α] (n₁ n₂ : ℕ)
    (M : Set TriEdge) [DecidablePred (· ∈ M)] (w : TriEdge → α) :
    ∏ᶠ e ∈ M ∩ {e | e.v ∈ torusDomain n₁ n₂}, w e =
      ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ M), w e := by
  rw [← finprod_mem_finset_eq_prod]
  congr 1
  ext e
  simp [and_comm]

open Classical in
/-- **The torus partition function is a finite sum**, over the finitely many torus tilings, of
finite products of values of `w` on edges with initial vertex in the fundamental domain; in
particular it is a polynomial in those values. -/
theorem torusPartitionFunction_eq_sum (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (w : TriEdge → ℝ) :
    torusPartitionFunction n₁ n₂ w =
      ∑ M ∈ (finite_setOf_isTorusTiling hn₁ hn₂).toFinset,
        ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ M), w e := by
  rw [torusPartitionFunction_def, ← finsum_mem_finset_eq_sum]
  refine finsum_congr fun M => ?_
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact finsum_congr fun _ => finprod_mem_inter_torusDomain_eq_prod n₁ n₂ M w

/-- **At `w ≡ 1` the torus partition function is the number of torus tilings.** -/
theorem torusPartitionFunction_one (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    torusPartitionFunction n₁ n₂ (fun _ => 1) =
      {M : Set TriEdge | IsTorusTiling n₁ n₂ M}.ncard := by
  rw [torusPartitionFunction_eq_sum hn₁ hn₂]
  simp [Set.ncard_eq_toFinset_card _ (finite_setOf_isTorusTiling hn₁ hn₂)]

/-- For a positive weight the torus partition function is positive, for `n₁, n₂ ≥ 1`: the torus
has a tiling (the tiling by lozenges of type `3`). -/
theorem torusPartitionFunction_pos (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {w : TriEdge → ℝ}
    (hw : ∀ e, 0 < w e) : 0 < torusPartitionFunction n₁ n₂ w := by
  classical
  obtain ⟨M, hM, -⟩ := (exists_isTorusTiling_heightChange_eq_iff hn₁ hn₂ (a := 0) (b := 0)).2
    (by simp)
  rw [torusPartitionFunction_eq_sum hn₁ hn₂]
  exact Finset.sum_pos (fun M' _ => Finset.prod_pos fun e _ => hw e)
    ⟨M, (finite_setOf_isTorusTiling hn₁ hn₂).mem_toFinset.2 hM⟩

/-! ### Twisted translations -/

/-- The sign picked up by the twisted translation of `Fin n` at `i`: `(−1)^c` at the last index
`n − 1`, where the translation wraps around, and `1` elsewhere. -/
def twistSign (n : ℕ) (c : Fin 2) (i : Fin n) : ℝ :=
  if (i : ℕ) + 1 = n then (-1) ^ (c : ℕ) else 1

theorem twistSign_def (n : ℕ) (c : Fin 2) (i : Fin n) :
    twistSign n c i = if (i : ℕ) + 1 = n then (-1) ^ (c : ℕ) else 1 :=
  (rfl)

@[simp] theorem twistSign_mul_self (n : ℕ) (c : Fin 2) (i : Fin n) :
    twistSign n c i * twistSign n c i = 1 := by
  rw [twistSign_def]
  split_ifs <;> simp [← pow_add, ← two_mul, pow_mul]

variable [NeZero n₁] [NeZero n₂]

variable (n₁ n₂) in
/-- The twisted translation `S₁` of the `n₁ × n₂` torus by `e₁`: `(S₁ f)(u) = f(u + e₁)`,
multiplied by `(−1)^a` for `u` in the last column, where the translation crosses the vertical
seam. -/
def twistedShiftFst (a : Fin 2) : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.of fun u u' => if u' = (u.1 + 1, u.2) then twistSign n₁ a u.1 else 0

variable (n₁ n₂) in
/-- The twisted translation `S₂` of the `n₁ × n₂` torus by `e₂`: `(S₂ f)(u) = f(u + e₂)`,
multiplied by `(−1)^b` for `u` in the last row, where the translation crosses the horizontal
seam. -/
def twistedShiftSnd (b : Fin 2) : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Matrix.of fun u u' => if u' = (u.1, u.2 + 1) then twistSign n₂ b u.2 else 0

omit [NeZero n₂] in
theorem twistedShiftFst_apply (a : Fin 2) (u u' : Fin n₁ × Fin n₂) :
    twistedShiftFst n₁ n₂ a u u' = if u' = (u.1 + 1, u.2) then twistSign n₁ a u.1 else 0 :=
  (rfl)

omit [NeZero n₁] in
theorem twistedShiftSnd_apply (b : Fin 2) (u u' : Fin n₁ × Fin n₂) :
    twistedShiftSnd n₁ n₂ b u u' = if u' = (u.1, u.2 + 1) then twistSign n₂ b u.2 else 0 :=
  (rfl)

/-- **The twisted translations commute.** -/
theorem commute_twistedShiftFst_twistedShiftSnd (a b : Fin 2) :
    Commute (twistedShiftFst n₁ n₂ a) (twistedShiftSnd n₁ n₂ b) := by
  ext u u''
  simp only [Matrix.mul_apply, twistedShiftFst_apply, twistedShiftSnd_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : u'' = (u.1 + 1, u.2 + 1) <;> simp [h, mul_comm]

omit [NeZero n₂] in
/-- **`S₁` is orthogonal**: `S₁ S₁ᵀ = 1`. -/
theorem twistedShiftFst_mul_transpose (a : Fin 2) :
    twistedShiftFst n₁ n₂ a * (twistedShiftFst n₁ n₂ a).transpose = 1 := by
  ext u u''
  simp only [Matrix.mul_apply, Matrix.transpose_apply, twistedShiftFst_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  by_cases h : u = u''
  · subst h
    simp
  · have : ¬ (u.1 + 1, u.2) = (u''.1 + 1, u''.2) := by simpa [Prod.ext_iff] using h
    simp [h, this]

omit [NeZero n₁] in
/-- **`S₂` is orthogonal**: `S₂ S₂ᵀ = 1`. -/
theorem twistedShiftSnd_mul_transpose (b : Fin 2) :
    twistedShiftSnd n₁ n₂ b * (twistedShiftSnd n₁ n₂ b).transpose = 1 := by
  ext u u''
  simp only [Matrix.mul_apply, Matrix.transpose_apply, twistedShiftSnd_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  by_cases h : u = u''
  · subst h
    simp
  · have : ¬ (u.1, u.2 + 1) = (u''.1, u''.2 + 1) := by simpa [Prod.ext_iff] using h
    simp [h, this]

/-- **`K_{ab}` for type weights**: for the edge weight `w₁, w₂, w₃` on the edges of directions
`e₁, e₂, e₃` (the Lean `w 0`, `w 1`, `w 2`), `K_{ab} = w₃ + w₁ S₂ᵀ + w₂ S₁`. -/
theorem twistedKasteleyn_typeWeight (w : Fin 3 → ℝ) (a b : Fin 2) :
    twistedKasteleyn n₁ n₂ (fun e => w e.k) a b =
      w 2 • 1 + w 0 • (twistedShiftSnd n₁ n₂ b).transpose + w 1 • twistedShiftFst n₁ n₂ a := by
  ext u u'
  simp only [twistedKasteleyn_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, twistedShiftSnd_apply, twistedShiftFst_apply, twistSign_def,
    smul_eq_mul]
  have hiff : u = (u'.1, u'.2 + 1) ↔ u' = (u.1, u.2 - 1) := by
    constructor <;> rintro rfl <;> simp
  have hseam : u' = (u.1, u.2 - 1) → ((u'.2 : ℕ) + 1 = n₂ ↔ (u.2 : ℕ) = 0) := by
    rintro rfl
    rw [← Fin.add_one_eq_zero_iff, sub_add_cancel, ← Fin.val_zero n₂,
      Fin.val_eq_val]
  have h₁ : (if u = (u'.1, u'.2 + 1) then
      (if (u'.2 : ℕ) + 1 = n₂ then (-1) ^ (b : ℕ) else 1) else 0 : ℝ) =
      if u' = (u.1, u.2 - 1) then (if (u.2 : ℕ) = 0 then (-1) ^ (b : ℕ) else 1) else 0 := by
    by_cases h : u' = (u.1, u.2 - 1)
    · simp only [eq_true (hiff.2 h), eq_true h, ite_true, hseam h]
    · simp only [eq_false (mt hiff.1 h), eq_false h, ite_false]
  have h₃ : (if u = u' then (1 : ℝ) else 0) = if u' = u then 1 else 0 := by
    simp only [eq_comm]
  rw [h₁, h₃]
  simp only [mul_ite, mul_one, mul_zero]
  split_ifs <;> ring

/-- **For type weights `K_{ab}` commutes with the twisted translation `S₁`.** -/
theorem commute_twistedKasteleyn_twistedShiftFst (w : Fin 3 → ℝ) (a b : Fin 2) :
    Commute (twistedKasteleyn n₁ n₂ (fun e => w e.k) a b) (twistedShiftFst n₁ n₂ a) := by
  have h₀ : Commute (twistedShiftFst n₁ n₂ a) (twistedShiftSnd n₁ n₂ b) :=
    commute_twistedShiftFst_twistedShiftSnd a b
  have hB := twistedShiftSnd_mul_transpose (n₁ := n₁) (n₂ := n₂) b
  have h₁ : Commute (twistedShiftFst n₁ n₂ a) (twistedShiftSnd n₁ n₂ b).transpose :=
    h₀.units_inv_right (u := ⟨_, _, hB, mul_eq_one_comm.1 hB⟩)
  have h₂ : Commute (twistedShiftSnd n₁ n₂ b).transpose (twistedShiftFst n₁ n₂ a) := h₁.symm
  rw [twistedKasteleyn_typeWeight]
  exact (((Commute.one_left _).smul_left _).add_left (h₂.smul_left _)).add_left
    ((Commute.refl _).smul_left _)

/-- **For type weights `K_{ab}` commutes with the twisted translation `S₂`.** -/
theorem commute_twistedKasteleyn_twistedShiftSnd (w : Fin 3 → ℝ) (a b : Fin 2) :
    Commute (twistedKasteleyn n₁ n₂ (fun e => w e.k) a b) (twistedShiftSnd n₁ n₂ b) := by
  have hB := twistedShiftSnd_mul_transpose (n₁ := n₁) (n₂ := n₂) b
  have h₂ : Commute (twistedShiftSnd n₁ n₂ b).transpose (twistedShiftSnd n₁ n₂ b) :=
    (mul_eq_one_comm.1 hB).trans hB.symm
  rw [twistedKasteleyn_typeWeight]
  exact (((Commute.one_left _).smul_left _).add_left (h₂.smul_left _)).add_left
    ((commute_twistedShiftFst_twistedShiftSnd a b).smul_left _)

end TauCeti
