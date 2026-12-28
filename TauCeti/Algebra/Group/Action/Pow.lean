/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.Nat.Find
import TauCeti.GroupTheory.Perm.Basic

/-!
# Powers of an element acting on strings, systems of divisions and translated families

For a monoid `M` acting on a type `V` with a zero, an element `x : M` and a vector `w : V`, the
`x`-string of `w` is the sequence `w, x • w, x² • w, …`. This file shows that if the string
contains `0` and `w ≠ 0`, then some nonzero term `xⁿ • w` is immediately followed by the zero
term `x • xⁿ • w`. The action need not fix `0`, so later terms of the string may be nonzero
again. Raising and lowering operators of representations, such as `E` and `F` for `U_q(sl₂)`,
use this to produce highest- and lowest-weight vectors. When the action fixes the zero, once a
term of the string vanishes all later terms vanish.

In the other direction, a system of divisions of a point `x₀` by an element `a` is a sequence with
`a • xₙ₊₁ = xₙ`. Then `aⁿ • xₙ = x₀`, and if `a` acts surjectively every point has such a system.

An element `g` that translates a family `c : A → α`, indexed by an additive monoid, by `t`, in
the sense that `g • c n = c (n + t)` for all `n`, translates it by `k • t` under its power `gᵏ`;
for a group acting and an additive group of indices this holds for integer powers as well. An
automorphism of a tree acting on its axis, parametrized by the integers, is an example.

If the action of `g` commutes with an action of scalars and `g • v = μ • v`, then the powers of
`g` act on `v` by the powers of `μ`; likewise, if two commuting elements of one monoid map a point
to the same point, then so do their powers. A map intertwining the actions of two group elements
intertwines the actions of their integer powers. Scalars correct power relations in a monoid: if
`Aⁿ = a • 1` and `λⁿ a = 1`, then `(λ • A)ⁿ = 1`; if `(A B)ᵐ = b • Aⁿ` and `(λ μ)ᵐ b = λⁿ`, then
`((λ • A) (μ • B))ᵐ = (λ • A)ⁿ`.

Along a path `a 0, a 1, …, a n` whose step `i` is carried back by `g i` to a translate by `l`, in
the sense that `g i • a (i + 1) = l • a i`, with `l` commuting with every `g i`, the product
`g 0 * ⋯ * g (n - 1)` carries the endpoint to `lⁿ • a 0`. Graded modules over a group graded
algebra give such paths: when the structure map of a module raises degrees by a central `l`, a
product of `n` coefficients along a path of generators shifts the degree by `lⁿ`. When the steps
carry back to translates by varying integer powers `l^{mᵢ}` and right translates by `cᵢ`, a
balanced map `π` out of two sets with actions turns the product into `l^{Σ mᵢ}` and the right
action of the product of the `cᵢ` (and dually into the inverse product and `l^{-Σ mᵢ}`); the box
tensor products of bordered Floer theory are graded this way. A balanced map that turns `l` on
its second argument into `l'⁻¹` turns `l ^ m` on its first argument into `l' ^ m`.

## Main results

* `TauCeti.exists_pow_smul_ne_zero_and_smul_eq_zero`: if `xⁿ • w = 0` for some `n` and `w ≠ 0`,
  then `xⁿ • w ≠ 0` and `x • xⁿ • w = 0` for some `n`.
* `TauCeti.pow_smul_eq_zero_of_le`: for an action fixing `0`, if `xᵐ • w = 0` and `m ≤ n`, then
  `xⁿ • w = 0`.
* `TauCeti.pow_smul_eq_of_forall_smul_succ_eq`: if `a • xₙ₊₁ = xₙ` for all `n`, then
  `aⁿ • xₙ = x₀`.
* `TauCeti.exists_forall_smul_succ_eq`: if `a` acts surjectively, every point is the `x₀` of such a
  sequence.
* `TauCeti.pow_smul_eq_add_nsmul`, `TauCeti.zpow_smul_eq_add_zsmul`: if `g • c n = c (n + t)` for
  all `n`, then `gᵏ • c n = c (n + k • t)`.
* `TauCeti.apply_zpow_apply_eq_zpow_mul`: if `f (φ x) = c * f x` for a permutation `φ` and `c ≠ 0`,
  then `f (φᵏ x) = cᵏ * f x` for every integer `k`.
* `TauCeti.pow_smul_eq_of_smul_eq`: if `g • v = μ • v`, then `gˡ • v = μˡ • v`.
* `Commute.pow_smul_eq_pow_smul`: if `h` and `c` commute and `h • y = c • y`, then
  `hˡ • y = cˡ • y`.
* `TauCeti.smul_pow_eq_one`, `TauCeti.smul_mul_smul_pow_eq_smul_pow`: scalar corrections
  `λ • A`, `μ • B` of power relations `Aⁿ = a • 1` and `(A B)ᵐ = b • Aⁿ` in a monoid.
* `TauCeti.apply_zpow_smul`: if `f (a • x) = b • f x` for all `x`, then `f (aᶻ • x) = bᶻ • f x` for
  every integer `z`.
* `TauCeti.zpow_smul_smul`: if `b • r • x = (a • r) • b • x` for all `r` and `x`, then
  `bᶻ • r • x = (aᶻ • r) • bᶻ • x` for every integer `z`.
* `TauCeti.prod_ofFn_smul_eq_pow_smul`: if `g i • a (i + 1) = l • a i` along a path of length `n`,
  then `(g 0 * ⋯ * g (n - 1)) • a n = lⁿ • a 0`.
* `TauCeti.apply_zpow_smul_left`: a balanced map turning `l` into `l'⁻¹` on its second argument
  turns `l ^ m` on its first argument into `l' ^ m`.
* `TauCeti.apply_pow_mul_inv_smul_left`: a balanced map turning `l` and `c` into `l'⁻¹` and
  `c'⁻¹` on its second argument turns `l ^ i * c⁻¹` on its first argument into `l' ^ i * c'⁻¹`.
* `TauCeti.apply_prod_ofFn_smul`, `TauCeti.apply_inv_prod_ofFn_smul`: the values of a balanced map
  along a path of translates by integer powers and by right actions.
-/

public section

namespace TauCeti

/-- If some power of `x` kills a nonzero vector `w`, then the string `w, x • w, x² • w, …` has a
nonzero term `xⁿ • w` immediately followed by the zero term `x • xⁿ • w`. -/
theorem exists_pow_smul_ne_zero_and_smul_eq_zero {M V : Type*} [Monoid M] [MulAction M V] [Zero V]
    {x : M} {w : V} (hw0 : w ≠ 0) (h : ∃ n : ℕ, x ^ n • w = 0) :
    ∃ n : ℕ, x ^ n • w ≠ 0 ∧ x • x ^ n • w = 0 := by
  classical
  have hn : 0 < Nat.find h :=
    Nat.pos_of_ne_zero fun hn ↦ hw0 (by simpa [hn] using Nat.find_spec h)
  refine ⟨Nat.find h - 1, Nat.find_min h (by omega), ?_⟩
  rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hn]
  exact Nat.find_spec h

/-- If a power of `x` kills `w` and scalars fix `0`, then every higher power of `x` kills `w`.
This is the action counterpart of `pow_mul_eq_zero_of_le`. It only uses `x • 0 = 0` and
`(x * y) • w = x • y • w` (`IsScalarTower M M N`); no addition on `N` is needed. -/
theorem pow_smul_eq_zero_of_le {M N : Type*} [Monoid M] [Zero N] [SMulZeroClass M N]
    [IsScalarTower M M N] {x : M} {w : N} {m n : ℕ} (hmn : m ≤ n) (h : x ^ m • w = 0) :
    x ^ n • w = 0 := by
  rw [← Nat.sub_add_cancel hmn, pow_add, ← smul_eq_mul, smul_assoc, h, smul_zero]

section Division

variable {S M : Type*} {a : S}

/-- In a system `a • xₙ₊₁ = xₙ` of divisions by `a`, `aⁿ • xₙ = x₀`. -/
theorem pow_smul_eq_of_forall_smul_succ_eq [Monoid S] [MulAction S M] {x : ℕ → M}
    (hx : ∀ n, a • x (n + 1) = x n) (n : ℕ) : a ^ n • x n = x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hx, ih]

/-- If `a` acts surjectively on `M`, every element of `M` has a compatible system of divisions by
the powers of `a`. -/
theorem exists_forall_smul_succ_eq [SMul S M] (ha : Function.Surjective fun m : M ↦ a • m)
    (m : M) : ∃ x : ℕ → M, x 0 = m ∧ ∀ n, a • x (n + 1) = x n :=
  ⟨fun n ↦ (Function.surjInv ha)^[n] m, rfl, fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using Function.surjInv_eq ha _⟩

end Division

section Translate

variable {α A : Type*}

/-- If `g` translates a family `c` indexed by an additive monoid by `t`, then `gᵏ` translates it
by `k • t`. -/
theorem pow_smul_eq_add_nsmul {M : Type*} [Monoid M] [MulAction M α] [AddMonoid A] {g : M}
    {c : A → α} {t : A} (hg : ∀ n, g • c n = c (n + t)) (k : ℕ) (n : A) :
    g ^ k • c n = c (n + k • t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, ih, hg, succ_nsmul, add_assoc]

/-- If `g` translates a family `c` indexed by an additive group by `t`, then `gᵏ` translates it by
`k • t` for every integer `k`. -/
theorem zpow_smul_eq_add_zsmul {G : Type*} [Group G] [MulAction G α] [AddGroup A] {g : G}
    {c : A → α} {t : A} (hg : ∀ n, g • c n = c (n + t)) (k : ℤ) (n : A) :
    g ^ k • c n = c (n + k • t) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, natCast_zsmul, pow_smul_eq_add_nsmul hg]
  · rw [zpow_neg, zpow_natCast, inv_smul_eq_iff, pow_smul_eq_add_nsmul hg, neg_zsmul,
      natCast_zsmul, neg_add_cancel_right]

end Translate

/-- If a power of `g` carries a family entry to another only within the same slot and at exponent
zero, then two translates of family entries coincide only in the same slot and at the same
exponent. -/
theorem eq_and_eq_of_zpow_smul_eq_zpow_smul {G I J α : Type*} [Group G] [MulAction G α]
    {g : G} {a : I → J → α}
    (h : ∀ i j u v (m : ℤ), g ^ m • a i u = a j v → i = j ∧ m = 0)
    {i j : I} {u v : J} {m k : ℤ} (he : g ^ m • a i u = g ^ k • a j v) : i = j ∧ m = k := by
  have he' : g ^ (m - k) • a i u = a j v := by
    simpa only [← mul_smul, ← zpow_neg, ← zpow_add, neg_add_eq_sub] using
      (inv_smul_eq_iff (g := g ^ k)).mpr he
  obtain ⟨hij, hmk⟩ := h i j u v (m - k) he'
  exact ⟨hij, sub_eq_zero.mp hmk⟩

/-- If the action of `g` commutes with the scalars and `g • v = μ • v`, then the powers of `g` act
on `v` by the powers of `μ`. -/
theorem pow_smul_eq_of_smul_eq {G K α : Type*} [Monoid G] [Monoid K] [MulAction G α]
    [MulAction K α] [SMulCommClass G K α] {g : G} {v : α} {μ : K} (hg : g • v = μ • v) (l : ℕ) :
    g ^ l • v = μ ^ l • v := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ', mul_smul, ih, smul_comm, hg, smul_smul, pow_succ]

/-- If two commuting elements `h` and `c` of a monoid map a point `y` to the same point, then so
do their powers. -/
theorem _root_.Commute.pow_smul_eq_pow_smul {M X : Type*} [Monoid M] [MulAction M X] {h c : M}
    (hhc : Commute h c) {y : X} (hy : h • y = c • y) (l : ℕ) : h ^ l • y = c ^ l • y := by
  induction l with
  | zero => rw [pow_zero, pow_zero]
  | succ l ih => rw [pow_succ, mul_smul, hy, smul_smul, (hhc.pow_left l).eq, mul_smul, ih,
      smul_smul, ← pow_succ']

section ScalarCorrection

variable {k M : Type*} [Monoid k] [Monoid M] [MulAction k M] [IsScalarTower k M M]
  [SMulCommClass k M M] {A B : M} {a b lam mu : k} {m n : ℕ}

/-- **Scalar correction of `Aⁿ = a • 1`.** If `Aⁿ = a • 1` and `λⁿ a = 1`, then
`(λ • A)ⁿ = 1`. -/
theorem smul_pow_eq_one (h : A ^ n = a • 1) (hc : lam ^ n * a = 1) : (lam • A) ^ n = 1 := by
  rw [smul_pow, h, smul_smul, hc, one_smul]

/-- **Scalar correction of `(A B)ᵐ = b • Aⁿ`.** If `(A B)ᵐ = b • Aⁿ` and `(λ μ)ᵐ b = λⁿ`, then
`((λ • A) (μ • B))ᵐ = (λ • A)ⁿ`. -/
theorem smul_mul_smul_pow_eq_smul_pow (h : (A * B) ^ m = b • A ^ n)
    (hc : (lam * mu) ^ m * b = lam ^ n) : (lam • A * mu • B) ^ m = (lam • A) ^ n := by
  rw [smul_mul_smul_comm, smul_pow, h, smul_smul, hc, smul_pow]

end ScalarCorrection

/-- A map intertwining the actions of group elements `a` and `b`, `f (a • x) = b • f x`,
intertwines the actions of their integer powers. This is `Function.Semiconj.perm_zpow_right`
read through `MulAction.toPermHom`. -/
theorem apply_zpow_smul {G H α β : Type*} [Group G] [Group H] [MulAction G α] [MulAction H β]
    {f : α → β} {a : G} {b : H} (h : ∀ x, f (a • x) = b • f x) (z : ℤ) (x : α) :
    f (a ^ z • x) = b ^ z • f x := by
  have := Function.Semiconj.perm_zpow_right (σ := MulAction.toPermHom G α a)
    (τ := MulAction.toPermHom H β b)
    (fun x ↦ by simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply] using h x) z x
  -- `MulAction.toPermHom` is a group hom, so the powers of the permutations are the actions of
  -- the powers.
  rw [← map_zpow, ← map_zpow] at this
  simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply] using this

/-- If a permutation `φ` scales a function `f` by a nonzero `c`, `f (φ x) = c * f x`, then its
integer powers scale `f` by the integer powers of `c`. -/
theorem apply_zpow_apply_eq_zpow_mul {α G₀ : Type*} [GroupWithZero G₀] {f : α → G₀}
    {φ : Equiv.Perm α} {c : G₀} (hc : c ≠ 0) (h : ∀ x, f (φ x) = c * f x) (z : ℤ) (x : α) :
    f ((φ ^ z) x) = c ^ z * f x := by
  simpa only [Equiv.Perm.smul_def, Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    smul_eq_mul] using apply_zpow_smul (f := f) (a := φ) (b := Units.mk0 c hc) h z x

/-- A map intertwining the actions of the generator of `Multiplicative ℤ`
intertwines the actions of every element. -/
theorem apply_smul_of_apply_ofAdd_one_smul {α β : Type*}
    [MulAction (Multiplicative ℤ) α] [MulAction (Multiplicative ℤ) β] {f : α → β}
    (h : ∀ x, f (Multiplicative.ofAdd (1 : ℤ) • x) = Multiplicative.ofAdd (1 : ℤ) • f x)
    (j : Multiplicative ℤ) (x : α) : f (j • x) = j • f x := by
  simpa only [← Int.ofAdd_mul, one_mul, ofAdd_toAdd] using apply_zpow_smul h j.toAdd x

/-- If `b` acts semilinearly for the action of `a` on the scalars, `b • r • x = (a • r) • b • x`,
then `b ^ z` acts semilinearly for `a ^ z`, for every integer `z`. -/
theorem zpow_smul_smul {G H R M : Type*} [Group G] [Group H] [MulAction G R] [MulAction H M]
    [SMul R M] {a : G} {b : H} (h : ∀ (r : R) (x : M), b • r • x = (a • r) • b • x) (z : ℤ) (r : R)
    (x : M) : b ^ z • r • x = (a ^ z • r) • b ^ z • x := by
  -- The integers act on the scalars through `a` and on `M` through `b`, so diagonally on pairs.
  let : MulAction (Multiplicative ℤ) R := MulAction.compHom R (zpowersHom G a)
  let : MulAction (Multiplicative ℤ) M := MulAction.compHom M (zpowersHom H b)
  have hR (n : ℤ) (r : R) : Multiplicative.ofAdd n • r = a ^ n • r := by
    rw [MulAction.compHom_smul_def, zpowersHom_apply, toAdd_ofAdd]
  have hM (n : ℤ) (x : M) : Multiplicative.ofAdd n • x = b ^ n • x := by
    rw [MulAction.compHom_smul_def, zpowersHom_apply, toAdd_ofAdd]
  have key := apply_smul_of_apply_ofAdd_one_smul (f := fun p : R × M ↦ p.1 • p.2)
    (fun p ↦ by
      rw [Prod.smul_fst, Prod.smul_snd, hR, hM, hM, zpow_one, zpow_one, h])
    (Multiplicative.ofAdd z) (r, x)
  simpa only [Prod.smul_fst, Prod.smul_snd, hR, hM] using key.symm

/-- **Products along a path of translates.** Along a path `a 0, …, a n` in which the step `i` is
carried back by `g i` to the translate of the previous point by `l`, `g i • a (i + 1) = l • a i`,
where `l` commutes with every `g i`, the product `g 0 * ⋯ * g (n - 1)` carries the endpoint to
`lⁿ • a 0`. -/
theorem prod_ofFn_smul_eq_pow_smul {M α : Type*} [Monoid M] [MulAction M α] {n : ℕ} {g : Fin n → M}
    {l : M} (hl : ∀ i, Commute (g i) l) {a : Fin (n + 1) → α}
    (h : ∀ i, g i • a i.succ = l • a i.castSucc) :
    (List.ofFn g).prod • a (Fin.last n) = l ^ n • a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (g := fun i ↦ g i.succ) (a := fun i ↦ a i.succ) (fun i ↦ hl i.succ)
      fun i ↦ by rw [Fin.succ_castSucc]; exact h i.succ
    rw [Fin.succ_last] at ih'
    simp only [List.ofFn_succ, List.prod_cons, mul_smul, ih']
    calc g 0 • l ^ n • a (Fin.succ 0)
        = l ^ n • g 0 • a (Fin.succ 0) := by
          rw [← mul_smul, ((hl 0).pow_right n).eq, mul_smul]
      _ = l ^ n • l • a 0 := by rw [h 0, Fin.castSucc_zero]
      _ = l ^ (n + 1) • a 0 := by rw [← mul_smul, pow_succ]

section BalancedPath

open MulOpposite

/-- **Translating the first argument of a balanced map by powers.** If `π : S → U → V` is balanced
for left actions of `G` on `S` and `U`, `π (g • s) u = π s (g⁻¹ • u)`, and turns the action of `l`
on `U` into that of `l'⁻¹` on `V`, then translating the first argument by `l ^ m` translates the
value by `l' ^ m`. -/
theorem apply_zpow_smul_left {G H S U V : Type*} [Group G] [Group H] [MulAction G S]
    [MulAction G U] [MulAction H V] {π : S → U → V} {l : G} {l' : H}
    (hπ : ∀ (g : G) s u, π (g • s) u = π s (g⁻¹ • u)) (hπl : ∀ s u, π s (l • u) = l'⁻¹ • π s u)
    (m : ℤ) (s : S) (u : U) : π (l ^ m • s) u = l' ^ m • π s u := by
  rw [hπ, ← zpow_neg, apply_zpow_smul (hπl s), inv_zpow', neg_neg]

/-- **Translating the first argument of a balanced map by `l ^ i c⁻¹`.** If `π : S → U → V` is
balanced for left actions of `G` on `S` and `U`, `π (g • s) u = π s (g⁻¹ • u)`, and turns the
actions of `l` and `c` on `U` into those of `l'⁻¹` and `c'⁻¹` on `V`, then translating the first
argument by `l ^ i * c⁻¹` translates the value by `l' ^ i * c'⁻¹`. -/
theorem apply_pow_mul_inv_smul_left {G H S U V : Type*} [Group G] [Group H] [MulAction G S]
    [MulAction G U] [MulAction H V] {π : S → U → V} {l c : G} {l' c' : H}
    (hπ : ∀ (g : G) s u, π (g • s) u = π s (g⁻¹ • u)) (hπl : ∀ s u, π s (l • u) = l'⁻¹ • π s u)
    (hπc : ∀ s u, π s (c • u) = c'⁻¹ • π s u) (i : ℕ) (s : S) (u : U) :
    π ((l ^ i * c⁻¹) • s) u = (l' ^ i * c'⁻¹) • π s u := by
  rw [mul_smul, ← zpow_natCast, apply_zpow_smul_left hπ hπl, hπ, inv_inv, hπc, zpow_natCast,
    mul_smul]

/-- **A balanced map along a path of translates in its second argument.** Let `π : U → W → V` be
balanced, `π (u · g) w = π u (g • w)`, equivariant for right actions of `K` on `W` and `V`, and
turn the action of `l_G` on `W` into that of `l_H` on `V`. Along a path `w 0, …, w k` whose step
`t` is carried back by `h t` to `l_G^{m t} • w t · c t`, moving the endpoint by `h 0 ⋯ h (k - 1)`
multiplies the value of `π` by `l_H^{∑ t, m t}` on the left and by `c 0 ⋯ c (k - 1)` on the right.
No commutation hypothesis between `l_H` and `K` is needed: it follows on the image of `π` from the
balancing and equivariance hypotheses. -/
theorem apply_prod_ofFn_smul {G H K U W V : Type*} [Group G] [Group H] [Monoid K]
    [SMul Gᵐᵒᵖ U] [MulAction G W] [SMul Kᵐᵒᵖ W] [MulAction H V] [MulAction Kᵐᵒᵖ V]
    {π : U → W → V} {lG : G} {lH : H} (hπG : ∀ (g : G) u w, π (op g • u) w = π u (g • w))
    (hπK : ∀ (c : K) u w, π u (op c • w) = op c • π u w) (hπl : ∀ u w, π u (lG • w) = lH • π u w)
    {k : ℕ} (h : Fin k → G) (c : Fin k → K) (m : Fin k → ℤ) (w : Fin (k + 1) → W)
    (hw : ∀ t, h t • w t.succ = lG ^ m t • op (c t) • w t.castSucc) (u : U) :
    π u ((List.ofFn h).prod • w (Fin.last k)) =
      lH ^ (∑ t, m t) • op (List.ofFn c).prod • π u (w 0) := by
  -- On the image of `π`, powers of `l_H` commute with the right action of `K`: `l_G^z` shifts to
  -- the first argument via `hπG`, past the right action of `K` on the second argument.
  have hcomm (z : ℤ) (c' : K) (u' : U) (w' : W) :
      op c' • lH ^ z • π u' w' = lH ^ z • op c' • π u' w' := by
    rw [← apply_zpow_smul (hπl u'), ← hπG, ← hπK, hπG, apply_zpow_smul (hπl u'), hπK]
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun t ↦ h t.succ) (fun t ↦ c t.succ) (fun t ↦ m t.succ) (fun t ↦ w t.succ)
      (fun t ↦ by simpa only [Fin.succ_castSucc] using hw t.succ) (op (h 0) • u)
    rw [Fin.succ_last, Fin.succ_zero_eq_one] at ih'
    have h0 : π (op (h 0) • u) (w 1) = lH ^ m 0 • π u (op (c 0) • w 0) := by
      have hw0 := hw 0
      rw [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hw0
      rw [hπG, hw0, apply_zpow_smul (hπl u)]
    calc π u ((List.ofFn h).prod • w (Fin.last (k + 1)))
      _ = π (op (h 0) • u) ((List.ofFn fun t ↦ h t.succ).prod • w (Fin.last (k + 1))) := by
        simp only [List.ofFn_succ, List.prod_cons, mul_smul, hπG]
      _ = lH ^ (∑ t : Fin k, m t.succ) • op (List.ofFn fun t ↦ c t.succ).prod •
            lH ^ m 0 • π u (op (c 0) • w 0) := by
        rw [ih', h0]
      _ = lH ^ (∑ t, m t) • op (List.ofFn c).prod • π u (w 0) := by
        rw [hcomm, hπK]
        simp only [smul_smul, ← zpow_add, Fin.sum_univ_succ, add_comm (m 0),
          List.ofFn_succ, List.prod_cons, op_mul]

/-- **A balanced map along a path of translates.** Let `π : S → U → V` be balanced for left
actions of `H` on `S` and `U`, `π (h • s) u = π s (h⁻¹ • u)`, turn a right action of `G` on `U`
into the inverse left action on `V`, `π s (u · g) = g⁻¹ • π s u`, and turn the action of `l_H` on
`U` into that of `l_G⁻¹` on `V`. Along a path `u 0, …, u k` whose step `t` is carried back by `h t`
to `l_H^{m t} • u t · g t`, moving the first argument by `(h 0 ⋯ h (k - 1))⁻¹` multiplies the value
of `π` at the endpoint by `(g 0 ⋯ g (k - 1))⁻¹ * l_G^{-∑ t, m t}`. -/
theorem apply_inv_prod_ofFn_smul {G H S U V : Type*} [Group G] [Group H] [SMul H S]
    [MulAction H U] [SMul Gᵐᵒᵖ U] [MulAction G V] {π : S → U → V} {lG : G} {lH : H}
    (hπH : ∀ (h : H) s u, π (h • s) u = π s (h⁻¹ • u))
    (hπG : ∀ (g : G) s u, π s (op g • u) = g⁻¹ • π s u)
    (hπl : ∀ s u, π s (lH • u) = lG⁻¹ • π s u) {k : ℕ} (h : Fin k → H) (g : Fin k → G)
    (m : Fin k → ℤ) (u : Fin (k + 1) → U)
    (hu : ∀ t, h t • u t.succ = lH ^ m t • op (g t) • u t.castSucc) (s : S) :
    π ((List.ofFn h).prod⁻¹ • s) (u (Fin.last k)) =
      ((List.ofFn g).prod⁻¹ * lG ^ (-∑ t, m t)) • π s (u 0) := by
  let _ : SMul Hᵐᵒᵖ S := ⟨fun a s ↦ a.unop⁻¹ • s⟩
  let _ : MulAction Gᵐᵒᵖ V := MulAction.compHom V (MulEquiv.inv' G).symm.toMonoidHom
  -- Unfold the auxiliary opposite actions `op a • x = a⁻¹ • x`.
  have hopS (a : H) (s : S) : op a • s = a⁻¹ • s := rfl
  have hopV (a : G) (v : V) : op a • v = a⁻¹ • v := by
    simp [MulAction.compHom_smul_def]
  -- On the image of `π`, powers of `l_G⁻¹` commute with the left action of `G`: `l_H^z` shifts to
  -- the first argument via `hπH`, past the right action of `G` on the second argument.
  have hcomm (z : ℤ) (g' : G) (s' : S) (u' : U) :
      (lG⁻¹) ^ z • g'⁻¹ • π s' u' = (g'⁻¹ * lG ^ (-z)) • π s' u' := by
    calc (lG⁻¹) ^ z • g'⁻¹ • π s' u'
      _ = π s' (lH ^ z • op g' • u') := by rw [← hπG, ← apply_zpow_smul (hπl s')]
      _ = π ((lH ^ z)⁻¹ • s') (op g' • u') := by rw [hπH, inv_inv]
      _ = g'⁻¹ • π s' (lH ^ z • u') := by rw [hπG, hπH, inv_inv]
      _ = (g'⁻¹ * lG ^ (-z)) • π s' u' := by rw [apply_zpow_smul (hπl s'), inv_zpow', smul_smul]
  have hmain := apply_prod_ofFn_smul (G := H) (H := G) (K := G) (lG := lH) (lH := lG⁻¹)
    (fun a s u ↦ by rw [hopS, hπH, inv_inv])
    (fun a s u ↦ by rw [hopV, hπG])
    hπl h g m u hu s
  rw [hπH, inv_inv, hmain, hopV, hcomm]

end BalancedPath

end TauCeti
