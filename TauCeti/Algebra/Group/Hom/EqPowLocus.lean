/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The subgroup `{(x, t) : N x = j t ^ n}` of a product

For homomorphisms `N : A →* C` and `j : B →* C` from groups to a commutative group and `n : ℕ`,
this file defines the subgroup `{(x, t) ∈ A × B : N x = j t ^ n}`.

For example, let `F/F₀` be a separable quadratic extension of number fields, `N : Fˣ →* F₀ˣ` the
norm and `j : ℚˣ →* F₀ˣ` the inclusion. Then the subgroup is `{(x, t) ∈ Fˣ × ℚˣ : N x = t ^ n}`,
the group of rational points of a torus. For `n > 0` this torus is `G/G^der`, where `G` is the
unitary similitude group of a hermitian space of dimension `n` with multiplier in `ℚ`. With
`j = id`, so `t ∈ F₀ˣ`, the subgroup is the same group for the multiplier in `F₀`.

Suppose now that `A` is also commutative and that `ι : B →* A` satisfies `N (ι b) = j b ^ d`, as
the inclusion `ℚˣ → Fˣ` does with `d = 2`. Then `(x, t) ↦ (x * (ι t ^ m)⁻¹, t)` identifies the
subgroup for `n + d * m` with the subgroup for `n`. For `d = 2` this computes the subgroup for
every `n`. For odd `n = 2 * m + 1` and injective `j` it is isomorphic to `{u ∈ A : N u ∈ j.range}`
(to `A` when `j = id`), and for even `n = 2 * m` to `N.ker × B`. These isomorphisms are natural in
the data `(N, j, ι)`, for example for a Galois action or for a completion.

## Main definitions

* `MonoidHom.eqPowLocus N j n`: the subgroup `{(x, t) : N x = j t ^ n}` of `A × B`.
* `MonoidHom.eqPowLocusProdMap`: the map `φ × ψ` between two such subgroups.
* `MonoidHom.eqPowLocusOneEquiv`, `MonoidHom.eqPowLocusZeroEquiv`: the subgroups for `n = 1`
  (with `j` injective) and `n = 0` are isomorphic to `{u : N u ∈ j.range}` and to `N.ker × B`.
* `MonoidHom.eqPowLocusShiftEquiv`: for commutative `A`, the isomorphism from the subgroup for
  `n + d * m` to the subgroup for `n`.
* `MonoidHom.eqPowLocusOddEquiv`, `MonoidHom.eqPowLocusEvenEquiv`: for commutative `A` and `d = 2`,
  the same for the exponents `2 * m + 1` and `2 * m`; `MonoidHom.eqPowLocusIdOddEquiv` is the odd
  case for `j = id`, with target `A`.

## Main results

* `MonoidHom.eqPowLocus_id_one`, `MonoidHom.eqPowLocus_zero`: for `n = 1` and `j = id` the subgroup
  is `N.graph`, and for `n = 0` it is `N.ker.prod ⊤`.
* `MonoidHom.eqPowLocusShiftEquiv_comp_eqPowLocusProdMap`: the shift is natural.
* `MonoidHom.coe_eqPowLocusOddEquiv_eqPowLocusProdMap`,
  `MonoidHom.coe_fst_eqPowLocusEvenEquiv_eqPowLocusProdMap`: the isomorphisms for `d = 2` are
  natural.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Lemma 8.21.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §7.
-/

public section

namespace MonoidHom

variable {A B C : Type*} [CommGroup C]

section Group

variable [Group A] [Group B]

/-- **The subgroup `{(x, t) : N x = j t ^ n}`.** For `N : A →* C`, `j : B →* C` and `n : ℕ`, the
pairs `(x, t) ∈ A × B` with `N x = j t ^ n`. -/
def eqPowLocus (N : A →* C) (j : B →* C) (n : ℕ) : Subgroup (A × B) :=
  (N.comp (fst A B)).eqLocus ((powMonoidHom n).comp (j.comp (snd A B)))

/-- A pair `p` lies in `N.eqPowLocus j n` exactly when `N p.1 = j p.2 ^ n`. -/
@[simp]
theorem mem_eqPowLocus {N : A →* C} {j : B →* C} {n : ℕ} {p : A × B} :
    p ∈ N.eqPowLocus j n ↔ N p.1 = j p.2 ^ n :=
  Iff.rfl

/-- For `j = id` and `n = 1`, the subgroup `{(x, t) : N x = t}` is the graph of `N`. -/
theorem eqPowLocus_id_one (N : A →* C) : N.eqPowLocus (MonoidHom.id C) 1 = N.graph := by
  ext p
  simp [mem_graph]

/-- For `n = 0`, the subgroup `{(x, t) : N x = 1}` is `N.ker × B`. -/
theorem eqPowLocus_zero (N : A →* C) (j : B →* C) : N.eqPowLocus j 0 = N.ker.prod ⊤ := by
  ext p
  simp [Subgroup.mem_prod]

/-- **The subgroup for `n = 1`.** If `j` is injective, the first projection is an isomorphism from
`{(x, t) : N x = j t}` to the subgroup `{u : N u ∈ j.range}` of `A`. -/
noncomputable def eqPowLocusOneEquiv (N : A →* C) {j : B →* C} (hj : Function.Injective j) :
    N.eqPowLocus j 1 ≃* j.range.comap N :=
  MulEquiv.ofBijective (((fst A B).comp (N.eqPowLocus j 1).subtype).codRestrict _ fun p =>
    Subgroup.mem_comap.2 <| mem_range.2
      ⟨(p : A × B).2, ((mem_eqPowLocus.1 p.prop).trans (pow_one _)).symm⟩) <| by
    constructor
    · intro p q h
      have h1 : (p : A × B).1 = (q : A × B).1 := congrArg Subtype.val h
      have hp := mem_eqPowLocus.1 p.prop
      have hq := mem_eqPowLocus.1 q.prop
      rw [pow_one] at hp hq
      exact Subtype.ext <| Prod.ext h1 <| hj <| by rw [← hp, ← hq, h1]
    · rintro ⟨u, hu⟩
      obtain ⟨t, ht⟩ := mem_range.1 (Subgroup.mem_comap.1 hu)
      exact ⟨⟨(u, t), by rw [mem_eqPowLocus, pow_one, ht]⟩, rfl⟩

/-- `eqPowLocusOneEquiv` sends `(x, t)` to `x`. -/
@[simp]
theorem coe_eqPowLocusOneEquiv_apply (N : A →* C) {j : B →* C} (hj : Function.Injective j)
    (p : N.eqPowLocus j 1) : (N.eqPowLocusOneEquiv hj p : A) = (p : A × B).1 := (rfl)

/-- The inverse of `eqPowLocusOneEquiv` sends `u` to a pair with first entry `u`. -/
@[simp]
theorem fst_eqPowLocusOneEquiv_symm_apply (N : A →* C) {j : B →* C} (hj : Function.Injective j)
    (u : j.range.comap N) : ((N.eqPowLocusOneEquiv hj).symm u : A × B).1 = u := by
  rw [← coe_eqPowLocusOneEquiv_apply N hj, MulEquiv.apply_symm_apply]

/-- The inverse of `eqPowLocusOneEquiv` sends `u` to a pair `(u, t)` with `j t = N u`. -/
@[simp]
theorem map_snd_eqPowLocusOneEquiv_symm_apply (N : A →* C) {j : B →* C}
    (hj : Function.Injective j) (u : j.range.comap N) :
    j ((N.eqPowLocusOneEquiv hj).symm u : A × B).2 = N u := by
  rw [← pow_one (j _), ← mem_eqPowLocus.1 ((N.eqPowLocusOneEquiv hj).symm u).prop,
    fst_eqPowLocusOneEquiv_symm_apply]

/-- **The subgroup for `n = 0`.** The pairs `(x, t)` with `N x = 1` form a group isomorphic to
`N.ker × B`. -/
def eqPowLocusZeroEquiv (N : A →* C) (j : B →* C) : N.eqPowLocus j 0 ≃* N.ker × B where
  toEquiv := (Equiv.subtypeEquivRight fun p => by simp).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ N.ker)))
  map_mul' _ _ := rfl

/-- The first factor of `eqPowLocusZeroEquiv (x, t)` is `x`. -/
@[simp]
theorem coe_fst_eqPowLocusZeroEquiv_apply (N : A →* C) (j : B →* C) (p : N.eqPowLocus j 0) :
    ((N.eqPowLocusZeroEquiv j p).1 : A) = (p : A × B).1 := (rfl)

/-- The second factor of `eqPowLocusZeroEquiv (x, t)` is `t`. -/
@[simp]
theorem snd_eqPowLocusZeroEquiv_apply (N : A →* C) (j : B →* C) (p : N.eqPowLocus j 0) :
    (N.eqPowLocusZeroEquiv j p).2 = (p : A × B).2 := (rfl)

/-- The inverse of `eqPowLocusZeroEquiv` sends `(y, t)` to `(y, t)`. -/
@[simp]
theorem coe_eqPowLocusZeroEquiv_symm_apply (N : A →* C) (j : B →* C) (q : N.ker × B) :
    ((N.eqPowLocusZeroEquiv j).symm q : A × B) = ((q.1 : A), q.2) := (rfl)

variable {A' B' C' : Type*} [Group A'] [Group B'] [CommGroup C'] {N : A →* C} {j : B →* C}
  {N' : A' →* C'} {j' : B' →* C'} {φ : A →* A'} {ψ : B →* B'} {χ : C →* C'}

/-- If `N' ∘ φ = χ ∘ N` and `j' ∘ ψ = χ ∘ j`, then `φ × ψ` maps `{(x, t) : N x = j t ^ n}` into
`{(x, t) : N' x = j' t ^ n}`. -/
theorem prodMap_mem_eqPowLocus (hN : ∀ a, N' (φ a) = χ (N a)) (hj : ∀ b, j' (ψ b) = χ (j b))
    {n : ℕ} {p : A × B} (hp : p ∈ N.eqPowLocus j n) : prodMap φ ψ p ∈ N'.eqPowLocus j' n := by
  rw [mem_eqPowLocus] at hp ⊢
  simp [hN, hj, hp]

/-- **The map of subgroups.** If `N' ∘ φ = χ ∘ N` and `j' ∘ ψ = χ ∘ j`, then `φ × ψ` restricts to
a homomorphism from `{(x, t) : N x = j t ^ n}` to `{(x, t) : N' x = j' t ^ n}`. -/
def eqPowLocusProdMap (hN : ∀ a, N' (φ a) = χ (N a)) (hj : ∀ b, j' (ψ b) = χ (j b)) (n : ℕ) :
    N.eqPowLocus j n →* N'.eqPowLocus j' n :=
  ((prodMap φ ψ).comp (N.eqPowLocus j n).subtype).codRestrict _ fun p =>
    prodMap_mem_eqPowLocus hN hj p.prop

/-- `eqPowLocusProdMap` sends `p` to `(φ × ψ) p`. -/
@[simp]
theorem coe_eqPowLocusProdMap_apply (hN : ∀ a, N' (φ a) = χ (N a))
    (hj : ∀ b, j' (ψ b) = χ (j b)) (n : ℕ) (p : N.eqPowLocus j n) :
    (eqPowLocusProdMap hN hj n p : A' × B') = prodMap φ ψ p := (rfl)

end Group

variable [CommGroup A] [Group B]

/-- **Shifting the exponent.** If `N (ι b) = j b ^ d` for all `b`, then
`(x, t) ↦ (x * (ι t ^ m)⁻¹, t)` is an isomorphism from `{(x, t) : N x = j t ^ (n + d * m)}` to
`{(x, t) : N x = j t ^ n}`, with inverse `(y, t) ↦ (y * ι t ^ m, t)`. -/
def eqPowLocusShiftEquiv (N : A →* C) (ι : B →* A) {j : B →* C} {d : ℕ}
    (hι : ∀ b, N (ι b) = j b ^ d) (n m : ℕ) : N.eqPowLocus j (n + d * m) ≃* N.eqPowLocus j n where
  toFun p := ⟨((p : A × B).1 * (ι (p : A × B).2 ^ m)⁻¹, (p : A × B).2), by
    simp [mem_eqPowLocus.1 p.prop, hι, ← pow_mul, pow_add]⟩
  invFun p := ⟨((p : A × B).1 * ι (p : A × B).2 ^ m, (p : A × B).2), by
    simp [mem_eqPowLocus.1 p.prop, hι, ← pow_mul, pow_add]⟩
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp
  map_mul' p q := by
    ext
    · simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul, mul_pow]
      rw [mul_inv, mul_mul_mul_comm]
    · simp

/-- The shift sends `(x, t)` to `(x * (ι t ^ m)⁻¹, t)`. -/
@[simp]
theorem coe_eqPowLocusShiftEquiv_apply (N : A →* C) (ι : B →* A) {j : B →* C} {d : ℕ}
    (hι : ∀ b, N (ι b) = j b ^ d) (n m : ℕ) (p : N.eqPowLocus j (n + d * m)) :
    (N.eqPowLocusShiftEquiv ι hι n m p : A × B) =
      ((p : A × B).1 * (ι (p : A × B).2 ^ m)⁻¹, (p : A × B).2) := (rfl)

/-- The inverse of the shift sends `(y, t)` to `(y * ι t ^ m, t)`. -/
@[simp]
theorem coe_eqPowLocusShiftEquiv_symm_apply (N : A →* C) (ι : B →* A) {j : B →* C} {d : ℕ}
    (hι : ∀ b, N (ι b) = j b ^ d) (n m : ℕ) (p : N.eqPowLocus j n) :
    ((N.eqPowLocusShiftEquiv ι hι n m).symm p : A × B) =
      ((p : A × B).1 * ι (p : A × B).2 ^ m, (p : A × B).2) := (rfl)

/-- **Odd exponent.** If `j` is injective and `N (ι b) = j b ^ 2` for all `b`, then
`(x, t) ↦ x * (ι t ^ m)⁻¹` is an isomorphism from `{(x, t) : N x = j t ^ (2 * m + 1)}` to the
subgroup `{u : N u ∈ j.range}` of `A`. -/
noncomputable def eqPowLocusOddEquiv (N : A →* C) (ι : B →* A) {j : B →* C}
    (hj : Function.Injective j) (hι : ∀ b, N (ι b) = j b ^ 2) (m : ℕ) :
    N.eqPowLocus j (2 * m + 1) ≃* j.range.comap N :=
  (MulEquiv.subgroupCongr (congrArg (N.eqPowLocus j) (Nat.add_comm _ _))).trans
    ((N.eqPowLocusShiftEquiv ι hι 1 m).trans (N.eqPowLocusOneEquiv hj))

/-- `eqPowLocusOddEquiv` sends `(x, t)` to `x * (ι t ^ m)⁻¹`. -/
@[simp]
theorem coe_eqPowLocusOddEquiv_apply (N : A →* C) (ι : B →* A) {j : B →* C}
    (hj : Function.Injective j) (hι : ∀ b, N (ι b) = j b ^ 2) (m : ℕ)
    (p : N.eqPowLocus j (2 * m + 1)) :
    (N.eqPowLocusOddEquiv ι hj hι m p : A) = (p : A × B).1 * (ι (p : A × B).2 ^ m)⁻¹ := by
  simp only [eqPowLocusOddEquiv, MulEquiv.trans_apply, coe_eqPowLocusOneEquiv_apply,
    coe_eqPowLocusShiftEquiv_apply, MulEquiv.subgroupCongr_apply]

/-- The inverse of `eqPowLocusOddEquiv` sends `u` to a pair `(u * ι t ^ m, t)`. -/
theorem fst_eqPowLocusOddEquiv_symm_apply (N : A →* C) (ι : B →* A) {j : B →* C}
    (hj : Function.Injective j) (hι : ∀ b, N (ι b) = j b ^ 2) (m : ℕ) (u : j.range.comap N) :
    ((N.eqPowLocusOddEquiv ι hj hι m).symm u : A × B).1 =
      u * ι ((N.eqPowLocusOddEquiv ι hj hι m).symm u : A × B).2 ^ m := by
  simp only [eqPowLocusOddEquiv, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    coe_eqPowLocusShiftEquiv_symm_apply, fst_eqPowLocusOneEquiv_symm_apply]

/-- The inverse of `eqPowLocusOddEquiv` sends `u` to a pair `(y, t)` with `j t = N u`. -/
@[simp]
theorem map_snd_eqPowLocusOddEquiv_symm_apply (N : A →* C) (ι : B →* A) {j : B →* C}
    (hj : Function.Injective j) (hι : ∀ b, N (ι b) = j b ^ 2) (m : ℕ) (u : j.range.comap N) :
    j ((N.eqPowLocusOddEquiv ι hj hι m).symm u : A × B).2 = N u := by
  simp only [eqPowLocusOddEquiv, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    coe_eqPowLocusShiftEquiv_symm_apply, map_snd_eqPowLocusOneEquiv_symm_apply]

/-- **Odd exponent, `j = id`.** If `N (ι b) = b ^ 2` for all `b`, then `(x, t) ↦ x * (ι t ^ m)⁻¹`
is an isomorphism from `{(x, t) : N x = t ^ (2 * m + 1)}` to `A`. -/
noncomputable def eqPowLocusIdOddEquiv (N : A →* C) (ι : C →* A) (hι : ∀ b, N (ι b) = b ^ 2)
    (m : ℕ) : N.eqPowLocus (MonoidHom.id C) (2 * m + 1) ≃* A :=
  ((N.eqPowLocusOddEquiv ι Function.injective_id hι m).trans
    (MulEquiv.subgroupCongr (by ext; simp))).trans Subgroup.topEquiv

/-- `eqPowLocusIdOddEquiv` sends `(x, t)` to `x * (ι t ^ m)⁻¹`. -/
@[simp]
theorem eqPowLocusIdOddEquiv_apply (N : A →* C) (ι : C →* A) (hι : ∀ b, N (ι b) = b ^ 2)
    (m : ℕ) (p : N.eqPowLocus (MonoidHom.id C) (2 * m + 1)) :
    N.eqPowLocusIdOddEquiv ι hι m p = (p : A × C).1 * (ι (p : A × C).2 ^ m)⁻¹ :=
  N.coe_eqPowLocusOddEquiv_apply ι Function.injective_id hι m p

/-- The inverse of `eqPowLocusIdOddEquiv` sends `u` to `(u * ι (N u) ^ m, N u)`. -/
@[simp]
theorem coe_eqPowLocusIdOddEquiv_symm_apply (N : A →* C) (ι : C →* A)
    (hι : ∀ b, N (ι b) = b ^ 2) (m : ℕ) (u : A) :
    ((N.eqPowLocusIdOddEquiv ι hι m).symm u : A × C) = (u * ι (N u) ^ m, N u) := by
  have hu : u ∈ (MonoidHom.id C).range.comap N := by simp
  have h2 := N.map_snd_eqPowLocusOddEquiv_symm_apply ι Function.injective_id hι m ⟨u, hu⟩
  have h1 := N.fst_eqPowLocusOddEquiv_symm_apply ι Function.injective_id hι m ⟨u, hu⟩
  rw [id_apply] at h2
  rw [h2] at h1
  exact Prod.ext h1 h2

/-- **Even exponent.** If `N (ι b) = j b ^ 2` for all `b`, then `(x, t) ↦ (x * (ι t ^ m)⁻¹, t)` is
an isomorphism from `{(x, t) : N x = j t ^ (2 * m)}` to `N.ker × B`, with inverse
`(y, t) ↦ (y * ι t ^ m, t)`. -/
def eqPowLocusEvenEquiv (N : A →* C) (ι : B →* A) {j : B →* C} (hι : ∀ b, N (ι b) = j b ^ 2)
    (m : ℕ) : N.eqPowLocus j (2 * m) ≃* N.ker × B :=
  (MulEquiv.subgroupCongr (congrArg (N.eqPowLocus j) (Nat.zero_add _).symm)).trans
    ((N.eqPowLocusShiftEquiv ι hι 0 m).trans (N.eqPowLocusZeroEquiv j))

/-- The first factor of `eqPowLocusEvenEquiv (x, t)` is `x * (ι t ^ m)⁻¹`. -/
@[simp]
theorem coe_fst_eqPowLocusEvenEquiv_apply (N : A →* C) (ι : B →* A) {j : B →* C}
    (hι : ∀ b, N (ι b) = j b ^ 2) (m : ℕ) (p : N.eqPowLocus j (2 * m)) :
    ((N.eqPowLocusEvenEquiv ι hι m p).1 : A) = (p : A × B).1 * (ι (p : A × B).2 ^ m)⁻¹ := by
  simp only [eqPowLocusEvenEquiv, MulEquiv.trans_apply, coe_fst_eqPowLocusZeroEquiv_apply,
    coe_eqPowLocusShiftEquiv_apply, MulEquiv.subgroupCongr_apply]

/-- The second factor of `eqPowLocusEvenEquiv (x, t)` is `t`. -/
@[simp]
theorem snd_eqPowLocusEvenEquiv_apply (N : A →* C) (ι : B →* A) {j : B →* C}
    (hι : ∀ b, N (ι b) = j b ^ 2) (m : ℕ) (p : N.eqPowLocus j (2 * m)) :
    (N.eqPowLocusEvenEquiv ι hι m p).2 = (p : A × B).2 := by
  simp only [eqPowLocusEvenEquiv, MulEquiv.trans_apply, snd_eqPowLocusZeroEquiv_apply,
    coe_eqPowLocusShiftEquiv_apply, MulEquiv.subgroupCongr_apply]

/-- The inverse of `eqPowLocusEvenEquiv` sends `(y, t)` to `(y * ι t ^ m, t)`. -/
@[simp]
theorem coe_eqPowLocusEvenEquiv_symm_apply (N : A →* C) (ι : B →* A) {j : B →* C}
    (hι : ∀ b, N (ι b) = j b ^ 2) (m : ℕ) (q : N.ker × B) :
    ((N.eqPowLocusEvenEquiv ι hι m).symm q : A × B) = ((q.1 : A) * ι q.2 ^ m, q.2) := by
  simp only [eqPowLocusEvenEquiv, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    coe_eqPowLocusShiftEquiv_symm_apply, coe_eqPowLocusZeroEquiv_symm_apply]

variable {A' B' C' : Type*} [CommGroup A'] [Group B'] [CommGroup C'] {N : A →* C} {j : B →* C}
  {ι : B →* A} {N' : A' →* C'} {j' : B' →* C'} {ι' : B' →* A'} {φ : A →* A'} {ψ : B →* B'}
  {χ : C →* C'}

/-- **Naturality of the shift.** If `N' ∘ φ = χ ∘ N`, `j' ∘ ψ = χ ∘ j` and `φ ∘ ι = ι' ∘ ψ`, then
the shifts for `(N, j, ι)` and `(N', j', ι')` commute with the maps `φ × ψ`. -/
theorem eqPowLocusShiftEquiv_comp_eqPowLocusProdMap {d : ℕ} (hι : ∀ b, N (ι b) = j b ^ d)
    (hι' : ∀ b, N' (ι' b) = j' b ^ d) (hN : ∀ a, N' (φ a) = χ (N a))
    (hj : ∀ b, j' (ψ b) = χ (j b)) (hφ : ∀ b, φ (ι b) = ι' (ψ b)) (n m : ℕ) :
    (N'.eqPowLocusShiftEquiv ι' hι' n m).toMonoidHom.comp (eqPowLocusProdMap hN hj _) =
      (eqPowLocusProdMap hN hj n).comp (N.eqPowLocusShiftEquiv ι hι n m).toMonoidHom := by
  ext p
  · simp [hφ]
  · simp

/-- **Naturality, odd exponent.** If `N' ∘ φ = χ ∘ N`, `j' ∘ ψ = χ ∘ j` and `φ ∘ ι = ι' ∘ ψ`, then
`eqPowLocusOddEquiv` carries `(φ × ψ) p` to `φ` of the image of `p`. -/
theorem coe_eqPowLocusOddEquiv_eqPowLocusProdMap (hjinj : Function.Injective j)
    (hjinj' : Function.Injective j') (hι : ∀ b, N (ι b) = j b ^ 2)
    (hι' : ∀ b, N' (ι' b) = j' b ^ 2) (hN : ∀ a, N' (φ a) = χ (N a))
    (hj : ∀ b, j' (ψ b) = χ (j b)) (hφ : ∀ b, φ (ι b) = ι' (ψ b)) (m : ℕ)
    (p : N.eqPowLocus j (2 * m + 1)) :
    (N'.eqPowLocusOddEquiv ι' hjinj' hι' m (eqPowLocusProdMap hN hj _ p) : A') =
      φ (N.eqPowLocusOddEquiv ι hjinj hι m p) := by
  simp [hφ]

/-- **Naturality, even exponent.** If `N' ∘ φ = χ ∘ N`, `j' ∘ ψ = χ ∘ j` and `φ ∘ ι = ι' ∘ ψ`,
then the first factor of `eqPowLocusEvenEquiv` carries `(φ × ψ) p` to `φ` of the first factor of
the image of `p`. The second factor needs no lemma: `simp` computes it. -/
theorem coe_fst_eqPowLocusEvenEquiv_eqPowLocusProdMap (hι : ∀ b, N (ι b) = j b ^ 2)
    (hι' : ∀ b, N' (ι' b) = j' b ^ 2) (hN : ∀ a, N' (φ a) = χ (N a))
    (hj : ∀ b, j' (ψ b) = χ (j b)) (hφ : ∀ b, φ (ι b) = ι' (ψ b)) (m : ℕ)
    (p : N.eqPowLocus j (2 * m)) :
    ((N'.eqPowLocusEvenEquiv ι' hι' m (eqPowLocusProdMap hN hj _ p)).1 : A') =
      φ (N.eqPowLocusEvenEquiv ι hι m p).1 := by
  simp [hφ]

end MonoidHom
