/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The subgroup `{(x, t) : N x = t ^ n}` of a product

For a homomorphism `N : A →* B` to a commutative group and `n : ℕ`, this file defines the subgroup
`{(x, t) ∈ A × B : N x = t ^ n}`. For a quadratic extension `E/F` with norm `N : Eˣ →* Fˣ` it is
the group of rational points of the torus `{(x, t) : N_{E/F}(x) = t ^ n}`, which is the quotient
`G/G^der` of a unitary similitude group of hermitian dimension `n`.

Suppose that `ι : B →* A` satisfies `N (ι b) = b ^ d`, as the inclusion `Fˣ → Eˣ` does with `d` the
degree. Then `(x, t) ↦ (x * (ι t ^ m)⁻¹, t)` identifies the subgroup for `n + d * m` with the
subgroup for `n`. For `d = 2` this computes the subgroup for every `n`: for odd `n = 2 * m + 1` it
is isomorphic to `A`, and for even `n = 2 * m` to `N.ker × B`. These isomorphisms commute with
compatible endomorphisms of `A` and `B`, for example with a Galois action.

## Main definitions

* `MonoidHom.eqPowLocus N n`: the subgroup `{(x, t) : N x = t ^ n}` of `A × B`.
* `MonoidHom.eqPowLocusShiftEquiv`: the isomorphism from the subgroup for `n + d * m` to the
  subgroup for `n`.
* `MonoidHom.eqPowLocusOneEquiv`, `MonoidHom.eqPowLocusZeroEquiv`: the subgroups for `n = 1`
  and `n = 0` are isomorphic to `A` and to `N.ker × B`.
* `MonoidHom.eqPowLocusOddEquiv`, `MonoidHom.eqPowLocusEvenEquiv`: for `d = 2`, the subgroup for
  `2 * m + 1` is isomorphic to `A`, and the subgroup for `2 * m` to `N.ker × B`.

## Main results

* `MonoidHom.prodMap_mem_eqPowLocus`: an endomorphism `φ × ψ` with `N ∘ φ = ψ ∘ N` preserves the
  subgroup.
* `MonoidHom.eqPowLocusShiftEquiv_prodMap`: the shift commutes with such endomorphisms when
  also `φ ∘ ι = ι ∘ ψ`.
* `MonoidHom.eqPowLocusOddEquiv_prodMap`, `MonoidHom.eqPowLocusEvenEquiv_prodMap_fst`,
  `MonoidHom.eqPowLocusEvenEquiv_prodMap_snd`: hence the two isomorphisms for `d = 2` commute
  with them.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Lemma 8.21.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §7.
-/

public section

namespace MonoidHom

variable {A B : Type*} [CommGroup B]

section Group

variable [Group A]

/-- **The subgroup `{(x, t) : N x = t ^ n}`.** For `N : A →* B` and `n : ℕ`, the pairs
`(x, t) ∈ A × B` with `N x = t ^ n`. -/
def eqPowLocus (N : A →* B) (n : ℕ) : Subgroup (A × B) :=
  (N.comp (fst A B)).eqLocus ((powMonoidHom n).comp (snd A B))

/-- A pair `p` lies in `N.eqPowLocus n` exactly when `N p.1 = p.2 ^ n`. -/
@[simp]
theorem mem_eqPowLocus {N : A →* B} {n : ℕ} {p : A × B} :
    p ∈ N.eqPowLocus n ↔ N p.1 = p.2 ^ n :=
  Iff.rfl

/-- If `N (φ a) = ψ (N a)` for all `a`, then `φ × ψ` maps `{(x, t) : N x = t ^ n}` into itself. -/
theorem prodMap_mem_eqPowLocus {N : A →* B} {φ : A →* A} {ψ : B →* B}
    (h : ∀ a, N (φ a) = ψ (N a)) {n : ℕ} {p : A × B} (hp : p ∈ N.eqPowLocus n) :
    prodMap φ ψ p ∈ N.eqPowLocus n := by
  rw [mem_eqPowLocus] at hp ⊢
  simp [h, hp]

/-- **The subgroup for `n = 1`.** The first projection is an isomorphism from
`{(x, t) : N x = t}` to `A`, with inverse `x ↦ (x, N x)`. -/
def eqPowLocusOneEquiv (N : A →* B) : N.eqPowLocus 1 ≃* A where
  toFun p := (p : A × B).1
  invFun a := ⟨(a, N a), by rw [mem_eqPowLocus, pow_one]⟩
  left_inv p := Subtype.ext <| Prod.ext rfl <| (mem_eqPowLocus.1 p.prop).trans (pow_one _)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- `eqPowLocusOneEquiv` sends `(x, t)` to `x`. -/
@[simp]
theorem eqPowLocusOneEquiv_apply (N : A →* B) (p : N.eqPowLocus 1) :
    N.eqPowLocusOneEquiv p = (p : A × B).1 := (rfl)

/-- The inverse of `eqPowLocusOneEquiv` sends `x` to `(x, N x)`. -/
@[simp]
theorem coe_eqPowLocusOneEquiv_symm_apply (N : A →* B) (a : A) :
    (N.eqPowLocusOneEquiv.symm a : A × B) = (a, N a) := (rfl)

/-- **The subgroup for `n = 0`.** The pairs `(x, t)` with `N x = 1` form a group isomorphic to
`N.ker × B`. -/
def eqPowLocusZeroEquiv (N : A →* B) : N.eqPowLocus 0 ≃* N.ker × B where
  toFun p := (⟨(p : A × B).1, (mem_eqPowLocus.1 p.prop).trans (pow_zero _)⟩, (p : A × B).2)
  invFun q := ⟨((q.1 : A), q.2), by rw [mem_eqPowLocus, pow_zero]; exact q.1.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The first factor of `eqPowLocusZeroEquiv (x, t)` is `x`. -/
@[simp]
theorem coe_fst_eqPowLocusZeroEquiv_apply (N : A →* B) (p : N.eqPowLocus 0) :
    ((N.eqPowLocusZeroEquiv p).1 : A) = (p : A × B).1 := (rfl)

/-- The second factor of `eqPowLocusZeroEquiv (x, t)` is `t`. -/
@[simp]
theorem snd_eqPowLocusZeroEquiv_apply (N : A →* B) (p : N.eqPowLocus 0) :
    (N.eqPowLocusZeroEquiv p).2 = (p : A × B).2 := (rfl)

/-- The inverse of `eqPowLocusZeroEquiv` sends `(y, t)` to `(y, t)`. -/
@[simp]
theorem coe_eqPowLocusZeroEquiv_symm_apply (N : A →* B) (q : N.ker × B) :
    (N.eqPowLocusZeroEquiv.symm q : A × B) = ((q.1 : A), q.2) := (rfl)

end Group

variable [CommGroup A]

/-- **Shifting the exponent.** If `N (ι b) = b ^ d` for all `b`, then
`(x, t) ↦ (x * (ι t ^ m)⁻¹, t)` is an isomorphism from `{(x, t) : N x = t ^ (n + d * m)}` to
`{(x, t) : N x = t ^ n}`, with inverse `(y, t) ↦ (y * ι t ^ m, t)`. -/
def eqPowLocusShiftEquiv (N : A →* B) (ι : B →* A) {d : ℕ} (hι : ∀ b, N (ι b) = b ^ d)
    (n m : ℕ) : N.eqPowLocus (n + d * m) ≃* N.eqPowLocus n where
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
theorem coe_eqPowLocusShiftEquiv_apply (N : A →* B) (ι : B →* A) {d : ℕ}
    (hι : ∀ b, N (ι b) = b ^ d) (n m : ℕ) (p : N.eqPowLocus (n + d * m)) :
    (N.eqPowLocusShiftEquiv ι hι n m p : A × B) =
      ((p : A × B).1 * (ι (p : A × B).2 ^ m)⁻¹, (p : A × B).2) := (rfl)

/-- The inverse of the shift sends `(y, t)` to `(y * ι t ^ m, t)`. -/
@[simp]
theorem coe_eqPowLocusShiftEquiv_symm_apply (N : A →* B) (ι : B →* A) {d : ℕ}
    (hι : ∀ b, N (ι b) = b ^ d) (n m : ℕ) (p : N.eqPowLocus n) :
    ((N.eqPowLocusShiftEquiv ι hι n m).symm p : A × B) =
      ((p : A × B).1 * ι (p : A × B).2 ^ m, (p : A × B).2) := (rfl)

/-- **Odd exponent.** If `N (ι b) = b ^ 2` for all `b`, then `(x, t) ↦ x * (ι t ^ m)⁻¹` is an
isomorphism from `{(x, t) : N x = t ^ (2 * m + 1)}` to `A`, with inverse
`u ↦ (u * ι (N u) ^ m, N u)`. -/
def eqPowLocusOddEquiv (N : A →* B) (ι : B →* A) (hι : ∀ b, N (ι b) = b ^ 2) (m : ℕ) :
    N.eqPowLocus (2 * m + 1) ≃* A :=
  (MulEquiv.subgroupCongr (congrArg N.eqPowLocus (Nat.add_comm _ _))).trans
    ((N.eqPowLocusShiftEquiv ι hι 1 m).trans N.eqPowLocusOneEquiv)

/-- `eqPowLocusOddEquiv` sends `(x, t)` to `x * (ι t ^ m)⁻¹`. -/
@[simp]
theorem eqPowLocusOddEquiv_apply (N : A →* B) (ι : B →* A) (hι : ∀ b, N (ι b) = b ^ 2) (m : ℕ)
    (p : N.eqPowLocus (2 * m + 1)) :
    N.eqPowLocusOddEquiv ι hι m p = (p : A × B).1 * (ι (p : A × B).2 ^ m)⁻¹ := by
  simp only [eqPowLocusOddEquiv, MulEquiv.trans_apply, eqPowLocusOneEquiv_apply,
    coe_eqPowLocusShiftEquiv_apply, MulEquiv.subgroupCongr_apply]

/-- The inverse of `eqPowLocusOddEquiv` sends `u` to `(u * ι (N u) ^ m, N u)`. -/
@[simp]
theorem coe_eqPowLocusOddEquiv_symm_apply (N : A →* B) (ι : B →* A) (hι : ∀ b, N (ι b) = b ^ 2)
    (m : ℕ) (u : A) :
    ((N.eqPowLocusOddEquiv ι hι m).symm u : A × B) = (u * ι (N u) ^ m, N u) := by
  simp only [eqPowLocusOddEquiv, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    coe_eqPowLocusShiftEquiv_symm_apply, coe_eqPowLocusOneEquiv_symm_apply]

/-- **Even exponent.** If `N (ι b) = b ^ 2` for all `b`, then `(x, t) ↦ (x * (ι t ^ m)⁻¹, t)` is
an isomorphism from `{(x, t) : N x = t ^ (2 * m)}` to `N.ker × B`, with inverse
`(y, t) ↦ (y * ι t ^ m, t)`. -/
def eqPowLocusEvenEquiv (N : A →* B) (ι : B →* A) (hι : ∀ b, N (ι b) = b ^ 2) (m : ℕ) :
    N.eqPowLocus (2 * m) ≃* N.ker × B :=
  (MulEquiv.subgroupCongr (congrArg N.eqPowLocus (Nat.zero_add _).symm)).trans
    ((N.eqPowLocusShiftEquiv ι hι 0 m).trans N.eqPowLocusZeroEquiv)

/-- The first factor of `eqPowLocusEvenEquiv (x, t)` is `x * (ι t ^ m)⁻¹`. -/
@[simp]
theorem coe_fst_eqPowLocusEvenEquiv_apply (N : A →* B) (ι : B →* A) (hι : ∀ b, N (ι b) = b ^ 2)
    (m : ℕ) (p : N.eqPowLocus (2 * m)) :
    ((N.eqPowLocusEvenEquiv ι hι m p).1 : A) = (p : A × B).1 * (ι (p : A × B).2 ^ m)⁻¹ := by
  simp only [eqPowLocusEvenEquiv, MulEquiv.trans_apply, coe_fst_eqPowLocusZeroEquiv_apply,
    coe_eqPowLocusShiftEquiv_apply, MulEquiv.subgroupCongr_apply]

/-- The second factor of `eqPowLocusEvenEquiv (x, t)` is `t`. -/
@[simp]
theorem snd_eqPowLocusEvenEquiv_apply (N : A →* B) (ι : B →* A) (hι : ∀ b, N (ι b) = b ^ 2)
    (m : ℕ) (p : N.eqPowLocus (2 * m)) :
    (N.eqPowLocusEvenEquiv ι hι m p).2 = (p : A × B).2 := by
  simp only [eqPowLocusEvenEquiv, MulEquiv.trans_apply, snd_eqPowLocusZeroEquiv_apply,
    coe_eqPowLocusShiftEquiv_apply, MulEquiv.subgroupCongr_apply]

/-- The inverse of `eqPowLocusEvenEquiv` sends `(y, t)` to `(y * ι t ^ m, t)`. -/
@[simp]
theorem coe_eqPowLocusEvenEquiv_symm_apply (N : A →* B) (ι : B →* A) (hι : ∀ b, N (ι b) = b ^ 2)
    (m : ℕ) (q : N.ker × B) :
    ((N.eqPowLocusEvenEquiv ι hι m).symm q : A × B) = ((q.1 : A) * ι q.2 ^ m, q.2) := by
  simp only [eqPowLocusEvenEquiv, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    coe_eqPowLocusShiftEquiv_symm_apply, coe_eqPowLocusZeroEquiv_symm_apply]

variable {N : A →* B} {ι : B →* A} {φ : A →* A} {ψ : B →* B}

/-- **Equivariance of the shift.** If `N ∘ φ = ψ ∘ N` and `φ ∘ ι = ι ∘ ψ`, then
`eqPowLocusShiftEquiv` carries `(φ × ψ) p` to `(φ × ψ)` of the image of `p`. -/
theorem eqPowLocusShiftEquiv_prodMap {d : ℕ} (hι : ∀ b, N (ι b) = b ^ d)
    (hN : ∀ a, N (φ a) = ψ (N a)) (hφ : ∀ b, φ (ι b) = ι (ψ b)) (n m : ℕ)
    (p : N.eqPowLocus (n + d * m)) :
    (N.eqPowLocusShiftEquiv ι hι n m ⟨prodMap φ ψ p, prodMap_mem_eqPowLocus hN p.prop⟩ : A × B) =
      prodMap φ ψ (N.eqPowLocusShiftEquiv ι hι n m p) := by
  simp only [coe_eqPowLocusShiftEquiv_apply, coe_prodMap, Prod.map_fst, Prod.map_snd,
    Prod.map_apply, map_mul, map_inv, map_pow, hφ]

/-- **Equivariance, odd exponent.** If `N ∘ φ = ψ ∘ N` and `φ ∘ ι = ι ∘ ψ`, then
`eqPowLocusOddEquiv` carries `(φ × ψ) p` to `φ` of the image of `p`. -/
theorem eqPowLocusOddEquiv_prodMap (hι : ∀ b, N (ι b) = b ^ 2) (hN : ∀ a, N (φ a) = ψ (N a))
    (hφ : ∀ b, φ (ι b) = ι (ψ b)) (m : ℕ) (p : N.eqPowLocus (2 * m + 1)) :
    N.eqPowLocusOddEquiv ι hι m ⟨prodMap φ ψ p, prodMap_mem_eqPowLocus hN p.prop⟩ =
      φ (N.eqPowLocusOddEquiv ι hι m p) := by
  have h := congrArg Prod.fst <| eqPowLocusShiftEquiv_prodMap hι hN hφ 1 m <|
    MulEquiv.subgroupCongr (congrArg N.eqPowLocus (Nat.add_comm _ _)) p
  simpa only [eqPowLocusOddEquiv_apply, coe_eqPowLocusShiftEquiv_apply, coe_prodMap,
    Prod.map_fst, Prod.map_snd, MulEquiv.subgroupCongr_apply] using h

/-- **Equivariance, even exponent, first factor.** If `N ∘ φ = ψ ∘ N` and `φ ∘ ι = ι ∘ ψ`, then
the first factor of `eqPowLocusEvenEquiv` carries `(φ × ψ) p` to `φ` of the image of `p`. -/
theorem eqPowLocusEvenEquiv_prodMap_fst (hι : ∀ b, N (ι b) = b ^ 2)
    (hN : ∀ a, N (φ a) = ψ (N a)) (hφ : ∀ b, φ (ι b) = ι (ψ b)) (m : ℕ)
    (p : N.eqPowLocus (2 * m)) :
    ((N.eqPowLocusEvenEquiv ι hι m ⟨prodMap φ ψ p, prodMap_mem_eqPowLocus hN p.prop⟩).1 : A) =
      φ (N.eqPowLocusEvenEquiv ι hι m p).1 := by
  have h := congrArg Prod.fst <| eqPowLocusShiftEquiv_prodMap hι hN hφ 0 m <|
    MulEquiv.subgroupCongr (congrArg N.eqPowLocus (Nat.zero_add _).symm) p
  simpa only [coe_fst_eqPowLocusEvenEquiv_apply, coe_eqPowLocusShiftEquiv_apply, coe_prodMap,
    Prod.map_fst, Prod.map_snd, MulEquiv.subgroupCongr_apply] using h

/-- **Equivariance, even exponent, second factor.** If `N ∘ φ = ψ ∘ N`, then the second factor
of `eqPowLocusEvenEquiv` carries `(φ × ψ) p` to `ψ` of the image of `p`. -/
theorem eqPowLocusEvenEquiv_prodMap_snd (hι : ∀ b, N (ι b) = b ^ 2)
    (hN : ∀ a, N (φ a) = ψ (N a)) (m : ℕ) (p : N.eqPowLocus (2 * m)) :
    (N.eqPowLocusEvenEquiv ι hι m ⟨prodMap φ ψ p, prodMap_mem_eqPowLocus hN p.prop⟩).2 =
      ψ (N.eqPowLocusEvenEquiv ι hι m p).2 := by
  simp

end MonoidHom
