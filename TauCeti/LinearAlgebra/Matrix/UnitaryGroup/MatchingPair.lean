/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Splitting
public import TauCeti.Algebra.Star.RootQuotient

/-!
# Norm roots, matching pairs and split cocycles for unitary matrices

Let `R` be a commutative ring with involution, `σ` a ring endomorphism of `R` commuting with
`star`, `q` a length and `u : R`. On the unitary group of `Matrix n n R`, `σ` acts entrywise
(`Matrix.unitaryMap`), and `N` denotes the twisted norm of length `q` of this action. An element of
twisted norm `γ` is produced as a root quotient `a * z(γ)ᴴ = z(γ)` (`Polynomial.IsRootQuotient`)
of a polynomial `z` attached to the characteristic polynomial of `γ`; the element `u` records where
this is required, with the conditions multiplied by `u` or by `1 - u`.

## Main definitions

* `Matrix.unitaryMap σ hσ`: `σ` applied to the entries of a unitary matrix.
* `Matrix.IsNormRoot n σ q u D P z`: `z` is a norm root for `P`: `(1 - u) • z = (1 - u) • 1`, and
  for every unitary `γ` with characteristic polynomial `P`, the determinant of `z(B)` lies in
  `D ≤ Rˣ` at every square matrix root `B` of `P`, and `1 + u • (γ - 1)` is a root quotient at `γ`
  of the twisted norm of `z` under `σ` on coefficients.
* `Matrix.IsMatchingPair hσ q u D j K f φ`: the functions `f` on `A` and `φ` on the unitary group
  match: `φ` is invariant under the twisted conjugation `δ ↦ k⁻¹ * δ * σ(k)` by `K`, and every
  `σ`-fixed characteristic polynomial of some `j g` with `f g ≠ 0` or of some `N δ` with
  `φ δ ≠ 0` has a norm root `z` whose root quotients `a` compare `f` and `φ`.
* `Matrix.idempotentCut he`: for an idempotent `e`, the multiplicative map
  `g ↦ e • g + (1 - e) • 1`, which is `g` where `e` is `1` and `1` where `e` is `0`.
* `Matrix.unitaryCuts hu`: the cuts at `u` (index `true`) and at `1 - u` (index `false`) of a
  unitary matrix. The cocycles of a subgroup `K` split on the support of `u` when
  `MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) (unitaryMap σ hσ) q {true} K`, which
  `Matrix.twistedCocycleSplitsOn_unitaryCuts_iff` unfolds.

## Provenance

Ported from `New.IsNormRoot`, `New.IsMatchingPair` and `New.CocyclesSplit` in
`src/Lib/GaloisRep/BaseChange/Defs.lean` of the Riemann Hypothesis repository
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0,
descended from <https://github.com/lsernau/grh-lean>). Here the unitary group is `unitary` of the
matrix ring, the values of `f` and `φ` lie in any type with a zero, and the split cocycles are an
instance of `MonoidHom.TwistedCocycleSplitsOn`.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- For an idempotent `e`, the **cut** `g ↦ e • g + (1 - e) • 1` of square matrices, a
multiplicative map that is `g` where `e` is `1` and `1` where `e` is `0`. -/
def idempotentCut {e : R} (he : IsIdempotentElem e) : Matrix n n R →* Matrix n n R where
  toFun g := e • g + (1 - e) • 1
  map_one' := by rw [← add_smul, add_sub_cancel, one_smul]
  map_mul' g h := by
    have h₁ : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have h₂ : (1 - e) * e = 0 := by rw [mul_comm, h₁]
    simp only [add_mul, mul_add, smul_mul_smul_comm, he.eq, he.one_sub.eq, h₁, h₂, zero_smul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

/-- The cut of `g` at `e` is `e • g + (1 - e) • 1`. -/
theorem idempotentCut_apply {e : R} (he : IsIdempotentElem e) (g : Matrix n n R) :
    idempotentCut he g = e • g + (1 - e) • 1 :=
  rfl

/-- The cut of `g` at the idempotent `e` is `1` exactly when `e • g = e • 1`. -/
theorem idempotentCut_eq_one_iff {e : R} (he : IsIdempotentElem e) {g : Matrix n n R} :
    idempotentCut he g = 1 ↔ e • g = e • 1 := by
  rw [idempotentCut_apply, sub_smul, one_smul, ← add_sub_assoc, sub_eq_iff_eq_add,
    add_comm 1, add_left_inj]

variable [StarRing R]

/-- A ring endomorphism `σ` of `R` commuting with `star`, applied to the entries of a unitary
matrix. -/
def unitaryMap (σ : R →+* R) (hσ : ∀ x, σ (star x) = star (σ x)) :
    unitary (Matrix n n R) →* unitary (Matrix n n R) :=
  let f : Matrix n n R →⋆* Matrix n n R :=
    { toMonoidHom := (RingHom.mapMatrix (m := n) σ).toMonoidHom
      map_star' := fun M ↦ by
        simp [star_eq_conjTranspose, conjTranspose_map σ hσ] }
  (Unitary.map f).toMonoidHom

/-- The matrix of `unitaryMap σ hσ g` is `g` with `σ` applied to its entries. -/
@[simp]
theorem coe_unitaryMap (σ : R →+* R) (hσ : ∀ x, σ (star x) = star (σ x))
    (g : unitary (Matrix n n R)) :
    (unitaryMap σ hσ g : Matrix n n R) = (g : Matrix n n R).map σ :=
  (rfl)

variable (n) in
/-- `z` is a **norm root** for `P`, with `σ`, the length `q`, `u` and `D ≤ Rˣ`, if
`(1 - u) • z = (1 - u) • 1`, and every unitary `γ` with characteristic polynomial `P` has:
`det z(B)` is the value of a unit in `D` for every square matrix `B` with `P(B) = 0`, and
`1 + u • (γ - 1)` is a root quotient at `γ` of the twisted norm of length `q` of `z` under `σ` on
coefficients. -/
def IsNormRoot (σ : R →+* R) (q : ℕ) (u : R) (D : Subgroup Rˣ) (P z : R[X]) : Prop :=
  (1 - u) • z = (1 - u) • 1 ∧
  ∀ γ : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
    (∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) R), aeval B P = 0 →
      ∃ d ∈ D, (d : R) = (aeval B z).det) ∧
    IsRootQuotient (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z)
      (γ : Matrix n n R) (1 + u • ((γ : Matrix n n R) - 1))

/-- The functions `f` on `A` and `φ` on the unitary group form a **matching pair**, for
`j : A → unitary (Matrix n n R)`, a subgroup `K`, the twisted norm `N` of length `q` of
`unitaryMap σ hσ`, `u` and `D`, if `φ` is invariant under `δ ↦ k⁻¹ * δ * σ(k)` for `k ∈ K`, and
every `σ`-fixed characteristic polynomial `P` of some `j g` with `f g ≠ 0` or of some `N δ` with
`φ δ ≠ 0` has a norm root `z` (`Matrix.IsNormRoot`) such that for all unitary `γ` with
characteristic polynomial `P` and every unitary root quotient `a` of `u • z` at `γ`: `f g = φ a`
whenever `j g = γ = N a`, and `a⁻¹ * δ ∈ K` whenever `N δ = γ` and `φ δ ≠ 0`. -/
def IsMatchingPair {σ : R →+* R} (hσ : ∀ x, σ (star x) = star (σ x)) (q : ℕ) (u : R)
    (D : Subgroup Rˣ) {A M : Type*} [Zero M] (j : A → unitary (Matrix n n R))
    (K : Subgroup (unitary (Matrix n n R))) (f : A → M) (φ : unitary (Matrix n n R) → M) :
    Prop :=
  (∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ) ∧
  ∀ P ∈ (fun g : unitary (Matrix n n R) ↦ (g : Matrix n n R).charpoly) ''
      (j '' Function.support f ∪ (unitaryMap σ hσ).twistedNorm q '' Function.support φ),
    P.map σ = P → ∃ z : R[X], IsNormRoot n σ q u D P z ∧
      ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
        IsRootQuotient (u • z) (γ : Matrix n n R) (a : Matrix n n R) →
        (∀ g, j g = γ → (unitaryMap σ hσ).twistedNorm q a = γ → f g = φ a) ∧
        ∀ δ, (unitaryMap σ hσ).twistedNorm q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K


/-- The cuts of a unitary matrix at the idempotent `u` (index `true`) and at `1 - u` (index
`false`). -/
def unitaryCuts {u : R} (hu : IsIdempotentElem u) (b : Bool) :
    unitary (Matrix n n R) →* Matrix n n R :=
  (cond b (idempotentCut hu) (idempotentCut hu.one_sub)).comp (Submonoid.subtype _)

/-- The cocycles of `K` **split on the support of the idempotent `u`** when every `s ∈ K` of
twisted norm `1` has some `t ∈ K` that is `1` off the support of `u` and with
`t⁻¹ * s * σ(t) = 1` on it. -/
theorem twistedCocycleSplitsOn_unitaryCuts_iff {u : R} (hu : IsIdempotentElem u)
    {τ : unitary (Matrix n n R) →* unitary (Matrix n n R)} {q : ℕ}
    {K : Subgroup (unitary (Matrix n n R))} :
    MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) τ q {true} K ↔
      ∀ s ∈ K, τ.twistedNorm q s = 1 → ∃ t ∈ K,
        (1 - u) • (t : Matrix n n R) = (1 - u) • 1 ∧
        u • ((t⁻¹ * s * τ t : unitary (Matrix n n R)) : Matrix n n R) = u • 1 := by
  have h_compl : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  simp only [MonoidHom.twistedCocycleSplitsOn_iff, MonoidHom.mem_kerOn, h_compl,
    Set.mem_singleton_iff, forall_eq, unitaryCuts, MonoidHom.comp_apply, Bool.cond_true,
    Bool.cond_false, Submonoid.coe_subtype, idempotentCut_eq_one_iff]

end Matrix
