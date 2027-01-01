/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The quotient of the general linear group by the upper-unitriangular matrices

For a ring `R` this file introduces the quotient `Uₘ(R) \ GLₘ(R)` by left multiplication. Over a
division ring `K` it splits off the last row: a coset in `Uₙ₊₁(K) \ GLₙ₊₁(K)` is given by its last
row, a nonzero vector `ξ`, and a coset in `Uₙ(K) \ GLₙ(K)`.

## Main definitions

* `TauCeti.UpperUnitriangularQuotient`: the quotient `Uₘ(R) \ GLₘ(R)`.
* `TauCeti.UpperUnitriangularQuotient.lastRowEquiv`: the bijection of
  `Uₙ(K) \ GLₙ(K) × {ξ ≠ 0}` with `Uₙ₊₁(K) \ GLₙ₊₁(K)` for a choice of matrices with last row `ξ`.

## Main results

* `TauCeti.UpperUnitriangularQuotient.out_mk_of_subsingleton`: for `m` with at most one element, the
  representative of a coset is its only element.
* `TauCeti.UpperUnitriangularQuotient.mk_eq_mk_iff`: `x` and `y` have the same coset exactly when
  `x = u y` for an upper-unitriangular `u`.
* `TauCeti.UpperUnitriangularQuotient.apply_leftCornerGL_map_zero_mul_eq_of_mk_eq`: for a function
  `F` on `GLₙ₊₁(S)` invariant under the upper-unitriangular matrices over `R`, the value
  `F ([[γ, 0], [0, 1]] g)` depends only on the coset of `γ` in `Uₙ(R) \ GLₙ(R)`.
-/

public section

open Matrix

namespace TauCeti

section Quotient

variable (m : Type*) [Fintype m] [LinearOrder m] (R : Type*) [Ring R]

/-- The quotient `Uₘ(R) \ GLₘ(R)`: the orbits of the upper-unitriangular matrices acting by left
multiplication. `GLₘ(R)` acts on it by right translation, `U x ↦ U (x g)`, written
`MulOpposite.op g • q`. -/
abbrev UpperUnitriangularQuotient : Type _ :=
  MulAction.orbitRel.Quotient (upperUnitriangularGroup m R) (GL m R)

end Quotient

/-- If `m` has at most one element, then `Uₘ(R)` is trivial, and the representative of a coset is
its only element. -/
@[simp]
theorem UpperUnitriangularQuotient.out_mk_of_subsingleton {m R : Type*} [Fintype m]
    [LinearOrder m] [Subsingleton m] [Ring R] (g : GL m R) :
    (Quotient.mk _ g : UpperUnitriangularQuotient m R).out = g := by
  have : Subsingleton (upperUnitriangularGroup m R) :=
    ⟨fun u v ↦ UpperUnitriangularGroup.ext fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne⟩
  have h := Setoid.le_def.1 (MulAction.orbitRel_of_subsingleton
    (G := upperUnitriangularGroup m R) (X := GL m R)).le (Quotient.mk_out g)
  rwa [Setoid.bot_def] at h

namespace UpperUnitriangularQuotient

/-- The classes of `x` and `y` in `Uₘ(R) \ GLₘ(R)` agree exactly when `x = u y` for an
upper-unitriangular matrix `u`. -/
theorem mk_eq_mk_iff {m R : Type*} [Fintype m] [LinearOrder m] [Ring R] {x y : GL m R} :
    (Quotient.mk _ x : UpperUnitriangularQuotient m R) = Quotient.mk _ y ↔
      ∃ u ∈ upperUnitriangularGroup m R, u * y = x := by
  rw [eq_comm, MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq, Subtype.exists]
  simp only [exists_prop, Subgroup.smul_def, smul_eq_mul]

/-- Let `f : R → S` be a ring homomorphism, and let `F` be a function on `GLₙ₊₁(S)` left invariant
under the images of the upper-unitriangular matrices over `R`. Then `F ([[γ, 0], [0, 1]] g)`, for
`γ ∈ GLₙ(R)`, depends only on the coset of `γ` in `Uₙ(R) \ GLₙ(R)`. -/
theorem apply_leftCornerGL_map_zero_mul_eq_of_mk_eq {R S X : Type*} [CommRing R] [CommRing S]
    {n : ℕ} {f : R →+* S} {F : GL (Fin (n + 1)) S → X}
    (hF : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) g,
      F (UpperUnitriangularGroup.map f u * g) = F g) {γ δ : GL (Fin n) R}
    (h : (Quotient.mk _ γ : UpperUnitriangularQuotient (Fin n) R) = Quotient.mk _ δ)
    (g : GL (Fin (n + 1)) S) :
    F (leftCornerGL (GeneralLinearGroup.map f γ) 0 * g) =
      F (leftCornerGL (GeneralLinearGroup.map f δ) 0 * g) := by
  obtain ⟨u, hu, rfl⟩ := mk_eq_mk_iff.1 h
  rw [← hF (UpperUnitriangularGroup.lastColumnEquiv (⟨u, hu⟩, 0))
    (leftCornerGL (GeneralLinearGroup.map f δ) 0 * g), ← mul_assoc]
  simp [Function.comp_def, ← Pi.zero_def]

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- **Splitting off the last row.** Let `s ξ ∈ GLₙ₊₁(K)` be a matrix with last row `ξ`, for every
nonzero vector `ξ`. Then `(δ, ξ) ↦ [[δ, 0], [0, 1]] s ξ` induces a bijection of
`Uₙ(K) \ GLₙ(K) × {ξ ≠ 0}` with `Uₙ₊₁(K) \ GLₙ₊₁(K)`. -/
noncomputable def lastRowEquiv (s : {ξ : Fin (n + 1) → K // ξ ≠ 0} → GL (Fin (n + 1)) K)
    (hs : ∀ ξ, (s ξ).val.row (Fin.last n) = ξ) :
    UpperUnitriangularQuotient (Fin n) K × {ξ : Fin (n + 1) → K // ξ ≠ 0} ≃
      UpperUnitriangularQuotient (Fin (n + 1)) K :=
  .ofBijective (fun p ↦ Quotient.map (fun δ ↦ leftCornerGL δ 0 * s p.2) (fun x y h ↦ by
      obtain ⟨u, hu, rfl⟩ := mk_eq_mk_iff.1 (Quotient.sound h)
      exact Quotient.exact <| mk_eq_mk_iff.2 ⟨leftCornerGL u 0,
        leftCornerGL_mem_upperUnitriangularGroup_iff.2 hu, by simp [← mul_assoc]⟩) p.1) <| by
    constructor
    · rintro ⟨p, ξ⟩ ⟨q, η⟩ h
      induction p using Quotient.inductionOn with | h x => ?_
      induction q using Quotient.inductionOn with | h y => ?_
      obtain ⟨u, hu, h⟩ := mk_eq_mk_iff.1 h
      obtain ⟨⟨v, z⟩, hv⟩ := UpperUnitriangularGroup.lastColumnEquiv.surjective ⟨u, hu⟩
      obtain rfl : leftCornerGL v z = u := by
        rw [← UpperUnitriangularGroup.coe_lastColumnEquiv (v, z), hv]
      obtain rfl : ξ = η := Subtype.ext <| funext fun j ↦ by
        have := congrArg (fun g : GL (Fin (n + 1)) K ↦ g.val.row (Fin.last n) j) h.symm
        simp only [← mul_assoc, leftCornerGL_mul_leftCornerGL, Units.val_mul, Matrix.row_apply,
          coe_leftCornerGL_mul_apply_last] at this
        simpa only [Matrix.row_apply, ← hs] using this
      rw [← mul_assoc, mul_left_inj, leftCornerGL_mul_leftCornerGL, leftCornerGL_inj] at h
      exact Prod.ext (mk_eq_mk_iff.2 ⟨v, v.property, h.1⟩) rfl
    · intro q
      induction q using Quotient.inductionOn with | h x => ?_
      have hx : x.val.row (Fin.last n) ≠ 0 :=
        (linearIndependent_rows_of_isUnit x.isUnit).ne_zero (Fin.last n)
      obtain ⟨⟨a, y⟩, h⟩ := (mem_range_uncurry_leftCornerGL_iff
        (g := x * (s ⟨_, hx⟩)⁻¹)).2 fun j ↦ by
          rw [Units.val_mul, ← (s ⟨_, hx⟩).mul_inv]
          exact congrArg (· ⬝ᵥ _) (hs ⟨_, hx⟩).symm
      refine ⟨(Quotient.mk _ a, ⟨_, hx⟩), mk_eq_mk_iff.2 ⟨leftCornerGL 1 (-y),
        leftCornerGL_mem_upperUnitriangularGroup_iff.2 (one_mem _), ?_⟩⟩
      rw [eq_mul_inv_iff_mul_eq, Function.uncurry_apply_pair] at h
      exact (congrArg _ h.symm).trans (by simp [← mul_assoc])

/-- The coset of `[[δ, 0], [0, 1]] s ξ` corresponds to the coset of `δ` and the row `ξ`. -/
@[simp]
theorem lastRowEquiv_mk (s : {ξ : Fin (n + 1) → K // ξ ≠ 0} → GL (Fin (n + 1)) K)
    (hs : ∀ ξ, (s ξ).val.row (Fin.last n) = ξ) (δ : GL (Fin n) K)
    (ξ : {ξ : Fin (n + 1) → K // ξ ≠ 0}) :
    lastRowEquiv s hs (Quotient.mk _ δ, ξ) = Quotient.mk _ (leftCornerGL δ 0 * s ξ) :=
  (rfl)

end UpperUnitriangularQuotient

end TauCeti
