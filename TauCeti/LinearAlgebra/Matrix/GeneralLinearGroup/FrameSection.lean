/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.GroupTheory.Coset.Basic

/-!
# Local sections obtained by summing over changes of frame

A local section sums a column datum on `Xg` over left cosets `gH`, with a weight at `g`.
On data with finitely many contributing cosets, the section is additive. When the weight is a
character and the datum transforms by the inverse character under `H`, the sum is independent of
the representatives, and changes of frame act by the inverse character on the resulting section.
In the local field application, the subgroup is the integral general linear group and the character
is applied to determinants.

The local section is that of `New.localSection` in lsernau/grh-lean,
[`grh/src/New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

namespace Matrix

open GeneralLinearGroup

variable {R C m n : Type*} [Semiring R] [Fintype n] [DecidableEq n]

section Weighted

variable [AddCommMonoid C] [Mul C]

/-- The weighted coset sum of a datum at a frame. The weight need not be multiplicative.
The representatives are explicit so the same choice can be used for several data, even if
they are not covariant. -/
noncomputable def frameSection (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (w : GL n R → C) (Ψ : Matrix m n R → C) : C :=
  ∑ᶠ q, w (r q) * Ψ (X * (r q : Matrix n n R))

/-- Evaluate the local section as a weighted sum over the chosen representatives. -/
theorem frameSection_def (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (w : GL n R → C) (Ψ : Matrix m n R → C) :
    X.frameSection r w Ψ = ∑ᶠ q, w (r q) * Ψ (X * (r q : Matrix n n R)) :=
  (rfl)

end Weighted

/-- The section of the zero datum vanishes when left multiplication preserves zero. -/
@[simp] theorem frameSection_zero [AddCommMonoid C] [Mul C]
    (X : Matrix m n R) {H : Subgroup (GL n R)} (r : GL n R ⧸ H → GL n R)
    (w : GL n R → C) (hzero : ∀ c : C, c * 0 = 0) : X.frameSection r w 0 = 0 := by
  simp only [frameSection_def, Pi.zero_apply, hzero, finsum_zero]

/-- The section is additive when both weighted summands have finite support. -/
theorem frameSection_add [AddCommMonoid C] [Mul C] [LeftDistribClass C]
    (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (w : GL n R → C) {Φ Ψ : Matrix m n R → C}
    (hΦ : (Function.support fun q ↦ w (r q) * Φ (X * (r q : Matrix n n R))).Finite)
    (hΨ : (Function.support fun q ↦ w (r q) * Ψ (X * (r q : Matrix n n R))).Finite) :
    X.frameSection r w (Φ + Ψ) = X.frameSection r w Φ + X.frameSection r w Ψ := by
  simpa only [frameSection_def, Pi.add_apply, mul_add] using finsum_add_distrib hΦ hΨ

/-- The section commutes with scalar actions that distribute over addition and commute with
left multiplication, provided the weighted summand has finite support. -/
theorem frameSection_smul {S : Type*} [AddCommMonoid C] [Mul C]
    [DistribSMul S C] [SMulCommClass S C C] (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (w : GL n R → C) (c : S) {Ψ : Matrix m n R → C}
    (hΨ : (Function.support fun q ↦ w (r q) * Ψ (X * (r q : Matrix n n R))).Finite) :
    X.frameSection r w (c • Ψ) = c • X.frameSection r w Ψ := by
  simpa only [frameSection_def, Pi.smul_apply, mul_smul_comm] using (smul_finsum' c hΨ).symm

/-- With left-distributive multiplication, negating a datum negates its section regardless of
support. -/
theorem frameSection_neg [AddCommGroup C] [Mul C] [LeftDistribClass C]
    (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (w : GL n R → C) (Ψ : Matrix m n R → C) :
    X.frameSection r w (-Ψ) = -X.frameSection r w Ψ := by
  have h (a b : C) : a * -b = -(a * b) :=
    (AddMonoidHom.mk' (a * ·) (mul_add a)).map_neg b
  simp only [frameSection_def, Pi.neg_apply, h, finsum_neg_distrib]

/-- The section of a covariant datum is independent of the representatives. -/
theorem frameSection_congr_representatives [AddCommMonoid C] [Monoid C]
    (X : Matrix m n R) {H : Subgroup (GL n R)}
    (χ : GL n R →* C) (Ψ : Matrix m n R → C)
    (hΨ : ∀ (Y : Matrix m n R) (h : H), χ h * Ψ (Y * (h.val : Matrix n n R)) = Ψ Y)
    {r r' : GL n R ⧸ H → GL n R} (hr : ∀ q, (r q : GL n R ⧸ H) = q)
    (hr' : ∀ q, (r' q : GL n R ⧸ H) = q) :
    X.frameSection r χ Ψ = X.frameSection r' χ Ψ := by
  simp only [frameSection_def]
  apply finsum_congr
  intro q
  let h : H := ⟨(r q)⁻¹ * r' q, QuotientGroup.eq.mp ((hr q).trans (hr' q).symm)⟩
  have he : r q * h.val = r' q := mul_inv_cancel_left (r q) (r' q)
  rw [← he, map_mul, Units.val_mul, ← Matrix.mul_assoc, mul_assoc, hΨ]

variable [Semiring C]

/-- Changing the basis of the frame transforms its section by the inverse character. -/
theorem mul_frameSection_mul (X : Matrix m n R) {H : Subgroup (GL n R)}
    (χ : GL n R →* C) (Ψ : Matrix m n R → C)
    (hΨ : ∀ (Y : Matrix m n R) (h : H), χ h * Ψ (Y * (h.val : Matrix n n R)) = Ψ Y)
    {r : GL n R ⧸ H → GL n R} (hr : ∀ q, (r q : GL n R ⧸ H) = q) (k : GL n R) :
    χ k * (X * (k : Matrix n n R)).frameSection r χ Ψ = X.frameSection r χ Ψ := by
  rw [frameSection_congr_representatives (X * (k : Matrix n n R)) χ Ψ hΨ hr
    QuotientGroup.out_eq', frameSection_congr_representatives X χ Ψ hΨ hr
    QuotientGroup.out_eq', frameSection_def, frameSection_def]
  have hk : IsUnit (χ k) := (Group.isUnit k).map χ
  rw [← AddMonoidHom.coe_mulLeft, AddMonoidHom.map_finsum_of_injective _ hk.mul_right_injective]
  simpa only [AddMonoidHom.coe_mulLeft, map_mul, Units.val_mul, Matrix.mul_assoc, mul_assoc] using
    QuotientGroup.finsum_mulLeft_eq (K := H) k (fun g ↦ χ g * Ψ (X * (g : Matrix n n R)))
      fun g h hh ↦ by rw [map_mul, Units.val_mul, ← Matrix.mul_assoc, mul_assoc, hΨ _ ⟨h, hh⟩]

end Matrix
