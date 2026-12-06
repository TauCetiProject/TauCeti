/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.FrameOrbit

/-!
# Local sections obtained by summing over changes of frame

For an open subgroup `H` of the general linear group, a local section sums a column datum on
`Xg` over left cosets `gH`, weighted by a character at `g`. A compactly supported datum on
split frames gives a finite sum. If the datum transforms by the inverse character under `H`,
the sum is independent of the representatives, and changes of frame act by the inverse
character on the resulting section. The subgroup in the local field application is the
integral general linear group, and the character is applied to determinants.

The local section is that of `New.localSection` in lsernau/grh-lean,
[`grh/src/New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

namespace Matrix

open GeneralLinearGroup Set

variable {R C m n : Type*} [Semiring R] [Semiring C] [Fintype n] [DecidableEq n]

/-- The character-weighted coset sum of a datum at a frame. The representatives are explicit
so the same choice can be used for several data, even if they are not covariant. -/
noncomputable def frameSection (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (χ : GL n R →* C) (Ψ : Matrix m n R → C) : C :=
  ∑ᶠ q, χ (r q) * Ψ (X * (r q : Matrix n n R))

/-- Evaluate the local section as a weighted sum over the chosen representatives. -/
theorem frameSection_def (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (χ : GL n R →* C) (Ψ : Matrix m n R → C) :
    X.frameSection r χ Ψ = ∑ᶠ q, χ (r q) * Ψ (X * (r q : Matrix n n R)) :=
  (rfl)

/-- The section of the zero datum is zero for every choice of representatives. -/
@[simp] theorem frameSection_zero (X : Matrix m n R) {H : Subgroup (GL n R)}
    (r : GL n R ⧸ H → GL n R) (χ : GL n R →* C) : X.frameSection r χ 0 = 0 := by
  simp [frameSection_def]

/-- The section of a covariant datum is independent of the representatives. -/
theorem frameSection_eq_of_representatives (X : Matrix m n R) {H : Subgroup (GL n R)}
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

/-- Changing the basis of the frame transforms its section by the inverse character. -/
theorem mul_frameSection (X : Matrix m n R) {H : Subgroup (GL n R)}
    (χ : GL n R →* C) (Ψ : Matrix m n R → C)
    (hΨ : ∀ (Y : Matrix m n R) (h : H), χ h * Ψ (Y * (h.val : Matrix n n R)) = Ψ Y)
    {r : GL n R ⧸ H → GL n R} (hr : ∀ q, (r q : GL n R ⧸ H) = q) (k : GL n R) :
    χ k * (X * (k : Matrix n n R)).frameSection r χ Ψ = X.frameSection r χ Ψ := by
  let e : (GL n R ⧸ H) ≃ (GL n R ⧸ H) := MulAction.toPerm k
  let r' : GL n R ⧸ H → GL n R := fun q ↦ k * r (e.symm q)
  have hr' (q : GL n R ⧸ H) : (r' q : GL n R ⧸ H) = q := by
    have hq : (r' q : GL n R ⧸ H) = k • (r (e.symm q) : GL n R ⧸ H) := (rfl)
    rw [hq, hr]
    exact e.apply_symm_apply q
  rw [frameSection_eq_of_representatives X χ Ψ hΨ hr hr']
  simp only [frameSection_def]
  rw [← finsum_comp_equiv e (f := fun q ↦ χ (r' q) * Ψ (X * (r' q : Matrix n n R)))]
  have hk : IsUnit (χ k) := (Group.isUnit k).map χ
  refine ((AddMonoidHom.mulLeft (χ k)).map_finsum_of_injective hk.mul_right_injective _).trans ?_
  apply finsum_congr
  intro q
  simp only [r', e.symm_apply_apply, map_mul, Units.val_mul, Matrix.mul_assoc, mul_assoc]
  rfl

/-- For an open subgroup, compact support in the split-frame locus ensures that only finitely
many cosets contribute. No covariance or choice of a particular set of representatives is
needed for this finiteness. -/
theorem finite_support_frameSection_summand
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [IsOpenUnits A] [Fintype m] (X : Matrix m n A) {H : Subgroup (GL n A)}
    (hH : IsOpen (H : Set (GL n A))) (χ : GL n A →* C) {Ψ : Matrix m n A → C}
    (hΨ : IsCompact (Function.support Ψ))
    (hsplit : ∀ Y ∈ Function.support Ψ, ∃ D : Matrix n m A, D * Y = 1)
    (r : GL n A ⧸ H → GL n A) (hr : ∀ q, (r q : GL n A ⧸ H) = q) :
    (Function.support fun q ↦ χ (r q) * Ψ (X * (r q : Matrix n n A))).Finite := by
  let K := (fun g : GL n A ↦ X * (g : Matrix n n A)) ⁻¹' Function.support Ψ
  have hK : IsCompact K := isCompact_preimage_mul_generalLinearGroup X hΨ hsplit
  have := QuotientGroup.discreteTopology hH
  refine (isCompact_iff_finite.mp (hK.image QuotientGroup.continuous_mk)).subset ?_
  intro q hq
  refine ⟨r q, ?_, hr q⟩
  exact fun (h : Ψ (X * (r q : Matrix n n A)) = 0) ↦ hq (by simp only [h, mul_zero])

end Matrix
