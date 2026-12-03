/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic

/-!
# Weighted coset sums supported on integral frames

A frame over an ambient ring can often be made split integral by a change of basis. A
weighted sum over changes of basis modulo the integral general linear group, with data
supported on split integral frames, then has at most one nonzero term. This statement
keeps the original representative of that coset, so it needs no covariance of the data.
-/

public section

namespace Matrix

open TauCeti (unimodularFrames mem_unimodularFrames_iff)

/-- If `X * u` is split integral, a weighted sum of evaluations at `X * r q` with support
on split integral frames reduces to the term for the coset of `u`. In addition, the frame
at the chosen representative of that coset is split integral. -/
theorem exists_mem_unimodularFrames_and_finsum_eq
    {A m n C : Type*} [CommRing A] [Fintype m] [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring C]
    (X : Matrix m n A) (O : Subring A)
    {r : GL n A ⧸ (GeneralLinearGroup.map O.subtype).range → GL n A}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (w : GL n A → C) (f : Matrix m n A → C)
    (hf : ∀ Z, f Z ≠ 0 → ∃ Y ∈ unimodularFrames O m n, Y.map O.subtype = Z)
    (u : GL n A) {Y : Matrix m n O} (hY : Y ∈ unimodularFrames O m n)
    (hXu : Y.map O.subtype = X * u.val) :
    ∃ Z ∈ unimodularFrames O m n,
      Z.map O.subtype = X * (r (QuotientGroup.mk u)).val ∧
      (∑ᶠ q, w (r q) * f (X * (r q).val)) = w (r (QuotientGroup.mk u)) * f (Z.map O.subtype) := by
  let q₀ : GL n A ⧸ (GeneralLinearGroup.map O.subtype).range := QuotientGroup.mk u
  obtain ⟨g, hg⟩ := QuotientGroup.eq.mp ((hr q₀).symm :
    QuotientGroup.mk u = QuotientGroup.mk (r q₀))
  have he : u * GeneralLinearGroup.map O.subtype g = r q₀ := by
    rw [hg, mul_inv_cancel_left]
  let Z := Y * g.val
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hY
  have hZ : (g⁻¹).val * L * Z = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L Y, hL, Matrix.one_mul, Units.inv_mul]
  have hZX : Z.map O.subtype = X * (r q₀).val := by
    rw [← he, Units.val_mul, ← Matrix.mul_assoc, ← hXu, Matrix.map_mul]
    rfl
  refine ⟨Z, mem_unimodularFrames_iff.mpr ⟨_, hZ⟩, hZX, ?_⟩
  rw [hZX]
  apply finsum_eq_single _ q₀
  intro q hq
  by_contra hne
  obtain ⟨Y', hY', hYX⟩ := hf (X * (r q).val) fun h ↦
    hne ((congrArg (w (r q) * ·) h).trans (mul_zero _))
  obtain ⟨L', hL'⟩ := mem_unimodularFrames_iff.mp hY'
  -- The integral transition matrices are inverse since both frames split over `O`.
  have transition {U V : Matrix m n O} {K : Matrix n m O} {g₁ g₂ : GL n A}
      (hK : K * U = 1) (hU : U.map O.subtype = X * g₁.val)
      (hV : V.map O.subtype = X * g₂.val) : (K * V).map O.subtype = (g₁⁻¹ * g₂).val := by
    have hl : K.map O.subtype * U.map O.subtype = 1 := by
      rw [← Matrix.map_mul, hK, Matrix.map_one _ (map_zero _) (map_one _)]
    have hUV : V.map O.subtype = U.map O.subtype * (g₁⁻¹ * g₂).val := by
      rw [hV, hU, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel_left]
    rw [Matrix.map_mul, hUV, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  have hab := transition hL hXu hYX
  have hba := transition hL' hYX hXu
  let v : GL n O := ⟨L * Y', L' * Y,
    Matrix.map_injective O.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, hab, hba, ← Units.val_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
      simp),
    Matrix.map_injective O.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, hba, hab, ← Units.val_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
      simp)⟩
  have hv : u⁻¹ * r q ∈ (GeneralLinearGroup.map O.subtype).range := ⟨v, Units.ext hab⟩
  exact hq ((hr q).symm.trans (QuotientGroup.eq.mpr hv).symm)

end Matrix
