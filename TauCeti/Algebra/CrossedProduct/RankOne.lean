/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Rank one semilinear actions and coboundaries

Let a group `G` act on `L` by ring automorphisms `σ g`. Let `V` be an `L`-space of
dimension one. Let `φ g` be `σ g`-semilinear maps with `φ 1 = id` and
`φ g (φ h v) = c g h • φ (g * h) v`. Such maps exist exactly when `c` is a coboundary.

The forward direction chooses a nonzero vector and reads off scalar coefficients.
The reverse direction acts on `L` by `λ ↦ x g * σ g λ`.

## Main results

* `TauCeti.exists_semilinearAction_one_iff_coboundary`: the rank one criterion.

## References

* A. Coste, T. Gannon and P. Ruelle, *Finite Group Modular Data* (2000), §5.1.
-/

public section

open Module

namespace TauCeti

universe u

variable {G : Type*} [Group G] {L : Type u} [Field L]

/-- A one-dimensional semilinear action with law `c` exists if and only if `c` is a coboundary
of a unit-valued function `x` with `x 1 = 1`. -/
theorem exists_semilinearAction_one_iff_coboundary
    (σ : G →* (L ≃+* L)) (c : G → G → Lˣ) :
    (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module L V)
        (φ : ∀ g : G, V →ₛₗ[(σ g).toRingHom] V),
          finrank L V = 1 ∧ (∀ v, φ 1 v = v) ∧
            ∀ g h v, φ g (φ h v) = (c g h : L) • φ (g * h) v) ↔
      ∃ x : G → Lˣ, x 1 = 1 ∧
        ∀ g h, (c g h : L) = (x g : L) * σ g (x h : L) * (x (g * h) : L)⁻¹ := by
  constructor
  · rintro ⟨V, _, _, φ, hrank, hid, hlaw⟩
    have : Module.Free L V := inferInstance
    obtain ⟨e, he0, hspan⟩ := finrank_eq_one_iff'.mp hrank
    -- Scalars cancel against the nonzero vector `e`. Only field arithmetic is used.
    have cancel : ∀ a b : L, a • e = b • e → a = b := by
      intro a b h
      by_contra hab
      apply he0
      have hc : a - b ≠ 0 := sub_ne_zero.mpr hab
      have h0 : (a - b) • e = 0 := by rw [sub_smul, h, sub_self]
      calc e = (a - b)⁻¹ • (a - b) • e := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = 0 := by rw [h0, smul_zero]
    choose a ha using fun g => hspan (φ g e)
    have hlaw' : ∀ g h, σ g (a h) * a g = (c g h : L) * a (g * h) := by
      intro g h
      refine cancel _ _ ?_
      calc (σ g (a h) * a g) • e = σ g (a h) • (a g • e) := (smul_smul _ _ _).symm
        _ = σ g (a h) • φ g e := by rw [ha g]
        _ = φ g (a h • e) := ((φ g).map_smulₛₗ (a h) e).symm
        _ = φ g (φ h e) := by rw [ha h]
        _ = (c g h : L) • φ (g * h) e := hlaw g h e
        _ = (c g h : L) • (a (g * h) • e) := by rw [ha (g * h)]
        _ = ((c g h : L) * a (g * h)) • e := smul_smul _ _ _
    have ha1 : a 1 = 1 := cancel _ _ (by rw [one_smul, ha 1, hid e])
    have hne : ∀ g, a g ≠ 0 := by
      intro g hg
      have h := hlaw' g g⁻¹
      rw [hg, mul_zero, mul_inv_cancel, ha1, mul_one] at h
      exact (c g g⁻¹).ne_zero h.symm
    have hcoc : ∀ g h, (c g h : L) = a g * σ g (a h) * (a (g * h))⁻¹ := by
      intro g h
      rw [mul_comm (a g) (σ g (a h)), hlaw' g h, mul_inv_cancel_right₀ (hne (g * h))]
    exact ⟨fun g => Units.mk0 (a g) (hne g), Units.ext (by simp [ha1]), fun g h => hcoc g h⟩
  · rintro ⟨x, hx1, hx⟩
    refine ⟨L, inferInstance, inferInstance, fun g => (x g : L) • (σ g).toRingHom.toSemilinearMap,
      (by simp), ?_, ?_⟩
    · intro v
      -- `change` unfolds the scalar multiple of the semilinear map, which `rw` cannot see.
      change (x 1 : L) * σ 1 v = v
      rw [hx1, Units.val_one, one_mul, map_one]
      rfl
    · intro g h v
      have hσ : ∀ l, σ (g * h) l = σ g (σ h l) := fun l =>
        DFunLike.congr_fun (map_mul σ g h) l
      have hB : (x (g * h) : L) ≠ 0 := Units.ne_zero _
      -- `change` unfolds the scalar multiples of the semilinear maps, which `rw` cannot see.
      change (x g : L) * σ g ((x h : L) * σ h v) =
        (c g h : L) • ((x (g * h) : L) * σ (g * h) v)
      rw [smul_eq_mul, hσ, map_mul, hx g h]
      simp only [mul_assoc, inv_mul_cancel_left₀ hB]

end TauCeti
