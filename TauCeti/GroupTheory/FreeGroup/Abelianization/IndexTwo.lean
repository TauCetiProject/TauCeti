/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Representation

/-!
# Automorphisms of a free group preserving an index-two subgroup

For `v : ι → ℤ/2` let `U_v` be the kernel of the homomorphism `F_ι →* ℤ/2` sending the generator
`g_i` to `v i`. For `v ≠ 0` it is a subgroup of index two
(`TauCeti.FreeGroup.index_ker_lift_zmod_two`), and distinct `v` give distinct subgroups
(`TauCeti.FreeGroup.ker_lift_zmod_two_eq_iff`).

Whether an automorphism `γ` of `F_ι` maps `U_v` onto itself is decided by the abelianization
representation `B` alone: it does iff `v ᵥ* B₂(γ) = v`, where `B₂(γ)` is the reduction of `B(γ)`
modulo `2` (`TauCeti.FreeGroup.map_ker_lift_zmod_two_eq_iff`). Indeed `γ(U_v)` is the kernel of
`ψ_v ∘ γ⁻¹`, and automorphisms act on such homomorphisms through row vectors on the right
(`TauCeti.FreeGroup.lift_comp_mulAut`). This is the simplest case of computing the image under
`B` of the stabilizer of a finite-index subgroup of `F_ι`.

For the transvection `g_a ↦ g_a g_b ^ n` the criterion reads `v b * n = 0`
(`TauCeti.FreeGroup.map_ker_lift_zmod_two_nielsenMul_eq_iff`): for `ι = Fin 2` and `v = (1, 0)`,
`g₀ ↦ g₀ g₁` maps `U_v` onto itself and `g₁ ↦ g₁ g₀` does not. The answers would be swapped if
`B` recorded the images of the generators in its rows rather than its columns.

## Main results

* `TauCeti.FreeGroup.ker_lift_zmod_two_eq_iff`: `U_u = U_v` iff `u = v`.
* `TauCeti.FreeGroup.index_ker_lift_zmod_two`: `U_v` has index two for `v ≠ 0`.
* `TauCeti.FreeGroup.map_ker_lift_zmod_two_eq_iff`: `γ(U_v) = U_v` iff `v ᵥ* B₂(γ) = v`.
* `TauCeti.FreeGroup.map_ker_lift_zmod_two_nielsenMul_eq_iff`: the criterion for the
  transvection `g_a ↦ g_a g_b ^ n`.

## References

* J. Breitner, *Loop subgroups of `F_r` and the image of their stabilizer subgroups in
  `GL_r(ℤ)`*, Israel J. Math. 191 (2012), 545–557, for the images under `B` of stabilizers of
  finite-index subgroups.
-/

public section

open Matrix

namespace TauCeti.FreeGroup

open _root_.FreeGroup

variable {ι : Type*}

/-- The kernel of `g_i ↦ v i` in `ℤ/2` determines `v : ι → ℤ/2`. -/
theorem ker_lift_zmod_two_eq_iff {u v : ι → ZMod 2} :
    (lift fun i => Multiplicative.ofAdd (u i)).ker =
        (lift fun i => Multiplicative.ofAdd (v i)).ker ↔
      u = v := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
  -- `g_i` lies in the kernel of `g_k ↦ u k` iff `u i = 0`, and `ℤ/2` has one nonzero element.
  have hi := congr(FreeGroup.of i ∈ $h)
  simp only [MonoidHom.mem_ker, lift_apply_of, ofAdd_eq_one, eq_iff_iff] at hi
  revert hi
  generalize u i = a
  generalize v i = b
  revert a b
  decide

/-- For `v ≠ 0`, the kernel of `g_i ↦ v i` in `ℤ/2` has index two. -/
theorem index_ker_lift_zmod_two {v : ι → ZMod 2} (hv : v ≠ 0) :
    (lift fun i => Multiplicative.ofAdd (v i)).ker.index = 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hvi : v i = 1 := by
    have hi' : v i ≠ 0 := hi
    revert hi'
    generalize v i = c
    revert c
    decide
  have hsurj : Function.Surjective (lift fun i => Multiplicative.ofAdd (v i)) := by
    intro y
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective y
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨FreeGroup.of i, by simp [hvi]⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _ hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- **Automorphisms preserving an index-two subgroup.** An automorphism `γ` of `F_ι` maps the
kernel of `g_i ↦ v i` in `ℤ/2` onto itself iff `v ᵥ* B₂(γ) = v`, where `B₂(γ)` is the
abelianization matrix `autToGL γ` reduced modulo `2`. -/
theorem map_ker_lift_zmod_two_eq_iff [DecidableEq ι] [Fintype ι] (v : ι → ZMod 2)
    (γ : MulAut (_root_.FreeGroup ι)) :
    (lift fun i => Multiplicative.ofAdd (v i)).ker.map
        (γ : _root_.FreeGroup ι →* _root_.FreeGroup ι) =
        (lift fun i => Multiplicative.ofAdd (v i)).ker ↔
      v ᵥ* (autToGL γ : Matrix ι ι ℤ).map Int.cast = v := by
  -- `γ(U_v)` is the preimage of `U_v` under `γ⁻¹`, which is the kernel of `ψ_v ∘ γ⁻¹`.
  have hcomap : ∀ δ : MulAut (_root_.FreeGroup ι),
      (lift fun i => Multiplicative.ofAdd (v i)).ker.comap
          (δ : _root_.FreeGroup ι →* _root_.FreeGroup ι) =
        (lift fun i => Multiplicative.ofAdd (v i)).ker ↔
      v ᵥ* (autToGL δ : Matrix ι ι ℤ).map Int.cast = v := fun δ => by
    rw [MonoidHom.comap_ker, lift_comp_mulAut, ker_lift_zmod_two_eq_iff]
  -- Reduction modulo `2` of `B` is multiplicative.
  have hmul : ∀ δ ε : MulAut (_root_.FreeGroup ι),
      (autToGL (δ * ε) : Matrix ι ι ℤ).map (Int.cast : ℤ → ZMod 2) =
        (autToGL δ : Matrix ι ι ℤ).map Int.cast * (autToGL ε : Matrix ι ι ℤ).map Int.cast :=
    fun δ ε => by
      rw [_root_.map_mul, Units.val_mul]
      exact Matrix.map_mul (f := Int.castRingHom (ZMod 2))
  -- A vector fixed by `B₂(δ)` is fixed by `B₂(ε)` when `δ ε = 1`, since `B₂` is multiplicative.
  have hfix : ∀ δ ε : MulAut (_root_.FreeGroup ι), δ * ε = 1 →
      v ᵥ* (autToGL δ : Matrix ι ι ℤ).map Int.cast = v →
        v ᵥ* (autToGL ε : Matrix ι ι ℤ).map Int.cast = v := fun δ ε hδε h => by
    rw [← h, vecMul_vecMul, ← hmul, hδε, _root_.map_one, Units.val_one,
      Matrix.map_one _ Int.cast_zero Int.cast_one, vecMul_one, h]
  rw [Subgroup.map_equiv_eq_comap_symm, hcomap γ.symm]
  exact ⟨hfix _ _ (inv_mul_cancel γ), hfix _ _ (mul_inv_cancel γ)⟩

/-- The transvection `g_a ↦ g_a g_b ^ n` maps the kernel of `g_i ↦ v i` in `ℤ/2` onto itself iff
`v b * n = 0`. -/
theorem map_ker_lift_zmod_two_nielsenMul_eq_iff [Finite ι] (v : ι → ZMod 2) {a b : ι}
    (hab : a ≠ b) (n : ℤ) :
    (lift fun i => Multiplicative.ofAdd (v i)).ker.map
        (nielsenMul a b hab n : _root_.FreeGroup ι →* _root_.FreeGroup ι) =
        (lift fun i => Multiplicative.ofAdd (v i)).ker ↔
      v b * n = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [map_ker_lift_zmod_two_eq_iff, autToGL_nielsenMul, coe_transvectionUnit_eq_one_add_single,
    Matrix.map_add _ Int.cast_add, Matrix.map_one _ Int.cast_zero Int.cast_one, vecMul_add,
    vecMul_one, add_eq_left, funext_iff]
  refine ⟨fun h => by simpa [vecMul, dotProduct, single_apply] using h a, fun h k => ?_⟩
  simp [vecMul, dotProduct, single_apply, ite_and, h]

/-- For `v = (1, 0)` on `F_{Fin 2}`, the transvection `g₀ ↦ g₀ g₁` maps the kernel of
`g_i ↦ v i` onto itself. -/
example :
    (lift fun i => Multiplicative.ofAdd ((Pi.single 0 1 : Fin 2 → ZMod 2) i)).ker.map
        (nielsenMul (0 : Fin 2) 1 (by decide) 1 :
          _root_.FreeGroup (Fin 2) →* _root_.FreeGroup (Fin 2)) =
      (lift fun i => Multiplicative.ofAdd ((Pi.single 0 1 : Fin 2 → ZMod 2) i)).ker := by
  rw [map_ker_lift_zmod_two_nielsenMul_eq_iff]
  simp

/-- For `v = (1, 0)` on `F_{Fin 2}`, the transvection `g₁ ↦ g₁ g₀` does not map the kernel of
`g_i ↦ v i` onto itself. -/
example :
    (lift fun i => Multiplicative.ofAdd ((Pi.single 0 1 : Fin 2 → ZMod 2) i)).ker.map
        (nielsenMul (1 : Fin 2) 0 (by decide) 1 :
          _root_.FreeGroup (Fin 2) →* _root_.FreeGroup (Fin 2)) ≠
      (lift fun i => Multiplicative.ofAdd ((Pi.single 0 1 : Fin 2 → ZMod 2) i)).ker := by
  rw [Ne, map_ker_lift_zmod_two_nielsenMul_eq_iff]
  simp

end TauCeti.FreeGroup
