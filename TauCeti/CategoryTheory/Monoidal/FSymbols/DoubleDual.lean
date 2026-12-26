/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Rotation

/-!
# The matrix of the double dual on the fusion spaces

Let `P` be a system of F-symbols and `a ↦ ā` an involution of the labels that gives duals
(`TauCeti.FSymbols.IsDuality`). In a category with a fusion basis `φ` whose F-symbols are `P`, the
object `S ā` is a right dual of `S a` by the standard pairing, and `S a` one of `S ā`. So the double
right adjoint mate maps `S a ⊗ S b ⟶ S c` to itself. This file computes its matrix `D^{ab}_c` in the
basis `φ^{ab→c}`.

Write `a'`, `b'` and `c'` for the duals of `a`, `b` and `c`. With
`s_a = F^{āaā}_ā[(u, 0, 0), (u, 0, 0)]` and the matrix `Ρ^{abc}` of the rotation from
`S a ⊗ S b ⟶ S c` to `S b ⊗ S c' ⟶ S a'`, the formula is
`D^{ab}_c = (s_{a'} s_{b'} s_c) / (s_a s_b s_{c'}) • Ρ^{abc} * Ρ^{bc'a'} * Ρ^{c'ab'}`.

## Main definitions

* `TauCeti.FSymbols.IsDuality.rotation`: the matrices `Ρ^{abc}`.
* `TauCeti.FSymbols.IsDuality.doubleDual`: the matrices `D^{ab}_c`.

## Main results

* `TauCeti.FSymbols.IsDuality.rightMate_rightMate_basis`: `D^{ab}_c` is the matrix of the double
  right adjoint mate.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ExactPairing Module

universe w v u u'

namespace TauCeti.FSymbols.IsDuality

variable {R : Type w} [CommSemiring R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι} {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)

include h

/-- The matrix `Ρ^{abc}` of the rotation from `S a ⊗ S b ⟶ S c` to `S b ⊗ S c' ⟶ S a'`, for
the standard pairings. The labels `a'` and `c'` are the duals of `a` and `c`. -/
def rotation {a a' c c' : ι} (ha : bar a = a') (hc : bar c = c') (b : ι) :
    Matrix (Fin (N.N a b c)) (Fin (N.N b c' a')) R :=
  (↑(h.scalar a')⁻¹ : R) •
    P.rotation a a' b c c' ⟨0, h.N_bar_self_unit_pos ha⟩ ⟨0, h.N_self_bar_unit_pos hc⟩

/-- The entries of `Ρ^{abc}`. -/
theorem rotation_apply {a a' c c' : ι} (ha : bar a = a') (hc : bar c = c') (b : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) (i : Fin (N.N a b c))
    (m : Fin (N.N b c' a')) :
    h.rotation ha hc b i m = (↑(h.scalar a')⁻¹ : R) * ∑ k : Fin (N.N a' c b),
      P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ *
        P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩ := by
  subst ha hc
  obtain rfl : i₀ = ⟨0, h.N_bar_self_unit_pos rfl⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (i₀.isLt.trans_eq (h.N_bar_self_unit a)))
  obtain rfl : k₀ = ⟨0, h.N_self_bar_unit_pos rfl⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (k₀.isLt.trans_eq (h.N_self_bar_unit c)))
  rw [rotation, Matrix.smul_apply, PreFSymbols.rotation_apply, smul_eq_mul]

/-- The matrix `D^{ab}_c` of the double dual on `S a ⊗ S b ⟶ S c`:
`(s_{a'} s_{b'} s_c) / (s_a s_b s_{c'}) • Ρ^{abc} * Ρ^{bc'a'} * Ρ^{c'ab'}`, where `a'`, `b'` and
`c'` are the duals of `a`, `b` and `c`. -/
def doubleDual (a b c : ι) : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R :=
  (↑(h.scalar (bar a) * h.scalar (bar b) * h.scalar c *
      (h.scalar a * h.scalar b * h.scalar (bar c))⁻¹) : R) •
    (h.rotation (a := a) (c := c) rfl rfl b *
      h.rotation (a := b) (c := bar a) rfl (h.involutive a) (bar c) *
      h.rotation (a := bar c) (c := bar b) (h.involutive c) (h.involutive b) a)

/-- The definition of `D^{ab}_c`. -/
theorem doubleDual_eq (a b c : ι) :
    h.doubleDual a b c = (↑(h.scalar (bar a) * h.scalar (bar b) * h.scalar c *
        (h.scalar a * h.scalar b * h.scalar (bar c))⁻¹) : R) •
      (h.rotation (a := a) (c := c) rfl rfl b *
        h.rotation (a := b) (c := bar a) rfl (h.involutive a) (bar c) *
        h.rotation (a := bar c) (c := bar b) (h.involutive c) (h.involutive b) a) :=
  (rfl)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {S : ι → C} (φ : FusionBasis R S N) [HasFiniteBiproducts C]
variable (hS : IsSplitSimpleFamily R S) [MonoidalPreadditive C] [MonoidalLinear R C]
variable (hP : φ.fSymbols hS = P)

omit [Fintype ι] [DecidableEq ι] [HasFiniteBiproducts C] h in
private theorem rotate_sum_smul {X X' Y Z Z' : C} (pX : ExactPairing X' X)
    (pZ : ExactPairing Z' Z) {κ : Type*} [Fintype κ] (r : κ → R) (f : κ → (X ⊗ Y ⟶ Z)) :
    rotate pX pZ (∑ k, r k • f k) = ∑ k, r k • rotate pX pZ (f k) := by
  simp only [rotate_eq, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul]

/-- The rotation of `φ^{ab→c}_i` for the standard pairings is given by row `i` of `Ρ^{abc}`. -/
theorem rotate_basis {a a' c c' : ι} (ha : bar a = a') (ha' : bar a' = a) (hc : bar c = c')
    (hc' : bar c' = c) (b : ι) (i : Fin (N.N a b c)) :
    rotate (h.pairing φ hS hP ha') (h.pairing φ hS hP hc') (φ.basis a b c i) =
      ∑ m, h.rotation ha hc b i m • φ.basis b c' a' m := by
  rw [φ.rotate_basis hS ⟨0, h.N_bar_self_unit_pos ha⟩ ⟨0, h.N_self_bar_unit_pos hc⟩ _ _
    (h.pairing_coevaluation φ hS hP ha' _) (h.pairing_evaluation φ hS hP hc' _), hP,
    Finset.smul_sum]
  simp only [rotation, Matrix.smul_apply, smul_smul, smul_eq_mul]

/-- **The matrix of the double dual.** The double right adjoint mate of the basis vector
`φ^{ab→c}_i`, for the standard pairings and the tensor product pairings of `S a ⊗ S b` with
`S b' ⊗ S a'` and back, is `∑ k, D^{ab}_c[i, k] • φ^{ab→c}_k`. The labels `a'`, `b'` and `c'` are
the duals of `a`, `b` and `c`. -/
theorem rightMate_rightMate_basis {a a' b b' c c' : ι} (ha : bar a = a') (ha' : bar a' = a)
    (hb : bar b = b') (hb' : bar b' = b) (hc : bar c = c') (hc' : bar c' = c)
    (i : Fin (N.N a b c)) :
    rightMate (h.pairing φ hS hP hc')
        (@tensor C _ _ _ _ _ _ (h.pairing φ hS hP hb') (h.pairing φ hS hP ha'))
        (rightMate (@tensor C _ _ _ _ _ _ (h.pairing φ hS hP ha) (h.pairing φ hS hP hb))
          (h.pairing φ hS hP hc) (φ.basis a b c i)) =
      ∑ k, h.doubleDual a b c i k • φ.basis a b c k := by
  subst ha hb hc
  refine (φ.rightMate_rightMate_eq_smul_rotate hS (h.pairing φ hS hP rfl)
    (h.pairing φ hS hP (h.involutive a)) (h.pairing φ hS hP rfl)
    (h.pairing φ hS hP (h.involutive b)) (h.pairing φ hS hP rfl)
    (h.pairing φ hS hP (h.involutive c))
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _) _).trans ?_
  rw [h.rotate_basis φ hS hP rfl (h.involutive a) rfl (h.involutive c), rotate_sum_smul]
  simp only [h.rotate_basis φ hS hP rfl (h.involutive b) (h.involutive a) rfl, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply]
  rw [rotate_sum_smul]
  simp only [h.rotate_basis φ hS hP (h.involutive c) rfl (h.involutive b) rfl, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, doubleDual_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum, mul_assoc]

end TauCeti.FSymbols.IsDuality
