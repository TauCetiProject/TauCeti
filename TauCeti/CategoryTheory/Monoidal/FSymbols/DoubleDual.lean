/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Duality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Rotation
import TauCeti.CategoryTheory.Monoidal.Rigid.SplitSimpleFamily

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
* `TauCeti.FSymbols.IsDuality.doubleDual_self_bar_unit`: `D^{aā}_u = 1`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, eq. (186), p. 74, for the scalar `s_a`, and §E.2.3, eq. (197), p. 77, for the
  maps that raise or lower one index of a fusion space, both over `ℂ`.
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

/-- The matrix `Ρ^{abc}` in terms of `TauCeti.PreFSymbols.rotation`. The indices `i₀` and `k₀` are
arbitrary, because the fusion spaces have rank one. -/
theorem rotation_eq_smul {a a' c c' : ι} (ha : bar a = a') (hc : bar c = c') (b : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) :
    h.rotation ha hc b = (↑(h.scalar a')⁻¹ : R) • P.rotation a a' b c c' i₀ k₀ := by
  subst ha hc
  obtain rfl : i₀ = ⟨0, h.N_bar_self_unit_pos rfl⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (i₀.isLt.trans_eq (h.N_bar_self_unit a)))
  obtain rfl : k₀ = ⟨0, h.N_self_bar_unit_pos rfl⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (k₀.isLt.trans_eq (h.N_self_bar_unit c)))
  rw [rotation]

/-- The entries of `Ρ^{abc}`. -/
theorem rotation_apply {a a' c c' : ι} (ha : bar a = a') (hc : bar c = c') (b : ι)
    (i₀ : Fin (N.N a' a N.unit)) (k₀ : Fin (N.N c c' N.unit)) (i : Fin (N.N a b c))
    (m : Fin (N.N b c' a')) :
    h.rotation ha hc b i m = (↑(h.scalar a')⁻¹ : R) * ∑ k : Fin (N.N a' c b),
      P.Finv a' a b b ⟨c, i, k⟩ ⟨N.unit, i₀, N.unitLeft b⟩ *
        P.Finv a' c c' a' ⟨N.unit, k₀, N.unitRight a'⟩ ⟨b, k, m⟩ := by
  rw [h.rotation_eq_smul ha hc b i₀ k₀, Matrix.smul_apply, PreFSymbols.rotation_apply, smul_eq_mul]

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
  refine (hS.rightMate_rightMate_eq_smul_rotate_rotate_rotate (h.pairing φ hS hP rfl)
    (h.pairing φ hS hP (h.involutive a)) (h.pairing φ hS hP rfl)
    (h.pairing φ hS hP (h.involutive b)) (h.pairing φ hS hP rfl)
    (h.pairing φ hS hP (h.involutive c))
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _)
    (h.pairing_coevaluation_comp_evaluation φ hS hP _ _) _).trans ?_
  rw [h.rotate_basis φ hS hP rfl (h.involutive a) rfl (h.involutive c), rotate_sum]
  simp only [h.rotate_basis φ hS hP rfl (h.involutive b) (h.involutive a) rfl, rotate_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply]
  rw [rotate_sum]
  simp only [h.rotate_basis φ hS hP (h.involutive c) rfl (h.involutive b) rfl, rotate_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, doubleDual_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum, mul_assoc]

include φ hS hP in
/-- The double dual of `φ^{aā→u}` is itself, for a category with F-symbols `P`. -/
private theorem doubleDual_self_bar_unit_of_fusionBasis (a : ι) :
    h.doubleDual a (bar a) N.unit = 1 := by
  have hu := h.bar_unit
  refine Matrix.ext fun i k ↦ ?_
  let p := h.pairing φ hS hP (rfl : bar a = bar a)
  let p' := h.pairing φ hS hP (h.involutive a)
  let q := h.pairing φ hS hP hu
  have hi : φ.basis a (bar a) N.unit i = ε_ (S (bar a)) (S a) ≫ φ.unitIso.hom := by
    rw [h.pairing_evaluation φ hS hP (h.involutive a) i, φ.evaluation_def, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hq : ε_ (S N.unit) (S N.unit) = φ.unitIso.inv ▷ S N.unit ≫ (λ_ _).hom ≫ φ.unitIso.inv := by
    refine (h.pairing_evaluation φ hS hP hu (N.unitLeft N.unit)).trans ?_
    rw [φ.evaluation_def, φ.basis_unitLeft, Category.assoc]
  -- The unit isomorphism is compatible with the pairings, and evaluations are dual to
  -- coevaluations.
  have hunit : rightMate exactPairingUnit q φ.unitIso.hom = φ.unitIso.inv := by
    refine @rightHom_ext C _ _ _ _ _ exactPairingUnit _ _ ?_
    rw [rightMate_comp_evaluation, hq, TauCeti.ExactPairing.unit_evaluation,
      whisker_exchange_assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id,
      unitors_equal]
  have hunit' : rightMate q exactPairingUnit φ.unitIso.inv = φ.unitIso.hom := by
    refine @rightHom_ext C _ _ _ _ _ q _ _ ?_
    rw [rightMate_comp_evaluation, hq, TauCeti.ExactPairing.unit_evaluation,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      ← unitors_equal, leftUnitor_naturality]
  have hε : rightMate (@tensor C _ _ _ _ _ _ p p') exactPairingUnit (ε_ (S (bar a)) (S a)) =
      η_ (S a) (S (bar a)) := rightMate_evaluation p' p
  have hη : rightMate exactPairingUnit (@tensor C _ _ _ _ _ _ p p') (η_ (S a) (S (bar a))) =
      ε_ (S (bar a)) (S a) := rightMate_coevaluation p p'
  have key := h.rightMate_rightMate_basis φ hS hP rfl (h.involutive a) (h.involutive a) rfl hu hu i
  rw [hi, comp_rightMate _ exactPairingUnit, comp_rightMate _ exactPairingUnit,
    hε, hη, hunit, hunit'] at key
  have key' := congrArg (fun f ↦ (φ.basis a (bar a) N.unit).repr f k) (hi.trans key)
  simpa only [Basis.repr_sum_self, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply,
    @eq_comm _ i k] using key'.symm

end TauCeti.FSymbols.IsDuality

namespace TauCeti.FSymbols.IsDuality

variable {R : Type w} [CommRing R] {ι : Type u'} [Fintype ι] [DecidableEq ι]
  {N : FusionRules ι} {P : FSymbols R N} {bar : ι → ι} (h : P.IsDuality bar)

/-- `D^{aā}_u = 1`. -/
@[simp]
theorem doubleDual_self_bar_unit (a : ι) :
    h.doubleDual a (bar a) N.unit = 1 :=
  h.doubleDual_self_bar_unit_of_fusionBasis P.standardFusionBasis Model.isSplitSimpleFamily_simple
    P.standardFusionBasis_fSymbols a

end TauCeti.FSymbols.IsDuality
