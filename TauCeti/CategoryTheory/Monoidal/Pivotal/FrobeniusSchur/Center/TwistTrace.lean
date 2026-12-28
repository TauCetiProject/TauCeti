/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Center.ZPow
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical.Basic
import TauCeti.CategoryTheory.Monoidal.Center.Encircle.Mate
import TauCeti.CategoryTheory.Monoidal.Center.Induction.Trace
import TauCeti.CategoryTheory.Monoidal.Center.Semisimple

/-!
# Frobenius–Schur indicators as traces of powers of the twist

Let `C` be a pivotal fusion category over an algebraically closed field `k`, let `V : C`, and let
`K(V)` be the object `⨁ S, S ⊗ V ⊗ Sᘁ` of the Drinfeld centre induced from `V`. This file proves

  `ptr(θ^n on K(V)) = ν_n(V) · dim C`

for every integer `n`, where `θ` is the twist of the centre, `ptr` is the left trace, and `ν_n(V)`
is the indicator `ν_{n,1}(V)` at the unit object of the centre. For `n > 0` it is the `n`-th
Frobenius–Schur indicator of `V`, and the formula is the theorem of Ng and Schauenburg, who state
it over `ℂ` for spherical `C` in the form `ν_n(V) = ptr(θ^n) / dim C`. Here `C` need not be
spherical, there is no condition on the characteristic of `k`, and `dim C` may vanish.

If `C` is not spherical, the left trace cannot in general be replaced by the right trace.
For negative `n`, the indicator `ν_{n,1}(V)` is `ν_{-n,-1}(Vᘁ)`.

The formula relates the exponents at which the indicators take the value `d(V)` to the order of
the twist on `K(V)`: if `θ^n = 1` on `K(V)` and `dim C ≠ 0`, then `ν_n(V) = d(V)`.

## Main results

* `CategoryTheory.Center.twist_pow_hom_f_comp_eq_coencircle` and
  `CategoryTheory.Center.twist_pow_inv_f_comp_eq_encircle`: composing `f : X.1 ⟶ V` with a power of
  the twist of `X` leads a strand `V^⊗n` around `X`;
* `CategoryTheory.Center.leftTrace_twist_zpow_induction`: the trace formula for integers `n`;
* `CategoryTheory.Center.leftTrace_twist_pow_induction`: the trace formula for `ν_n(V)`, `n > 0`;
* `CategoryTheory.Center.trace_twist_pow_induction`: the same formula for spherical `C`;
* `CategoryTheory.Center.frobeniusSchurIndicator_smul_id_eq_leftDim_of_twist_pow_eq_one`: if
  `θ^n = 1` on `K(V)` and `dim C ≠ 0`, then `ν_n(V) = d(V)`.

## References

* S.-H. Ng, P. Schauenburg, *Frobenius–Schur indicators and exponents of spherical categories*,
  Adv. Math. **211** (2007), 34–71, [arXiv:math/0601012](https://arxiv.org/abs/math/0601012),
  Theorem 4.1
* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493),
  Definition 2.1 and Lemma 2.7
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ExactPairing TauCeti

universe w v u

namespace CategoryTheory.Center

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  (X : Center C) {V : C}

/-- `E^{(m,1)}` leads a single strand `V` around `X` from the left to the right. -/
private theorem frobeniusSchurRotate_one_eq_encircle (m : ℕ) (x : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m 1 x = encircle X (x ▷ V ≫ (tensorPowSuccIso V m).hom) := by
  let g : X.1 ⊗ V ⟶ (V ⊗ 𝟙_ C) ⊗ tensorPow V m :=
    x ▷ V ≫ tensorPow V m ◁ (ρ_ V).inv ≫ (tensorPowAddCommIso V m 1).hom
  have h₁ : X.1 ◁ (ρ_ V).hom ≫ g = x ▷ tensorPow V 1 ≫ (tensorPowAddCommIso V m 1).hom := by
    simp only [g]
    rw [whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
  have h₂ : g ≫ (ρ_ V).hom ▷ tensorPow V m = x ▷ V ≫ (tensorPowSuccIso V m).hom := by
    simp only [g, Category.assoc, whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_hom]
  rw [← Nat.cast_one, frobeniusSchurRotate_index_natCast, ← h₁, ← encircle_comp_whiskerRight, h₂]

/-- `E^{(m,-1)}` leads a single strand `V` around `X` from the right to the left. -/
private theorem frobeniusSchurRotate_neg_one_eq_coencircle (m : ℕ) (x : X.1 ⟶ tensorPow V m) :
    frobeniusSchurRotate X V m (-1) x = coencircle X (V ◁ x ≫ (tensorPowSuccIso V m).inv) := by
  let g : V ⊗ X.1 ⟶ tensorPow V m ⊗ (V ⊗ 𝟙_ C) :=
    V ◁ x ≫ (ρ_ V).inv ▷ tensorPow V m ≫ (tensorPowAddCommIso V 1 m).hom
  have h₁ : (ρ_ V).hom ▷ X.1 ≫ g = tensorPow V 1 ◁ x ≫ (tensorPowAddCommIso V 1 m).hom := by
    simp only [g]
    rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc]
  have h₂ : g ≫ tensorPow V m ◁ (ρ_ V).hom = V ◁ x ≫ (tensorPowSuccIso V m).inv := by
    simp only [g, Category.assoc, rightUnitor_inv_whiskerRight_comp_tensorPowAddCommIso_hom]
  have h := frobeniusSchurRotate_index_neg_natCast X V m 1 x
  rw [Nat.cast_one] at h
  rw [h, ← h₁, ← coencircle_comp_whiskerLeft, h₂]

/-- **Powers of the inverse twist**: composing `f : X.1 ⟶ V` with `θ_X⁻ⁿ` leads a strand `V^⊗n`
around `X` from the left to the right. -/
theorem twist_pow_inv_f_comp_eq_encircle (n : ℕ) (f : X.1 ⟶ V) :
    ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ n).asIso.inv.f ≫ f =
      encircle X (f ▷ tensorPow V n ≫ (tensorPowSuccIso V n).inv) := by
  have h := frobeniusSchurRotate_mul_add X V 1 n 0 (f ≫ (ρ_ V).inv)
  rw [Nat.cast_one, one_mul, add_zero, frobeniusSchurRotate_index_zero,
    frobeniusSchurRotate_index_natCast, ← Category.assoc] at h
  rw [← cancel_mono (ρ_ V).inv, ← h, ← encircle_comp_whiskerLeft,
    ← rightUnitor_inv_whiskerRight_comp_tensorPowAddCommIso_hom]
  congr 1
  simp

/-- **Powers of the twist**: composing `f : X.1 ⟶ V` with `θ_Xⁿ` leads a strand `V^⊗n` around `X`
from the right to the left. -/
theorem twist_pow_hom_f_comp_eq_coencircle (n : ℕ) (f : X.1 ⟶ V) :
    ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) : Aut X) ^ n).asIso.hom.f ≫ f =
      coencircle X (tensorPow V n ◁ f ≫ (tensorPowSuccIso V n).hom) := by
  -- Both sides are carried to `f` by the inverse of the power of the twist.
  let e := (forget C).mapIso ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app X) :
    Aut X) ^ n).asIso
  have h := frobeniusSchurRotate_mul_add X V 1 n 0
    (frobeniusSchurRotate X V 1 (-(n : ℤ)) (f ≫ (ρ_ V).inv))
  rw [Nat.cast_one, one_mul, add_zero, frobeniusSchurRotate_index_zero,
    frobeniusSchurRotate_frobeniusSchurRotate_neg, frobeniusSchurRotate_index_neg_natCast] at h
  have h' : e.hom ≫ f ≫ (ρ_ V).inv = coencircle X (tensorPow V n ◁ (f ≫ (ρ_ V).inv) ≫
      (tensorPowAddCommIso V n 1).hom) :=
    (congrArg (e.hom ≫ ·) h).trans (e.hom_inv_id_assoc _)
  refine (cancel_mono (ρ_ V).inv).1 ((Category.assoc _ _ _).trans (h'.trans ?_))
  rw [← coencircle_comp_whiskerRight, ← whiskerLeft_rightUnitor_inv_comp_tensorPowAddCommIso_hom]
  congr 1
  simp

omit [PivotalCategory C] in
/-- The rotations of `n + 1` factors `V` and of `n + 1` factors `Vᘁ` by one factor are adjoint for
the nested evaluations. -/
private theorem tensorPowSuccIso_inv_adjoint (V : C) (n : ℕ) :
    (tensorPowSuccIso (Vᘁ : C) n).inv ▷ (V ⊗ tensorPow V n) ⊗≫
        tensorPow (Vᘁ : C) n ◁ ε_ V (Vᘁ : C) ▷ tensorPow V n ⊗≫
          @ExactPairing.evaluation C _ _ _ _
            ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow n) =
      ((Vᘁ : C) ⊗ tensorPow (Vᘁ : C) n) ◁ (tensorPowSuccIso V n).inv ⊗≫
        (Vᘁ : C) ◁ @ExactPairing.evaluation C _ _ _ _
          ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow n) ▷ V ⊗≫ ε_ V (Vᘁ : C) := by
  let p : ExactPairing V (Vᘁ : C) := HasRightDual.exact
  let := p.tensorPow n
  let E := @ExactPairing.evaluation C _ _ _ _ (p.tensorPow n)
  have h : _ ≫ @ExactPairing.evaluation C _ _ _ _ (p.tensorPow (n + 1)) = _ :=
    p.tensorPowSuccIso_hom_evaluation n
  have h₁ := (tensorPow (Vᘁ : C) (n + 1)) ◁ (tensorPowSuccIso V n).inv ≫= h
  rw [whiskerLeft_inv_hom_assoc, ExactPairing.tensorPow_succ_evaluation,
    ExactPairing.tensor_evaluation] at h₁
  calc _ = (tensorPowSuccIso (Vᘁ : C) n).inv ▷ (V ⊗ tensorPow V n) ≫
        (𝟙 _ ⊗≫ tensorPow (Vᘁ : C) n ◁ ε_ V (Vᘁ : C) ▷ tensorPow V n ⊗≫ E) := by
        simp only [E]; monoidal
    _ = _ := h₁
    _ = _ := by monoidal

/-- Encircling the unit object of the centre is a partial trace. -/
private theorem encircle_tensorUnit {B N : C} (g : 𝟙_ C ⊗ B ⟶ B ⊗ N) :
    encircle (𝟙_ (Center C)) g = leftPartialTrace ((ρ_ B).hom ≫ (λ_ B).inv ≫ g) := by
  -- The half-braiding of the unit object of the centre consists of unitors, by definition.
  have h : ((𝟙_ (Center C)).2.β B).inv = (ρ_ B).hom ≫ (λ_ B).inv := rfl
  exact (encircle_def (𝟙_ (Center C)) g).trans
    (congrArg leftPartialTrace ((congrArg (· ≫ g) h).trans (Category.assoc _ _ _)))

end Pivotal

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [PivotalCategory C] [Simple (𝟙_ C)] (V : C)

/-- **Indicators are traces of powers of the twist**, for all integers: the left trace of `θ^n` on
the object of the centre induced from `V` is `ν_{n,1}(V)` times the global dimension of `C`. -/
theorem leftTrace_twist_zpow_induction (n : ℤ) :
    leftTrace ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
        ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ n).asIso.hom.f =
      frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 • globalDim C := by
  match n with
  | (n : ℕ) =>
    rw [zpow_natCast, frobeniusSchurZIndicator_natCast, frobeniusSchurIndicator_def]
    refine leftTrace_f_eq_trace_smul_globalDim k _ (tensorPowSuccIso V n).hom
      (twist_pow_hom_f_comp_eq_coencircle _ n _) _ fun x ↦ ?_
    rw [← encircle_tensorUnit]
    exact (frobeniusSchurEnd_apply _ _ _ _ _ _).trans
      (frobeniusSchurRotate_one_eq_encircle (𝟙_ (Center C)) n x)
  | Int.negSucc n =>
    rw [zpow_negSucc, frobeniusSchurZIndicator_negSucc, frobeniusSchurIndicator_def]
    obtain ⟨g, hg, hg'⟩ := exists_encircle_eq_coencircle
      ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow (n + 1)) HasRightDual.exact
      (tensorPowSuccIso V (n + 1)).inv (tensorPowSuccIso Vᘁ (n + 1)).inv
      (tensorPowSuccIso_inv_adjoint V (n + 1))
    refine leftTrace_f_eq_trace_smul_globalDim k _ g
      ((twist_pow_inv_f_comp_eq_encircle _ (n + 1) _).trans (hg _ _)) _ fun x ↦ ?_
    rw [← encircle_tensorUnit]
    exact (frobeniusSchurEnd_apply _ _ _ _ _ _).trans
      ((frobeniusSchurRotate_neg_one_eq_coencircle (𝟙_ (Center C)) (n + 1) x).trans
        (hg' (𝟙_ (Center C)) x).symm)

/-- **Ng–Schauenburg**: for `n > 0`, the left trace of `θ^n` on the object of the centre induced
from `V` is the `n`-th Frobenius–Schur indicator of `V` times the global dimension of `C`. -/
theorem leftTrace_twist_pow_induction (n : ℕ+) :
    leftTrace ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
        ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ (n : ℕ)).asIso.hom.f =
      TauCeti.frobeniusSchurIndicator k V n • globalDim C := by
  have h := leftTrace_twist_zpow_induction k V (n : ℕ)
  rwa [zpow_natCast, frobeniusSchurZIndicator_natCast, frobeniusSchurIndicator_unit] at h

/-- **Ng–Schauenburg**, for a spherical category: for `n > 0`, the trace of `θ^n` on the object of
the centre induced from `V` is the `n`-th Frobenius–Schur indicator of `V` times the global
dimension of `C`. -/
theorem trace_twist_pow_induction [SphericalCategory C] (n : ℕ+) :
    trace ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
        ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ (n : ℕ)).asIso.hom.f =
      TauCeti.frobeniusSchurIndicator k V n • globalDim C :=
  (trace_eq_leftTrace _).trans (leftTrace_twist_pow_induction k V n)

/-- If `θ^n = 1` on the object of the centre induced from `V`, for some `n > 0`, and the global
dimension of `C` is nonzero, then the `n`-th Frobenius–Schur indicator of `V` is the left dimension
of `V`. -/
theorem frobeniusSchurIndicator_smul_id_eq_leftDim_of_twist_pow_eq_one (hdim : globalDim C ≠ 0)
    {n : ℕ+} (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
      ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ (n : ℕ) = 1) :
    TauCeti.frobeniusSchurIndicator k V n • 𝟙 (𝟙_ C) = leftDim V := by
  have h₁ := leftTrace_twist_pow_induction k V n
  have h₂ : leftTrace (𝟙 ((induction k C).obj V).1) = globalDim C ≫ leftDim V :=
    (leftTrace_id _).trans ((leftDim_f _).symm.trans (leftDim_induction_obj_f k V))
  rw [h] at h₁
  have h₃ := h₂.symm.trans h₁
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (globalDim C)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact hdim (by rw [← hc, zero_smul])
  rw [← hc, Linear.smul_comp, Category.id_comp, smul_comm] at h₃
  exact (smul_right_injective _ hc₀ h₃).symm

end CategoryTheory.Center
