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

* `CategoryTheory.Center.leftTrace_twist_zpow_induction_obj`: the trace formula for integers `n`;
* `CategoryTheory.Center.leftTrace_twist_pow_induction_obj`: the trace formula for `ν_n(V)`, for
  `n > 0`;
* `CategoryTheory.Center.trace_twist_pow_induction_obj`: the same formula for spherical `C`;
* `CategoryTheory.Center.frobeniusSchurIndicator_smul_id_eq_leftDim_of_twist_pow_eq_one`: if
  `θ^n = 1` on `K(V)` and `dim C ≠ 0`, then `ν_n(V) = d(V)`.

## References

* S.-H. Ng, P. Schauenburg, *Frobenius–Schur indicators and exponents of spherical categories*,
  Adv. Math. **211** (2007), 34–71, [arXiv:math/0601012](https://arxiv.org/abs/math/0601012),
  Theorem 4.1
* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493),
  Definition 2.1
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ExactPairing TauCeti

universe w v u

namespace CategoryTheory.Center

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [PivotalCategory C] [Simple (𝟙_ C)] (V : C)

/-- **Indicators are traces of powers of the twist**, for all integers: the left trace of `θ^n` on
the object of the centre induced from `V` is `ν_{n,1}(V)` times the global dimension of `C`. -/
theorem leftTrace_twist_zpow_induction_obj (n : ℤ) :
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
      (frobeniusSchurRotate_one_eq_encircle (𝟙_ (Center C)) V n x)
  | Int.negSucc n =>
    rw [zpow_negSucc, frobeniusSchurZIndicator_negSucc, frobeniusSchurIndicator_def]
    obtain ⟨g, hg, hg'⟩ := exists_encircle_eq_coencircle
      ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow (n + 1)) HasRightDual.exact
      (tensorPowSuccIso V (n + 1)).inv (tensorPowSuccIso Vᘁ (n + 1)).inv
      (tensorPowSuccIso_inv_whiskerRight_evaluation HasRightDual.exact (n + 1))
    refine leftTrace_f_eq_trace_smul_globalDim k _ g
      ((twist_pow_inv_f_comp_eq_encircle _ (n + 1) _).trans (hg _ _)) _ fun x ↦ ?_
    rw [← encircle_tensorUnit]
    exact (frobeniusSchurEnd_apply _ _ _ _ _ _).trans
      ((frobeniusSchurRotate_neg_one_eq_coencircle (𝟙_ (Center C)) Vᘁ (n + 1) x).trans
        (hg' (𝟙_ (Center C)) x).symm)

/-- **Ng–Schauenburg**: for `n > 0`, the left trace of `θ^n` on the object of the centre induced
from `V` is the `n`-th Frobenius–Schur indicator of `V` times the global dimension of `C`. -/
theorem leftTrace_twist_pow_induction_obj (n : ℕ+) :
    leftTrace ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
        ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ (n : ℕ)).asIso.hom.f =
      TauCeti.frobeniusSchurIndicator k V n • globalDim C := by
  have h := leftTrace_twist_zpow_induction_obj k V (n : ℕ)
  rwa [zpow_natCast, frobeniusSchurZIndicator_natCast, frobeniusSchurIndicator_unit] at h

/-- **Ng–Schauenburg**, for a spherical category: for `n > 0`, the trace of `θ^n` on the object of
the centre induced from `V` is the `n`-th Frobenius–Schur indicator of `V` times the global
dimension of `C`. -/
theorem trace_twist_pow_induction_obj [SphericalCategory C] (n : ℕ+) :
    trace ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
        ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ (n : ℕ)).asIso.hom.f =
      TauCeti.frobeniusSchurIndicator k V n • globalDim C :=
  (trace_eq_leftTrace _).trans (leftTrace_twist_pow_induction_obj k V n)

/-- If `θ^n = 1` on the object of the centre induced from `V`, for some `n > 0`, and the global
dimension of `C` is nonzero, then the `n`-th Frobenius–Schur indicator of `V` is the left dimension
of `V`. -/
theorem frobeniusSchurIndicator_smul_id_eq_leftDim_of_twist_pow_eq_one (hdim : globalDim C ≠ 0)
    {n : ℕ+} (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
      ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ (n : ℕ) = 1) :
    TauCeti.frobeniusSchurIndicator k V n • 𝟙 (𝟙_ C) = leftDim V := by
  have h₁ := leftTrace_twist_pow_induction_obj k V n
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
