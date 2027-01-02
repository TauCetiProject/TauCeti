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
the twist on `K(V)`: if `θ^n = 1` on `K(V)`, then `ν_n(V) = d(V)`. This follows from the formula by
division if `dim C ≠ 0`. In general it follows from the trace of `θ^n` on the summand `𝟙 ⊗ V ⊗ 𝟙ᘁ`
of `K(V)`, which is `ν_n(V)`. In the same way, if `θ^N = 1` on `K(V)`, then `ν_n(V)` depends only on
`n` modulo `N`.

## Main results

* `CategoryTheory.Center.leftTrace_twist_zpow_induction_obj`: the trace formula for integers `n`;
* `CategoryTheory.Center.leftTrace_twist_pow_induction_obj`: the trace formula for `ν_n(V)`, for
  `n > 0`;
* `CategoryTheory.Center.trace_twist_pow_induction_obj`: the same formula for spherical `C`;
* `CategoryTheory.Center.frobeniusSchurZIndicator_smul_id_eq_leftTrace`: `ν_{n,1}(V)` is the left
  trace of `θ^n` on the summand of the tensor unit;
* `CategoryTheory.Center.frobeniusSchurZIndicator_eq_of_twist_zpow_eq_one` and
  `CategoryTheory.Center.frobeniusSchurIndicator_eq_of_twist_pow_eq_one`: if `θ^N = 1` on `K(V)`,
  then `ν_{n,1}(V)`, and for `n > 0` the indicator `ν_n(V)`, depends only on `n` modulo `N`, also if
  `dim C = 0`;
* `CategoryTheory.Center.frobeniusSchurZIndicator_smul_id_eq_leftDim_of_twist_zpow_eq_one` and
  `CategoryTheory.Center.frobeniusSchurIndicator_smul_id_eq_leftDim_of_twist_pow_eq_one`: if
  `θ^n = 1` on `K(V)`, then `ν_n(V) = d(V)`, also if `dim C = 0`.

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

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [PivotalCategory C] [Simple (𝟙_ C)] (V : C)

omit [Simple (𝟙_ C)] in
/-- For every integer `n`, the composite of `θ^n` on the object of the centre induced from `V` with
the counit is the counit with a strand `B` led around the induced object, and the operator on
`𝟙_ C ⟶ B` which leads `V` around a point of `B` has trace `ν_{n,1}(V)`. -/
private theorem exists_twist_zpow_hom_f_comp_counit_eq_coencircle (n : ℤ) :
    ∃ (B : C) (g : B ⊗ V ⟶ V ⊗ B) (R : Module.End k (𝟙_ C ⟶ B)),
      ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
        ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ n).asIso.hom.f ≫
          (forgetInductionAdjunction k C).counit.app V =
        coencircle _ (B ◁ (forgetInductionAdjunction k C).counit.app V ≫ g) ∧
      (∀ x : 𝟙_ C ⟶ B, R x = leftPartialTrace ((ρ_ V).hom ≫ (λ_ V).inv ≫ x ▷ V ≫ g)) ∧
      LinearMap.trace k _ R = frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 := by
  match n with
  | (n : ℕ) =>
    rw [zpow_natCast, frobeniusSchurZIndicator_natCast, frobeniusSchurIndicator_def]
    refine ⟨_, (tensorPowSuccIso V n).hom, _, twist_pow_hom_f_comp_eq_coencircle _ n _, fun x ↦ ?_,
      rfl⟩
    rw [← encircle_tensorUnit]
    exact (frobeniusSchurEnd_apply _ _ _ _ _ _).trans
      (frobeniusSchurRotate_one_eq_encircle (𝟙_ (Center C)) V n x)
  | Int.negSucc n =>
    rw [zpow_negSucc, frobeniusSchurZIndicator_negSucc, frobeniusSchurIndicator_def]
    obtain ⟨g, hg, hg'⟩ := exists_encircle_eq_coencircle
      ((HasRightDual.exact : ExactPairing V Vᘁ).tensorPow (n + 1)) HasRightDual.exact
      (tensorPowSuccIso V (n + 1)).inv (tensorPowSuccIso Vᘁ (n + 1)).inv
      (tensorPowSuccIso_inv_whiskerRight_evaluation HasRightDual.exact (n + 1))
    refine ⟨_, g, _, (twist_pow_inv_f_comp_eq_encircle _ (n + 1) _).trans (hg _ _), fun x ↦ ?_, rfl⟩
    rw [← encircle_tensorUnit]
    exact (frobeniusSchurEnd_apply _ _ _ _ _ _).trans
      ((frobeniusSchurRotate_neg_one_eq_coencircle (𝟙_ (Center C)) Vᘁ (n + 1) x).trans
        (hg' (𝟙_ (Center C)) x).symm)

/-- **Indicators are traces of powers of the twist**, for all integers: the left trace of `θ^n` on
the object of the centre induced from `V` is `ν_{n,1}(V)` times the global dimension of `C`. -/
theorem leftTrace_twist_zpow_induction_obj (n : ℤ) :
    leftTrace ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
        ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ n).asIso.hom.f =
      frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 • globalDim C := by
  obtain ⟨B, g, R, h, hR, htr⟩ := exists_twist_zpow_hom_f_comp_counit_eq_coencircle k V n
  rw [← htr]
  exact leftTrace_f_eq_trace_smul_globalDim k _ g h R hR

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

/-- For every integer `n`, the indicator `ν_{n,1}(V)` is the left trace of the diagonal component of
`θ^n` at the summand of the tensor unit of the object `⨁ S, S ⊗ V ⊗ Sᘁ` of the centre induced from
`V`. The global dimension of `C` may be zero. -/
theorem frobeniusSchurZIndicator_smul_id_eq_leftTrace (n : ℤ) :
    frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 • 𝟙 (𝟙_ C) =
      leftTrace (biproduct.ι (inductionSummand V) (SimpleClasses.classOf (𝟙_ C)) ≫
        ((Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
          ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ n).asIso.hom.f ≫
            biproduct.π (inductionSummand V) (SimpleClasses.classOf (𝟙_ C))) := by
  obtain ⟨B, g, R, h, hR, htr⟩ := exists_twist_zpow_hom_f_comp_counit_eq_coencircle k V n
  rw [← htr]
  exact trace_smul_id_eq_leftTrace_ι_comp_f_comp_π k _ g h R hR

/-- If `θ^N = 1` on the object of the centre induced from `V`, then `ν_{n,1}(V)` depends only on `n`
modulo `N`. The global dimension of `C` may be zero. -/
theorem frobeniusSchurZIndicator_eq_of_twist_zpow_eq_one {N n m : ℤ}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
      ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ N = 1) (hnm : n ≡ m [ZMOD N]) :
    frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 =
      frobeniusSchurZIndicator (𝟙_ (Center C)) V k m 1 := by
  obtain ⟨c, hc⟩ := hnm.dvd
  obtain rfl : m = n + N * c := by omega
  refine smul_left_injective k (id_ne_zero (𝟙_ C)) ?_
  dsimp only
  rw [frobeniusSchurZIndicator_smul_id_eq_leftTrace, frobeniusSchurZIndicator_smul_id_eq_leftTrace,
    zpow_add, zpow_mul, h, one_zpow, mul_one]

/-- If `θ^N = 1` on the object of the centre induced from `V`, then the `n`-th Frobenius–Schur
indicator of `V` depends only on `n > 0` modulo `N`. The global dimension of `C` may be zero. -/
theorem frobeniusSchurIndicator_eq_of_twist_pow_eq_one {N : ℕ} {n m : ℕ+}
    (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
      ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ N = 1)
    (hnm : (n : ℕ) ≡ m [MOD N]) :
    TauCeti.frobeniusSchurIndicator k V n = TauCeti.frobeniusSchurIndicator k V m := by
  have h' := frobeniusSchurZIndicator_eq_of_twist_zpow_eq_one k V (N := N)
    (by rwa [zpow_natCast]) (Int.natCast_modEq_iff.2 hnm)
  rwa [frobeniusSchurZIndicator_natCast, frobeniusSchurZIndicator_natCast,
    frobeniusSchurIndicator_unit, frobeniusSchurIndicator_unit] at h'

/-- If `θ^n = 1` on the object of the centre induced from `V`, for an integer `n`, then `ν_{n,1}(V)`
is the left dimension of `V`. The global dimension of `C` may be zero. -/
theorem frobeniusSchurZIndicator_smul_id_eq_leftDim_of_twist_zpow_eq_one
    {n : ℤ} (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
      ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ n = 1) :
    frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 • 𝟙 (𝟙_ C) = leftDim V := by
  obtain ⟨B, g, R, hB, hR, htr⟩ := exists_twist_zpow_hom_f_comp_counit_eq_coencircle k V n
  -- The morphism of `1 : Aut Y` is `𝟙 Y` by definition, and the source of the counit is the object
  -- of `C` underlying the induced object by definition. `rw` does not see the second.
  have h₁ : (1 : Aut ((induction k C).obj V)).asIso.hom.f = 𝟙 ((induction k C).obj V).1 := rfl
  rw [h, h₁] at hB
  rw [← htr]
  exact trace_smul_id_eq_leftDim_of_counit_eq_coencircle k g
    ((Category.id_comp _).symm.trans hB) R hR

/-- If `θ^n = 1` on the object of the centre induced from `V`, for some `n > 0`, then the `n`-th
Frobenius–Schur indicator of `V` is the left dimension of `V`. The global dimension of `C` may be
zero. -/
theorem frobeniusSchurIndicator_smul_id_eq_leftDim_of_twist_pow_eq_one
    {n : ℕ+} (h : (Aut.of ((balancedOfBraidedPivotal (Center C)).twist.app
      ((induction k C).obj V)) : Aut ((induction k C).obj V)) ^ (n : ℕ) = 1) :
    TauCeti.frobeniusSchurIndicator k V n • 𝟙 (𝟙_ C) = leftDim V := by
  have h' := frobeniusSchurZIndicator_smul_id_eq_leftDim_of_twist_zpow_eq_one k V (n := (n : ℕ))
    (by rwa [zpow_natCast])
  rwa [frobeniusSchurZIndicator_natCast, frobeniusSchurIndicator_unit] at h'

end CategoryTheory.Center
