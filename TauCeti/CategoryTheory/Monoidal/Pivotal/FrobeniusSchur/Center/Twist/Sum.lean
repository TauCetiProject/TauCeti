/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Scalar
public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Center.Twist.Trace
public import TauCeti.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Scalar
import TauCeti.CategoryTheory.Monoidal.Center.Ribbon
import TauCeti.CategoryTheory.Monoidal.Center.Semisimple
import TauCeti.CategoryTheory.Monoidal.Pivotal.Semisimple
import TauCeti.CategoryTheory.Semisimple.Finrank
import TauCeti.CategoryTheory.Simple.Rigid

/-!
# Frobenius–Schur indicators as sums over the simple objects of the centre

Let `C` be a pivotal fusion category over an algebraically closed field `k`, and let `V : C`. If the
Drinfeld centre of `C` is semisimple, the object `K(V)` of the centre induced from `V` is a sum of
simple objects, in which a simple object `X` has multiplicity `dim Hom_C(X, V)`. The twist of the
centre is a scalar `θ_X` on `X`, so the trace formula
`CategoryTheory.Center.leftTrace_twist_zpow_induction_obj` becomes

  `ν_n(V) · dim C = ∑ X, θ_X^n · dim Hom_C(X, V) · d(X)`,

the sum over the simple classes of the centre, for every integer `n`. Here `ν_n(V)` is the
indicator `ν_{n,1}(V)` at the unit object of the centre, which for `n > 0` is the `n`-th
Frobenius–Schur indicator of `V`, and `d` is the left dimension. This is the theorem of Ng and
Schauenburg, who state it over `ℂ` for spherical `C`. Here `C` need not be spherical and there is no
condition on the characteristic of `k`. If `dim C ≠ 0`, the centre is semisimple, and one can divide
by `dim C`.

For `n ≠ 0`, the rotation operator which defines `ν_n(V)` has an inverse, whose trace is
`ν_{n,-1}(V)`. If `C` is spherical and `dim C ≠ 0`, this is `ν_{-n}(V)`, so it is given by the same
formulas with `θ^(-n)` in place of `θ^n`. The reason is that the twist has the same scalar on a
simple object of the centre and on its dual.

## Main results

* `CategoryTheory.Center.frobeniusSchurZIndicator_smul_globalDim_eq_sum`: the formula above;
* `CategoryTheory.Center.frobeniusSchurZIndicator_eq_inv_globalDim_mul_sum`: the formula divided by
  `dim C ≠ 0`, for every integer `n`;
* `CategoryTheory.Center.frobeniusSchurIndicator_eq_inv_globalDim_mul_sum`: the same formula for the
  `n`-th Frobenius–Schur indicator, for `n > 0`;
* `CategoryTheory.Center.frobeniusSchurZIndicator_neg_one`: `ν_{n,-1}(V) = ν_{-n,1}(V)`, for
  spherical `C` with `dim C ≠ 0`.

## References

* S.-H. Ng, P. Schauenburg, *Frobenius–Schur indicators and exponents of spherical categories*,
  Adv. Math. **211** (2007), 34–71, [arXiv:math/0601012](https://arxiv.org/abs/math/0601012),
  Theorem 4.1
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti TauCeti.BalancedCategory

universe w v u

namespace CategoryTheory.Center

attribute [local instance] balancedOfBraidedPivotal

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [PivotalCategory C] [Simple (𝟙_ C)] (V : C)
  [Fintype (SimpleClasses (Center C))]

/-- **Indicators as sums over the simple objects of the centre**, for all integers `n`: if the
centre of `C` is finite semisimple with finitely many simple classes, `ν_{n,1}(V)` times the global
dimension of `C` is the sum over the simple classes `X` of the centre of `θ_X^n`, times the
dimension of the space of morphisms from `X` to `V` in `C`, times the left dimension of `X`. Here
`θ_X` is the scalar of the twist of the centre on `X`. -/
theorem frobeniusSchurZIndicator_smul_globalDim_eq_sum [IsFiniteSemisimpleCategory (Center C)]
    (n : ℤ) :
    frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 • globalDim C =
      ∑ X : SimpleClasses (Center C),
        (((twistScalar (bijective_algebraMap_end_of_simple k X.repr) ^ n : kˣ) : k) *
          Module.finrank k (X.repr.1 ⟶ V)) • leftDim X.repr.1 := by
  -- The power `θ^n` as a natural endomorphism of the identity functor of the centre.
  let z : 𝟭 (Center C) ⟶ 𝟭 (Center C) :=
    ((Aut.of (twist (C := Center C)) : Aut (𝟭 (Center C))) ^ n).asIso.hom
  -- Evaluation at `Y` is a group homomorphism from the automorphisms of the identity functor to
  -- `Aut Y`. By definition it takes an automorphism to its component at `Y`.
  have hz (Y : Center C) : ((Aut.of (twist.app Y) : Aut Y) ^ n).asIso.hom = z.app Y := by
    have h : (Aut.of (twist.app Y) : Aut Y) =
        ((evaluation (Center C) (Center C)).obj Y).mapAut (𝟭 (Center C)) (Aut.of twist) := rfl
    rw [h, ← map_zpow]
    -- The value of `mapAut` at an automorphism of `𝟭` is its component at `Y`, as for `h`.
    rfl
  have h := congrArg Hom.f
    (NatTrans.leftTrace_app_eq_sum_simpleMultiplicities z ((induction k C).obj V))
  rw [← hz, leftTrace_f, leftTrace_twist_zpow_induction_obj, Finsupp.sum_fintype _ _ (by simp),
    sum_f] at h
  rw [h]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← hz, twist_zpow_hom_eq_twistScalar_zpow_smul (bijective_algebraMap_end_of_simple k X.repr)]
  simp only [induction_obj, simpleMultiplicities_inductionCenterObj_apply_eq_finrank,
    leftTrace_smul, leftTrace_id, smul_f, leftDim_f, ← Nat.cast_smul_eq_nsmul k]
  -- `leftDim X.repr.1` is an endomorphism of the unit of `C`, which is by definition the object
  -- underlying the unit of the centre. `rw` does not see this.
  exact (smul_smul _ _ _).trans (congrArg (· • _) (mul_comm _ _))

/-- If the global dimension of `C` is not zero, then for every integer `n` the indicator
`ν_{n,1}(V)` is `(dim C)⁻¹ ∑ X, θ_X^n · dim Hom_C(X, V) · d(X)`, the sum over the simple classes `X`
of the centre. Here `θ_X` is the scalar of the twist of the centre on `X`, and `dim C` and the left
dimension `d(X)` are read in `k`. -/
theorem frobeniusSchurZIndicator_eq_inv_globalDim_mul_sum (hdim : globalDim C ≠ 0) (n : ℤ) :
    frobeniusSchurZIndicator (𝟙_ (Center C)) V k n 1 =
      (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)))⁻¹ *
        ∑ X : SimpleClasses (Center C),
          ((twistScalar (bijective_algebraMap_end_of_simple k X.repr) ^ n : kˣ) : k) *
            Module.finrank k (X.repr.1 ⟶ V) *
              endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim X.repr.1)) := by
  have := isFiniteSemisimpleCategory_of_globalDim_ne_zero k hdim
  have h₀ : endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)) ≠ 0 := fun h ↦ hdim <| by
    simpa using (endAlgEquivOfSimple_apply_eq_iff _ _).1 h
  let φ : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] k :=
    (End.linearEquiv (R := k) (X := 𝟙_ C)).symm.trans (endAlgEquivOfSimple k (𝟙_ C)).toLinearEquiv
  -- By definition `End.linearEquiv.symm` is `End.of`.
  have hφ (f : 𝟙_ C ⟶ 𝟙_ C) : φ f = endAlgEquivOfSimple k (𝟙_ C) (End.of f) := rfl
  have h := congrArg φ (frobeniusSchurZIndicator_smul_globalDim_eq_sum k V n)
  simp only [map_smul, map_sum] at h
  rw [eq_inv_mul_iff_mul_eq₀ h₀, mul_comm]
  simpa only [hφ, smul_eq_mul] using h

/-- **Ng–Schauenburg**: if the global dimension of `C` is not zero, then for `n > 0` the `n`-th
Frobenius–Schur indicator of `V` is `(dim C)⁻¹ ∑ X, θ_X^n · dim Hom_C(X, V) · d(X)`. This is the
case of positive integers of
`CategoryTheory.Center.frobeniusSchurZIndicator_eq_inv_globalDim_mul_sum`. -/
theorem frobeniusSchurIndicator_eq_inv_globalDim_mul_sum (hdim : globalDim C ≠ 0) (n : ℕ+) :
    TauCeti.frobeniusSchurIndicator k V n =
      (endAlgEquivOfSimple k (𝟙_ C) (End.of (globalDim C)))⁻¹ *
        ∑ X : SimpleClasses (Center C),
          ((twistScalar (bijective_algebraMap_end_of_simple k X.repr) : kˣ) : k) ^ (n : ℕ) *
            Module.finrank k (X.repr.1 ⟶ V) *
              endAlgEquivOfSimple k (𝟙_ C) (End.of (leftDim X.repr.1)) := by
  simpa only [frobeniusSchurZIndicator_natCast, frobeniusSchurIndicator_unit, zpow_natCast,
    Units.val_pow_eq_pow_val] using
      frobeniusSchurZIndicator_eq_inv_globalDim_mul_sum k V hdim ((n : ℕ) : ℤ)

omit [Fintype (SimpleClasses (Center C))] in
/-- **The inverse rotation**: if `C` is spherical and its global dimension is not zero, then
`ν_{n,-1}(V) = ν_{-n,1}(V)` for every integer `n`. For `n ≠ 0`, the left hand side is the trace of
the inverse of the operator which defines `ν_{n,1}(V)`, so this trace is given by the formulas for
`ν_{n,1}(V)` with `θ^(-n)` in place of `θ^n`. -/
theorem frobeniusSchurZIndicator_neg_one [SphericalCategory C] (hdim : globalDim C ≠ 0) (n : ℤ) :
    frobeniusSchurZIndicator (𝟙_ (Center C)) V k n (-1) =
      frobeniusSchurZIndicator (𝟙_ (Center C)) V k (-n) 1 := by
  have := isFiniteSemisimpleCategory_of_globalDim_ne_zero k hdim
  have := finite_simpleClasses k (C := C)
  let _ := Fintype.ofFinite (SimpleClasses (Center C))
  have : RibbonCategory (Center C) :=
    ribbonCategory_of_sphericalCategory_of_globalDim_ne_zero k hdim
  have h := frobeniusSchurZIndicator_rightDual (𝟙_ (Center C)) V k (-n) 1
  rw [neg_neg] at h
  rw [← h]
  refine smul_left_injective k hdim ?_
  dsimp only
  rw [frobeniusSchurZIndicator_smul_globalDim_eq_sum,
    frobeniusSchurZIndicator_smul_globalDim_eq_sum]
  -- Reindex the sum by the duality of the simple classes of the centre.
  refine (Fintype.sum_bijective SimpleClasses.dual
    (Function.Involutive.bijective SimpleClasses.dual_dual_of_pivotal) _ _ fun X ↦ ?_).symm
  let e : X.dual.repr ≅ X.reprᘁ := X.dualReprIso
  have hd : leftDim X.dual.repr.1 = leftDim X.repr.1 := by
    rw [← leftDim_f, leftDim_congr e, leftDim_rightDual, rightDim_f, ← leftDim_eq_rightDim]
  have hr : Module.finrank k (X.dual.repr.1 ⟶ Vᘁ) = Module.finrank k (X.repr.1 ⟶ V) := by
    -- By definition `(forget C).obj Y` is `Y.1`.
    let e' : X.dual.repr.1 ≅ X.repr.1ᘁ :=
      (forget C).mapIso e ≪≫ eqToIso (by rw [forget_obj, rightDual_fst])
    rw [(Linear.homCongr k e' (Iso.refl (Vᘁ : C))).finrank_eq,
      ← (rightAdjointMateLinearEquiv k V X.repr.1).finrank_eq,
      finrank_hom_comm k (IsFiniteSemisimpleCategory.isSemisimpleObject V)
        (IsFiniteSemisimpleCategory.isSemisimpleObject X.repr.1)]
  have ht : twistScalar (bijective_algebraMap_end_of_simple k X.dual.repr) =
      twistScalar (bijective_algebraMap_end_of_simple k X.repr) :=
    (twistScalar_congr _ (bijective_algebraMap_end_of_simple k (X.reprᘁ)) e).trans
      (RibbonCategory.twistScalar_rightDual _ _)
  rw [hd, hr, ht]

end CategoryTheory.Center
