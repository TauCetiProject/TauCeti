/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.MonoidAlgebra.MonomialDerivation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Lie algebra of an alternating lattice form

An alternating form `β : Γ →ₗ[ℤ] Γ →ₗ[ℤ] R` defines the Lie bracket `[X_n, X_m] = β(m, n) X_(n + m)`
on the free `R`-module on an additive abelian group `Γ`. The construction retains all generators,
including those in the radical of `β`. Its Poisson derivation action on `AddMonoidAlgebra R Γ`
sends `X_n(z^p)` to `β(p, n) z^(n + p)`; this action can have a nontrivial kernel.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1, arXiv:1411.1394v2.
* M. Kontsevich and Y. Soibelman, *Stability structures, motivic Donaldson–Thomas invariants
  and cluster transformations*, arXiv:0811.2435v2; *Wall-crossing structures in Donaldson–Thomas
  invariants, integrable systems and mirror symmetry*, arXiv:1303.3253v2.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(ii), arXiv:1503.06183v5.

Adapted from `Mei/Algebra/Lie/Skew/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

namespace TauCeti

variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ]

/-- The free module on the exponent group, with the Lie bracket determined by an
alternating form. Radical degrees remain independent generators. -/
def SkewLieAlgebra (β : Γ →ₗ[ℤ] Γ →ₗ[ℤ] R) (_hβ : β.IsAlt) := Γ →₀ R

namespace SkewLieAlgebra

variable (β : Γ →ₗ[ℤ] Γ →ₗ[ℤ] R) (hβ : β.IsAlt)

instance : AddCommGroup (SkewLieAlgebra β hβ) := inferInstanceAs (AddCommGroup (Γ →₀ R))

instance {S : Type*} [Semiring S] [Module S R] : Module S (SkewLieAlgebra β hβ) :=
  inferInstanceAs (Module S (Γ →₀ R))

instance {S : Type*} [Semiring S] [Module S R] [IsScalarTower S R R] :
    IsScalarTower S R (SkewLieAlgebra β hβ) :=
  inferInstanceAs (IsScalarTower S R (Γ →₀ R))

/-- The coefficient coordinates of a skew Lie element. -/
def toFinsupp : SkewLieAlgebra β hβ ≃ₗ[R] Γ →₀ R where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The homogeneous inclusion `r ↦ r X_n`. -/
def single (n : Γ) : R →ₗ[R] SkewLieAlgebra β hβ :=
  (toFinsupp β hβ).symm.toLinearMap.comp (Finsupp.lsingle n)

/-- The homogeneous inclusion in coefficient coordinates. -/
theorem single_def (n : Γ) :
    single β hβ n = (toFinsupp β hβ).symm.toLinearMap.comp (Finsupp.lsingle n) := (rfl)

/-- Converting a homogeneous skew generator to coefficient coordinates yields `Finsupp.single`. -/
@[simp]
theorem toFinsupp_single (n : Γ) (r : R) :
    toFinsupp β hβ (single β hβ n r) = Finsupp.single n r := (rfl)

/-- The inverse of `toFinsupp` sends `Finsupp.single` to a homogeneous skew generator. -/
@[simp]
theorem toFinsupp_symm_single (n : Γ) (r : R) :
    (toFinsupp β hβ).symm (Finsupp.single n r) = single β hβ n r := (rfl)

/-- A homogeneous skew generator vanishes exactly when its coefficient does. -/
@[simp]
theorem single_eq_zero (n : Γ) (r : R) : single β hβ n r = 0 ↔ r = 0 := by
  rw [← (toFinsupp β hβ).map_eq_zero_iff, toFinsupp_single, Finsupp.single_eq_zero]

/-- Equality is detected by all exponent coefficients. -/
@[ext]
theorem ext {x y : SkewLieAlgebra β hβ}
    (h : ∀ n, toFinsupp β hβ x n = toFinsupp β hβ y n) : x = y :=
  (toFinsupp β hβ).injective (Finsupp.ext h)

/-- Induction on finite sums of homogeneous skew generators. -/
@[elab_as_elim]
theorem induction_on {P : SkewLieAlgebra β hβ → Prop} (x : SkewLieAlgebra β hβ)
    (h0 : P 0) (hs : ∀ n r, P (single β hβ n r))
    (ha : ∀ x y, P x → P y → P (x + y)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | single n r => exact hs n r
  | add x y hx hy => exact ha x y hx hy

/-- Induction on pairs of skew Lie elements by additivity in each variable. -/
@[elab_as_elim]
theorem induction_on₂ {P : SkewLieAlgebra β hβ → SkewLieAlgebra β hβ → Prop}
    (x y : SkewLieAlgebra β hβ) (hzl : ∀ y, P 0 y) (hzr : ∀ x, P x 0)
    (hs : ∀ n r m s, P (single β hβ n r) (single β hβ m s))
    (hal : ∀ x y z, P x z → P y z → P (x + y) z)
    (har : ∀ x y z, P x y → P x z → P x (y + z)) : P x y := by
  induction x using induction_on β hβ with
  | h0 => exact hzl _
  | ha x z hx hz => exact hal _ _ _ hx hz
  | hs n r =>
    induction y using induction_on β hβ with
    | h0 => exact hzr _
    | hs m s => exact hs n r m s
    | ha y z hy hz => exact har _ _ _ hy hz

instance : Bracket (SkewLieAlgebra β hβ) (SkewLieAlgebra β hβ) :=
  ⟨fun x y => (Finsupp.lsum R fun n =>
      (Finsupp.lsum R fun m =>
        ((LinearMap.mul R R).compr₂
          ((single β hβ (n + m)).comp (LinearMap.mulRight R (β m n)))).flip).flip)
        (toFinsupp β hβ x) (toFinsupp β hβ y)⟩

private theorem bracket_def (x y : SkewLieAlgebra β hβ) :
    ⁅x, y⁆ = (Finsupp.lsum R fun n =>
      (Finsupp.lsum R fun m =>
        ((LinearMap.mul R R).compr₂
          ((single β hβ (n + m)).comp (LinearMap.mulRight R (β m n)))).flip).flip)
        (toFinsupp β hβ x) (toFinsupp β hβ y) := (rfl)

/-- The alternating-form bracket on homogeneous generators. -/
@[simp]
theorem single_lie_single (n m : Γ) (r s : R) :
    ⁅single β hβ n r, single β hβ m s⁆ =
      single β hβ (n + m) (r * s * β m n) := by
  simp [bracket_def, Finsupp.lsum_single]

private theorem bracket_add_left (x y z : SkewLieAlgebra β hβ) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp only [bracket_def, map_add, LinearMap.add_apply]

private theorem bracket_add_right (x y z : SkewLieAlgebra β hβ) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [bracket_def, map_add]

private theorem bracket_swap (x y : SkewLieAlgebra β hβ) : ⁅x, y⁆ = -⁅y, x⁆ := by
  induction x, y using induction_on₂ β hβ with
  | hzl y => simp [bracket_def]
  | hzr x => simp [bracket_def]
  | hs n r m s =>
    simp only [single_lie_single, ← hβ.neg n m, add_comm m n]
    rw [← (single β hβ (n + m)).map_neg]
    congr 1
    ring
  | har x y z hy hz => simp [bracket_add_left, bracket_add_right, hy, hz, add_comm]
  | hal x z y hx hz => simp [bracket_add_left, bracket_add_right, hx, hz, add_comm]

instance : LieRing (SkewLieAlgebra β hβ) where
  add_lie := by exact bracket_add_left β hβ
  lie_add := by exact bracket_add_right β hβ
  lie_self x := by
    induction x using induction_on β hβ with
    | h0 => simp [bracket_def]
    | hs n r => simp [hβ.self_eq_zero]
    | ha x y hx hy =>
      simp only [bracket_add_left, bracket_add_right, hx, hy, zero_add, add_zero]
      rw [bracket_swap β hβ x y, add_neg_cancel]
  leibniz_lie x y z := by
    induction x, y using induction_on₂ β hβ with
    | hzl y => simp [bracket_def]
    | hzr x => simp [bracket_def]
    | hs n r m s =>
      induction z using induction_on β hβ with
      | h0 => simp [bracket_def]
      | hs p t =>
        simp only [single_lie_single, add_assoc, add_left_comm m n p]
        rw [← (single β hβ (n + (m + p))).map_add]
        congr 1
        simp only [map_add, LinearMap.add_apply, ← hβ.neg n m]
        ring
      | ha z w hz hw =>
        simp only [bracket_add_right, hz, hw]
        abel
    | har x y w hy hw =>
      simp only [bracket_add_left, bracket_add_right, hy, hw]
      abel
    | hal x w y hx hw =>
      simp only [bracket_add_left, bracket_add_right, hx, hw]
      abel

/-- Scalar action over any compatible commutative ring makes the skew Lie algebra a Lie algebra. -/
instance {S : Type*} [CommRing S] [Module S R] [IsScalarTower S R R] :
    LieAlgebra S (SkewLieAlgebra β hβ) where
  lie_smul s x y := by
    rw [← smul_one_smul R s y, ← smul_one_smul R s ⁅x, y⁆]
    simp only [bracket_def, map_smul]

/-- The zero form gives an abelian skew Lie algebra: every bracket vanishes. -/
theorem lie_eq_zero_of_eq_zero (hβ0 : β = 0) (x y : SkewLieAlgebra β hβ) : ⁅x, y⁆ = 0 := by
  induction x, y using induction_on₂ β hβ with
  | hzl y => exact zero_lie y
  | hzr x => exact lie_zero _
  | hs n r m s => simp [hβ0]
  | har x y z hy hz => rw [lie_add, hy, hz, add_zero]
  | hal x z y hx hz => rw [add_lie, hx, hz, add_zero]

/-- The skew Lie algebra of the zero form is abelian. -/
theorem isLieAbelian_of_eq_zero (hβ0 : β = 0) : IsLieAbelian (SkewLieAlgebra β hβ) :=
  ⟨lie_eq_zero_of_eq_zero β hβ hβ0⟩

/-- Generators on the same integer ray commute, without any nondegeneracy assumption. -/
theorem single_zsmul_lie_single_zsmul (w : Γ) (a b : ℤ) (r s : R) :
    ⁅single β hβ (a • w) r, single β hβ (b • w) s⁆ = 0 := by
  simp [single_lie_single, hβ.self_eq_zero]

private def actionLinear : SkewLieAlgebra β hβ →ₗ[R]
    Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ) :=
  (Finsupp.lsum R fun n => LinearMap.toSpanSingleton R _
    (monomialDerivation n (β.flip n).toAddMonoidHom)).comp
      (toFinsupp β hβ).toLinearMap

private theorem actionLinear_single (n : Γ) (r : R) :
    actionLinear β hβ (single β hβ n r) =
      r • monomialDerivation n (β.flip n).toAddMonoidHom := by
  simp only [actionLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    toFinsupp_single, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

include hβ in
private theorem bracketCharacter_smul_flip (n m : Γ) (r s : R) :
    bracketCharacter (AddMonoidHom.id Γ) n m (r • (β.flip n).toAddMonoidHom)
      (s • (β.flip m).toAddMonoidHom) = (r * s * β m n) • (β.flip (n + m)).toAddMonoidHom := by
  ext p
  simp only [bracketCharacter_apply, AddMonoidHom.id_apply, AddMonoidHom.smul_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, smul_eq_mul, map_add, LinearMap.add_apply]
  rw [← hβ.neg n m]
  ring

/-- The Poisson action of skew generators on monoid coefficients. It need not be
faithful: generators in the radical act by zero. -/
def action : SkewLieAlgebra β hβ →ₗ⁅R⁆
    Derivation R (AddMonoidAlgebra R Γ) (AddMonoidAlgebra R Γ) :=
  { actionLinear β hβ with
    map_lie' := by
      intro x y
      simp only [LinearMap.toFun_eq_coe]
      induction x, y using induction_on₂ β hβ with
      | hzl y => simp
      | hzr x => simp
      | hs n r m s =>
        rw [single_lie_single, actionLinear_single, actionLinear_single,
          actionLinear_single]
        rw [← (monomialDerivation (R := R) n).map_smul,
          ← (monomialDerivation (R := R) m).map_smul,
          lie_monomialDerivation,
          ← (monomialDerivation (R := R) (n + m)).map_smul]
        rw [bracketCharacter_smul_flip β hβ]
      | har x y z hy hz => simp_all
      | hal x z y hx hz => simp_all }

/-- The action of one generator is its monomial logarithmic derivation. -/
@[simp]
theorem action_single (n : Γ) (r : R) :
    action β hβ (single β hβ n r) =
      r • monomialDerivation n (β.flip n).toAddMonoidHom :=
  actionLinear_single β hβ n r

/-- The skew Poisson formula on a coefficient monomial. -/
theorem action_single_apply (n p : Γ) (r s : R) :
    action β hβ (single β hβ n r) (AddMonoidAlgebra.single p s) =
      AddMonoidAlgebra.single (n + p) (r * s * β p n) := by
  simp [mul_comm, mul_assoc]

end SkewLieAlgebra
end TauCeti
