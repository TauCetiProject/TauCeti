/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Exp
public import TauCeti.RingTheory.GradedAlgebra.Derivation
public import TauCeti.Geometry.ScatteringDiagram.FunctionWall.Basic
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Function walls as finite exponentials

For an integer-graded commutative algebra with a rational module structure, a weight-zero unit `f`
with nilpotent `f - 1` defines a nilpotent derivation `log(f) D`, where `D` multiplies weight `i`
by `i`. Its finite exponential is the function-wall automorphism, on positive and negative weights
alike. This identifies multiplicative wall functions with exponential derivation actions in
nilpotent coefficient quotients.

The comparison uses `Derivation.exp_smul_toLinearMap_apply_of_mul`, Mathlib's finite exponential,
and Tau Ceti's finite logarithm and exponential one-parameter group.

References: T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
Example 2.1(i), [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5); M. Gross, P. Hacking,
S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2); M. Carl, M. Pumperla, and B. Siebert,
*A tropical view on Landau–Ginzburg models*,
[arXiv:2205.07753v2](https://arxiv.org/abs/2205.07753v2).

Adapted from `Mei/RingTheory/GradedAlgebra/FunctionWall/Exp.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.GradedAlgebra

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Module ℚ A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]

/-- The logarithmic function-wall derivation `log(f) D`, where `D` is the integer degree
derivation. Its exponential is meaningful when `f - 1` is nilpotent. -/
def functionWallDerivation (f : (𝒜 0)ˣ) : Derivation R A A :=
  IsNilpotent.log (algebraMap (𝒜 0) A (f : 𝒜 0)) •
    degreeDerivation 𝒜 (AddMonoidHom.id ℤ)

/-- The logarithmic wall derivation is the scalar multiple of the integer degree derivation by the
logarithm of the wall function. -/
theorem functionWallDerivation_def (f : (𝒜 0)ˣ) :
    functionWallDerivation 𝒜 f =
      IsNilpotent.log (algebraMap (𝒜 0) A (f : 𝒜 0)) •
        degreeDerivation 𝒜 (AddMonoidHom.id ℤ) := (rfl)

/-- The logarithmic wall derivation multiplies a homogeneous element by its weight times the
logarithm of the wall function. -/
theorem functionWallDerivation_apply_of_mem (f : (𝒜 0)ˣ) {i : ℤ} {a : A}
    (ha : a ∈ 𝒜 i) : functionWallDerivation 𝒜 f a =
      IsNilpotent.log (algebraMap (𝒜 0) A (f : 𝒜 0)) * (i • a) := by
  simp only [functionWallDerivation, smul_apply,
    degreeDerivation_apply_of_mem 𝒜 _ ha, AddMonoidHom.id_apply, smul_eq_mul]

/-- Evaluation on a homogeneous element with its weight in its type. -/
@[simp]
theorem functionWallDerivation_apply (f : (𝒜 0)ˣ) {i : ℤ} (a : 𝒜 i) :
    functionWallDerivation 𝒜 f a =
      IsNilpotent.log (algebraMap (𝒜 0) A (f : 𝒜 0)) * (i • (a : A)) :=
  functionWallDerivation_apply_of_mem 𝒜 f a.property

private theorem degreeDerivation_log (f : (𝒜 0)ˣ) :
    degreeDerivation 𝒜 (AddMonoidHom.id ℤ)
      (IsNilpotent.log (algebraMap (𝒜 0) A (f : 𝒜 0))) = 0 := by
  rw [IsNilpotent.log_def]
  simp [map_rat_smul, Derivation.leibniz_pow]

/-- A vanishing power of `f - 1` bounds the nilpotency of the logarithmic function-wall
derivation. Thus no finite-rank assumption on the algebra is needed. -/
theorem functionWallDerivation_pow_eq_zero (f : (𝒜 0)ˣ) {k : ℕ}
    (hf : (algebraMap (𝒜 0) A (f : 𝒜 0) - 1) ^ k = 0) :
    (functionWallDerivation 𝒜 f).toLinearMap ^ k = 0 :=
  (degreeDerivation 𝒜 (AddMonoidHom.id ℤ)).smul_toLinearMap_pow_eq_zero
    (degreeDerivation_log 𝒜 f) (IsNilpotent.pow_log_eq_zero hf)

private theorem algebraMap_zpow_eq_exp (f : (𝒜 0)ˣ)
    (hf : IsNilpotent (algebraMap (𝒜 0) A (f : 𝒜 0) - 1)) (i : ℤ) :
    algebraMap (𝒜 0) A ↑(f ^ i) =
      IsNilpotent.exp (i • IsNilpotent.log (algebraMap (𝒜 0) A (f : 𝒜 0))) := by
  -- Units.exp_zsmul_log needs a rational algebra. Algebra.ofModule uses the given ℚ-action.
  let : Algebra ℚ A := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have he := Units.exp_zsmul_log (Units.map (algebraMap (𝒜 0) A).toMonoidHom f)
    (by simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using hf) i
  rw [← map_zpow (Units.map (algebraMap (𝒜 0) A).toMonoidHom)] at he
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using he.symm

/-- The function-wall automorphism is the finite exponential of its logarithmic degree derivation.
The unipotence hypothesis is on the ambient algebra, so the result applies directly to
finite-order coefficient quotients. -/
theorem functionWallAction_eq_exp (f : (𝒜 0)ˣ)
    (hf : IsNilpotent (algebraMap (𝒜 0) A (f : 𝒜 0) - 1)) :
    (functionWallAction 𝒜 f).toLinearMap =
      IsNilpotent.exp (functionWallDerivation 𝒜 f).toLinearMap := by
  ext a
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    have hci : degreeDerivation 𝒜 (AddMonoidHom.id ℤ) (i : A) = 0 := by
      rw [← zsmul_one, map_zsmul, Derivation.map_one_eq_zero, smul_zero]
    rw [AlgEquiv.toLinearMap_apply, functionWallAction_apply, functionWallDerivation,
      (degreeDerivation 𝒜 (AddMonoidHom.id ℤ)).exp_smul_toLinearMap_apply_of_mul
        (degreeDerivation_log 𝒜 f) (IsNilpotent.isNilpotent_log hf) hci
        (by simp [zsmul_eq_mul])]
    rw [← zsmul_eq_mul]
    rw [algebraMap_zpow_eq_exp 𝒜 f hf, mul_comm]
  | add a b ha hb => simp_all

end TauCeti.GradedAlgebra
