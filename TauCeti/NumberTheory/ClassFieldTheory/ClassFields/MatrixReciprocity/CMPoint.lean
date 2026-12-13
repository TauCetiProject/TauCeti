/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.QuadraticPoint

/-!
# Multiplication-matrix reciprocity at the CM point `τ_D`

Let `K` be an imaginary quadratic field of discriminant `D`, with a complex embedding `φ`, and let
`τ_D = TauCeti.BinaryQuadraticForm.cmPoint D` be the CM point of minimal polynomial
`X² + B X + C`. The ring isomorphism
`TauCeti.BinaryQuadraticForm.cmPointRingEquiv : 𝓞 K ≃+* QuadraticAlgebra ℤ (-C) (-B)` writes
algebraic integers in the basis `(τ_D, 1)`, so that the multiplication matrix of `s τ_D + t` is
`!![t - B s, -C s; s, t]`. Feeding it to `TauCeti.ClassFieldTheory.periodMatrixArtinHom` gives the
action of these matrices on the ray class field `K_(N)` over the Hilbert class field `H_K`. This
file computes the kernel of that action, the reduction of the units of `𝓞 K`, in each case:

* `ker_periodMatrixArtinHom_cmPointRingEquiv_of_discr_lt_neg_four`: for `D < -4` the kernel is
  `{±1}`;
* `zpowers_neg_one_lt_ker_periodMatrixArtinHom_cmPointRingEquiv_iff`: for `N ≥ 2` the kernel is
  strictly larger than `{±1}` exactly when `D ∈ {-3, -4}`;
* `mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_four`: for `D = -4`
  (`τ_D = i`, `B = 0`, `C = 1`) the kernel is `{±1, ±!![0, -1; 1, 0]}`, the matrices of `±1, ±i`;
* `mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_three`: for `D = -3`
  (`τ_D = (3 + √-3) / 2`, `B = -3`, `C = 3`) the kernel consists of the six matrices of the sixth
  roots of unity `±1, ±(τ_D - 1), ±(τ_D - 2)`.

The same matrices act on the field `F_N` of level-`N` modular functions with Fourier coefficients
in `ℚ(ζ_N)` (`TauCeti.modularFunctionFieldGLAction`), and the value `F^M(τ_D)` depends only on the
automorphism of `K_(N)` over `H_K` that `M` induces
(`modularFunctionFieldGLAction_apply_ofQuotient_cmPoint_eq_of_periodMatrixArtinHom_eq`). So sending
the automorphism `σ_M` induced by `M` to the family of values `F ↦ F^M(τ_D)`, the right-hand side of
Shimura reciprocity, is well defined on `Gal(K_(N)/H_K)`.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2 (the group
  `W_(N, τ_K)` and Proposition 2.5).
* D. A. Cox, *Primes of the Form x² + ny²*, §§9, 11.
-/

public noncomputable section

open Module NumberField QuadraticAlgebra TauCeti.GlobalNumberFields TauCeti.BinaryQuadraticForm
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **The kernel away from `D = -3, -4`.** For an imaginary quadratic field of discriminant
`D < -4`, a multiplication matrix in the basis `(τ_D, 1)` acts trivially on `K_(N)` over `H_K`
exactly when it is `±1`. -/
theorem ker_periodMatrixArtinHom_cmPointRingEquiv_of_discr_lt_neg_four
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K < -4)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))] :
    (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker = Subgroup.zpowers (-1) := by
  rw [ker_periodMatrixArtinHom, unitPeriodMatrixSubgroup_eq_zpowers_neg_one]
  rwa [discr_neg_cmNormCoeff_neg_cmTraceCoeff
    (TauCeti.NumberField.discr_emod_four_eq_zero_or_one K)]

/-- **The kernel exceeds `{±1}` exactly at `D = -3, -4`.** For an imaginary quadratic field of
discriminant `D` and a level `N ≥ 2`, the kernel of the multiplication-matrix action on `K_(N)`
over `H_K` strictly contains `{±1}` if and only if `-4 ≤ D`, that is `D ∈ {-3, -4}`. -/
theorem zpowers_neg_one_lt_ker_periodMatrixArtinHom_cmPointRingEquiv_iff
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))] (hN : N ≠ 1) :
    Subgroup.zpowers (-1) < (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker ↔
      -4 ≤ discr K := by
  have hd := discr_neg_cmNormCoeff_neg_cmTraceCoeff
    (TauCeti.NumberField.discr_emod_four_eq_zero_or_one K)
  rw [ker_periodMatrixArtinHom,
    zpowers_neg_one_lt_unitPeriodMatrixSubgroup_iff (hd.symm ▸ hD0) hN, hd]

/-- **The exceptional kernel at `D = -4`.** For an imaginary quadratic field of discriminant `-4`,
where `τ_D = i`, a multiplication matrix in the basis `(i, 1)` acts trivially on `K_(N)` over
`H_K` exactly when it is one of the matrices `±1`, `±!![0, -1; 1, 0]` of the units `±1, ±i`. -/
theorem mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_four
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K = -4)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)} :
    M ∈ (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker ↔
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = -1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![0, -1; 1, 0] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![0, 1; -1, 0] := by
  rw [ker_periodMatrixArtinHom]
  generalize ha : -cmNormCoeff (discr K) = a at M ⊢
  generalize hb : -cmTraceCoeff (discr K) = b at M ⊢
  norm_num [hD, cmNormCoeff_def, cmTraceCoeff_def] at ha hb
  subst a b
  exact mem_unitPeriodMatrixSubgroup_neg_one_zero_iff

/-- **The exceptional kernel at `D = -3`.** For an imaginary quadratic field of discriminant `-3`,
where `τ_D = (3 + √-3) / 2` has minimal polynomial `X² - 3X + 3`, a multiplication matrix in the
basis `(τ_D, 1)` acts trivially on `K_(N)` over `H_K` exactly when it is one of the matrices `±1`,
`±!![2, -3; 1, -1]`, `±!![1, -3; 1, -2]` of the six units `±1, ±(τ_D - 1), ±(τ_D - 2)`. -/
theorem mem_ker_periodMatrixArtinHom_cmPointRingEquiv_iff_of_discr_eq_neg_three
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K = -3)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)} :
    M ∈ (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker ↔
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = -1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![2, -3; 1, -1] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![-2, 3; -1, 1] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![1, -3; 1, -2] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![-1, 3; -1, 2] := by
  rw [ker_periodMatrixArtinHom]
  generalize ha : -cmNormCoeff (discr K) = a at M ⊢
  generalize hb : -cmTraceCoeff (discr K) = b at M ⊢
  norm_num [hD, cmNormCoeff_def, cmTraceCoeff_def] at ha hb
  subst a b
  exact mem_unitPeriodMatrixSubgroup_neg_three_three_iff

section Values

open CongruenceSubgroup MulOpposite _root_.Subgroup.CompactifiedQuotient TauCeti.RiemannSurface

/-- **Values at `τ_D` factor through `Gal(K_(N)/H_K)`.** For an imaginary quadratic field `K` of
discriminant `D`, if two level-`N` multiplication matrices `M`, `M'` in the basis `(τ_D, 1)` act
as the same automorphism of `K_(N)` over `H_K`, then `F^M` and `F^M'` take the same value at `τ_D`
for every `F ∈ F_N`. -/
theorem modularFunctionFieldGLAction_apply_ofQuotient_cmPoint_eq_of_periodMatrixArtinHom_eq
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M M' : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)}
    (h : periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N M =
      periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N M')
    (F : modularFunctionField N) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
      (unop (modularFunctionFieldGLAction N M') F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) := by
  refine modularFunctionFieldGLAction_apply_ofQuotient_eq_of_mk_eq
    (cmPoint_quadratic hD0 (TauCeti.NumberField.discr_emod_four_eq_zero_or_one K))
    (QuotientGroup.eq.mpr ?_) F
  rw [← ker_periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N, MonoidHom.mem_ker, map_mul,
    map_inv, h, inv_mul_cancel]

end Values

end TauCeti.ClassFieldTheory
