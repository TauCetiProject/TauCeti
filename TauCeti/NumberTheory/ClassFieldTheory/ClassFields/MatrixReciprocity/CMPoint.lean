/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.QuadraticPoint
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.PeriodMatrixHom
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Stabilizer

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
Shimura reciprocity, is well defined on `Gal(K_(N)/H_K)`. Conversely, a multiplication matrix
fixes the value at `τ_D` of every `F ∈ F_N` exactly when it acts trivially on `K_(N)` over `H_K`
(`forall_modularFunctionFieldGLAction_apply_cmPoint_eq_iff_mem_ker_periodMatrixArtinHom`), for
every discriminant: both conditions say that `M` is the reduction of a unit of `𝓞 K`, including
the four units at `D = -4` and the six at `D = -3`.

On the Fricke functions `f_a`, which generate `F_N` over `ℚ(ζ_N)(j)`, this right-hand side is
explicit: the matrix of multiplication by `x ∈ 𝓞 K` sends the value `f_a(τ_D)`, the Fricke formula
at the `N`-division point `(a₀ τ_D + a₁) / N` of `φ(𝓞 K) = ℤ τ_D + ℤ`, to the Fricke formula at
`φ(x)` times that point
(`unop_modularFunctionFieldGLAction_frickeModularFunction_apply_cmPoint`). For `D < -4`, where
`j(τ_D) ≠ 0, 1728`, a multiplication matrix fixes every Fricke value at `τ_D` exactly when it acts
trivially on `K_(N)` over `H_K`
(`forall_frickeModularFunction_apply_cmPoint_eq_iff_mem_ker_periodMatrixArtinHom`). For
`D = -3, -4` every Fricke function vanishes at `τ_D`
(`frickeModularFunction_apply_cmPoint_of_neg_four_le`), so the Fricke values do not see the
exceptional unit kernels there; the regularized powers `f_a² / (j - 1728)` and `f_a³ / j` do, which
is how the statement for all of `F_N` covers these two discriminants.

Let `k ⊆ ℂ` be a subfield containing `τ_D` and `j(τ_D)`, for instance the image of `H_K`, and let
`V` be the field generated over `k` by the values at `τ_D` of the functions of `F_N`. An
automorphism `σ` of `V` over `k` acts on these values through a multiplication matrix `M`, unique
modulo the units (`TauCeti.modularFunctionValueFieldPeriodMatrixHom`), and sending `σ` to the
automorphism `σ_M` of `K_(N)` over `H_K` embeds `Gal(V/k)` into `Gal(K_(N)/H_K)`
(`modularFunctionValueFieldPeriodMatrixArtinHom`,
`modularFunctionValueFieldPeriodMatrixArtinHom_injective`). So `[V : k]` divides `[K_(N) : H_K]`
(`finrank_modularFunctionValueField_cmPoint_dvd`). Shimura's reciprocity law at `τ_D` says
moreover that, for `k` the image of `H_K`, `V` is the image of `K_(N)` and this embedding is inverse
to restriction to `V`; that is not proved here.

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
    (NumberField.discr_emod_four_eq_zero_or_one K)]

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
    (NumberField.discr_emod_four_eq_zero_or_one K)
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
    (cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K))
    (QuotientGroup.eq.mpr ?_) F
  rw [← ker_periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N, MonoidHom.mem_ker, map_mul,
    map_inv, h, inv_mul_cancel]

open PeriodPair in
open scoped Real in
/-- **Multiplication matrices on Fricke values at `τ_D`.** For an imaginary quadratic field `K`
with complex embedding `φ` and `x ∈ 𝓞 K`, let `M` be the reduction modulo `N` of the matrix of
multiplication by `x` in the basis `(τ_D, 1)`. Then `f_a^M` takes at `τ_D` the value of the Fricke
formula at the `N`-division point `φ(x) (a₀ τ_D + a₁) / N` of the lattice `φ(𝓞 K) = ℤ τ_D + ℤ`:
the matrix of `x` acts on the Fricke values at `τ_D` by multiplying division points by `φ(x)`. -/
theorem unop_modularFunctionFieldGLAction_frickeModularFunction_apply_cmPoint
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) {N : ℕ} [NeZero N] (x : 𝓞 K)
    {M : GL (Fin 2) (ZMod N)}
    (hM : (M : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      (cmPointRingEquiv hK hD0 φ x).periodMulMatrix.map (Int.castRingHom (ZMod N)))
    (a : Fin 2 → ZMod N) :
    (unop (modularFunctionFieldGLAction N M) (frickeModularFunction a) :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
      ((_root_.ModularForm.E₄ (cmPoint (discr K) hD0) *
            _root_.ModularForm.E₆ (cmPoint (discr K) hD0) /
          _root_.ModularForm.discriminant (cmPoint (discr K) hD0) *
          (((N : ℂ) ^ 2)⁻¹ * ℘[(cmPoint (discr K) hD0).periodPair]
            (φ x * (((a 0).val * (cmPoint (discr K) hD0 : ℂ) + (a 1).val) / N))) /
        (2 * π * Complex.I) ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_of_quadratic
    (cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K)) _ hM,
    ← (cmPointRingEquiv_apply_eq_iff hK hD0 φ).mp rfl]

/-- **The values at `τ_D` see exactly the Artin kernel.** For an imaginary quadratic field `K` of
discriminant `D`, a level-`N` multiplication matrix `M` in the basis `(τ_D, 1)` satisfies
`F^M(τ_D) = F(τ_D)` for every `F ∈ F_N` exactly when it acts trivially on `K_(N)` over `H_K`. Both
conditions say that `M` is the reduction of a unit of `𝓞 K`; at `D = -3, -4`, where the Fricke
values all vanish, the regularized powers of the Fricke functions detect the exceptional units. -/
theorem forall_modularFunctionFieldGLAction_apply_cmPoint_eq_iff_mem_ker_periodMatrixArtinHom
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)} :
    (∀ F : modularFunctionField N,
      (unop (modularFunctionFieldGLAction N M) F :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
        (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0)))) ↔
      M ∈ (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker := by
  rw [ker_periodMatrixArtinHom]
  exact forall_modularFunctionFieldGLAction_apply_ofQuotient_eq_iff_mem_unitPeriodMatrixSubgroup
    (cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K))

/-- **The Fricke values at `τ_D` see exactly the Artin kernel, for `D < -4`.** For an imaginary
quadratic field `K` of discriminant `D < -4`, a level-`N` multiplication matrix `M` in the basis
`(τ_D, 1)` fixes the value at `τ_D` of every Fricke function `f_a`, `a ≠ 0`, of `F_N` exactly when
it acts trivially on `K_(N)` over `H_K`. Both conditions say `M = ± 1`: here `j(τ_D) ≠ 0, 1728`,
so the Fricke values separate the residues up to sign, and the units of `𝓞 K` are `± 1`. -/
theorem forall_frickeModularFunction_apply_cmPoint_eq_iff_mem_ker_periodMatrixArtinHom
    (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (hD : discr K < -4)
    (N : ℕ) [NeZero N] [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)} :
    (∀ a : Fin 2 → ZMod N, a ≠ 0 →
      (unop (modularFunctionFieldGLAction N M) (frickeModularFunction a) :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
        (frickeModularFunction a :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0)))) ↔
      M ∈ (periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N).ker := by
  have hmod := NumberField.discr_emod_four_eq_zero_or_one K
  have h₄ : _root_.ModularForm.E₄ (cmPoint (discr K) hD0) ≠ 0 := by
    rw [Ne, ← ModularForm.j_eq_zero_iff, j_cmPoint_eq_zero_iff hD0 hmod]
    omega
  have h₆ : _root_.ModularForm.E₆ (cmPoint (discr K) hD0) ≠ 0 := by
    rw [Ne, ← ModularForm.j_eq_1728_iff, j_cmPoint_eq_1728_iff hD0 hmod]
    omega
  rw [forall_unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_eq_iff h₄ h₆,
    ker_periodMatrixArtinHom_cmPointRingEquiv_of_discr_lt_neg_four hK hD0 φ hD,
    Subgroup.mem_zpowers_neg_one_iff, Subtype.ext_iff, Subtype.ext_iff, coe_neg_periodMatrixGroup,
    OneMemClass.coe_one]

/-- **At `D = -3, -4` the Fricke functions vanish at `τ_D`.** For an imaginary quadratic field of
discriminant `D ∈ {-3, -4}`, `j(τ_D)` is `0` or `1728`, where `E₄` or `E₆` vanishes, so every
Fricke function of `F_N` vanishes at `τ_D`. Their values cannot detect the exceptional unit
kernels of `TauCeti.ClassFieldTheory.periodMatrixArtinHom` at these discriminants. -/
theorem frickeModularFunction_apply_cmPoint_of_neg_four_le (hD0 : discr K < 0)
    (hD : -4 ≤ discr K) {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) :
    (frickeModularFunction a :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) = ((0 : ℂ) : OnePoint ℂ) := by
  have hmod := NumberField.discr_emod_four_eq_zero_or_one K
  rw [coe_frickeModularFunction, frickeMeromorphicFunction_ofQuotient_mk,
    frickeFunction_apply_eq_zero_of_E₄_mul_E₆_eq_zero]
  rw [mul_eq_zero, ← ModularForm.j_eq_zero_iff, ← ModularForm.j_eq_1728_iff,
    j_cmPoint_eq_zero_iff hD0 hmod, j_cmPoint_eq_1728_iff hD0 hmod]
  omega

/-- **The Galois group of the value field at `τ_D` inside `Gal(K_(N)/H_K)`.** Let `K` be an
imaginary quadratic field of discriminant `D` with a complex embedding `φ`, and `k ⊆ ℂ` a subfield
containing `τ_D` and `j(τ_D)`. An automorphism `σ` of the field generated over `k` by the values at
`τ_D` of `F_N` is sent to the automorphism `σ_M` of `K_(N)` over `H_K` induced by a level-`N`
multiplication matrix `M` in the basis `(τ_D, 1)` with `σ(F(τ_D)) = F^M(τ_D)` for every `F ∈ F_N`
finite at `τ_D`
(`modularFunctionValueFieldPeriodMatrixArtinHom_eq_periodMatrixArtinHom_iff`). -/
def modularFunctionValueFieldPeriodMatrixArtinHom (hK : finrank ℚ K = 2) (hD0 : discr K < 0)
    (φ : K →+* ℂ) (N : ℕ) [NeZero N]
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
    {k : Subfield ℂ} (hτk : (cmPoint (discr K) hD0 : ℂ) ∈ k)
    (hjk : ModularForm.j (cmPoint (discr K) hD0) ∈ k) :
    Gal(modularFunctionValueField N (cmPoint (discr K) hD0) k/k) →*
      Gal(rayClassField (Modulus.spanNat K N)/hilbertClassField K) :=
  (periodMatrixQuotientArtinEquiv (cmPointRingEquiv hK hD0 φ) N).toMonoidHom.comp
    (modularFunctionValueFieldPeriodMatrixHom N
      (cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K)) hτk hjk)

section ValueField

variable (hK : finrank ℚ K = 2) (hD0 : discr K < 0) (φ : K →+* ℂ) (N : ℕ) [NeZero N]
  [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
  [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))]
  {k : Subfield ℂ} (hτk : (cmPoint (discr K) hD0 : ℂ) ∈ k)
  (hjk : ModularForm.j (cmPoint (discr K) hD0) ∈ k)

/-- **Characterization of `modularFunctionValueFieldPeriodMatrixArtinHom`.** An automorphism `σ` of
the value field at `τ_D` over `k` is sent to the automorphism `σ_M` of `K_(N)` over `H_K` induced
by a multiplication matrix `M` exactly when `σ(F(τ_D)) = F^M(τ_D)` for every `F ∈ F_N` finite at
`τ_D`. -/
theorem modularFunctionValueFieldPeriodMatrixArtinHom_eq_periodMatrixArtinHom_iff
    (σ : Gal(modularFunctionValueField N (cmPoint (discr K) hD0) k/k))
    (M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
      ((-cmTraceCoeff (discr K) : ℤ) : ZMod N)) :
    modularFunctionValueFieldPeriodMatrixArtinHom hK hD0 φ N hτk hjk σ =
        periodMatrixArtinHom (cmPointRingEquiv hK hD0 φ) N M ↔
      ∀ (F : modularFunctionField N) (z : ℂ)
        (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) = z),
        (unop (modularFunctionFieldGLAction N M) F :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ (cmPoint (discr K) hD0))) =
          ((σ ⟨z, mem_modularFunctionValueField k F hz⟩ :
            modularFunctionValueField N (cmPoint (discr K) hD0) k) : ℂ) := by
  rw [periodMatrixArtinHom_apply, modularFunctionValueFieldPeriodMatrixArtinHom,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (MulEquiv.injective _).eq_iff]
  exact modularFunctionValueFieldPeriodMatrixHom_eq_mk_iff _ _ _ σ M

/-- **The values at `τ_D` see the value field faithfully in `Gal(K_(N)/H_K)`.** The homomorphism
`modularFunctionValueFieldPeriodMatrixArtinHom` is injective. -/
theorem modularFunctionValueFieldPeriodMatrixArtinHom_injective :
    Function.Injective (modularFunctionValueFieldPeriodMatrixArtinHom hK hD0 φ N hτk hjk) :=
  (MulEquiv.injective _).comp (modularFunctionValueFieldPeriodMatrixHom_injective _ _ _)

include hK hτk hjk in
/-- **The degree of the value field at `τ_D` divides the ray degree.** For an imaginary quadratic
field `K` of discriminant `D` and a subfield `k ⊆ ℂ` containing `τ_D` and `j(τ_D)`, the degree over
`k` of the field generated by the values at `τ_D` of the level-`N` modular functions of `F_N`
divides `[K_(N) : H_K]`. -/
theorem finrank_modularFunctionValueField_cmPoint_dvd :
    finrank k (modularFunctionValueField N (cmPoint (discr K) hD0) k) ∣
      finrank (hilbertClassField K) (rayClassField (Modulus.spanNat K N)) := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have : IsGalois (hilbertClassField K) (rayClassField (Modulus.spanNat K N)) :=
    IsGalois.tower_top_of_isGalois K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))
  have : FiniteDimensional (hilbertClassField K) (rayClassField (Modulus.spanNat K N)) :=
    FiniteDimensional.right K (hilbertClassField K) (rayClassField (Modulus.spanNat K N))
  rw [← IsGalois.card_aut_eq_finrank (hilbertClassField K) (rayClassField (Modulus.spanNat K N)),
    ← Nat.card_congr (periodMatrixQuotientArtinEquiv (cmPointRingEquiv hK hD0 φ) N).toEquiv]
  exact finrank_modularFunctionValueField_dvd_card
    (cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K)) hτk hjk

end ValueField

end Values

end TauCeti.ClassFieldTheory
