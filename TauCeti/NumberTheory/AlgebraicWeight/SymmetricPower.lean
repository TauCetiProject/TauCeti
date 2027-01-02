/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.CoefficientModule
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.InverseTranspose
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import TauCeti.RingTheory.MvPolynomial.BinaryMonomial

/-!
# The one-variable coefficient module `L_{n,s}` as a symmetric power

With a single label, the algebraic coefficient module `L_n(K)` of `TauCeti.algWeightModule` is
the module of polynomials of degree at most `n` in one variable `z`. Writing `z^m` as
`e₁^m e₂^{n - m}` identifies it with the `n`-th symmetric power `Symⁿ(K²)` of the standard
representation over any commutative semiring `K`. When `K` is a commutative ring, the
weight-`(n, s)` slash becomes a determinant twist of the symmetric power, and the corresponding
left action of `GL₂(K)` is the twist of `TauCeti.symPowerRep` by `det^{-n-s}`.

The identification passes through the binary forms of degree `n`: `z^m ↦ x^m y^{n - m}`, with
`x = X 0` and `y = X 1`, carries the untwisted slash
`z^m ↦ (a z + b)^m (c z + d)^{n - m}` to the linear substitution
`x ↦ a x + b y`, `y ↦ c x + d y` of `MvPolynomial.linearSubstRep`
(`TauCeti.algWeightMatrixRepEquivLinearSubstRep`); its inverse sets `x = z` and `y = 1`. The
substitution by `γ` is the substitution of standard vectors by the transpose `γᵀ`, so on
`Symⁿ(K²)` the slash `P ↦ P ∣ γ` becomes `det(γ)^s · Symⁿ(γᵀ)`
(`TauCeti.algWeightSymPowerEquiv_algWeightSlash`).

Since `γ ↦ γᵀ` reverses products, this is a right action. The left action `g ↦ (· ∣ g⁻¹)` involves
the inverse transpose `(g⁻¹)ᵀ = det(g)⁻¹ S⁻¹ g S` with `S = !![0, -1; 1, 0]`
(`TauCeti.symPowerRep_mapGL_S_inverseTranspose`), so composing with `Symⁿ(S)`
identifies it with `Symⁿ(K²) ⊗ det^{-n-s}`, the twist `Representation.charTwist` of
`TauCeti.symPowerRep` (`TauCeti.algWeightInvActionEquivCharTwistSymPowerRep`).

The single label is any type `ι` with `[Unique ι]`, so that the statements apply to the
one-embedding case of the several-variable modules.

## Main definitions

* `TauCeti.algWeightMatrixRepEquivLinearSubstRep K n`: the untwisted slash on `L_n(K)` is the
  linear substitution on binary forms of degree `n`.
* `TauCeti.algWeightSymPowerEquiv K n`: the linear equivalence `L_n(K) ≃ Symⁿ(K²)`,
  `z^m ↦ e₁^m e₂^{n - m}`.
* `TauCeti.algWeightInvActionEquivCharTwistSymPowerRep K n s`: the left action `g ↦ (· ∣ g⁻¹)`
  of the weight-`(n, s)` slash is equivalent to `Symⁿ(K²) ⊗ det^{-n-s}`.

## Main results

* `TauCeti.coe_algWeightMatrixRepEquivLinearSubstRep_monomial`: `z^m ↦ x^m y^{n - m}`.
* `TauCeti.coe_algWeightMatrixRepEquivLinearSubstRep_symm_apply`: the inverse sets `x = z`,
  `y = 1`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_algWeightSymPowerEquiv` and
  `TauCeti.coe_algWeightSymPowerEquiv_symm_apply`: `TauCeti.algWeightSymPowerEquiv` through binary
  forms, and its inverse as the dehomogenization `Q(x, y) ↦ Q(z, 1)`.
* `TauCeti.algWeightSymPowerEquiv_monomial`: `z^m ↦ e₁^m e₂^{n - m}`.
* `TauCeti.algWeightSymPowerEquiv_algWeightSlash`: the slash by `γ` becomes
  `det(γ)^s · Symⁿ(γᵀ)`.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320, Cambridge University Press (2007), §9.
-/

public section

open MvPolynomial Matrix MulOpposite
open scoped TensorProduct

namespace TauCeti

variable {ι : Type*}

section Semiring

variable {K : Type*} [CommSemiring K] [Fintype ι] [DecidableEq ι] [Unique ι]

variable (ι) in
/-- The renaming `(i, p) ↦ p.rev` of the variables of a single block of two: the homogenizing
variable `Y = X (i, 0)` becomes `X 1` and the affine variable `X (i, 1)` becomes `X 0`. -/
private def blockRevEquiv : ι × Fin 2 ≃ Fin 2 :=
  (Equiv.uniqueProd (Fin 2) ι).trans Fin.revPerm

omit [Fintype ι] [DecidableEq ι] in
@[simp]
private theorem blockRevEquiv_apply (x : ι × Fin 2) : blockRevEquiv ι x = x.2.rev :=
  (rfl)

omit [Fintype ι] in
/-- With a single block, the multihomogeneous polynomials of multidegree `n` are renamed onto the
binary forms of degree `n default`. -/
private noncomputable def multiHomogeneousEquivHomogeneous (n : ι → ℕ) :
    multiHomogeneousSubmodule K (Fin 2) n ≃ₗ[K] homogeneousSubmodule (Fin 2) K (n default) :=
  (renameEquiv K (blockRevEquiv ι)).toLinearEquiv.ofSubmodules _ _ <| by
    ext Q
    rw [Submodule.mem_map_equiv, mem_multiHomogeneousSubmodule, mem_homogeneousSubmodule,
      isMultiHomogeneous_iff_isHomogeneous,
      ← IsHomogeneous.rename_isHomogeneous_iff (blockRevEquiv ι).injective]
    simp [rename_rename]

/-- Renaming the single block intertwines the block-diagonal substitution of
`TauCeti.algWeightSubstMatrix γ` with the linear substitution by `γ default`. -/
private theorem rename_linearSubst_algWeightSubstMatrix (γ : ι → Matrix (Fin 2) (Fin 2) K)
    (Q : MvPolynomial (ι × Fin 2) K) :
    rename (blockRevEquiv ι) (linearSubst (algWeightSubstMatrix γ) Q) =
      linearSubst (γ default) (rename (blockRevEquiv ι) Q) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun ⟨i, p⟩ ↦ ?_
  obtain rfl := Unique.eq_default i
  obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
  · simp only [AlgHom.comp_apply, rename_X, linearSubst_algWeightSubstMatrix_X_zero]
    simp [Fin.sum_univ_two]
  · simp only [AlgHom.comp_apply, rename_X, linearSubst_algWeightSubstMatrix_X_one]
    simp [Fin.sum_univ_two]

variable (K) in
/-- **The untwisted slash in one variable is the substitution on binary forms.** With a single
label, `z^m ↦ x^m y^{n - m}` (`x = X 0`, `y = X 1`) identifies `L_n(K)` with the binary forms of
degree `n`, carrying the untwisted slash
`P ↦ (c z + d)^n P((a z + b) / (c z + d))` by `γ = !![a, b; c, d]` to the substitution
`x ↦ a x + b y`, `y ↦ c x + d y`. -/
noncomputable def algWeightMatrixRepEquivLinearSubstRep (n : ι → ℕ) :
    (algWeightMatrixRep K n).Equiv
      ((linearSubstRep (Fin 2) K (n default)).comp
        (MonoidHom.op (Pi.evalMonoidHom (fun _ ↦ Matrix (Fin 2) (Fin 2) K) default))) :=
  .mk ((blockDehomogenizeEquiv K n).symm.trans (multiHomogeneousEquivHomogeneous n)) fun γ ↦ by
    refine LinearMap.ext fun P ↦ Subtype.ext ?_
    have h : (blockDehomogenizeEquiv K n).symm (algWeightMatrixRep K n γ P) =
        algWeightHomogeneousRep K n γ ((blockDehomogenizeEquiv K n).symm P) := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext <| by simp [coe_algWeightMatrixRep_apply]
    simp [h, multiHomogeneousEquivHomogeneous, rename_linearSubst_algWeightSubstMatrix]

/-- `TauCeti.algWeightMatrixRepEquivLinearSubstRep` sends `z^m` to `x^m y^{n - m}`. -/
theorem coe_algWeightMatrixRepEquivLinearSubstRep_monomial {n : ι → ℕ} {m : ι →₀ ℕ}
    (hm : ∀ i, m i ≤ n i) :
    (algWeightMatrixRepEquivLinearSubstRep K n ⟨monomial m 1, by simp [hm]⟩ :
        MvPolynomial (Fin 2) K) =
      X 0 ^ m default * X 1 ^ (n default - m default) := by
  have h := coe_blockDehomogenizeEquiv_symm_monomial (R := K) hm
  simp only [algWeightMatrixRepEquivLinearSubstRep, multiHomogeneousEquivHomogeneous] at h ⊢
  simp [h]

/-- The inverse of `TauCeti.algWeightMatrixRepEquivLinearSubstRep` dehomogenizes a binary form
`Q(x, y)` to `Q(z, 1)`. -/
@[simp]
theorem coe_algWeightMatrixRepEquivLinearSubstRep_symm_apply {n : ι → ℕ}
    (Q : homogeneousSubmodule (Fin 2) K (n default)) :
    ((algWeightMatrixRepEquivLinearSubstRep K n).symm Q : MvPolynomial ι K) =
      aeval ![X default, 1] (Q : MvPolynomial (Fin 2) K) := by
  have h : blockDehomogenize.comp (rename (blockRevEquiv ι).symm) =
      aeval (R := K) ![X default, 1] := by
    refine algHom_ext fun p ↦ ?_
    obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    · simp [blockRevEquiv]
    · simp [blockRevEquiv]
  simp [algWeightMatrixRepEquivLinearSubstRep, multiHomogeneousEquivHomogeneous, ← h]

/-- `TauCeti.algWeightMatrixRepEquivLinearSubstRep` carries the untwisted slash by `γ` to the
linear substitution by `γ default`. -/
@[simp]
theorem coe_algWeightMatrixRepEquivLinearSubstRep_algWeightMatrixRep {n : ι → ℕ}
    (γ : (ι → Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ) (P : algWeightModule K n) :
    (algWeightMatrixRepEquivLinearSubstRep K n (algWeightMatrixRep K n γ P) :
        MvPolynomial (Fin 2) K) =
      linearSubst (γ.unop default) (algWeightMatrixRepEquivLinearSubstRep K n P) := by
  have h := (algWeightMatrixRepEquivLinearSubstRep K n).toIntertwiningMap.isIntertwining _ _ γ P
  rw [Representation.Equiv.coe_toIntertwiningMap] at h
  rw [h]
  simp

variable (K) in
/-- **The one-variable coefficient module as a symmetric power**: the linear equivalence
`L_n(K) ≃ Symⁿ(K²)`, `z^m ↦ e₁^m e₂^{n - m}` (`TauCeti.algWeightSymPowerEquiv_monomial`), through
the binary forms of `TauCeti.algWeightMatrixRepEquivLinearSubstRep` and
`TauCeti.symPowerRepEquivPolynomialRep`. -/
noncomputable def algWeightSymPowerEquiv (n : ι → ℕ) :
    algWeightModule K n ≃ₗ[K] Sym[K]^(n default) (Fin 2 → K) :=
  (algWeightMatrixRepEquivLinearSubstRep K n).toLinearEquiv.trans
    (symPowerRepEquivPolynomialRep K 2 (n default)).toLinearEquiv.symm

/-- `TauCeti.algWeightSymPowerEquiv`, read as a binary form through
`TauCeti.symPowerRepEquivPolynomialRep`, is `TauCeti.algWeightMatrixRepEquivLinearSubstRep`. -/
@[simp]
theorem coe_symPowerRepEquivPolynomialRep_algWeightSymPowerEquiv {n : ι → ℕ}
    (P : algWeightModule K n) :
    (symPowerRepEquivPolynomialRep K 2 (n default) (algWeightSymPowerEquiv K n P) :
        MvPolynomial (Fin 2) K) =
      algWeightMatrixRepEquivLinearSubstRep K n P := by
  simp only [algWeightSymPowerEquiv, LinearEquiv.trans_apply, Representation.Equiv.coe_symm,
    Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.apply_symm_apply]

/-- The inverse of `TauCeti.algWeightSymPowerEquiv` dehomogenizes the binary form `Q(x, y)` of a
symmetric tensor to `Q(z, 1)`. -/
@[simp]
theorem coe_algWeightSymPowerEquiv_symm_apply {n : ι → ℕ} (x : Sym[K]^(n default)(Fin 2 → K)) :
    ((algWeightSymPowerEquiv K n).symm x : MvPolynomial ι K) =
      aeval ![X default, 1]
        (symPowerRepEquivPolynomialRep K 2 (n default) x : MvPolynomial (Fin 2) K) := by
  simp only [algWeightSymPowerEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    Representation.Equiv.coe_symm, Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap,
    coe_algWeightMatrixRepEquivLinearSubstRep_symm_apply]

/-- `TauCeti.algWeightSymPowerEquiv` sends `z^m` to the symmetric tensor `e₁^m e₂^{n - m}`. -/
theorem algWeightSymPowerEquiv_monomial {n : ι → ℕ} {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ n i) :
    algWeightSymPowerEquiv K n ⟨monomial m 1, by simp [hm]⟩ =
      ⨂ₛ[K] l : Fin (n default),
        (Pi.single (if (l : ℕ) < m default then 0 else 1) 1 : Fin 2 → K) := by
  have hmon : algWeightMatrixRepEquivLinearSubstRep K n ⟨monomial m 1, by simp [hm]⟩ =
      ⟨polynomialMonomial K (n default) (n default - m default),
        polynomialMonomial_mem_homogeneousSubmodule K _ _⟩ := Subtype.ext <| by
    rw [coe_algWeightMatrixRepEquivLinearSubstRep_monomial hm, Subtype.coe_mk,
      polynomialMonomial_of_le (Nat.sub_le _ _), Nat.sub_sub_self (hm default)]
  have h := symPowerRepEquivPolynomialRep_symm_polynomialMonomial (k := K)
    (Nat.sub_le (n default) (m default))
  rw [Nat.sub_sub_self (hm default)] at h
  simp only [algWeightSymPowerEquiv, LinearEquiv.trans_apply, Representation.Equiv.coe_symm,
    Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap]
  rw [hmon, h]

end Semiring

section Twist

variable {K : Type*} [CommRing K] [Fintype ι] [DecidableEq ι] [Unique ι]

/-- **The weight-`(n, s)` slash on the symmetric power.** In one variable,
`TauCeti.algWeightSymPowerEquiv` carries the slash `P ↦ P ∣ γ` to `det(γ)^s · Symⁿ(γᵀ)`. -/
@[simp]
theorem algWeightSymPowerEquiv_algWeightSlash (n : ι → ℕ) (s : ι → ℤ) (γ : ι → GL (Fin 2) K)
    (P : algWeightModule K n) :
    algWeightSymPowerEquiv K n (algWeightSlash n s γ P) =
      ((GeneralLinearGroup.det (γ default) ^ s default : Kˣ) : K) •
        symPowerRep K 2 (n default) (GeneralLinearGroup.transposeMulEquiv (Fin 2) (γ default)).unop
          (algWeightSymPowerEquiv K n P) := by
  rw [algWeightSlash_eq_smul, LinearMap.smul_apply, map_smul, Fintype.prod_unique]
  congr 1
  apply (symPowerRepEquivPolynomialRep K 2 (n default)).toLinearEquiv.injective
  refine Subtype.ext ?_
  simp only [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
    coe_symPowerRepEquivPolynomialRep_algWeightSymPowerEquiv,
    coe_symPowerRepEquivPolynomialRep_symPowerRep,
    coe_algWeightMatrixRepEquivLinearSubstRep_algWeightMatrixRep,
    GeneralLinearGroup.coe_unop_transposeMulEquiv, unop_op]
  rw [polynomialAction_eq_linearSubst_transpose, transpose_transpose]

variable (K) in
/-- **The left action of the weight-`(n, s)` slash is `Symⁿ(K²) ⊗ det^{-n-s}`.** In one variable,
the representation `g ↦ (· ∣ g⁻¹)` of `GL₂(K)` on `L_n(K)` is equivalent to the twist of the
symmetric power `TauCeti.symPowerRep` by `det^{-n-s}`. The equivalence is
`TauCeti.algWeightSymPowerEquiv` followed by `Symⁿ(S)` for `S = !![0, -1; 1, 0]`, the image of
`ModularGroup.S` (`TauCeti.algWeightInvActionEquivCharTwistSymPowerRep_apply`). -/
noncomputable def algWeightInvActionEquivCharTwistSymPowerRep (n : ι → ℕ) (s : ι → ℤ) :
    Representation.Equiv
      ((algWeightAction K n s).comp ((MonoidHom.op (Pi.constMonoidHom ι (GL (Fin 2) K))).comp
        (MulEquiv.inv' (GL (Fin 2) K)).toMonoidHom))
      (Representation.charTwist ((zpowGroupHom (-(n default : ℤ) - s default)).comp
        GeneralLinearGroup.det) (symPowerRep K 2 (n default))) :=
  .mk ((algWeightSymPowerEquiv K n).trans (LinearMap.GeneralLinearGroup.toLinearEquiv
      ((symPowerRep K 2 (n default)).asGroupHom (SpecialLinearGroup.mapGL K ModularGroup.S))))
    fun g ↦ LinearMap.ext fun P ↦ by
      have hg : ((MonoidHom.op (Pi.constMonoidHom ι (GL (Fin 2) K))).comp
          (MulEquiv.inv' (GL (Fin 2) K)).toMonoidHom) g = op fun _ ↦ g⁻¹ := by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.inv'_apply,
          MonoidHom.op_apply_apply, Function.comp_apply, unop_op]
        exact congrArg op (funext (Pi.constMonoidHom_apply ι _ g⁻¹))
      rw [MonoidHom.comp_apply, hg, algWeightAction_op]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Representation.asGroupHom_apply,
        Representation.charTwist_apply_apply]
      rw [algWeightSymPowerEquiv_algWeightSlash, map_smul,
        GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, inv_inv,
        symPowerRep_mapGL_S_inverseTranspose, smul_smul, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul]
      congr 2
      simp only [MonoidHom.comp_apply, zpowGroupHom_apply, map_inv]
      group

/-- `TauCeti.algWeightInvActionEquivCharTwistSymPowerRep` is `TauCeti.algWeightSymPowerEquiv`
followed by `Symⁿ(S)` for `S = !![0, -1; 1, 0]`. -/
@[simp]
theorem algWeightInvActionEquivCharTwistSymPowerRep_apply (n : ι → ℕ) (s : ι → ℤ)
    (P : algWeightModule K n) :
    algWeightInvActionEquivCharTwistSymPowerRep K n s P =
      symPowerRep K 2 (n default) (SpecialLinearGroup.mapGL K ModularGroup.S)
        (algWeightSymPowerEquiv K n P) := by
  simp only [algWeightInvActionEquivCharTwistSymPowerRep, Representation.Equiv.mk_apply,
    LinearEquiv.trans_apply, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    Representation.asGroupHom_apply]

end Twist

end TauCeti
