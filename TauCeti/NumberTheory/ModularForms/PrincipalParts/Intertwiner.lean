/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.NumberTheory.ModularForms.VectorValued.Intertwiner

/-!
# Intertwiners and coefficient vectors of vector-valued weak forms

Let `ρ` and `σ` be representations of `SL₂(ℤ)` on `ℂ^ι` and `ℂ^κ`, and let `P` be a matrix with
`P ρ(γ) = σ(γ) P` for every `γ`. If `F` is a vector-valued weak form of weight `k` for `ρ`, then
`P F` is one for `σ`.

Suppose that `ρ(T)` is diagonalizable, `E⁻¹ ρ(T) E = diag (exp (2πi r_j))`. The component
`(E⁻¹ F)_j` has an expansion in the exponentials `exp (2πi (r_j + n) τ)`, whose coefficients depend
on the eigenbasis `E` and on the lifts `r_j`. Collecting the terms of all components with the same
exponent `x ∈ ℂ` gives a vector `c_F(x) ∈ ℂ^ι` in the original coordinates (`exponentCoeff`), and
`F(τ) = ∑ₓ exp (2πi x τ) c_F(x)` for `τ` high in the upper half-plane. In this form an intertwiner
acts without any shift of indices: `c_{P F}(x) = P c_F(x)`. In particular `c_F(x)` does not depend
on `E` or on the lifts `r_j`. Moreover `ρ(T) c_F(x) = exp (2πi x) c_F(x)`, the vectors `c_F(x)` lie
in every `ρ(T)`-invariant subspace containing the values of `F`, and together they determine `F`.

## Main declarations

* `TauCeti.PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.mulVec`: `P F` is a weak form
  for `σ`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.exponentCoeff`: the coefficient vector
  `c_F(x)`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.hasSum_exponentCoeff`: the
  expansion of `F`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.exponentCoeff_mulVec`: the
  formula `c_{P F}(x) = P c_F(x)`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.mulVec_exponentCoeff`: the eigenvector equation
  for `c_F(x)`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.exponentCoeff_mem`: `c_F(x)`
  lies in every invariant subspace containing the values of `F`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.eq_of_exponentCoeff_eq`: the
  coefficient vectors determine `F`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, Contrib. Math. Comput. Sci. 8,
  Springer, 2014, 247–286 (arXiv:1310.4458), §2.
-/

public noncomputable section

open UpperHalfPlane Function Filter Complex Matrix
open scoped MatrixGroups Manifold ModularForm Real

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {σ : SL(2, ℤ) →* GL κ ℂ} {F : ℍ → ι → ℂ}
  {E : GL ι ℂ} {E' : GL κ ℂ} {r : ι → ℂ} {s : κ → ℂ}

/-- **Intertwiners preserve weak forms.** If `F` is a weak form of weight `k` for `ρ` and
`P ρ(γ) = σ(γ) P` for every `γ`, then `P F` is a weak form of weight `k` for `σ`. The matrix `P`
may be rectangular or singular. -/
theorem IsVectorWeakForm.mulVec (hF : IsVectorWeakForm k ρ F) {P : Matrix κ ι ℂ}
    (hP : ∀ γ, P * (ρ γ : Matrix ι ι ℂ) = (σ γ : Matrix κ κ ℂ) * P) :
    IsVectorWeakForm k σ fun τ ↦ P *ᵥ F τ where
  mdifferentiable l := by
    rw [fun_mulVec_apply_eq_sum]
    exact MDifferentiable.sum fun j _ ↦ (hF.mdifferentiable j).const_smul (P l j)
  slash_eq γ l := funext fun τ ↦
    VectorValuedModularForm.slash_mulVec (hP γ) (fun τ j ↦ congrFun (hF.slash_eq γ j) τ) τ l
  exists_bound l a b C hC := by
    choose A B hAB using fun j ↦ hF.exists_bound j a b C hC
    obtain ⟨M, hM⟩ := Finite.exists_le B
    refine ⟨∑ j, ‖P l j‖ * |A j|, M, fun τ ha hb hτ ↦ ?_⟩
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    have := τ.im_pos.le
    rw [norm_mul, mul_assoc]
    grw [hAB j τ ha hb hτ, le_abs_self (A j), hM j]

/-! ### Coefficient vectors at actual exponents -/

/-- The coefficient vector `c_F(x)` of `F` at the exponent `x ∈ ℂ`, computed from an eigenbasis `E`
of translation and lifts `r` of the exponents. In the eigenbasis, its `j`-th entry is the
coefficient of `exp (2πi x τ)` in the expansion of `(E⁻¹ F)_j`, which is zero unless
`x ∈ r_j + ℤ`. -/
def exponentCoeff (E : GL ι ℂ) (r : ι → ℂ) (F : ℍ → ι → ℂ) (x : ℂ) : ι → ℂ :=
  (E : Matrix ι ι ℂ) *ᵥ fun j ↦ extend (fun n : ℤ ↦ r j + n)
    (gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j) 0 x

/-- The coefficient vector in the eigenbasis `E`. -/
theorem inv_mulVec_exponentCoeff (E : GL ι ℂ) (r : ι → ℂ) (F : ℍ → ι → ℂ) (x : ℂ) :
    (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ exponentCoeff E r F x = fun j ↦ extend (fun n : ℤ ↦ r j + n)
      (gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j) 0 x := by
  rw [exponentCoeff, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- At the exponent `r_j + n`, the `j`-th entry of the coefficient vector in the eigenbasis `E` is
the coefficient of index `n` of `(E⁻¹ F)_j` in the gauge `r`. -/
theorem inv_mulVec_exponentCoeff_add_intCast (E : GL ι ℂ) (r : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι)
    (n : ℤ) : ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ exponentCoeff E r F (r j + n)) j =
      gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j n := by
  have hinj : Injective fun n : ℤ ↦ r j + n := (add_right_injective _).comp Int.cast_injective
  rw [inv_mulVec_exponentCoeff]
  exact hinj.extend_apply _ _ n

/-- If the translation matrix is already diagonal, the `j`-th entry of the coefficient vector at the
exponent `r_j + n` is the coefficient of index `n` of `F_j` in the gauge `r`. -/
@[simp]
theorem exponentCoeff_one_add_intCast (r : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι) (n : ℤ) :
    exponentCoeff 1 r F (r j + n) j = gaugeCoeff r F j n := by
  simpa using inv_mulVec_exponentCoeff_add_intCast 1 r F j n

/-- At an exponent outside `r_j + ℤ`, the `j`-th entry of the coefficient vector in the eigenbasis
`E` is zero. -/
theorem inv_mulVec_exponentCoeff_eq_zero (E : GL ι ℂ) (F : ℍ → ι → ℂ) {j : ι} {x : ℂ}
    (hx : ∀ n : ℤ, r j + n ≠ x) : ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ exponentCoeff E r F x) j = 0 := by
  rw [inv_mulVec_exponentCoeff]
  exact extend_apply' _ _ _ fun ⟨n, hn⟩ ↦ hx n hn

/-- If `E⁻¹ A E = diag (exp (2πi r_j))`, the coefficient vector at the exponent `x` is zero or an
eigenvector of `A` with eigenvalue `exp (2πi x)`. For `A = ρ(T)` this applies to weak forms
for `ρ`. -/
theorem mulVec_exponentCoeff {A : Matrix ι ι ℂ}
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * A * E = diagonal fun j ↦ cexp (2 * π * I * r j))
    (F : ℍ → ι → ℂ) (x : ℂ) :
    A *ᵥ exponentCoeff E r F x = cexp (2 * π * I * x) • exponentCoeff E r F x := by
  refine mulVec_injective_of_isUnit E⁻¹.isUnit (funext fun j ↦ ?_)
  have h : (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ A *ᵥ exponentCoeff E r F x =
      (diagonal fun j ↦ cexp (2 * π * I * r j)) *ᵥ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ
        exponentCoeff E r F x := by
    rw [← hE, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ (E : Matrix ι ι ℂ), Units.mul_inv,
      Matrix.mul_one]
  rw [h, mulVec_diagonal, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : ∃ n : ℤ, r j + n = x
  · obtain ⟨n, rfl⟩ := hx
    congr 1
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, by push_cast; ring⟩
  · push Not at hx
    rw [inv_mulVec_exponentCoeff_eq_zero E F hx, mul_zero, mul_zero]

/-- With the trivial eigenbasis and the zero lifts, the `j`-th entry of the coefficient vector at an
integer exponent `n` is the coefficient of index `n` of `F_j` in the gauge `0`. -/
@[simp]
theorem exponentCoeff_one_zero_intCast (F : ℍ → ι → ℂ) (n : ℤ) (j : ι) :
    exponentCoeff 1 0 F n j = gaugeCoeff 0 F j n := by
  simpa using exponentCoeff_one_add_intCast 0 F j n

/-- The coefficient vectors of the zero function vanish. -/
@[simp]
theorem exponentCoeff_zero (E : GL ι ℂ) (r : ι → ℂ) (x : ℂ) : exponentCoeff E r 0 x = 0 := by
  have h : (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ (0 : ℍ → ι → ℂ) τ) = 0 := by
    funext τ
    simp
  have hc : gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ (0 : ℍ → ι → ℂ) τ) = 0 := by
    funext j n
    rw [h, gaugeCoeff_zero, Pi.zero_apply, Pi.zero_apply]
  rw [exponentCoeff, hc]
  simp only [Pi.zero_apply, extend_zero]
  exact mulVec_zero _

/-- The coefficient vectors are additive on functions whose gauged components in the eigenbasis
`E` are meromorphic at the cusp. -/
theorem exponentCoeff_add {F G : ℍ → ι → ℂ}
    (hF : ∀ j, MeromorphicAt
      (cuspFunction 1 (gaugeComponent r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0)
    (hG : ∀ j, MeromorphicAt
      (cuspFunction 1 (gaugeComponent r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ G τ) j)) 0) (x : ℂ) :
    exponentCoeff E r (F + G) x = exponentCoeff E r F x + exponentCoeff E r G x := by
  have h : (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ (F + G) τ) =
      (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) + fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ G τ := by
    funext τ
    simp [mulVec_add]
  rw [exponentCoeff, exponentCoeff, exponentCoeff, ← mulVec_add, h]
  congr 1
  funext j
  have hc : gaugeCoeff r ((fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) +
      fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ G τ) j =
      gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j +
        gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ G τ) j :=
    funext fun n ↦ gaugeCoeff_add (hF j) (hG j) n
  have hext := congrFun (extend_add (fun n : ℤ ↦ r j + n)
    (gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)
    (gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ G τ) j) 0 0) x
  rw [add_zero] at hext
  rw [Pi.add_apply, hc, hext, Pi.add_apply]

/-- The coefficient vectors are homogeneous on functions whose gauged components in the eigenbasis
`E` are meromorphic at the cusp. -/
theorem exponentCoeff_smul {F : ℍ → ι → ℂ}
    (hF : ∀ j, MeromorphicAt
      (cuspFunction 1 (gaugeComponent r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0) (c : ℂ)
    (x : ℂ) : exponentCoeff E r (c • F) x = c • exponentCoeff E r F x := by
  have h : (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ (c • F) τ) =
      c • fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ := by
    funext τ
    simp [mulVec_smul]
  rw [exponentCoeff, exponentCoeff, ← mulVec_smul, h]
  congr 1
  funext j
  have hc : gaugeCoeff r (c • fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j =
      c • gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j :=
    funext fun n ↦ gaugeCoeff_smul (hF j) c n
  have hext := congrFun (extend_smul c (fun n : ℤ ↦ r j + n)
    (gaugeCoeff r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j) 0) x
  rw [smul_zero] at hext
  rw [Pi.smul_apply, hc, hext, Pi.smul_apply]

/-- With the trivial eigenbasis and the zero lifts, the coefficient vectors of a constant function
are its value at the exponent `0` and `0` elsewhere. -/
theorem exponentCoeff_one_zero_const (v : ι → ℂ) (x : ℂ) :
    exponentCoeff 1 0 (fun _ : ℍ ↦ v) x = if x = 0 then v else 0 := by
  funext j
  by_cases hx : ∃ n : ℤ, (n : ℂ) = x
  · obtain ⟨n, rfl⟩ := hx
    rw [exponentCoeff_one_zero_intCast, gaugeCoeff_zero_const]
    split_ifs <;> simp_all
  · push Not at hx
    have h := inv_mulVec_exponentCoeff_eq_zero (r := 0) 1 (fun _ : ℍ ↦ v) (j := j) (x := x)
      (by simpa using hx)
    rw [ite_eq_right fun h0 ↦ hx 0 (by simp [h0])]
    simpa using h

namespace IsVectorWeakForm

/-- In an eigenbasis `E` of `ρ(T)`, a weak form for `ρ` becomes one for the conjugate
representation `E⁻¹ ρ E`, for which `r` is an exponent. -/
private theorem exists_isExponent_inv_mulVec (hF : IsVectorWeakForm k ρ F)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j)) :
    ∃ ρ' : SL(2, ℤ) →* GL ι ℂ, IsExponent ρ' r ∧
      IsVectorWeakForm k ρ' fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ := by
  refine ⟨(MulAut.conj E⁻¹).toMonoidHom.comp ρ, ?_, hF.mulVec fun γ ↦ ?_⟩
  · simpa [isExponent_iff] using hE
  · simp [Matrix.mul_assoc]

/-- In an eigenbasis `E` of `ρ(T)`, every gauged component of `E⁻¹ F` is meromorphic at the cusp. -/
private theorem meromorphicAt_inv_mulVec (hF : IsVectorWeakForm k ρ F)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j)) (j : ι) :
    MeromorphicAt
      (cuspFunction 1 (gaugeComponent r (fun τ ↦ (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) j)) 0 := by
  obtain ⟨ρ', hr, hF'⟩ := hF.exists_isExponent_inv_mulVec hE
  exact hF'.meromorphicAt_cuspFunction_gaugeComponent hr j

/-- The coefficient vectors are additive on weak forms. -/
theorem exponentCoeff_add {G : ℍ → ι → ℂ} (hF : IsVectorWeakForm k ρ F)
    (hG : IsVectorWeakForm k ρ G)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j)) (x : ℂ) :
    exponentCoeff E r (F + G) x = exponentCoeff E r F x + exponentCoeff E r G x :=
  PrincipalPartsOfVectorValuedModularForms.exponentCoeff_add (hF.meromorphicAt_inv_mulVec hE)
    (hG.meromorphicAt_inv_mulVec hE) x

/-- The coefficient vectors are homogeneous on weak forms. -/
theorem exponentCoeff_smul (hF : IsVectorWeakForm k ρ F)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j)) (c : ℂ) (x : ℂ) :
    exponentCoeff E r (c • F) x = c • exponentCoeff E r F x :=
  PrincipalPartsOfVectorValuedModularForms.exponentCoeff_smul (hF.meromorphicAt_inv_mulVec hE) c x

/-- **Expansion of a weak form.** For `τ` sufficiently high in the upper half-plane,
`F(τ) = ∑ₓ exp (2πi x τ) c_F(x)`, where `x` runs over `ℂ` and only the exponents in the finitely
many classes `r_j + ℤ` contribute. -/
theorem hasSum_exponentCoeff (hF : IsVectorWeakForm k ρ F)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j)) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun x : ℂ ↦ cexp (2 * π * I * x * τ) • exponentCoeff E r F x) (F τ) := by
  obtain ⟨ρ', hr, hF'⟩ := hF.exists_isExponent_inv_mulVec hE
  filter_upwards [eventually_all.2 fun j ↦ hF'.hasSum_gaugeCoeff hr j] with τ hτ
  have h : HasSum (fun x : ℂ ↦ cexp (2 * π * I * x * τ) •
      (↑E⁻¹ : Matrix ι ι ℂ) *ᵥ exponentCoeff E r F x) ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ F τ) := by
    refine Pi.hasSum.2 fun j ↦ ?_
    have hinj : Injective fun n : ℤ ↦ r j + n := (add_right_injective _).comp Int.cast_injective
    refine (hinj.hasSum_iff fun x hx ↦ ?_).1 ?_
    · rw [Pi.smul_apply, inv_mulVec_exponentCoeff_eq_zero E F fun n hn ↦ hx ⟨n, hn⟩, smul_zero]
    · simpa only [comp_def, Pi.smul_apply, inv_mulVec_exponentCoeff_add_intCast, smul_eq_mul,
        mul_comm] using hτ j
  have hE' := h.map (E : Matrix ι ι ℂ).mulVecLin
    (LinearMap.continuous_of_finiteDimensional _)
  simpa [comp_def, mulVec_smul, mulVec_mulVec] using hE'

/-- **An intertwiner acts on coefficient vectors by itself.** Let `F` be a weak form for `ρ`, let
`P ρ(T) = σ(T) P`, and let `E⁻¹ ρ(T) E = diag (exp (2πi r_j))` and
`E'⁻¹ σ(T) E' = diag (exp (2πi s_l))`. Then `c_{P F}(x) = P c_F(x)` for every exponent `x`. The
shifts of the integer indices in the two eigenbases are absorbed by the actual exponent. -/
theorem exponentCoeff_mulVec (hF : IsVectorWeakForm k ρ F)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j))
    (hE' : (↑E'⁻¹ : Matrix κ κ ℂ) * (σ ModularGroup.T : Matrix κ κ ℂ) * E' =
      diagonal fun l ↦ cexp (2 * π * I * s l))
    {P : Matrix κ ι ℂ}
    (hP : P * (ρ ModularGroup.T : Matrix ι ι ℂ) = (σ ModularGroup.T : Matrix κ κ ℂ) * P) (x : ℂ) :
    exponentCoeff E' s (fun τ ↦ P *ᵥ F τ) x = P *ᵥ exponentCoeff E r F x := by
  obtain ⟨ρ', hr, hF'⟩ := hF.exists_isExponent_inv_mulVec hE
  obtain ⟨d, hd, hcoeff⟩ :=
    VectorValuedModularForm.exists_int_laurentQExpansion_coeff_exponentGauge_mulVec one_pos hE hE'
      hP fun _ j _ ↦ by
        simpa only [gaugeComponent_def] using hF'.meromorphicAt_cuspFunction_gaugeComponent hr j
  refine mulVec_injective_of_isUnit E'⁻¹.isUnit (funext fun l ↦ ?_)
  -- Expand the right-hand side in the eigenbasis `E`.
  have hrow : ((↑E'⁻¹ : Matrix κ κ ℂ) *ᵥ P *ᵥ exponentCoeff E r F x) l =
      ∑ j, ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j *
        ((↑E⁻¹ : Matrix ι ι ℂ) *ᵥ exponentCoeff E r F x) j := by
    rw [← Matrix.mulVec_apply_eq_sum, GeneralLinearGroup.mul_mulVec_inv_mulVec, mulVec_mulVec]
  rw [hrow]
  by_cases hx : ∃ n : ℤ, s l + n = x
  · obtain ⟨n, rfl⟩ := hx
    rw [inv_mulVec_exponentCoeff_add_intCast, gaugeCoeff_def, gaugeComponent_def, hcoeff l n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hQ : ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j = 0
    · rw [hQ, zero_mul, zero_mul]
    · have hexp : s l + n = r j + (n - d l j : ℤ) := by
        rw [hd l j hQ]
        push_cast
        ring
      rw [hexp, inv_mulVec_exponentCoeff_add_intCast, gaugeCoeff_def, gaugeComponent_def]
  · push Not at hx
    rw [inv_mulVec_exponentCoeff_eq_zero E' _ hx]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    by_cases hQ : ((↑E'⁻¹ : Matrix κ κ ℂ) * P * (E : Matrix ι ι ℂ)) l j = 0
    · rw [hQ, zero_mul]
    · rw [inv_mulVec_exponentCoeff_eq_zero E F fun n hn ↦ hx (n + d l j) ?_, mul_zero]
      rw [← hn, hd l j hQ]
      push_cast
      ring

/-- The coefficient vectors of a weak form lie in every subspace that is invariant under `ρ(T)` and
contains the values of the form. -/
theorem exponentCoeff_mem (hF : IsVectorWeakForm k ρ F)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j))
    {U : Submodule ℂ (ι → ℂ)} (hU : ∀ v ∈ U, (ρ ModularGroup.T : Matrix ι ι ℂ) *ᵥ v ∈ U)
    (hFU : ∀ τ, F τ ∈ U) (x : ℂ) : exponentCoeff E r F x ∈ U := by
  -- A projection `P` onto `U` that commutes with `ρ(T)` satisfies `P F = F`.
  obtain ⟨p, hp, hpT⟩ :=
    (isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal hE).exists_equivariant_retraction (D := U) hU
  let P := LinearMap.toMatrix' (U.subtype ∘ₗ p)
  have hP (v : ι → ℂ) : P *ᵥ v = p v := by simp [P, LinearMap.toMatrix'_mulVec]
  have hcomm : P * (ρ ModularGroup.T : Matrix ι ι ℂ) = (ρ ModularGroup.T : Matrix ι ι ℂ) * P :=
    Matrix.ext_of_mulVec_single fun i ↦ by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hP, hP]
      exact hpT (Pi.single i 1)
  have hPF : (fun τ ↦ P *ᵥ F τ) = F := funext fun τ ↦ by
    rw [hP]
    exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨F τ, hFU τ⟩)
  have h := hF.exponentCoeff_mulVec hE hE hcomm x
  rw [hPF, hP] at h
  exact h ▸ (p _).property

/-- **A weak form is determined by its coefficient vectors.** -/
theorem eq_of_exponentCoeff_eq {G : ℍ → ι → ℂ} (hF : IsVectorWeakForm k ρ F)
    (hG : IsVectorWeakForm k ρ G)
    (hE : (↑E⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E =
      diagonal fun j ↦ cexp (2 * π * I * r j))
    (h : exponentCoeff E r F = exponentCoeff E r G) : F = G := by
  have hFG : ∀ᶠ τ in atImInfty, F τ = G τ := by
    filter_upwards [hF.hasSum_exponentCoeff hE, hG.hasSum_exponentCoeff hE] with τ hFτ hGτ
    rw [h] at hFτ
    exact hFτ.unique hGτ
  funext τ j
  exact congrFun (TauCeti.UpperHalfPlane.eq_of_eventuallyEq_atImInfty
    ((UpperHalfPlane.mdifferentiable_iff.mp (hF.mdifferentiable j)).analyticOnNhd
      isOpen_upperHalfPlaneSet)
    ((UpperHalfPlane.mdifferentiable_iff.mp (hG.mdifferentiable j)).analyticOnNhd
      isOpen_upperHalfPlaneSet) (hFG.mono fun τ hτ ↦ congrFun hτ j)) τ

/-- The coefficient vectors of a weak form do not depend on the eigenbasis of `ρ(T)` or on the
lifts of the exponents. -/
theorem exponentCoeff_eq_exponentCoeff (hF : IsVectorWeakForm k ρ F) {E₁ E₂ : GL ι ℂ}
    {r₁ r₂ : ι → ℂ}
    (h₁ : (↑E₁⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E₁ =
      diagonal fun j ↦ cexp (2 * π * I * r₁ j))
    (h₂ : (↑E₂⁻¹ : Matrix ι ι ℂ) * (ρ ModularGroup.T : Matrix ι ι ℂ) * E₂ =
      diagonal fun j ↦ cexp (2 * π * I * r₂ j)) :
    exponentCoeff E₁ r₁ F = exponentCoeff E₂ r₂ F := by
  funext x
  simpa using hF.exponentCoeff_mulVec h₂ h₁ (P := 1) (by simp) x

end IsVectorWeakForm

end TauCeti.PrincipalPartsOfVectorValuedModularForms
