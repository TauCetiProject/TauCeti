/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.FactorPermutation
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.Probability.RandomMatrices.CircularUnitary.Weingarten.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.SchurWeyl
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix.KroneckerPi

/-!
# The Weingarten formula

Let `U` be a Haar distributed `n × n` unitary matrix and let `c(σ)` be the number of cycles of a
permutation `σ` of a finite type `ι`. This file computes the moments of the entries of `U`:

`E ∏ₐ U (i a) (j a) conj (U (i' a) (j' a)) = ∑ Wg(τ⁻¹ σ)`,

the sum over the pairs of permutations of `ι` with `i ∘ σ = i'` and `j ∘ τ = j'`. Here `Wg` is the
Weingarten function, the inverse of `G = ∑ σ, n ^ c(σ) σ` in the group algebra. The inverse exists
for `|ι| ≤ n`. For every `n` the formula holds with `Wg` replaced by any generalized inverse of
`G`, that is, by any `w` with `G w G = G`; one exists by `TauCeti.exists_orbitCountSum_mul_mul_eq`.

The proof averages `U^{⊗ι} B (U^{⊗ι})ᴴ` over the unitary group. The average commutes with `V^{⊗ι}`
for every unitary matrix `V`, so by Schur–Weyl duality it is a linear combination of the matrices
`P(σ)` that permute the tensor factors. Averaging does not change the traces against the matrices
`P(σ)`, and the matrix of these traces for the family `P` itself is given by `G`.

Taking traces against Kronecker products gives the expectations of products of traces of mixed words
`A₁ U B₁ U⋆ A₂ U B₂ U⋆ ⋯` in `U` and deterministic matrices.

## Main results

* `TauCeti.integral_prod_unitaryGroup_mul_prod_conj`: the Weingarten formula for `|ι| ≤ n`.
* `TauCeti.integral_prod_unitaryGroup_mul_prod_conj_of_mul_mul_eq`: the formula for every `n`, with
  a generalized inverse.
* `TauCeti.integral_prod_unitaryGroup_mul_prod_conj_eq_zero`: moments with different numbers of
  entries and of conjugated entries vanish.
* `TauCeti.integral_kroneckerPower_mul_mul_conjTranspose_apply`: the average of
  `U^{⊗ι} B (U^{⊗ι})ᴴ`.
* `TauCeti.integral_trace_factorPermHom_mul_kroneckerPi_unitaryGroup_conj`,
  `TauCeti.integral_prod_trace_mul_unitaryGroup_conj`,
  `TauCeti.integral_trace_prod_ofFn_mul_unitaryGroup_conj`: the formulas for products of traces of
  mixed words, for products of traces `tr (A U B U⋆)`, and for the trace of a single mixed word.

## References

* D. Weingarten, *Asymptotic behavior of group integrals in the limit of infinite rank*, J. Math.
  Phys. 19 (1978), 999–1001.
* B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the
  Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. 2003, 953–982.
* B. Collins, P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal and
  symplectic group*, Comm. Math. Phys. 264 (2006), 773–795.
-/

public section

open Equiv Finset Matrix MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Average

open scoped Matrix.Norms.Frobenius

/-- The continuous family `U ↦ U^{⊗ι} B (U^{⊗ι})ᴴ`. -/
private def conjFamily (B : Matrix (ι → κ) (ι → κ) ℂ) :
    C(unitaryGroup κ ℂ, Matrix (ι → κ) (ι → κ) ℂ) where
  toFun U := U.val.kroneckerPower ι * B * (U.val.kroneckerPower ι)ᴴ
  continuous_toFun :=
    have hU : Continuous fun U : unitaryGroup κ ℂ ↦ U.val.kroneckerPower ι :=
      continuous_subtypeVal.matrix_kroneckerPower
    (hU.mul continuous_const).mul hU.matrix_conjTranspose

/-- The average of `U^{⊗ι} B (U^{⊗ι})ᴴ` over the unitary group. -/
private noncomputable def haarConj (B : Matrix (ι → κ) (ι → κ) ℂ) : Matrix (ι → κ) (ι → κ) ℂ :=
  haarAverage (unitaryGroup κ ℂ) (𝕜 := ℂ) (conjFamily B)

/-- A linear functional of the average is the average of its values. -/
private theorem apply_haarConj (L : Matrix (ι → κ) (ι → κ) ℂ →ₗ[ℂ] ℂ)
    (B : Matrix (ι → κ) (ι → κ) ℂ) :
    L (haarConj B) = ∫ U : unitaryGroup κ ℂ,
      L (U.val.kroneckerPower ι * B * (U.val.kroneckerPower ι)ᴴ) ∂haarProb (unitaryGroup κ ℂ) :=
  -- By definition the composite of `L` and `conjFamily B` maps `U` to the integrand.
  ((LinearMap.toContinuousLinearMap L).haarAverage_comp_comm _ (conjFamily B)).symm.trans
    (haarAverage_apply _ _)

/-- The average commutes with the diagonal action of the unitary group, by invariance of Haar
measure. -/
private theorem haarConj_mul_kroneckerPower (B : Matrix (ι → κ) (ι → κ) ℂ)
    (V : unitaryGroup κ ℂ) :
    haarConj B * V.val.kroneckerPower ι = V.val.kroneckerPower ι * haarConj B := by
  -- Conjugation by `V^{⊗ι}` is linear and translates the family.
  let L := LinearMap.toContinuousLinearMap <|
    LinearMap.mulLeftRight ℂ (V.val.kroneckerPower ι, (V.val.kroneckerPower ι)ᴴ)
  have hL : (ContinuousMap.ofClass L).comp (conjFamily B) =
      (conjFamily B).comp (ContinuousMap.mulLeft V) := by
    ext1 U
    simp [L, conjFamily, kroneckerPower_mul, Matrix.mul_assoc]
  have hB : L (haarConj B) = haarConj B :=
    (L.haarAverage_comp_comm _ (conjFamily B)).symm.trans <|
      (congrArg _ hL).trans (haarAverage_comp_mulLeft _ (conjFamily B) V)
  have h : V.val.kroneckerPower ι * haarConj B * (V.val.kroneckerPower ι)ᴴ = haarConj B := by
    simpa [L] using hB
  calc haarConj B * V.val.kroneckerPower ι
      = V.val.kroneckerPower ι * haarConj B * (V.val.kroneckerPower ι)ᴴ *
          V.val.kroneckerPower ι := by rw [h]
    _ = _ := by
        rw [Matrix.mul_assoc,
          conjTranspose_kroneckerPower_mul_self (mem_unitary_iff_conjTranspose.1 V.property).1,
          Matrix.mul_one]

end Average

/-- The trace of the average against a fixed matrix is the average of the traces. -/
private theorem trace_mul_haarConj (M B : Matrix (ι → κ) (ι → κ) ℂ) :
    (M * haarConj B).trace = ∫ U : unitaryGroup κ ℂ,
      (M * (U.val.kroneckerPower ι * B * (U.val.kroneckerPower ι)ᴴ)).trace
        ∂haarProb (unitaryGroup κ ℂ) := by
  simpa using apply_haarConj (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ M) B

/-- Averaging does not change the trace against a factor permutation. -/
private theorem trace_haarConj_mul_factorPermHom (B : Matrix (ι → κ) (ι → κ) ℂ) (σ : Perm ι) :
    (haarConj B * factorPermHom κ ℂ σ).trace = (B * factorPermHom κ ℂ σ).trace := by
  have hU (U : unitaryGroup κ ℂ) :
      (factorPermHom κ ℂ σ * (U.val.kroneckerPower ι * B * (U.val.kroneckerPower ι)ᴴ)).trace =
        (factorPermHom κ ℂ σ * B).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, kroneckerPower_eq_kroneckerPi,
      factorPermHom_mul_kroneckerPi_const, ← kroneckerPower_eq_kroneckerPi, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      conjTranspose_kroneckerPower_mul_self (mem_unitary_iff_conjTranspose.1 U.property).1,
      Matrix.mul_one]
  rw [trace_mul_comm, trace_mul_haarConj, trace_mul_comm B]
  simp only [hU, integral_const, probReal_univ, one_smul]

/-- The action of the group algebra on the tensor power. -/
private noncomputable def factorAlgHom :
    MonoidAlgebra ℂ (Perm ι) →ₐ[ℂ] Matrix (ι → κ) (ι → κ) ℂ :=
  MonoidAlgebra.lift ℂ _ _ (factorPermHom κ ℂ)

private theorem factorAlgHom_apply (y : MonoidAlgebra ℂ (Perm ι)) :
    factorAlgHom (κ := κ) y = ∑ σ, y.coeff σ • factorPermHom κ ℂ σ :=
  MonoidAlgebra.lift_apply_eq_sum _ _

/-- Traces against factor permutations are the coefficients of the product with the cycle-count
element. -/
private theorem trace_factorAlgHom_mul (y : MonoidAlgebra ℂ (Perm ι)) (τ : Perm ι) :
    (factorAlgHom (κ := κ) y * factorPermHom κ ℂ τ⁻¹).trace =
      (y * orbitCountSum ι (Fintype.card κ : ℂ)).coeff τ := by
  rw [factorAlgHom_apply, MonoidAlgebra.coeff_mul_eq_sum, Finset.sum_mul, trace_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.smul_mul, trace_smul, ← map_mul, trace_factorPermHom, coeff_orbitCountSum,
    ← Perm.orbitCount_inv, _root_.mul_inv_rev, inv_inv, orbitCount_mul_comm, smul_eq_mul]

open scoped ComplexOrder in
/-- If `y G = 0` for the cycle-count element `G`, then `y` acts on the tensor power as zero. This
holds because the trace of `M Mᴴ` vanishes only for `M = 0`. -/
private theorem factorAlgHom_eq_zero {y : MonoidAlgebra ℂ (Perm ι)}
    (h : y * orbitCountSum ι (Fintype.card κ : ℂ) = 0) : factorAlgHom (κ := κ) y = 0 := by
  rw [← trace_mul_conjTranspose_self_eq_zero_iff]
  conv_lhs => rw [factorAlgHom_apply y, conjTranspose_sum, ← factorAlgHom_apply y, Finset.mul_sum,
    trace_sum]
  refine sum_eq_zero fun σ _ ↦ ?_
  rw [conjTranspose_smul, conjTranspose_factorPermHom, Matrix.mul_smul, trace_smul,
    trace_factorAlgHom_mul, h]
  simp

/-- The Weingarten formula for the average, for any generalized inverse `w` of the cycle-count
element. -/
private theorem haarConj_eq {w : MonoidAlgebra ℂ (Perm ι)}
    (hw : orbitCountSum ι (Fintype.card κ : ℂ) * w * orbitCountSum ι (Fintype.card κ : ℂ) =
      orbitCountSum ι (Fintype.card κ : ℂ)) (B : Matrix (ι → κ) (ι → κ) ℂ) :
    haarConj B = ∑ σ, ∑ τ, ((B * factorPermHom κ ℂ τ⁻¹).trace * w.coeff (τ⁻¹ * σ)) •
      factorPermHom κ ℂ σ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 <|
    mem_span_range_factorPermHom_of_forall_unitaryGroup (haarConj_mul_kroneckerPower B)
  let y : MonoidAlgebra ℂ (Perm ι) := ∑ σ, MonoidAlgebra.single σ (c σ)
  let a : MonoidAlgebra ℂ (Perm ι) :=
    ∑ τ, MonoidAlgebra.single τ (B * factorPermHom κ ℂ τ⁻¹).trace
  have hy : factorAlgHom y = haarConj B := by
    simp [y, factorAlgHom, ← hc]
  have ha : y * orbitCountSum ι (Fintype.card κ : ℂ) = a := by
    ext τ
    rw [← trace_factorAlgHom_mul, hy, trace_haarConj_mul_factorPermHom]
    simp [a, Finsupp.single_apply]
  have h0 : (y - a * w) * orbitCountSum ι (Fintype.card κ : ℂ) = 0 := by
    rw [← ha, sub_mul, mul_assoc y, mul_assoc y, hw, sub_self]
  have h := factorAlgHom_eq_zero (κ := κ) h0
  rw [map_sub, sub_eq_zero, hy] at h
  rw [h, factorAlgHom_apply]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [MonoidAlgebra.coeff_mul_eq_sum, sum_smul]
  simp [a, Finsupp.single_apply]

/-- **The Weingarten formula, operator form.** Let `w` be a generalized inverse of the cycle-count
element at the matrix size `n = |κ|`. The average of `U^{⊗ι} B (U^{⊗ι})ᴴ` over Haar distributed
unitary matrices is `∑ σ, ∑ τ, tr (B P(τ⁻¹)) w(τ⁻¹ σ) P(σ)`, where `P` permutes the tensor
factors. -/
theorem integral_kroneckerPower_mul_mul_conjTranspose_apply {w : MonoidAlgebra ℂ (Perm ι)}
    (hw : orbitCountSum ι (Fintype.card κ : ℂ) * w * orbitCountSum ι (Fintype.card κ : ℂ) =
      orbitCountSum ι (Fintype.card κ : ℂ)) (B : Matrix (ι → κ) (ι → κ) ℂ) (p q : ι → κ) :
    ∫ U : unitaryGroup κ ℂ, (U.val.kroneckerPower ι * B * (U.val.kroneckerPower ι)ᴴ) p q
        ∂haarProb (unitaryGroup κ ℂ) =
      ∑ σ, ∑ τ, (B * factorPermHom κ ℂ τ⁻¹).trace * w.coeff (τ⁻¹ * σ) *
        factorPermHom κ ℂ σ p q := by
  have h := apply_haarConj (entryLinearMap ℂ ℂ p q) B
  simp only [entryLinearMap_apply] at h
  rw [← h, haarConj_eq hw]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **The Weingarten formula for a generalized inverse.** Let `w` be an element of the group algebra
with `G w G = G`, where `G = ∑ σ, n ^ c(σ) σ` is the cycle-count element at the matrix size
`n = |κ|`. The moments of the entries of a Haar distributed unitary matrix are

`E ∏ₐ U (i a) (j a) conj (U (i' a) (j' a)) = ∑ w(τ⁻¹ σ)`,

the sum over the pairs of permutations with `i ∘ σ = i'` and `j ∘ τ = j'`. Such a `w` exists for
every size; for `|ι| ≤ n` it is the Weingarten function. -/
theorem integral_prod_unitaryGroup_mul_prod_conj_of_mul_mul_eq {w : MonoidAlgebra ℂ (Perm ι)}
    (hw : orbitCountSum ι (Fintype.card κ : ℂ) * w * orbitCountSum ι (Fintype.card κ : ℂ) =
      orbitCountSum ι (Fintype.card κ : ℂ)) (i j i' j' : ι → κ) :
    ∫ U : unitaryGroup κ ℂ, (∏ a, U.val (i a) (j a)) * ∏ a, conj (U.val (i' a) (j' a))
        ∂haarProb (unitaryGroup κ ℂ) =
      ∑ σ : Perm ι, ∑ τ : Perm ι, if i ∘ σ = i' ∧ j ∘ τ = j' then w.coeff (τ⁻¹ * σ) else 0 := by
  have h := integral_kroneckerPower_mul_mul_conjTranspose_apply hw (Matrix.single j j' (1 : ℂ)) i i'
  have hE (U : unitaryGroup κ ℂ) :
      (U.val.kroneckerPower ι * Matrix.single j j' (1 : ℂ) * (U.val.kroneckerPower ι)ᴴ) i i' =
        (∏ a, U.val (i a) (j a)) * ∏ a, conj (U.val (i' a) (j' a)) := by
    rw [mul_single_mul_apply]
    simp
  simp only [hE] at h
  rw [h]
  refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ ?_
  have hτ : j' ∘ ⇑τ⁻¹ = j ↔ j ∘ τ = j' := by
    constructor <;> rintro rfl <;> ext <;> simp
  rw [trace_single_mul, factorPermHom_apply, factorPermHom_apply]
  simp only [hτ]
  split_ifs <;> simp_all

/-- **The Weingarten formula** for the moments of the entries of a Haar distributed `n × n` unitary
matrix, of order `|ι| ≤ n`:

`E ∏ₐ U (i a) (j a) conj (U (i' a) (j' a)) = ∑ Wg(τ⁻¹ σ)`,

the sum over the pairs of permutations with `i ∘ σ = i'` and `j ∘ τ = j'`, where `Wg` is the
Weingarten function `TauCeti.weingarten ι n`. -/
theorem integral_prod_unitaryGroup_mul_prod_conj (h : Fintype.card ι ≤ Fintype.card κ)
    (i j i' j' : ι → κ) :
    ∫ U : unitaryGroup κ ℂ, (∏ a, U.val (i a) (j a)) * ∏ a, conj (U.val (i' a) (j' a))
        ∂haarProb (unitaryGroup κ ℂ) =
      ∑ σ : Perm ι, ∑ τ : Perm ι, if i ∘ σ = i' ∧ j ∘ τ = j' then
        (weingarten ι (Fintype.card κ : ℂ)).coeff (τ⁻¹ * σ) else 0 :=
  integral_prod_unitaryGroup_mul_prod_conj_of_mul_mul_eq
    (orbitCountSum_mul_weingarten_mul_orbitCountSum (isUnit_orbitCountSum_natCast h)) i j i' j'

omit [DecidableEq ι] in
/-- **Unbalanced moments vanish.** The integral of a product of entries of `U` and of conjugated
entries of `U` is zero when the numbers of the two kinds of factors differ. -/
theorem integral_prod_unitaryGroup_mul_prod_conj_eq_zero {ι' : Type*} [Fintype ι']
    (h : Fintype.card ι ≠ Fintype.card ι') (i j : ι → κ) (i' j' : ι' → κ) :
    ∫ U : unitaryGroup κ ℂ, (∏ a, U.val (i a) (j a)) * ∏ a, conj (U.val (i' a) (j' a))
        ∂haarProb (unitaryGroup κ ℂ) = 0 := by
  -- multiplication by the unit scalar `z` changes the sign of the integrand
  obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) ^ Fintype.card ι * conj (z : ℂ) ^ Fintype.card ι' = -1 :=
    ⟨_, Circle.mixed_power_rotation_factor h⟩
  have hU (U : unitaryGroup κ ℂ) (a b : κ) :
      (unitaryTorusHom κ (fun _ ↦ z) * U).val a b = z * U.val a b := by
    rw [UnitaryGroup.mul_val, coe_unitaryTorusHom_const, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul]
  rw [← self_eq_neg, ← integral_neg]
  refine (integral_mul_left_eq_self _ (unitaryTorusHom κ fun _ ↦ z)).symm.trans
    (integral_congr_ae (.of_forall fun U ↦ ?_))
  simp only [hU, map_mul, prod_mul_distrib, prod_const, card_univ]
  linear_combination ((∏ a, U.val (i a) (j a)) * ∏ a, conj (U.val (i' a) (j' a))) * hz

/-- **The Weingarten formula for mixed words.** Let `w` be any generalized inverse of the
cycle-count element `G = ∑ σ, n ^ c(σ) σ` at the matrix size `n = |κ|`, that is, `G w G = G`, and
let `P(σ)` be the factor permutation `Matrix.factorPermHom κ ℂ σ`. For a permutation `γ` and
matrices `A a` and `B a`, `tr (P(γ) ⨂ₐ A a U B a U⋆)` is a product of traces of words
`A a U B a U⋆ A b U B b U⋆ ⋯`, one for each cycle of `γ⁻¹`. The word follows that cycle: the index
after `a` is `b = γ⁻¹ a`. The expectation of this product is the sum of
`tr (P(σ γ) ⨂ₐ A a) tr (P(τ⁻¹) ⨂ₐ B a) w(τ⁻¹ σ)` over the pairs of permutations `σ` and `τ`. -/
theorem integral_trace_factorPermHom_mul_kroneckerPi_unitaryGroup_conj
    {w : MonoidAlgebra ℂ (Perm ι)}
    (hw : orbitCountSum ι (Fintype.card κ : ℂ) * w * orbitCountSum ι (Fintype.card κ : ℂ) =
      orbitCountSum ι (Fintype.card κ : ℂ)) (γ : Perm ι) (A B : ι → Matrix κ κ ℂ) :
    ∫ U : unitaryGroup κ ℂ, (factorPermHom κ ℂ γ *
        kroneckerPi fun a ↦ A a * (U.val * B a * star U.val)).trace ∂haarProb (unitaryGroup κ ℂ) =
      ∑ σ, ∑ τ, (factorPermHom κ ℂ (σ * γ) * kroneckerPi A).trace *
        (factorPermHom κ ℂ τ⁻¹ * kroneckerPi B).trace * w.coeff (τ⁻¹ * σ) := by
  have hE (U : unitaryGroup κ ℂ) : (factorPermHom κ ℂ γ *
        kroneckerPi fun a ↦ A a * (U.val * B a * star U.val)).trace =
      (factorPermHom κ ℂ γ * kroneckerPi A * (U.val.kroneckerPower ι * kroneckerPi B *
        (U.val.kroneckerPower ι)ᴴ)).trace := by
    rw [kroneckerPower_eq_kroneckerPi, conjTranspose_kroneckerPi, Matrix.mul_assoc,
      ← kroneckerPi_mul, ← kroneckerPi_mul, ← kroneckerPi_mul]
    simp only [star_eq_conjTranspose]
  simp only [hE]
  rw [← trace_mul_haarConj, haarConj_eq hw, Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm _ (factorPermHom κ ℂ σ),
    ← Matrix.mul_assoc, ← map_mul, trace_mul_comm (kroneckerPi B)]
  ring

/-- **The Weingarten formula for products of traces.** Let `w` be any generalized inverse of the
cycle-count element `G = ∑ σ, n ^ c(σ) σ` at the matrix size `n = |κ|`, that is, `G w G = G`, and
let `P(σ)` be the factor permutation `Matrix.factorPermHom κ ℂ σ`. The expectation of
`∏ₐ tr (A a U B a U⋆)` is the sum of
`tr (P(σ) ⨂ₐ A a) tr (P(τ⁻¹) ⨂ₐ B a) w(τ⁻¹ σ)` over the pairs of permutations `σ` and `τ`. -/
theorem integral_prod_trace_mul_unitaryGroup_conj {w : MonoidAlgebra ℂ (Perm ι)}
    (hw : orbitCountSum ι (Fintype.card κ : ℂ) * w * orbitCountSum ι (Fintype.card κ : ℂ) =
      orbitCountSum ι (Fintype.card κ : ℂ)) (A B : ι → Matrix κ κ ℂ) :
    ∫ U : unitaryGroup κ ℂ, ∏ a, (A a * (U.val * B a * star U.val)).trace
        ∂haarProb (unitaryGroup κ ℂ) =
      ∑ σ, ∑ τ, (factorPermHom κ ℂ σ * kroneckerPi A).trace *
        (factorPermHom κ ℂ τ⁻¹ * kroneckerPi B).trace * w.coeff (τ⁻¹ * σ) := by
  simpa [trace_kroneckerPi] using
    integral_trace_factorPermHom_mul_kroneckerPi_unitaryGroup_conj hw 1 A B

/-- **The Weingarten formula for a single mixed word.** Let `w` be any generalized inverse of the
cycle-count element `G = ∑ σ, n ^ c(σ) σ` at the matrix size `n = |κ|`, that is, `G w G = G`. Let
`P(σ)` be the factor permutation `Matrix.factorPermHom κ ℂ σ`, and let `ρ = finRotate d` be the
cyclic shift `a ↦ a + 1` of the `d` indices. The expectation of
`tr (A₁ U B₁ U⋆ A₂ U B₂ U⋆ ⋯ A_d U B_d U⋆)` is the sum of
`tr (P(σ ρ⁻¹) ⨂ₐ A a) tr (P(τ⁻¹) ⨂ₐ B a) w(τ⁻¹ σ)` over the pairs of permutations `σ` and `τ`. -/
theorem integral_trace_prod_ofFn_mul_unitaryGroup_conj {d : ℕ} [NeZero d]
    {w : MonoidAlgebra ℂ (Perm (Fin d))}
    (hw : orbitCountSum (Fin d) (Fintype.card κ : ℂ) * w *
      orbitCountSum (Fin d) (Fintype.card κ : ℂ) = orbitCountSum (Fin d) (Fintype.card κ : ℂ))
    (A B : Fin d → Matrix κ κ ℂ) :
    ∫ U : unitaryGroup κ ℂ, (List.ofFn fun a ↦ A a * (U.val * B a * star U.val)).prod.trace
        ∂haarProb (unitaryGroup κ ℂ) =
      ∑ σ, ∑ τ, (factorPermHom κ ℂ (σ * (finRotate d)⁻¹) * kroneckerPi A).trace *
        (factorPermHom κ ℂ τ⁻¹ * kroneckerPi B).trace * w.coeff (τ⁻¹ * σ) := by
  rw [← integral_trace_factorPermHom_mul_kroneckerPi_unitaryGroup_conj hw]
  simp only [trace_factorPermHom_inv_finRotate_mul_kroneckerPi]

end TauCeti
