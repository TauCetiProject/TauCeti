/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.Terry.MultisolutionCrumFactors.WronskianFactor

/-!
# Multisolution Crum factors for Serre differential operators

This file implements the multisolution right factor and Crum flag described in
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in roadmap PR #5007.
The accepted-files packet has SHA256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.

The convention is that solution rows come first and the variable row comes last.  Columns are
the changing-weight Serre derivatives of orders `0, ..., r`.  This fixes all determinant signs.
-/

open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

@[expose] public noncomputable section

namespace MultisolutionCrum
/-- A differential expression of order strictly below `r` which annihilates all `r` selected
solutions has every coefficient zero on the Wronskian-regular domain.  This is the linear-algebra
step that forces the remainder in finite right division to vanish; no factorization hypothesis is
used. -/
theorem coeff_eq_zero_of_annihilates {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (c : Fin r → ℍ → ℂ) (hW : WronskianNonzeroOn U k f)
    (hann : ∀ i z, z ∈ U → ∑ j, c j z * serreIterate k j (f i) z = 0) :
    ∀ j z, z ∈ U → c j z = 0 := by
  intro j z hz
  have hmul : wronskianMatrix k f z *ᵥ (fun l ↦ c l z) = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, wronskianMatrix, mul_comm] using hann i z hz
  have hc : (fun l ↦ c l z) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (by simpa [wronskian] using hW z hz) hmul
  exact congrFun hc j

/-- If the dividend and its composed quotient annihilate the same Wronskian-regular family, the
low-order remainder coefficients vanish.  This is the zero-remainder step of finite right
division, separated from the analytic proof that the composition annihilates the solutions. -/
theorem low_coeff_eq_comp_rightQuotient_of_annihilates {r d : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d)) (R : SerreOperator r)
    (hR : R.IsMonic) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hCann : ∀ i z, z ∈ U →
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).apply k (f i) z = 0) :
    ∀ j z, z ∈ U → L.coeff (SerreOperator.lowIndex j) z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff
        (SerreOperator.lowIndex j) z := by
  intro j z hz
  have hzero := coeff_eq_zero_of_annihilates U k f (fun l w ↦
    L.coeff (SerreOperator.lowIndex l) w -
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff
        (SerreOperator.lowIndex l) w) hW (by
    intro i w hw
    have hrem := SerreOperator.apply_sub_comp_rightQuotient_eq_low_sum L R k hR (f i) w
    rw [hLann i w hw, hCann i w hw] at hrem
    simpa using hrem.symm) j z hz
  exact sub_eq_zero.mp hzero

/-- Local monicity on the Wronskian-regular domain suffices to eliminate every low-order
remainder coefficient. -/
theorem low_coeff_eq_comp_rightQuotient_of_annihilates_on {r d : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d)) (R : SerreOperator r)
    (hRmonic : ∀ z, z ∈ U → R.coeff (Fin.last r) z = 1)
    (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hCann : ∀ i z, z ∈ U →
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).apply k (f i) z = 0) :
    ∀ j z, z ∈ U → L.coeff (SerreOperator.lowIndex j) z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff
        (SerreOperator.lowIndex j) z := by
  intro j z hz
  have hzero := coeff_eq_zero_of_annihilates U k f (fun l w ↦
    L.coeff (SerreOperator.lowIndex l) w -
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff
        (SerreOperator.lowIndex l) w) hW (by
    intro i w hw
    have hrem := SerreOperator.apply_sub_comp_rightQuotient_eq_low_sum_at
      L R k (f i) w (hRmonic w hw)
    rw [hLann i w hw, hCann i w hw] at hrem
    simpa using hrem.symm) j z hz
  exact sub_eq_zero.mp hzero

/-- Combining triangular high-coefficient matching with Wronskian elimination of the remainder
gives coefficientwise right factorization on the regular domain. -/
theorem coeff_eq_comp_rightQuotient_of_annihilates {r d : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d)) (R : SerreOperator r)
    (hR : R.IsMonic) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hCann : ∀ i z, z ∈ U →
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).apply k (f i) z = 0) :
    ∀ l z, z ∈ U → L.coeff l z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff l z := by
  intro l z hz
  by_cases hl : (l : ℕ) < r
  · let j : Fin r := ⟨l, hl⟩
    have hlow := low_coeff_eq_comp_rightQuotient_of_annihilates U k f L R hR hW
      hLann hCann j z hz
    simpa only [SerreOperator.lowIndex, j] using hlow
  · let a : Fin (d + 1) := ⟨(l : ℕ) - r, by omega⟩
    have hidx : SerreOperator.compIndex r a = l := by
      apply Fin.ext
      simp only [SerreOperator.compIndex, a]
      omega
    have hhigh := congrFun
      (SerreOperator.comp_rightQuotient_coeff_compIndex L R k hR a) z
    rw [hidx] at hhigh
    exact hhigh.symm

/-- Coefficientwise right factorization on a regular domain only requires pointwise monicity on
that domain. -/
theorem coeff_eq_comp_rightQuotient_of_annihilates_on {r d : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d)) (R : SerreOperator r)
    (hRmonic : ∀ z, z ∈ U → R.coeff (Fin.last r) z = 1)
    (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hCann : ∀ i z, z ∈ U →
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).apply k (f i) z = 0) :
    ∀ l z, z ∈ U → L.coeff l z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff l z := by
  intro l z hz
  by_cases hl : (l : ℕ) < r
  · let j : Fin r := ⟨l, hl⟩
    have hlow := low_coeff_eq_comp_rightQuotient_of_annihilates_on U k f L R hRmonic hW
      hLann hCann j z hz
    simpa only [SerreOperator.lowIndex, j] using hlow
  · let a : Fin (d + 1) := ⟨(l : ℕ) - r, by omega⟩
    have hidx : SerreOperator.compIndex r a = l := by
      apply Fin.ext
      simp only [SerreOperator.compIndex, a]
      omega
    have hhigh := SerreOperator.comp_rightQuotient_coeff_compIndex_at
      L R k a z (hRmonic z hz)
    rw [hidx] at hhigh
    exact hhigh.symm

/-- Finite right division with zero remainder derived from actual solutions: if both `L` and the
monic right factor `R` annihilate a Wronskian-regular family on an open domain, then all
coefficients of `L` equal those of the explicitly composed quotient on that domain. -/
theorem coeff_eq_comp_rightQuotient_of_solution_family {r d : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d)) (R : SerreOperator r)
    (hU : IsOpen U) (hR : R.IsMonic) (hRcoeff : ∀ j, MDiff (R.coeff j))
    (hf : ∀ i, MDiff (f i)) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hRann : ∀ i z, z ∈ U → R.apply k (f i) z = 0) :
    ∀ l z, z ∈ U → L.coeff l z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff l z := by
  apply coeff_eq_comp_rightQuotient_of_annihilates U k f L R hR hW hLann
  intro i z hz
  exact SerreOperator.comp_apply_eq_zero_on_open
    (SerreOperator.rightQuotient L R k) R k (f i) hU hRcoeff (hf i) (hRann i) z hz

/-- Finite right division with zero remainder under hypotheses localized to the regular open
domain. -/
theorem coeff_eq_comp_rightQuotient_of_solution_family_on {r d : ℕ}
    (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d))
    (R : SerreOperator r) (hU : IsOpen U)
    (hRmonic : ∀ z, z ∈ U → R.coeff (Fin.last r) z = 1)
    (hRcoeff : ∀ j, MDiff[U] (R.coeff j)) (hf : ∀ i, MDiff[U] (f i))
    (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hRann : ∀ i z, z ∈ U → R.apply k (f i) z = 0) :
    ∀ l z, z ∈ U → L.coeff l z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).coeff l z := by
  apply coeff_eq_comp_rightQuotient_of_annihilates_on U k f L R hRmonic hW hLann
  intro i z hz
  exact SerreOperator.comp_apply_eq_zero_on_open_of_mdifferentiableOn
    (SerreOperator.rightQuotient L R k) R k (f i) hU hRcoeff (hf i) (hRann i) z hz

/-- The coefficientwise factorization acts as exact composition on every holomorphic input, not
only on the selected solutions. -/
theorem apply_eq_comp_rightQuotient_of_solution_family {r d : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d)) (R : SerreOperator r)
    (hU : IsOpen U) (hR : R.IsMonic) (hRcoeff : ∀ j, MDiff (R.coeff j))
    (hf : ∀ i, MDiff (f i)) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hRann : ∀ i z, z ∈ U → R.apply k (f i) z = 0) :
    ∀ y z, z ∈ U → L.apply k y z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).apply k y z := by
  intro y z hz
  rw [SerreOperator.apply, SerreOperator.apply]
  apply Finset.sum_congr rfl
  intro l hl
  rw [coeff_eq_comp_rightQuotient_of_solution_family U k f L R hU hR hRcoeff hf hW
    hLann hRann l z hz]

/-- The localized coefficient factorization acts as exact composition on every input. -/
theorem apply_eq_comp_rightQuotient_of_solution_family_on {r d : ℕ}
    (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d))
    (R : SerreOperator r) (hU : IsOpen U)
    (hRmonic : ∀ z, z ∈ U → R.coeff (Fin.last r) z = 1)
    (hRcoeff : ∀ j, MDiff[U] (R.coeff j)) (hf : ∀ i, MDiff[U] (f i))
    (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (hRann : ∀ i z, z ∈ U → R.apply k (f i) z = 0) :
    ∀ y z, z ∈ U → L.apply k y z =
      (SerreOperator.comp (SerreOperator.rightQuotient L R k) R k).apply k y z := by
  intro y z hz
  rw [SerreOperator.apply, SerreOperator.apply]
  apply Finset.sum_congr rfl
  intro l hl
  rw [coeff_eq_comp_rightQuotient_of_solution_family_on U k f L R hU hRmonic
    hRcoeff hf hW hLann hRann l z hz]

/-- A monic operator annihilating a Wronskian-regular family factors coefficientwise through its
canonical Wronskian right factor on the regular domain. -/
theorem coeff_eq_comp_rightQuotient_rightFactorOperator {r d : ℕ}
    (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d))
    (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i)) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0) :
    ∀ l z, z ∈ U → L.coeff l z =
      (SerreOperator.comp
        (SerreOperator.rightQuotient L (rightFactorOperator k f) k)
        (rightFactorOperator k f) k).coeff l z := by
  apply coeff_eq_comp_rightQuotient_of_solution_family_on U k f L
    (rightFactorOperator k f) hU
      (rightFactorOperator_isMonicOn U k f hW)
      (rightFactorOperator_coeff_mdifferentiableOn U k f hU hf hW) hf hW hLann
  intro i z hz
  rw [rightFactorOperator_apply, rightFactor_solution]

/-- The canonical finite right factorization is an exact identity on every input function on the
Wronskian-regular domain. -/
theorem apply_eq_comp_rightQuotient_rightFactorOperator {r d : ℕ}
    (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d))
    (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i)) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0) :
    ∀ y z, z ∈ U → L.apply k y z =
      (SerreOperator.comp
        (SerreOperator.rightQuotient L (rightFactorOperator k f) k)
        (rightFactorOperator k f) k).apply k y z := by
  intro y z hz
  rw [SerreOperator.apply, SerreOperator.apply]
  apply Finset.sum_congr rfl
  intro l hl
  rw [coeff_eq_comp_rightQuotient_rightFactorOperator U k f L hU hf hW hLann l z hz]

/-- A holomorphic solution of a Serre operator on a specified domain. -/
def SerreOperator.IsSolutionOn {r : ℕ} (U : Set ℍ) (L : SerreOperator r)
    (k : ℤ) (y : ℍ → ℂ) : Prop :=
  MDiff[U] y ∧ ∀ z ∈ U, L.apply k y z = 0

/-- The span of any holomorphic solution family is contained in the local solution space. -/
theorem solutionCombination_isSolutionOn {s r : ℕ} (U : Set ℍ) (hU : IsOpen U)
    (k : ℤ) (f : Fin r → ℍ → ℂ) (L : SerreOperator s)
    (hf : ∀ i, MDiff[U] (f i))
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0) (c : Fin r → ℂ) :
    L.IsSolutionOn U k (solutionCombination c f) := by
  constructor
  · exact solutionCombination_mdifferentiableOn c f hf
  · intro z hz
    rw [SerreOperator.apply_solutionCombination L U hU k c f hf z hz]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hLann i z hz, mul_zero]

/-- The canonical right factor sends local solutions of `L` to local solutions of its explicit
right quotient.  This is the middle map in the local solution exact sequence. -/
theorem rightFactorOperator_maps_solutionOn {r d : ℕ}
    (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) (L : SerreOperator (r + d))
    (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i)) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    {y : ℍ → ℂ} (hy : L.IsSolutionOn U k y) :
    (SerreOperator.rightQuotient L (rightFactorOperator k f) k).IsSolutionOn U
      (k + 2 * (r : ℤ)) (fun z ↦ (rightFactorOperator k f).apply k y z) := by
  let R := rightFactorOperator k f
  let Q := SerreOperator.rightQuotient L R k
  have hRcoeff : ∀ j, MDiff[U] (R.coeff j) :=
    rightFactorOperator_coeff_mdifferentiableOn U k f hU hf hW
  constructor
  · exact SerreOperator.apply_mdifferentiableOn R k y hU hRcoeff hy.1
  · intro z hz
    have hfactor := apply_eq_comp_rightQuotient_rightFactorOperator
      U k f L hU hf hW hLann y z hz
    have hcompose := SerreOperator.comp_apply_on Q R k y hU hRcoeff hy.1 z hz
    change Q.apply (k + 2 * (r : ℤ)) (fun w ↦ R.apply k y w) z = 0
    rw [← hcompose, ← hfactor, hy.2 z hz]

/-- The kernel of the canonical Wronskian right factor on an open preconnected regular domain is
exactly the constant span of the selected solutions. -/
theorem rightFactorOperator_kernel_eq_solutionSpan {r : ℕ}
    (U : Set ℍ) (hU : IsOpen U) (hUconn : IsPreconnected U) (k : ℤ)
    (f : Fin (r + 1) → ℍ → ℂ) (hf : ∀ i, MDiff[U] (f i))
    (hW : WronskianNonzeroOn U k f) {y : ℍ → ℂ} (hy : MDiff[U] y)
    (hker : ∀ z, z ∈ U → (rightFactorOperator k f).apply k y z = 0)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) :
    ∃ c : Fin (r + 1) → ℂ, Set.EqOn y (solutionCombination c f) U := by
  let M := (wronskianMatrix k f z₀)ᵀ
  have hdet : M.det ≠ 0 := by
    simpa [M, wronskian] using hW z₀ hz₀
  have hM : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hM)
    (SerreOperator.jet (r + 1) k y z₀)
  have hcombHol : MDiff[U] (solutionCombination c f) :=
    solutionCombination_mdifferentiableOn c f hf
  have hcombKer : ∀ z, z ∈ U →
      (rightFactorOperator k f).apply k (solutionCombination c f) z = 0 :=
    fun z hz ↦ rightFactorOperator_solutionCombination U hU k c f hf z hz
  have hjet : SerreOperator.jet (r + 1) k y z₀ =
      SerreOperator.jet (r + 1) k (solutionCombination c f) z₀ := by
    rw [jet_solutionCombination U hU k c f hf z₀ hz₀]
    exact hc.symm
  refine ⟨c, SerreOperator.eqOn_of_solution_eq_jet
    (rightFactorOperator k f) k hU hUconn ?_ ?_ hy hcombHol hker hcombKer hz₀ hjet⟩
  · exact rightFactorOperator_coeff_mdifferentiableOn U k f hU hf hW
  · exact rightFactorOperator_isMonicOn U k f hW

/-- Every local solution of the explicit right quotient has a local lift to a solution of the
dividend, with an arbitrary prescribed initial Serre jet.  This is local surjectivity in the
analytic solution exact sequence. -/
theorem rightFactorOperator_locally_surjectiveOn_solution {r d : ℕ}
    (U : Set ℍ) (k : ℤ) (f : Fin (r + 1) → ℍ → ℂ)
    (L : SerreOperator ((r + 1) + d)) (hU : IsOpen U)
    (hf : ∀ i, MDiff[U] (f i)) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    (q : ℍ → ℂ)
    (hq : (SerreOperator.rightQuotient L (rightFactorOperator k f) k).IsSolutionOn U
      (k + 2 * ((r + 1 : ℕ) : ℤ)) q)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) (v₀ : Fin (r + 1) → ℂ) :
    ∃ ρ : ENNReal, 0 < ρ ∧
      Metric.eball (z₀ : ℂ) ρ ⊆ ((↑) : ℍ → ℂ) '' U ∧
      ∃ y : ℍ → ℂ,
        let W := ((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ
        L.IsSolutionOn W k y ∧
        SerreOperator.jet (r + 1) k y z₀ = v₀ ∧
        Set.EqOn (fun z ↦ (rightFactorOperator k f).apply k y z) q W := by
  let R := rightFactorOperator k f
  let Q := SerreOperator.rightQuotient L R k
  have hRcoeff : ∀ j, MDiff[U] (R.coeff j) :=
    rightFactorOperator_coeff_mdifferentiableOn U k f hU hf hW
  obtain ⟨ρ, hρ, hball, y, hy, hjet, hRy⟩ :=
    SerreOperator.exists_local_monic_lift_on R k q hU
      (rightFactorOperator_isMonicOn U k f hW) hRcoeff hq.1 hz₀ v₀
  let W : Set ℍ := ((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ
  have hWopen : IsOpen W := Metric.isOpen_eball.preimage UpperHalfPlane.continuous_coe
  have hWU : W ⊆ U := by
    intro z hz
    obtain ⟨u, hu, huz⟩ := hball hz
    have huz' : u = z := UpperHalfPlane.coe_injective huz
    simpa [huz'] using hu
  have hRcoeffW : ∀ j, MDiff[W] (R.coeff j) := fun j ↦ (hRcoeff j).mono hWU
  have hyL : L.IsSolutionOn W k y := by
    refine ⟨hy, fun z hz ↦ ?_⟩
    have hfactor := apply_eq_comp_rightQuotient_rightFactorOperator
      U k f L hU hf hW hLann y z (hWU hz)
    have hcompose := SerreOperator.comp_apply_on Q R k y hWopen hRcoeffW hy z hz
    rw [hfactor, hcompose]
    change Q.apply (k + 2 * ((r + 1 : ℕ) : ℤ)) (fun w ↦ R.apply k y w) z = 0
    rw [SerreOperator.apply]
    conv_rhs => rw [← hq.2 z (hWU hz), SerreOperator.apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [serreIterate_eqOn_of_eqOn_open _ hWopen hRy j hz]
  exact ⟨ρ, hρ, hball, y, hyL, hjet, hRy⟩

/-- The local analytic solution sequence determined by the canonical right factor is exact.
The four clauses say that the chosen span lies in `Sol(L)`, the right factor maps `Sol(L)` to
`Sol(Q)`, its holomorphic kernel is exactly the chosen span, and every germ in `Sol(Q)` has a
local lift with an arbitrary initial Serre jet. -/
theorem rightFactorOperator_local_solution_exact {r d : ℕ}
    (U : Set ℍ) (hU : IsOpen U) (hUconn : IsPreconnected U) (k : ℤ)
    (f : Fin (r + 1) → ℍ → ℂ) (L : SerreOperator ((r + 1) + d))
    (hf : ∀ i, MDiff[U] (f i)) (hW : WronskianNonzeroOn U k f)
    (hLann : ∀ i z, z ∈ U → L.apply k (f i) z = 0)
    {z₀ : ℍ} (hz₀ : z₀ ∈ U) :
    (∀ c, L.IsSolutionOn U k (solutionCombination c f)) ∧
    (∀ {y : ℍ → ℂ}, L.IsSolutionOn U k y →
      (SerreOperator.rightQuotient L (rightFactorOperator k f) k).IsSolutionOn U
        (k + 2 * ((r + 1 : ℕ) : ℤ))
        (fun z ↦ (rightFactorOperator k f).apply k y z)) ∧
    (∀ {y : ℍ → ℂ}, MDiff[U] y →
      ((∀ z, z ∈ U → (rightFactorOperator k f).apply k y z = 0) ↔
        ∃ c, Set.EqOn y (solutionCombination c f) U)) ∧
    (∀ q,
      (SerreOperator.rightQuotient L (rightFactorOperator k f) k).IsSolutionOn U
        (k + 2 * ((r + 1 : ℕ) : ℤ)) q →
      ∀ v₀ : Fin (r + 1) → ℂ,
        ∃ ρ : ENNReal, 0 < ρ ∧
          Metric.eball (z₀ : ℂ) ρ ⊆ ((↑) : ℍ → ℂ) '' U ∧
          ∃ y : ℍ → ℂ,
            let W := ((↑) : ℍ → ℂ) ⁻¹' Metric.eball (z₀ : ℂ) ρ
            L.IsSolutionOn W k y ∧
            SerreOperator.jet (r + 1) k y z₀ = v₀ ∧
            Set.EqOn (fun z ↦ (rightFactorOperator k f).apply k y z) q W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun c ↦ solutionCombination_isSolutionOn U hU k f L hf hLann c
  · exact fun {_} hy ↦ rightFactorOperator_maps_solutionOn U k f L hU hf hW hLann hy
  · intro y hy
    constructor
    · exact fun hker ↦
        rightFactorOperator_kernel_eq_solutionSpan U hU hUconn k f hf hW hy hker hz₀
    · rintro ⟨c, hc⟩ z hz
      calc
        (rightFactorOperator k f).apply k y z =
            (rightFactorOperator k f).apply k (solutionCombination c f) z := by
          rw [SerreOperator.apply, SerreOperator.apply]
          apply Finset.sum_congr rfl
          intro j hj
          rw [serreIterate_eqOn_of_eqOn_open k hU hc j hz]
        _ = 0 := rightFactorOperator_solutionCombination U hU k c f hf z hz
  · intro q hq v₀
    exact rightFactorOperator_locally_surjectiveOn_solution
      U k f L hU hf hW hLann q hq hz₀ v₀

/-- Two differential expressions of order strictly below `r` which agree on the selected
solutions have identical coefficients on the Wronskian-regular domain. -/
theorem coeff_eq_of_eq_on_solutions {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (c d : Fin r → ℍ → ℂ) (hW : WronskianNonzeroOn U k f)
    (heq : ∀ i z, z ∈ U →
      ∑ j, c j z * serreIterate k j (f i) z =
        ∑ j, d j z * serreIterate k j (f i) z) :
    ∀ j z, z ∈ U → c j z = d j z := by
  intro j z hz
  have hzero := coeff_eq_zero_of_annihilates U k f (fun l z ↦ c l z - d l z) hW
    (fun i z hz ↦ by
      simp_rw [sub_mul, Finset.sum_sub_distrib, heq i z hz, sub_self]) j z hz
  exact sub_eq_zero.mp hzero

/-- Two pointwise monic operators of the same order which agree on a Wronskian-regular
solution basis have the same coefficients on that domain. -/
theorem monic_operator_coeff_eq_on_solutions {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (L M : SerreOperator r) (hW : WronskianNonzeroOn U k f)
    (hL : ∀ z, z ∈ U → L.coeff (Fin.last r) z = 1)
    (hM : ∀ z, z ∈ U → M.coeff (Fin.last r) z = 1)
    (heq : ∀ i z, z ∈ U → L.apply k (f i) z = M.apply k (f i) z) :
    ∀ j z, z ∈ U → L.coeff j z = M.coeff j z := by
  have hlower := coeff_eq_of_eq_on_solutions U k f
    (fun j z ↦ L.coeff j.castSucc z) (fun j z ↦ M.coeff j.castSucc z) hW (by
      intro i z hz
      have h := heq i z hz
      rw [SerreOperator.apply, SerreOperator.apply, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, hL z hz, hM z hz] at h
      simpa only [Fin.val_castSucc, Pi.one_apply, one_mul] using add_right_cancel h)
  intro j z hz
  refine Fin.lastCases ?_ (fun l ↦ hlower l z hz) j
  exact (hL z hz).trans (hM z hz).symm

/-- A complete Crum flag has every nonempty prefix Wronskian nonzero. -/
def IsCrumFlag {r : ℕ} (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) : Prop :=
  ∀ j : Fin (r + 1), 0 < j →
    WronskianNonzeroOn U k (fun i : Fin j ↦ f (Fin.castLE j.is_le i))

/-- Every prefix Wronskian of a complete flag is nonzero on the flag domain; for the empty
prefix this is the empty determinant `1`. -/
theorem prefix_wronskian_ne_zero_of_isCrumFlag {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hflag : IsCrumFlag U k f) (j : Fin (r + 1))
    (z : ℍ) (hz : z ∈ U) : wronskian k (solutionPrefix f j) z ≠ 0 := by
  by_cases hj : (j : ℕ) = 0
  · rw [wronskian, Matrix.det_eq_one_of_card_eq_zero (by simpa using hj)]
    exact one_ne_zero
  · exact hflag j (Fin.pos_iff_ne_zero.mpr (fun hzero ↦ hj (congrArg Fin.val hzero))) z hz

/-- Every transformed solution in a complete Crum flag is nonzero on the flag domain. -/
theorem flagSolution_ne_zero_of_isCrumFlag {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hflag : IsCrumFlag U k f) (j : Fin r) (z : ℍ) (hz : z ∈ U) :
    flagSolution k f j z ≠ 0 := by
  rw [flagSolution_eq_wronskian_div]
  apply div_ne_zero
  · exact prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.succ z hz
  · exact prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.castSucc z hz

/-- The explicit first-order left composition at a flag step annihilates the enlarged prefix.
Holomorphy of the preceding right-factor coefficients is stated explicitly because it is exactly
what is needed to differentiate its application. -/
theorem firstOrderCompose_rightFactor_annihilates_flag {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (hflag : IsCrumFlag U k f)
    (j : Fin r)
    (hcoeff : ∀ l, MDiff ((rightFactorOperator k (solutionPrefix f j.castSucc)).coeff l))
    (i : Fin j.succ) (z : ℍ) (hz : z ∈ U) :
    (SerreOperator.firstOrderCompose (rightFactorOperator k (solutionPrefix f j.castSucc)) k
      (flagSolution k f j)).apply k (solutionPrefix f j.succ i) z = 0 := by
  have hy : MDiff (solutionPrefix f j.succ i) := hf _
  rw [SerreOperator.firstOrderCompose_apply _ _ _ _ hcoeff hy]
  refine Fin.lastCases ?_ (fun l ↦ ?_) i
  · have hlast : solutionPrefix f j.succ (Fin.last j) = f j := by
      simp only [solutionPrefix]
      congr 1
    rw [hlast]
    have hinner :
        (fun w ↦ (rightFactorOperator k (solutionPrefix f j.castSucc)).apply k (f j) w) =
          flagSolution k f j := by
      funext w
      rw [rightFactorOperator_apply]
      rfl
    rw [hinner]
    exact SerreOperator.firstOrderFactor_self_apply (k + 2 * (j : ℕ))
      (flagSolution k f j) z (flagSolution_ne_zero_of_isCrumFlag U k f hflag j z hz)
  · have hprefix : solutionPrefix f j.succ l.castSucc = solutionPrefix f j.castSucc l := by
      simp only [solutionPrefix]
      congr 1
    rw [hprefix]
    have hinner :
        (fun w ↦ (rightFactorOperator k (solutionPrefix f j.castSucc)).apply k
          (solutionPrefix f j.castSucc l) w) = 0 := by
      funext w
      rw [rightFactorOperator_apply, rightFactor_solution]
      rfl
    rw [hinner]
    simp only [SerreOperator.firstOrderFactor_apply, serreIterate_zero_fun, Pi.zero_apply,
      mul_zero, sub_zero]

/-- The first-order flag composition annihilates the enlarged prefix under holomorphy hypotheses
localized to the flag domain. -/
theorem firstOrderCompose_rightFactor_annihilates_flag_on {r : ℕ}
    (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) (hU : IsOpen U)
    (hf : ∀ i, MDiff[U] (f i)) (hflag : IsCrumFlag U k f) (j : Fin r)
    (hcoeff : ∀ l, MDiff[U]
      ((rightFactorOperator k (solutionPrefix f j.castSucc)).coeff l))
    (i : Fin j.succ) (z : ℍ) (hz : z ∈ U) :
    (SerreOperator.firstOrderCompose (rightFactorOperator k (solutionPrefix f j.castSucc)) k
      (flagSolution k f j)).apply k (solutionPrefix f j.succ i) z = 0 := by
  have hy : MDiff[U] (solutionPrefix f j.succ i) := hf _
  rw [SerreOperator.firstOrderCompose_apply_on _ _ _ _ hU hcoeff hy z hz]
  refine Fin.lastCases ?_ (fun l ↦ ?_) i
  · have hlast : solutionPrefix f j.succ (Fin.last j) = f j := by
      simp only [solutionPrefix]
      congr 1
    rw [hlast]
    have hinner :
        (fun w ↦ (rightFactorOperator k (solutionPrefix f j.castSucc)).apply k (f j) w) =
          flagSolution k f j := by
      funext w
      rw [rightFactorOperator_apply]
      rfl
    rw [hinner]
    exact SerreOperator.firstOrderFactor_self_apply (k + 2 * (j : ℕ))
      (flagSolution k f j) z (flagSolution_ne_zero_of_isCrumFlag U k f hflag j z hz)
  · have hprefix : solutionPrefix f j.succ l.castSucc = solutionPrefix f j.castSucc l := by
      simp only [solutionPrefix]
      congr 1
    rw [hprefix]
    have hinner :
        (fun w ↦ (rightFactorOperator k (solutionPrefix f j.castSucc)).apply k
          (solutionPrefix f j.castSucc l) w) = 0 := by
      funext w
      rw [rightFactorOperator_apply, rightFactor_solution]
      rfl
    rw [hinner]
    simp only [SerreOperator.firstOrderFactor_apply, serreIterate_zero_fun, Pi.zero_apply,
      mul_zero, sub_zero]

/-- One Crum flag step identifies the explicit first-order composition with the canonical next
right factor, coefficient by coefficient on the flag domain. -/
theorem firstOrderCompose_rightFactor_coeff_eq {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (hflag : IsCrumFlag U k f)
    (j : Fin r)
    (hcoeff : ∀ l, MDiff ((rightFactorOperator k (solutionPrefix f j.castSucc)).coeff l)) :
    ∀ l z, z ∈ U →
      (SerreOperator.firstOrderCompose (rightFactorOperator k (solutionPrefix f j.castSucc)) k
        (flagSolution k f j)).coeff l z =
        (rightFactorOperator k (solutionPrefix f j.succ)).coeff l z := by
  apply monic_operator_coeff_eq_on_solutions U k (solutionPrefix f j.succ)
  · intro z hz
    exact prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.succ z hz
  · intro z hz
    change
      (SerreOperator.firstOrderCompose
        (rightFactorOperator k (solutionPrefix f j.castSucc)) k (flagSolution k f j)).coeff
          (Fin.last ((j : ℕ) + 1)) z = 1
    have hidx :
        (Fin.last ((j : ℕ) + 1) : Fin ((j.castSucc : ℕ) + 2)) =
          Fin.last ((j.castSucc : ℕ) + 1) := by
      apply Fin.ext
      rfl
    rw [hidx, SerreOperator.firstOrderCompose_coeff_last]
    exact rightFactorCoeff_last k (solutionPrefix f j.castSucc) z
      (prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.castSucc z hz)
  · intro z hz
    exact rightFactorCoeff_last k (solutionPrefix f j.succ) z
      (prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.succ z hz)
  · intro i z hz
    rw [firstOrderCompose_rightFactor_annihilates_flag U k f hf hflag j hcoeff i z hz,
      rightFactorOperator_apply, rightFactor_solution]

/-- One Crum flag step identifies adjacent canonical right factors on the flag domain under local
holomorphy hypotheses. -/
theorem firstOrderCompose_rightFactor_coeff_eq_on {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (hflag : IsCrumFlag U k f) (j : Fin r)
    (hcoeff : ∀ l, MDiff[U]
      ((rightFactorOperator k (solutionPrefix f j.castSucc)).coeff l)) :
    ∀ l z, z ∈ U →
      (SerreOperator.firstOrderCompose (rightFactorOperator k (solutionPrefix f j.castSucc)) k
        (flagSolution k f j)).coeff l z =
        (rightFactorOperator k (solutionPrefix f j.succ)).coeff l z := by
  apply monic_operator_coeff_eq_on_solutions U k (solutionPrefix f j.succ)
  · intro z hz
    exact prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.succ z hz
  · intro z hz
    change
      (SerreOperator.firstOrderCompose
        (rightFactorOperator k (solutionPrefix f j.castSucc)) k (flagSolution k f j)).coeff
          (Fin.last ((j : ℕ) + 1)) z = 1
    have hidx :
        (Fin.last ((j : ℕ) + 1) : Fin ((j.castSucc : ℕ) + 2)) =
          Fin.last ((j.castSucc : ℕ) + 1) := by
      apply Fin.ext
      rfl
    rw [hidx, SerreOperator.firstOrderCompose_coeff_last]
    exact rightFactorCoeff_last k (solutionPrefix f j.castSucc) z
      (prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.castSucc z hz)
  · intro z hz
    exact rightFactorCoeff_last k (solutionPrefix f j.succ) z
      (prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.succ z hz)
  · intro i z hz
    rw [firstOrderCompose_rightFactor_annihilates_flag_on U k f hU hf hflag j hcoeff i z hz,
      rightFactorOperator_apply, rightFactor_solution]

/-- On an open Crum-flag domain, the holomorphy needed for each adjacent-factor recursion follows
from the prefix Wronskians themselves. -/
theorem firstOrderCompose_rightFactor_coeff_eq_of_flag {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (hflag : IsCrumFlag U k f) (j : Fin r) :
    ∀ l z, z ∈ U →
      (SerreOperator.firstOrderCompose (rightFactorOperator k (solutionPrefix f j.castSucc)) k
        (flagSolution k f j)).coeff l z =
        (rightFactorOperator k (solutionPrefix f j.succ)).coeff l z := by
  apply firstOrderCompose_rightFactor_coeff_eq_on U k f hU hf hflag j
  apply rightFactorOperator_coeff_mdifferentiableOn U k (solutionPrefix f j.castSucc) hU
  · intro i
    exact hf _
  · intro z hz
    exact prefix_wronskian_ne_zero_of_isCrumFlag U k f hflag j.castSucc z hz

/-- For a globally nondegenerate complete Crum flag, the holomorphy needed at each flag step
follows from the Wronskian formula itself. -/
theorem firstOrderCompose_rightFactor_coeff_eq_of_global_flag {r : ℕ} (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hflag : IsCrumFlag Set.univ k f) (j : Fin r) :
    ∀ l z,
      (SerreOperator.firstOrderCompose (rightFactorOperator k (solutionPrefix f j.castSucc)) k
        (flagSolution k f j)).coeff l z =
        (rightFactorOperator k (solutionPrefix f j.succ)).coeff l z := by
  have hcoeff :
      ∀ l, MDiff ((rightFactorOperator k (solutionPrefix f j.castSucc)).coeff l) := by
    intro l
    apply rightFactorCoeff_mdifferentiable
    · intro i
      exact hf _
    · intro z
      exact prefix_wronskian_ne_zero_of_isCrumFlag Set.univ k f hflag j.castSucc z
        (Set.mem_univ z)
  intro l z
  exact firstOrderCompose_rightFactor_coeff_eq Set.univ k f hf hflag j hcoeff l z
    (Set.mem_univ z)

/-- Operator-level Crum recursion: the canonical factor for the next prefix is obtained by
left-composing the preceding factor with the Darboux factor of the transformed next solution. -/
theorem firstOrderCompose_rightFactor_eq_of_global_flag {r : ℕ} (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (hflag : IsCrumFlag Set.univ k f) (j : Fin r) :
    SerreOperator.firstOrderCompose (rightFactorOperator k (solutionPrefix f j.castSucc)) k
        (flagSolution k f j) =
      rightFactorOperator k (solutionPrefix f j.succ) := by
  cases j with
  | mk j hj =>
    apply congrArg (fun c ↦ SerreOperator.mk c)
    funext l z
    exact firstOrderCompose_rightFactor_coeff_eq_of_global_flag k f hf hflag ⟨j, hj⟩ l z


end MultisolutionCrum

end

end TauCeti
