/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.QuantumGroups.HalfAlgebra.DegreeTwo
public import TauCeti.QuantumGroups.HalfAlgebra.RankOne

import Mathlib.Tactic

/-!
# The half quantum algebra: checks

These are checks from §1.0 of the roadmap QuantumEnvelopingAlgebras. Write `J` for the radical of
Lusztig's form on the free algebra, and `f` for the quotient by `J`.

* Empty `I`: `J = 0` and `f` is the coefficient ring. The remaining part of this check,
  `r(1) = 1 ⊗ 1`, holds because `r` is an algebra map.
* For the Cartan matrix of type `B₂` with `d = (1, 2)` and `q = 2`, the Gram matrix of Lusztig's
  form on `θ₁θ₂, θ₂θ₁` has determinant `15/16`. The Gram matrix in general is
  `TauCeti.freePairing_gram_ι_mul_ι`.
* If `i ≠ j` and `aᵢⱼ = 0`, then a combination of `θᵢθⱼ` and `θⱼθᵢ` lies in `J` if and only if it is
  a multiple of the commutator.
* The Serre lengths `1 - aᵢⱼ`: in `B₂` they are `3` and `2`, for the parameters `q` and `q²`; in
  `A₁^(1)` both are `3`; for `aᵢⱼ = -4` the length is `5`. For `q` nonzero and not a root of unity,
  the Serre elements of these lengths lie in `J` without a finite-type assumption.
-/

public section

open FreeAlgebra Module Finset
open TauCeti.QuantizedEnvelopingAlgebra (serreSum)

namespace TauCeti.HalfAlgebraChecks

/-! ### The empty index set -/

/-- For empty `I`, the radical of Lusztig's form is zero and the half algebra is the coefficient
ring. -/
example {R I : Type*} [CommRing R] [IsDomain R] [DecidableEq I] [IsEmpty I]
    (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i) :
    halfIdeal χ hχ = ⊥ ∧ Function.Bijective (algebraMap R (Half χ hχ)) :=
  ⟨halfIdeal_eq_bot_of_subsingleton χ hχ isEmptyElim, (bijective_algebraMap_half_iff χ hχ).2 ‹_›⟩

/-! ### Two Cartan data of rank two -/

/-- The simply connected Cartan datum with Cartan matrix `[[2, -2], [-1, 2]]` of type `B₂` and
symmetrizer `(1, 2)`. -/
noncomputable def datumB₂ : CartanDatum (Fin 2) (Dual ℤ (Fin 2 → ℤ)) (Fin 2 → ℤ) :=
  .simplyConnected !![2, -2; -1, 2] ![1, 2] (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two])
    (by simp [Matrix.det_fin_two_of])

@[simp] theorem cartan_datumB₂ : datumB₂.cartan = !![2, -2; -1, 2] := by simp [datumB₂]

@[simp] theorem symmetrizer_datumB₂ : datumB₂.symmetrizer = ![1, 2] := by simp [datumB₂]

/-- In type `B₂` at `q = 2`, the Gram matrix of Lusztig's form on `θ₁θ₂, θ₂θ₁` has determinant
`15/16`. -/
theorem det_gram_datumB₂ :
    (Matrix.of fun a b : Fin 2 ↦ freePairing (cartanBraiding datumB₂ (2 : ℚ))
      (![ι ℚ 0 * ι ℚ 1, ι ℚ 1 * ι ℚ 0] a) (![ι ℚ 0 * ι ℚ 1, ι ℚ 1 * ι ℚ 0] b)).det = 15 / 16 := by
  rw [freePairing_gram_ι_mul_ι _ (by decide : (0 : Fin 2) ≠ 1), Matrix.det_fin_two_of]
  norm_num [cartanBraiding_apply]

/-- If `i ≠ j` and `aᵢⱼ = 0`, then `a θᵢθⱼ + b θⱼθᵢ` lies in the radical of Lusztig's form if and
only if `a + b = 0`, that is, if it is a multiple of the commutator. This holds for every `q`. -/
example {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]
    (D : CartanDatum I X Y) (q : K) {i j : I} (hij : i ≠ j) (h : D.cartan i j = 0) (a b : K) :
    a • (ι K i * ι K j) + b • (ι K j * ι K i) ∈ halfRadical (cartanBraiding D q) ↔ a + b = 0 := by
  rw [smul_ι_mul_ι_add_smul_mem_halfRadical_iff (cartanBraiding_symm D q) hij]
  simp [cartanBraiding_apply, h]

/-! ### Serre lengths -/

section Serre

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]

/-- If `aᵢⱼ = -n` for a natural number `n`, and `q` is nonzero and not a root of unity, then the
element `∑_(r ≤ n + 1) (-1)^r θᵢ^(r) θⱼ θᵢ^(n + 1 - r)`, with divided powers for `qᵢ = q^(dᵢ)`, lies
in the radical of Lusztig's form. There is no finite-type assumption. -/
theorem sum_mem_halfRadical_of_cartan_eq_neg [DecidableEq I] (D : CartanDatum I X Y) {q : K}
    (hq : IsGenericQuantumParameter q) {i j : I} {n : ℕ} (h : D.cartan i j = -n) :
    ∑ r ∈ range (n + 2), (-1 : K) ^ r •
        (quantumDividedPower (q ^ D.symmetrizer i) (ι K i) r * ι K j *
          quantumDividedPower (q ^ D.symmetrizer i) (ι K i) (n + 1 - r)) ∈
      halfRadical (cartanBraiding D q) := by
  have hij : i ≠ j := by
    rintro rfl
    rw [D.cartan_apply_self] at h
    omega
  have hlen : D.serreLength i j = n + 1 := by
    rw [D.serreLength_def, h]
    omega
  have hmem := serreSum_mem_halfRadical D q hij
    (quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i)) _)
  rwa [QuantizedEnvelopingAlgebra.serreSum_def, hlen] at hmem

/-- In type `B₂` the Serre lengths are `3` and `2`, and the parameters `qᵢ` are `q` and `q²`. -/
example (q : K) : datumB₂.serreLength 0 1 = 3 ∧ q ^ datumB₂.symmetrizer 0 = q ∧
    datumB₂.serreLength 1 0 = 2 ∧ q ^ datumB₂.symmetrizer 1 = q ^ 2 :=
  ⟨by simp [CartanDatum.serreLength_def], by simp, by simp [CartanDatum.serreLength_def], by simp⟩

/-- For `aᵢⱼ = -4` the Serre element of length `5` lies in the radical of Lusztig's form. -/
example [DecidableEq I] (D : CartanDatum I X Y) {q : K} (hq : IsGenericQuantumParameter q)
    {i j : I} (h : D.cartan i j = -4) :
    ∑ r ∈ range 6, (-1 : K) ^ r •
        (quantumDividedPower (q ^ D.symmetrizer i) (ι K i) r * ι K j *
          quantumDividedPower (q ^ D.symmetrizer i) (ι K i) (5 - r)) ∈
      halfRadical (cartanBraiding D q) :=
  sum_mem_halfRadical_of_cartan_eq_neg D hq (n := 4) h

end Serre

/-- A Cartan datum of affine type `A₁^(1)`. The Cartan matrix `[[2, -2], [-2, 2]]` is singular, so
the coweight lattice has rank `3`. -/
noncomputable def datumAffineA₁ : CartanDatum (Fin 2) (Dual ℤ (Fin 3 → ℤ)) (Fin 3 → ℤ) where
  pairing := .id
  root := ![2 • LinearMap.proj 0 - 2 • LinearMap.proj 1 + LinearMap.proj 2,
    2 • LinearMap.proj 1 - 2 • LinearMap.proj 0]
  coroot := ![Pi.single 0 1, Pi.single 1 1]
  linearIndependent_root := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h₂ := LinearMap.congr_fun h (Pi.single 2 1)
    have h₁ := LinearMap.congr_fun h (Pi.single 1 1)
    simp at h₁ h₂
    omega
  linearIndependent_coroot := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp at h₀ h₁
    omega
  pairing_root_coroot_self i := by fin_cases i <;> simp
  pairing_root_coroot_nonpos {i j} hij := by fin_cases i <;> fin_cases j <;> simp_all
  symmetrizer _ := 1
  symmetrizer_pos _ := one_pos
  symmetrizer_mul_pairing i j := by fin_cases i <;> fin_cases j <;> simp

@[simp] theorem cartan_datumAffineA₁ : datumAffineA₁.cartan = !![2, -2; -2, 2] := by
  ext i j
  rw [CartanDatum.cartan_apply]
  fin_cases i <;> fin_cases j <;> simp [datumAffineA₁]

/-- In type `A₁^(1)` both Serre lengths are `3`. -/
example : datumAffineA₁.serreLength 0 1 = 3 ∧ datumAffineA₁.serreLength 1 0 = 3 :=
  ⟨by simp [CartanDatum.serreLength_def], by simp [CartanDatum.serreLength_def]⟩

end TauCeti.HalfAlgebraChecks
