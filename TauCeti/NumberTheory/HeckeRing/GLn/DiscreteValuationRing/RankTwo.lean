/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.HeckeRing.Associativity
import TauCeti.NumberTheory.HeckeRing.Degree
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
import TauCeti.NumberTheory.HeckeRing.Map.Submonoid
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support

/-!
# The relation `T² = T(ϖ²) + (q + 1) S` in the local Hecke ring of `GL₂`

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` with image `π` in
`K`, and finite residue field with `q` elements, and let `K₀ = GL₂(R)`. Write
`η = diag(π, 1)` (`HeckeRing.GLn.minusculeDiag π 2 1`), so that `η² = diag(π², 1)`, and let
`π` also denote the central scalar matrix (`HeckeRing.GLn.minusculeDiag π 2 2`). In the Hecke ring
of `(GL₂(K), K₀)`, over any coefficient semiring, put `T = [K₀ η K₀]`, `T(ϖ²) = [K₀ η² K₀]` and
`S = [K₀ π K₀]`. This file proves

`T² = T(ϖ²) + (q + 1) S`

(`HeckeRing.GLn.single_minusculeCoset_two_one_mul_self`), the local form of the relation among
the Hecke operators `T(p)`, `T(p²)` and `T(p, p)` (Shimura, Theorem 3.24). For a nonarchimedean
local field these are the operators `T_v`, `T_{v²}` and `S_v` at a place `v` where a quaternion
algebra splits, and the relation is what makes their eigenvalues satisfy the Hecke recursion.

The proof computes the structure constants of `T · T`.

* **Support.** For `k ∈ K₀` with lower-right entry `d`, the product `η k η` lies in `K₀ η² K₀`
  when `d` is a unit and in `π K₀` when `d` lies in the maximal ideal; both are explicit
  factorizations by integral matrices. So `T · T` is supported on `T(ϖ²)` and `S`.
* **The coefficient of `S`.** For every left coset `σ η K₀` of `K₀ η K₀`, the element
  `(σ η)⁻¹ π = (π η⁻¹) σ⁻¹` lies in `K₀ η K₀`, so each of the `q + 1` left cosets contributes once
  (`HeckeRing.GLn.degree_minusculeCoset`).
* **The coefficient of `T(ϖ²)`.** `(σ η)⁻¹ η²` lies in `K₀ η K₀` only when it is integral, which
  forces `σ ∈ η K₀ η⁻¹`, the trivial left coset; so the coefficient is one.

The relation holds in the Hecke ring of every submonoid `Δ` of `GL₂(K)` containing `η` and forming
a Hecke pair with `K₀` (`HeckeRing.GLn.single_mk_minusculeDiag_two_one_mul_self`), such as the
invertible matrices with integral entries: such a `Δ` also contains `η²` and `π`, and its Hecke
ring embeds in that of `GL₂(K)` (`HeckeCosetModule.mapSubmonoidRingHom`). Applying the degree
homomorphism gives the number of left cosets in `K₀ η² K₀`, namely `q² + q`
(`HeckeRing.GLn.degree_mk_minusculeDiag_two_one_sq`).

## Main results

* `HeckeRing.GLn.single_minusculeCoset_two_one_mul_self`: `T² = T(ϖ²) + (q + 1) S` in the Hecke
  ring of `(GL₂(K), GL₂(R))`.
* `HeckeRing.GLn.minusculeDiag_two_two_mem`: a submonoid containing `GL₂(R)` and `η` contains the
  scalar `π`.
* `HeckeRing.GLn.single_mk_minusculeDiag_two_one_mul_self`: the same relation in the Hecke ring of
  any such submonoid.
* `HeckeRing.GLn.degree_mk_minusculeDiag_two_one_sq`: `K₀ η² K₀` is the union of `q² + q` left
  cosets.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), Proposition 3.3 and Theorem 3.24.
-/

public section

open DoubleCoset HeckeCosetModule IsLocalRing TauCeti
open scoped HeckeCosetModule Pointwise

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ}

section Support

open Matrix in
/-- For `k ∈ GL₂(R)`, the product `η k η`, with `η = diag(π, 1)`, lies in `GL₂(R) η² GL₂(R)` when
the lower-right entry of `k` is a unit, and in `GL₂(R) π GL₂(R)` otherwise. -/
private theorem minusculeDiag_mul_mul_mem_doubleCoset (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {k : GL (Fin 2) K} (hk : k ∈ integralGL R K (Fin 2)) :
    minusculeDiag π 2 1 * k * minusculeDiag π 2 1 ∈
        doubleCoset (minusculeDiag π 2 1 ^ 2) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) ∨
      minusculeDiag π 2 1 * k * minusculeDiag π 2 1 ∈
        doubleCoset (minusculeDiag π 2 2) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) := by
  obtain ⟨γ, rfl⟩ := hk
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2) (Fin 2) R, M = γ := ⟨_, rfl⟩
  have hdet : IsUnit M.det := hM ▸ isUnits_det_units γ
  by_cases hd : IsUnit (M 1 1)
  · left
    obtain ⟨e, he⟩ := hd.exists_right_inv
    let U : Matrix (Fin 2) (Fin 2) R := !![1, ϖ * M 0 1 * e; 0, 1]
    let V : Matrix (Fin 2) (Fin 2) R := !![M.det * e, 0; ϖ * M 1 0, M 1 1]
    have hUdet : IsUnit U.det := by simp [U, det_fin_two_of]
    have hVdet : IsUnit V.det := by
      have : V.det = M.det := by
        simp only [V, det_fin_two_of]
        linear_combination M.det * he
      rwa [this]
    refine mem_doubleCoset.mpr ⟨GeneralLinearGroup.map (algebraMap R K) (nonsingInvUnit U hUdet),
      ⟨_, rfl⟩, GeneralLinearGroup.map (algebraMap R K) (nonsingInvUnit V hVdet), ⟨_, rfl⟩, ?_⟩
    have he' : algebraMap R K (M 1 1) * algebraMap R K e = 1 := by rw [← map_mul, he, map_one]
    have hd0 : algebraMap R K (M 1 1) ≠ 0 := left_ne_zero_of_mul_eq_one he'
    have hinv : algebraMap R K e = (algebraMap R K (M 1 1))⁻¹ := eq_inv_of_mul_eq_one_right he'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minusculeDiag_def, diagGL_coe, sq, Matrix.mul_apply, Fin.sum_univ_two, U, V,
        nonsingInvUnit, det_fin_two, ← hπ, ← hM, hinv] <;>
      field_simp
    ring
  · right
    obtain ⟨d, hd⟩ : ∃ d, d * ϖ = M 1 1 := Ideal.mem_span_singleton'.mp
      (hϖ.maximalIdeal_eq ▸ (mem_maximalIdeal _).mpr hd)
    let W : Matrix (Fin 2) (Fin 2) R := !![ϖ * M 0 0, M 0 1; M 1 0, d]
    have hWdet : IsUnit W.det := by
      have : W.det = M.det := by
        simp only [W, det_fin_two_of]
        rw [det_fin_two, ← hd]
        ring
      rwa [this]
    refine mem_doubleCoset.mpr ⟨1, one_mem _,
      GeneralLinearGroup.map (algebraMap R K) (nonsingInvUnit W hWdet), ⟨_, rfl⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minusculeDiag_def, diagGL_coe, Matrix.mul_apply, Fin.sum_univ_two, W,
        nonsingInvUnit, ← hπ, ← hM, ← hd] <;> ring

/-- `GL₂(R) η GL₂(R) η GL₂(R)` lies in `GL₂(R) η² GL₂(R) ∪ GL₂(R) π GL₂(R)`. -/
private theorem mem_doubleCoset_sq_or_scalar_of_mem (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {x : GL (Fin 2) K}
    (hx : x ∈ doubleCoset (minusculeDiag π 2 1)
      (doubleCoset (minusculeDiag π 2 1) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)))
      (integralGL R K (Fin 2))) :
    x ∈ doubleCoset (minusculeDiag π 2 1 ^ 2) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) ∨
      x ∈ doubleCoset (minusculeDiag π 2 2) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) := by
  obtain ⟨y, hy, k₃, hk₃, rfl⟩ := mem_doubleCoset.mp hx
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hy
  have hx' : k₁ * minusculeDiag π 2 1 * k₂ * minusculeDiag π 2 1 * k₃ =
      k₁ * (minusculeDiag π 2 1 * k₂ * minusculeDiag π 2 1) * k₃ := by group
  rw [hx']
  exact (minusculeDiag_mul_mul_mem_doubleCoset hϖ hπ hk₂).imp
    (mul_mul_mem_doubleCoset hk₁ · hk₃) (mul_mul_mem_doubleCoset hk₁ · hk₃)

end Support

section Submonoid

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- A submonoid `Δ` containing `GL₂(R)` and `η = diag(π, 1)` contains the scalar matrix `π`: it is
`(w η w⁻¹) η` for the permutation matrix `w ∈ GL₂(R)`. -/
theorem minusculeDiag_two_two_mem {Δ : Submonoid (GL (Fin 2) K)}
    (hΔ : (integralGL R K (Fin 2)).toSubmonoid ≤ Δ) (hη : minusculeDiag π 2 1 ∈ Δ) :
    minusculeDiag π 2 2 ∈ Δ := by
  have hw (σ : Equiv.Perm (Fin 2)) : permutationGL (k := K) σ ∈ Δ :=
    hΔ (permutationGL_mem_integralGL (R := R) σ)
  have h := minusculeDiag_self_mul_inv_eq π (n := 2) (j := 1) (by norm_num)
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [h]
  exact mul_mem (mul_mem (mul_mem (by simpa using hw Fin.revPerm⁻¹) hη) (hw _)) hη

end Submonoid

section Multiplicity

/-- For `σ ∈ GL₂(R)`, `(σ η)⁻¹ η²` lies in `GL₂(R) η GL₂(R)` exactly when `σ ∈ η GL₂(R) η⁻¹`. -/
private theorem inv_mul_sq_mem_doubleCoset_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {σ : GL (Fin 2) K} (hσ : σ ∈ integralGL R K (Fin 2)) :
    (σ * minusculeDiag π 2 1)⁻¹ * minusculeDiag π 2 1 ^ 2 ∈
        doubleCoset (minusculeDiag π 2 1) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) ↔
      σ ∈ ConjAct.toConjAct (minusculeDiag π 2 1) • integralGL R K (Fin 2) := by
  have hinj : Function.Injective (algebraMap R K) :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ hϖ (hπ ▸ π.ne_zero)
  have heq : (σ * minusculeDiag π 2 1)⁻¹ * minusculeDiag π 2 1 ^ 2 =
      (minusculeDiag π 2 1)⁻¹ * σ⁻¹ * minusculeDiag π 2 1 * minusculeDiag π 2 1 := by rw [sq]; group
  rw [heq]
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := inv_mem hσ
    obtain ⟨A, -, hA, -, -⟩ :=
      (mem_doubleCoset_minusculeDiag_iff hϖ hπ (n := 2) (j := 1) (by norm_num) _).mp h
    -- the `(0, 1)` entry of `η⁻¹ σ⁻¹ η η` is `π⁻¹ (σ⁻¹)₀₁`, and it is integral
    have h01 : algebraMap R K (A 0 1) =
        (π : K)⁻¹ * algebraMap R K ((τ : Matrix (Fin 2) (Fin 2) R) 0 1) := by
      have h := congrFun (congrFun hA 0) 1
      rw [Units.val_mul _ (minusculeDiag π 2 1), Matrix.mul_apply, Fin.sum_univ_two,
        coe_minusculeDiag_inv_mul_mul_apply, coe_minusculeDiag_inv_mul_mul_apply] at h
      simpa [minusculeDiag_def, ← hτ] using h
    rw [eq_inv_mul_iff_mul_eq₀ π.ne_zero, ← hπ, ← map_mul] at h01
    have hmem := (map_mem_conjAct_minusculeDiag_iff hϖ hπ 1 τ).mpr fun a b ha hb ↦ by
      obtain rfl : a = 0 := Fin.ext (by omega)
      obtain rfl : b = 1 := Fin.ext (by omega)
      rw [← hinj h01, hϖ.maximalIdeal_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
    rw [hτ] at hmem
    simpa using inv_mem hmem
  · intro h
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at h
    exact mem_doubleCoset.mpr ⟨_, inv_mem h, 1, one_mem _, by group⟩

/-- The double coset `GL₂(R) η² GL₂(R)` occurs once in `T · T`. -/
private theorem multiplicity_sq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {d : GL (Fin 2) K} (hd : d ∈ doubleCoset (minusculeDiag π 2 1 ^ 2) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2))) :
    multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1) (minusculeDiag π 2 1) d = 1 := by
  rw [multiplicity_doubleCoset_congr _ _ hd]
  have hset (i : DecompQuotient (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1)) :
      ((i.out : GL (Fin 2) K) * minusculeDiag π 2 1)⁻¹ * minusculeDiag π 2 1 ^ 2 ∈
        doubleCoset (minusculeDiag π 2 1) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) ↔
      i = QuotientGroup.mk 1 := by
    rw [inv_mul_sq_mem_doubleCoset_iff hϖ hπ i.out.property, ← Subgroup.mem_subgroupOf,
      ← inv_mem_iff, ← mul_one (Quotient.out i)⁻¹, ← QuotientGroup.eq, QuotientGroup.out_eq']
  rw [multiplicity_eq_card_filter]
  simp only [hset, Set.ofPred_eq_eq_singleton, Nat.card_unique]

variable [Finite (ResidueField R)]

/-- The central double coset `GL₂(R) π GL₂(R)` occurs `q + 1` times in `T · T`. -/
private theorem multiplicity_scalar (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {d : GL (Fin 2) K} (hd : d ∈ doubleCoset (minusculeDiag π 2 2) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2))) :
    multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1) (minusculeDiag π 2 1) d = Nat.card (ResidueField R) + 1 := by
  rw [multiplicity_doubleCoset_congr _ _ hd]
  have hcen := Subgroup.mem_center_iff.mp (minusculeDiag_self_mem_center π 2)
  have hall (i : DecompQuotient (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1)) :
      ((i.out : GL (Fin 2) K) * minusculeDiag π 2 1)⁻¹ * minusculeDiag π 2 2 ∈
        doubleCoset (minusculeDiag π 2 1) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) := by
    rw [_root_.mul_inv_rev, _root_.mul_assoc, hcen, ← _root_.mul_assoc, hcen]
    exact mul_mem_doubleCoset_of_mem_right
      (minusculeDiag_self_mul_inv_mem_doubleCoset (R := R) π (n := 2) (j := 1) (by norm_num))
      (inv_mem i.out.property)
  have hdeg := degree_minusculeCoset (R := R) hϖ hπ (n := 2) (j := 1) (by norm_num)
  rw [minusculeCoset_def, HeckeCoset.degree_mk, Subgroup.relIndex, Subgroup.index] at hdeg
  rw [multiplicity_eq_card_filter]
  simp only [hall, Set.ofPred_true, Nat.card_univ]
  refine hdeg.trans ?_
  simp [gaussianBinomial_succ_succ, add_comm]

/-- `T · T` is supported on `GL₂(R) η² GL₂(R)` and `GL₂(R) π GL₂(R)`. -/
private theorem multiplicity_eq_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    [IsFractionRing R K] {d : GL (Fin 2) K}
    (h₁ : d ∉ doubleCoset (minusculeDiag π 2 1 ^ 2) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2)))
    (h₂ : d ∉ doubleCoset (minusculeDiag π 2 2) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2))) :
    multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1) (minusculeDiag π 2 1) d = 0 := by
  -- the decomposition quotient of `η` is finite because `η` lies in the Hecke monoid `⊤`
  obtain ⟨g, hg⟩ : ∃ g : (⊤ : Submonoid (GL (Fin 2) K)), (g : GL (Fin 2) K) =
      minusculeDiag π 2 1 := ⟨⟨_, Submonoid.mem_top _⟩, rfl⟩
  have : Finite (DecompQuotient (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (g : GL (Fin 2) K)) := inferInstance
  rw [hg] at this
  by_contra h
  exact (mem_doubleCoset_sq_or_scalar_of_mem hϖ hπ (multiplicity_ne_zero_iff.mp h)).elim h₁ h₂

end Multiplicity

variable [IsFractionRing R K] [Finite (ResidueField R)] (S : Type*) [Semiring S]

/-- The coefficient of a double coset `A` in `T · T` is the multiplicity
`m(η, η; A)`, computed at the representative `η` of `T`. -/
private theorem single_minusculeCoset_two_one_mul_self_apply
    (A : HeckeCoset (⊤ : Submonoid (GL (Fin 2) K)) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2))) :
    (single S (minusculeCoset R π 2 1) 1 * single S (minusculeCoset R π 2 1) 1) A =
      (multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
        (minusculeDiag π 2 1) (minusculeDiag π 2 1) (A.rep : GL (Fin 2) K) : S) := by
  have hrep : ((minusculeCoset R π 2 1).rep : GL (Fin 2) K) ∈
      doubleCoset (minusculeDiag π 2 1) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) := by
    rw [minusculeCoset_def]
    exact HeckeCoset.rep_mk_mem_doubleCoset (H₁ := integralGL R K (Fin 2))
      (H₂ := integralGL R K (Fin 2)) ⟨_, Submonoid.mem_top (minusculeDiag π 2 1)⟩
  have hmul : single S (minusculeCoset R π 2 1) 1 * single S (minusculeCoset R π 2 1) 1 =
      structureConstants S (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
        (integralGL R K (Fin 2)) (minusculeCoset R π 2 1).rep (minusculeCoset R π 2 1).rep := by
    rw [single_mul_single]
    exact (one_smul S _).trans (one_smul S _)
  rw [hmul, structureConstants_apply, multiplicity_doubleCoset_congr_first _ _ _ _ _ hrep,
    multiplicity_doubleCoset_congr_second _ _ _ _ _ hrep]

/-- **The relation `T² = T(ϖ²) + (q + 1) S`** in the local Hecke ring of `(GL₂(K), GL₂(R))` over
any coefficient semiring, with `T = [GL₂(R) diag(π, 1) GL₂(R)]`,
`T(ϖ²) = [GL₂(R) diag(π², 1) GL₂(R)]`, `S = [GL₂(R) π GL₂(R)]` the central coset and `q` the size
of the residue field. -/
theorem single_minusculeCoset_two_one_mul_self (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    single S (minusculeCoset R π 2 1) 1 * single S (minusculeCoset R π 2 1) 1 =
      single S (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
          ⟨minusculeDiag π 2 1 ^ 2, Submonoid.mem_top _⟩) 1 +
        single S (minusculeCoset R π 2 2) (Nat.card (ResidueField R) + 1 : S) := by
  classical
  set T₂ : HeckeCoset (⊤ : Submonoid (GL (Fin 2) K)) (integralGL R K (Fin 2))
    (integralGL R K (Fin 2)) := HeckeCoset.mk _ _ ⟨minusculeDiag π 2 1 ^ 2, Submonoid.mem_top _⟩
  set Z := minusculeCoset R π 2 2 with hZdef
  have hrepmem (g : GL (Fin 2) K) : ((HeckeCoset.mk (integralGL R K (Fin 2))
      (integralGL R K (Fin 2)) ⟨g, Submonoid.mem_top g⟩).rep : GL (Fin 2) K) ∈
        doubleCoset g (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) :=
    HeckeCoset.rep_mk_mem_doubleCoset (H₁ := integralGL R K (Fin 2))
      (H₂ := integralGL R K (Fin 2)) ⟨g, Submonoid.mem_top g⟩
  have hT₂ : multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2)) (minusculeDiag π 2 1) (minusculeDiag π 2 1)
      (T₂.rep : GL (Fin 2) K) = 1 :=
    multiplicity_sq hϖ hπ (hrepmem _)
  have hZ : multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2)) (minusculeDiag π 2 1) (minusculeDiag π 2 1)
      (Z.rep : GL (Fin 2) K) = Nat.card (ResidueField R) + 1 := by
    rw [hZdef, minusculeCoset_def]
    exact multiplicity_scalar hϖ hπ (hrepmem _)
  -- the two cosets differ, as they occur with the different multiplicities `1` and `q + 1`
  have hne : T₂ ≠ Z := fun h ↦ by
    have hq : 0 < Nat.card (ResidueField R) := Nat.card_pos
    have h1 := hT₂.symm.trans (h ▸ hZ)
    omega
  ext A
  rw [single_minusculeCoset_two_one_mul_self_apply, HeckeCosetModule.add_apply, single_apply,
    single_apply]
  by_cases h₁ : T₂ = A
  · subst h₁
    simp [hne.symm, hT₂]
  by_cases h₂ : Z = A
  · subst h₂
    simp [h₁, hZ]
  -- every other coset is off the support of `T · T`
  rw [multiplicity_eq_zero hϖ hπ
    (fun h ↦ h₁ ((HeckeCoset.mk_eq_mk_of_mem h).symm.trans (HeckeCoset.mk_rep A)))
    (fun h ↦ h₂ ?_)]
  · simp [h₁, h₂]
  · rw [hZdef, minusculeCoset_def]
    exact (HeckeCoset.mk_eq_mk_of_mem (g₂ := ⟨minusculeDiag π 2 2, Submonoid.mem_top _⟩)
      h).symm.trans (HeckeCoset.mk_rep A)

/-- **`K₀ η² K₀` is the union of `q² + q` left cosets**, where `η = diag(π, 1)`, `K₀ = GL₂(R)` and
`q` is the size of the residue field. -/
theorem degree_mk_minusculeDiag_two_one_sq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
        ⟨minusculeDiag π 2 1 ^ 2, Submonoid.mem_top _⟩).degree =
      Nat.card (ResidueField R) ^ 2 + Nat.card (ResidueField R) := by
  have h := congrArg (LeftCosetModule.deg (⊤ : Submonoid (GL (Fin 2) K))
    (integralGL R K (Fin 2)) ℕ) (single_minusculeCoset_two_one_mul_self ℕ hϖ hπ)
  simp only [map_mul, map_add, LeftCosetModule.deg_single, smul_eq_mul, _root_.mul_one,
    _root_.one_mul, Nat.cast_id, degree_minusculeCoset hϖ hπ (show 1 ≤ 2 by norm_num),
    degree_minusculeCoset hϖ hπ (le_refl 2), gaussianBinomial_self, gaussianBinomial_succ_succ,
    gaussianBinomial_zero_right, zero_add, pow_one] at h
  nlinarith [h]

/-- **The relation `T² = T(ϖ²) + (q + 1) S` in the Hecke ring of any submonoid** `Δ` of `GL₂(K)`
forming a Hecke pair with `GL₂(R)` and containing `η = diag(π, 1)`, such as the invertible matrices
with entries in `R`. Such a `Δ` contains `η²` and, since it contains `GL₂(R)`, the scalar `π`
(`HeckeRing.GLn.minusculeDiag_two_two_mem`). -/
theorem single_mk_minusculeDiag_two_one_mul_self (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {Δ : Submonoid (GL (Fin 2) K)}
    [IsHeckeTriple Δ (integralGL R K (Fin 2)) (integralGL R K (Fin 2))]
    (hη : minusculeDiag π 2 1 ∈ Δ) :
    single S (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) ⟨_, hη⟩) 1 *
        single S (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) ⟨_, hη⟩) 1 =
      single S (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
          ⟨_, pow_mem hη 2⟩) 1 +
        single S (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
          ⟨_, minusculeDiag_two_two_mem (IsHeckeTriple.left_le (H₁ := integralGL R K (Fin 2))
            (integralGL R K (Fin 2))) hη⟩) (Nat.card (ResidueField R) + 1 : S) := by
  apply mapSubmonoidRingHom_injective S (le_top : Δ ≤ ⊤)
  simp only [map_mul, map_add, mapSubmonoidRingHom_single, HeckeCoset.map_mk]
  have h := single_minusculeCoset_two_one_mul_self S hϖ hπ
  rw [minusculeCoset_def, minusculeCoset_def] at h
  exact h

end HeckeRing.GLn
