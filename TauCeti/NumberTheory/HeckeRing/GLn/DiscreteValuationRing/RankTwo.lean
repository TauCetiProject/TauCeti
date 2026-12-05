/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

import TauCeti.NumberTheory.HeckeRing.Degree
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support

/-!
# The relation `T² = T(ϖ²) + (q + 1) S` in the local Hecke ring of `GL₂`

Let `R` be a discrete valuation ring with uniformizer `ϖ`, mapping to `π ∈ Kˣ` in a field `K`, and
residue field `k` with `q` elements, and let `K₀ = GL₂(R)`. Write `η = diag(π, 1)`
(`HeckeRing.GLn.minusculeDiag π 2 1`), so that `η² = diag(π², 1)`, and let `π` also denote the
central scalar matrix (`HeckeRing.GLn.minusculeDiag π 2 2`). Let `Δ` be a submonoid of `GL₂(K)`
containing `η` and forming a Hecke pair with `K₀`, such as all of `GL₂(K)` when `K` is the
fraction field of `R` and `k` is finite, or the elements of `GL₂(K)` whose entries lie in `R`
(integral matrices with nonzero determinant). Such a `Δ` contains `η²` and, since it contains `K₀`,
the scalar `π` (`HeckeRing.GLn.minusculeDiag_two_two_mem`). Its existence forces `k` to be
finite, as `K₀ η K₀` is then a finite union of left cosets, one for each line in `k²`. In the Hecke
ring of `(Δ, K₀)`, over any coefficient semiring, put `T = [K₀ η K₀]`, `T(ϖ²) = [K₀ η² K₀]` and
`S = [K₀ π K₀]`, each a single double coset. This file proves

`T² = T(ϖ²) + (q + 1) S`

(`HeckeRing.GLn.single_mk_minusculeDiag_two_one_mul_self`, and
`HeckeRing.GLn.single_minusculeCoset_two_one_mul_self` for `Δ = GL₂(K)`). This is the local
form of Shimura's Theorem 3.24 for `T(p) T(p)`. His operator `T(p²)` is the sum of all double
cosets of determinant `p²`. Its single-coset part `T(1, p²)` corresponds to `T(ϖ²)` here, and
`T(p, p)` to `S`, so the summed analogue of `T(p²)` is `T(ϖ²) + S`. For a nonarchimedean local
field these are the operators `T_v`, `T_{v²}` and `S_v` at a place `v` where a quaternion algebra
splits.

The proof computes the structure constants of `T · T`.

* **Support.** For `k ∈ K₀` with lower-right entry `d`, the product `η k η` lies in `K₀ η² K₀`
  when `d` is a unit and in `π K₀` when `d` lies in the maximal ideal; both are explicit
  factorizations by integral matrices. So `T · T` is supported on `T(ϖ²)` and `S`.
* **The coefficient of `S`.** For every left coset `σ η K₀` of `K₀ η K₀`, the element
  `(σ η)⁻¹ π = (π η⁻¹) σ⁻¹` lies in `K₀ η K₀`, so each of the `q + 1` left cosets contributes once
  (`HeckeRing.GLn.degree_minusculeCoset`).
* **The coefficient of `T(ϖ²)`.** `(σ η)⁻¹ η²` lies in `K₀ η K₀` only when it is integral, which
  forces `σ ∈ η K₀ η⁻¹`, that is `σ η K₀ = η K₀`; so only the left coset `η K₀` contributes, and
  the coefficient is one.

The double cosets `K₀ η K₀` and `K₀ π K₀` are unions of `q + 1` and `1` left cosets
(`HeckeRing.GLn.degree_minusculeCoset_two_one`, `HeckeRing.GLn.degree_minusculeCoset_self`).
When `k` is finite, `η` commensurates `K₀`, so the relation holds in the Hecke pair formed by `K₀`
and its commensurator. Applying the degree homomorphism there gives the number of left cosets in
`K₀ η² K₀`, namely `q² + q`, and as a degree depends only on the representative this holds in any
submonoid containing `η²` (`HeckeRing.GLn.degree_mk_minusculeDiag_two_one_sq`). When `k` is
infinite, both sides are `0`: `K₀ ∩ η² K₀ η⁻²` lies in `K₀ ∩ η K₀ η⁻¹`, which has infinite index
in `K₀`.

## Main results

* `HeckeRing.GLn.single_mk_minusculeDiag_two_one_mul_self`: `T² = T(ϖ²) + (q + 1) S` in the Hecke
  ring of any submonoid `Δ` as above.
* `HeckeRing.GLn.single_minusculeCoset_two_one_mul_self`: the same relation in the Hecke ring of
  `(GL₂(K), GL₂(R))`, for `K` the fraction field of `R`.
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
/-- For `k ∈ GL₂(R)`, the product `η k η`, with `η = diag(π, 1)`, lies in `GL₂(R) η² GL₂(R)` or in
`GL₂(R) π GL₂(R)`. The proof splits on the lower-right entry of `k`: when it is a unit the product
lies in the first double coset, and otherwise in the second. -/
private theorem minusculeDiag_mul_mul_mem_doubleCoset_sq_or_scalar (hϖ : Irreducible ϖ)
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
    have hinv : algebraMap R K e = (algebraMap R K (M 1 1))⁻¹ := eq_inv_of_mul_eq_one_right he'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minusculeDiag_def, diagGL_coe, sq, Matrix.mul_apply, Fin.sum_univ_two,
        U, V, nonsingInvUnit, det_fin_two, ← hπ, ← hM, hinv] <;>
      -- each entry left open is a field identity, using `d e = 1`
      grind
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
      simp [minusculeDiag_def, diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul, W,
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
  exact (minusculeDiag_mul_mul_mem_doubleCoset_sq_or_scalar hϖ hπ hk₂).imp
    (mul_mul_mem_doubleCoset hk₁ · hk₃) (mul_mul_mem_doubleCoset hk₁ · hk₃)

end Support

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
      have hη : (minusculeDiag π 2 1 : Matrix (Fin 2) (Fin 2) K) =
          Matrix.diagonal fun i : Fin 2 ↦ ((if (i : ℕ) < 1 then π else 1 : Kˣ) : K) := by
        rw [minusculeDiag_def, diagGL_coe]
      rw [Units.val_mul _ (minusculeDiag π 2 1), hη, Matrix.mul_diagonal,
        coe_minusculeDiag_inv_mul_mul_apply] at h
      simpa [← hτ] using h
    rw [eq_inv_mul_iff_mul_eq₀ π.ne_zero, ← hπ, ← map_mul] at h01
    have hmem := (map_mem_conjAct_minusculeDiag_iff hϖ hπ 1 τ).mpr fun a b ha hb ↦ by
      obtain rfl : a = 0 := Fin.ext (by omega)
      obtain rfl : b = 1 := Fin.ext (by omega)
      rw [← hinj h01, hϖ.maximalIdeal_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
    rw [hτ] at hmem
    simpa using inv_mem hmem
  · intro h
    -- `σ` stabilizes `η GL₂(R)`, so `η⁻¹ σ η ∈ GL₂(R)`
    have hconj := conj_mem_of_stabilizer (H₁ := integralGL R K (Fin 2)) (minusculeDiag π 2 1)
      ⟨⟨σ, hσ⟩, Subgroup.mem_subgroupOf.mpr h⟩
    exact mem_doubleCoset.mpr ⟨_, inv_mem hconj, 1, one_mem _, by group⟩

/-- The double coset `GL₂(R) η² GL₂(R)` occurs once in `T · T`. -/
private theorem multiplicity_sq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {d : GL (Fin 2) K} (hd : d ∈ doubleCoset (minusculeDiag π 2 1 ^ 2) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2))) :
    multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1) (minusculeDiag π 2 1) d = 1 := by
  rw [multiplicity_doubleCoset_congr _ _ hd]
  -- the class of `1` in `GL₂(R) ⧸ (GL₂(R) ∩ η GL₂(R) η⁻¹)` consists of the `σ` with `σ η K₀ = η K₀`
  have hone (i : DecompQuotient (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1)) :
      i = QuotientGroup.mk 1 ↔
        (i.out : GL (Fin 2) K) ∈
          ConjAct.toConjAct (minusculeDiag π 2 1) • integralGL R K (Fin 2) := by
    conv_lhs => rw [← QuotientGroup.out_eq' i]
    rw [QuotientGroup.eq, _root_.mul_one, inv_mem_iff, Subgroup.mem_subgroupOf]
  have hset (i : DecompQuotient (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1)) :
      ((i.out : GL (Fin 2) K) * minusculeDiag π 2 1)⁻¹ * minusculeDiag π 2 1 ^ 2 ∈
        doubleCoset (minusculeDiag π 2 1) (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) ↔
      i = QuotientGroup.mk 1 := by
    rw [inv_mul_sq_mem_doubleCoset_iff hϖ hπ i.out.property, hone]
  rw [multiplicity_eq_card_filter]
  simp only [hset, Set.ofPred_eq_eq_singleton, Nat.card_unique]

/-- `T · T` is supported on `GL₂(R) η² GL₂(R)` and `GL₂(R) π GL₂(R)`. -/
private theorem multiplicity_eq_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {Δ : Submonoid (GL (Fin 2) K)}
    [IsHeckeTriple Δ (integralGL R K (Fin 2)) (integralGL R K (Fin 2))]
    (hη : minusculeDiag π 2 1 ∈ Δ) {d : GL (Fin 2) K}
    (h₁ : d ∉ doubleCoset (minusculeDiag π 2 1 ^ 2) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2)))
    (h₂ : d ∉ doubleCoset (minusculeDiag π 2 2) (integralGL R K (Fin 2))
      (integralGL R K (Fin 2))) :
    multiplicity (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (minusculeDiag π 2 1) (minusculeDiag π 2 1) d = 0 := by
  -- the decomposition quotient of `η` is finite because `η` lies in the Hecke monoid `Δ`
  obtain ⟨g, hg⟩ : ∃ g : Δ, (g : GL (Fin 2) K) = minusculeDiag π 2 1 := ⟨⟨_, hη⟩, rfl⟩
  have : Finite (DecompQuotient (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
      (g : GL (Fin 2) K)) := inferInstance
  rw [hg] at this
  by_contra h
  exact (mem_doubleCoset_sq_or_scalar_of_mem hϖ hπ (multiplicity_ne_zero_iff.mp h)).elim h₁ h₂

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The degree of a double coset `K₀ η_j K₀` in the Hecke ring of `Δ` is that of
`minusculeCoset`: a degree depends only on the representative, not on the ambient monoid. -/
private theorem degree_mk_minusculeDiag {Δ : Submonoid (GL (Fin 2) K)} {j : ℕ}
    (hj : minusculeDiag π 2 j ∈ Δ) :
    (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (⟨_, hj⟩ : Δ)).degree =
      (minusculeCoset R π 2 j).degree := by
  rw [minusculeCoset_def, HeckeCoset.degree_mk, HeckeCoset.degree_mk]

/-- If `K₀ η K₀` is a finite union of left cosets, the residue field is finite: `K₀ η K₀` is the
union of as many left cosets as there are lines in `k²`, and the lines `k · (1, t)` are pairwise
distinct. -/
private theorem finite_residueField_of_degree_ne_zero (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (h : (minusculeCoset R π 2 1).degree ≠ 0) :
    Finite (ResidueField R) := by
  rw [degree_minusculeCoset_eq_natCard hϖ hπ] at h
  have := Nat.finite_of_card_ne_zero h
  have hv (t : ResidueField R) : (![1, t] : Fin 2 → ResidueField R) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun h 0)
  refine Finite.of_injective (β := {W : Submodule (ResidueField R) (Fin 2 → ResidueField R) //
    Module.finrank (ResidueField R) W = 2 - 1})
    (fun t ↦ ⟨Submodule.span (ResidueField R) {![1, t]}, finrank_span_singleton (hv t)⟩) ?_
  intro s t hst
  have hspan : Submodule.span (ResidueField R) {![1, s]} =
      Submodule.span (ResidueField R) {(![1, t] : Fin 2 → ResidueField R)} :=
    congrArg Subtype.val hst
  have hmem : (![1, s] : Fin 2 → ResidueField R) ∈ Submodule.span (ResidueField R) {![1, t]} :=
    hspan ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : a = 1 := by simpa using congrFun ha 0
  simpa [h0] using (congrFun ha 1).symm

/-- A Hecke pair `(Δ, K₀)` with `η ∈ Δ` forces a finite residue field, as `K₀ η K₀` is then a finite
union of left cosets. -/
private theorem finite_residueField_of_mem (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {Δ : Submonoid (GL (Fin 2) K)}
    [IsHeckeTriple Δ (integralGL R K (Fin 2)) (integralGL R K (Fin 2))]
    (hη : minusculeDiag π 2 1 ∈ Δ) : Finite (ResidueField R) := by
  refine finite_residueField_of_degree_ne_zero hϖ hπ ?_
  rw [← degree_mk_minusculeDiag hη]
  exact (HeckeCoset.degree_pos _).ne'

/-- `GL₂(R) ∩ η² GL₂(R) η⁻²` lies in `η GL₂(R) η⁻¹`: for `σ = η² k η⁻²` with `k ∈ GL₂(R)`, the
element `(σ η)⁻¹ η² = η k⁻¹` lies in `GL₂(R) η GL₂(R)`. -/
private theorem conjAct_sq_inf_le_conjAct (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    ConjAct.toConjAct (minusculeDiag π 2 1 ^ 2) • integralGL R K (Fin 2) ⊓
        integralGL R K (Fin 2) ≤
      ConjAct.toConjAct (minusculeDiag π 2 1) • integralGL R K (Fin 2) := by
  intro σ hσ'
  obtain ⟨hσ₂, hσ⟩ := Subgroup.mem_inf.mp hσ'
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, inv_inv] at hσ₂
  refine (inv_mul_sq_mem_doubleCoset_iff hϖ hπ hσ).mp
    (mem_doubleCoset.mpr ⟨1, one_mem _, _, inv_mem hσ₂, ?_⟩)
  group

/-- For an infinite residue field, `K₀ η² K₀` is the union of infinitely many left cosets, so its
degree is `0`: `[K₀ : K₀ ∩ η² K₀ η⁻²]` is a multiple of `[K₀ : K₀ ∩ η K₀ η⁻¹]`, the number of
lines in `k²`, which is infinite. -/
private theorem relIndex_conjAct_sq_eq_zero (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    [Infinite (ResidueField R)] :
    (ConjAct.toConjAct (minusculeDiag π 2 1 ^ 2) • integralGL R K (Fin 2)).relIndex
      (integralGL R K (Fin 2)) = 0 := by
  have h : (minusculeCoset R π 2 1).degree = 0 := by
    by_contra h
    have := finite_residueField_of_degree_ne_zero hϖ hπ h
    exact not_finite (ResidueField R)
  rw [minusculeCoset_def, HeckeCoset.degree_mk] at h
  rw [← Subgroup.inf_relIndex_right]
  exact Nat.eq_zero_of_zero_dvd
    (h ▸ Subgroup.relIndex_dvd_of_le_left _ (conjAct_sq_inf_le_conjAct hϖ hπ))

variable [Finite (ResidueField R)]

/-- `η = diag(π, 1)` commensurates `K₀ = GL₂(R)`: both `K₀ η K₀` and `K₀ η⁻¹ K₀ = π⁻¹ K₀ η K₀`
are unions of `q + 1` left cosets. -/
private theorem minusculeDiag_two_one_mem_commensurator (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    minusculeDiag π 2 1 ∈ Subgroup.Commensurable.commensurator (integralGL R K (Fin 2)) := by
  -- every `g ∈ K₀ η K₀` has `[K₀ : K₀ ∩ g K₀ g⁻¹] = q + 1`
  have hne {g : GL (Fin 2) K}
      (hg : g ∈ doubleCoset (minusculeDiag π 2 1) (integralGL R K (Fin 2))
        (integralGL R K (Fin 2))) :
      (ConjAct.toConjAct g • integralGL R K (Fin 2)).relIndex (integralGL R K (Fin 2)) ≠ 0 := by
    have h := degree_minusculeCoset_two_one hϖ hπ
    rw [minusculeCoset_def, ← HeckeCoset.mk_eq_mk_of_mem (g₁ := ⟨g, Submonoid.mem_top _⟩) hg,
      HeckeCoset.degree_mk] at h
    exact h ▸ Nat.succ_ne_zero _
  rw [Subgroup.Commensurable.commensurator_mem_iff, Subgroup.Commensurable,
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
  -- `MulAut.conj g • H` and `ConjAct.toConjAct g • H` are the same subgroup by definition
  refine ⟨hne (mem_doubleCoset_self _ _ _), ?_⟩
  -- `π η⁻¹ ∈ K₀ η K₀`, and conjugation by the central scalar `π` fixes `η⁻¹ K₀ η`
  have h := hne (minusculeDiag_self_mul_inv_mem_doubleCoset (R := R) π (n := 2) (j := 1)
    (by norm_num))
  rw [map_mul, mul_smul, Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.center_le_normalizer _ (minusculeDiag_self_mem_center π 2))] at h
  rw [← Subgroup.relIndex_pointwise_smul (MulAut.conj (minusculeDiag π 2 1))⁻¹, inv_smul_smul,
    ← map_inv]
  exact h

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
  rw [multiplicity_eq_card_filter]
  simp only [hall, Set.ofPred_true, Nat.card_univ]
  rw [← degree_minusculeCoset_two_one hϖ hπ, minusculeCoset_def,
    HeckeCoset.degree_mk_eq_natCard_decompQuotient]

end Multiplicity

variable (S : Type*) [Semiring S]

/-- **The relation `T² = T(ϖ²) + (q + 1) S` in the Hecke ring of any submonoid** `Δ` of `GL₂(K)`
forming a Hecke pair with `K₀ = GL₂(R)` and containing `η = diag(π, 1)`, such as the elements of
`GL₂(K)` whose entries lie in `R` (integral matrices with nonzero determinant), over any coefficient
semiring: here `T = [K₀ η K₀]`, `T(ϖ²) = [K₀ η² K₀]`, `S = [K₀ π K₀]` is the central coset and `q`
is the size of the residue field, which is finite for such a `Δ` to exist. Such a `Δ` contains `η²`
and, since it contains `K₀`, the scalar `π` (`HeckeRing.GLn.minusculeDiag_two_two_mem`). -/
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
  classical
  have := finite_residueField_of_mem hϖ hπ hη
  have hπΔ : minusculeDiag π 2 2 ∈ Δ := minusculeDiag_two_two_mem
    (IsHeckeTriple.left_le (H₁ := integralGL R K (Fin 2)) (integralGL R K (Fin 2))) hη
  have hT₂ := multiplicity_sq hϖ hπ (HeckeCoset.rep_mk_mem_doubleCoset
    (H₁ := integralGL R K (Fin 2)) (H₂ := integralGL R K (Fin 2)) (⟨_, pow_mem hη 2⟩ : Δ))
  have hZ := multiplicity_scalar hϖ hπ (HeckeCoset.rep_mk_mem_doubleCoset
    (H₁ := integralGL R K (Fin 2)) (H₂ := integralGL R K (Fin 2)) (⟨_, hπΔ⟩ : Δ))
  set T₂ := HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2))
    (⟨_, pow_mem hη 2⟩ : Δ)
  set Z := HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (⟨_, hπΔ⟩ : Δ)
  -- the two cosets differ, as they occur with the different multiplicities `1` and `q + 1`
  have hne : T₂ ≠ Z := fun h ↦ by
    have hq : 0 < Nat.card (ResidueField R) := Nat.card_pos
    have h1 := hT₂.symm.trans (h ▸ hZ)
    omega
  -- the coefficient of `A` in `T · T` is the multiplicity `m(η, η; A)`
  ext A
  rw [single_one_mul_single_one, structureConstants_apply,
    multiplicity_doubleCoset_congr_first _ _ _ _ _ (HeckeCoset.rep_mk_mem_doubleCoset _),
    multiplicity_doubleCoset_congr_second _ _ _ _ _ (HeckeCoset.rep_mk_mem_doubleCoset _),
    HeckeCosetModule.add_apply, single_apply, single_apply]
  by_cases h₁ : T₂ = A
  · subst h₁
    simp [hne.symm, hT₂]
  by_cases h₂ : Z = A
  · subst h₂
    simp [h₁, hZ]
  -- every other coset is off the support of `T · T`
  rw [multiplicity_eq_zero hϖ hπ hη
    (fun h ↦ h₁ ((HeckeCoset.mk_eq_mk_of_mem h).symm.trans (HeckeCoset.mk_rep A)))
    (fun h ↦ h₂ ((HeckeCoset.mk_eq_mk_of_mem h).symm.trans (HeckeCoset.mk_rep A)))]
  simp [h₁, h₂]

/-- **`K₀ η² K₀` is the union of `q² + q` left cosets**, where `η = diag(π, 1)`, `K₀ = GL₂(R)` and
`q` is the size of the residue field, in any submonoid `Δ` containing `η²`: the degree depends only
on the representative. For an infinite residue field both sides are `0`, as `K₀ η² K₀` is then an
infinite union of left cosets. -/
theorem degree_mk_minusculeDiag_two_one_sq (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {Δ : Submonoid (GL (Fin 2) K)}
    (hη₂ : minusculeDiag π 2 1 ^ 2 ∈ Δ) :
    (HeckeCoset.mk (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) (⟨_, hη₂⟩ : Δ)).degree =
      Nat.card (ResidueField R) ^ 2 + Nat.card (ResidueField R) := by
  by_cases hk : Infinite (ResidueField R)
  · rw [HeckeCoset.degree_mk, relIndex_conjAct_sq_eq_zero hϖ hπ, Nat.card_eq_zero_of_infinite,
      zero_pow two_ne_zero]
  have := not_infinite_iff_finite.mp hk
  -- apply the degree to the relation in the Hecke pair `(Comm(K₀), K₀)`, which contains `η`
  have : IsHeckeTriple
      (Subgroup.Commensurable.commensurator (integralGL R K (Fin 2))).toSubmonoid
      (integralGL R K (Fin 2)) (integralGL R K (Fin 2)) :=
    .of_diagonal (fun k hk ↦ (Subgroup.Commensurable.commensurator_mem_iff _ k).mpr
      ((Subgroup.conj_smul_eq_self_of_mem hk).symm ▸ .refl _)) le_rfl
  have h := congrArg (LeftCosetModule.deg _ (integralGL R K (Fin 2)) ℕ)
    (single_mk_minusculeDiag_two_one_mul_self ℕ hϖ hπ
      (minusculeDiag_two_one_mem_commensurator hϖ hπ))
  simp only [map_mul, map_add, LeftCosetModule.deg_single, smul_eq_mul, _root_.mul_one,
    Nat.cast_id, degree_mk_minusculeDiag, degree_minusculeCoset_two_one hϖ hπ,
    degree_minusculeCoset_self R π 2] at h
  -- both degrees of `K₀ η² K₀` are the same relative index
  rw [HeckeCoset.degree_mk] at h ⊢
  nlinarith [h]

variable [IsFractionRing R K] [Finite (ResidueField R)]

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
  rw [minusculeCoset_def, minusculeCoset_def]
  exact single_mk_minusculeDiag_two_one_mul_self S hϖ hπ (Submonoid.mem_top _)

end HeckeRing.GLn
