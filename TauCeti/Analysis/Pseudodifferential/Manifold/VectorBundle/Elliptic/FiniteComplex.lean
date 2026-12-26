/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.GradedComplex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HermitianPi
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# The folded operator and the index of a finite elliptic complex

Let `M` be a compact manifold modelled on `ℝⁿ` and

`Γ(E 0) --d 0--> Γ(E 1) --d 1--> ⋯ --d (2N)--> Γ(E (2N + 1)) --> 0`

a complex of classical pseudodifferential operators of a common order `m` between smooth complex
vector bundles with Hermitian metrics. A complex with an odd number of terms is of this form with
`E (2N + 1)` the zero bundle. Let `d' j : Γ(E (j + 1)) → Γ(E j)` be formal adjoints of the `d j`
for a measure `μ` with a smooth positive density. Atiyah and Singer (I, §7) roll the complex up into
the operator

`d + d' : Γ(⊕ₖ E (2k)) → Γ(⊕ₖ E (2k + 1))`, `0 ≤ k ≤ N`,

between the orthogonal direct sums (`TauCeti.HermitianPi`) of the terms of even and of odd degree,
`TauCeti.foldedOperator N d d'`. This file proves that

* it is elliptic exactly when the complex is, that is, when the symbol sequence
  `0 → E 0 → E 1 → ⋯ → E (2N + 1) → 0` is exact at every nonzero covector
  (`TauCeti.isSectionClassicalElliptic_foldedOperator_iff`);
* when it is elliptic and `m > 0`, its index between Sobolev spaces is the Euler characteristic
  `∑ⱼ (-1)ʲ dim Hʲ` of the cohomology of the complex of smooth sections
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_foldedOperator`).

The results of `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.GradedComplex`
state this for bundles which are decomposed into the terms of even and of odd degree by given
operators, with a cyclic indexing of the terms. Here the bundles are the direct sums themselves and
the complex is indexed by its degree. The proof puts the complex into the cyclic form, with
`τ = finRotate (N + 1)` and the zero map from the top degree back to degree `0`.

The de Rham complex is treated in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Index`.

## Main definitions

* `TauCeti.foldedOperator`: the operator `d + d'` from the even to the odd terms.

## Main results

* `TauCeti.projLinearMap_castSucc_foldedOperator`, `TauCeti.projLinearMap_last_foldedOperator`: its
  components.
* `TauCeti.foldedOperator_mem_sectionClassicalPseudodifferentialOperators`: it has the order of the
  complex.
* `TauCeti.isSectionClassicalElliptic_foldedOperator_iff`: the ellipticity criterion.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_foldedOperator`: the index.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522.
-/

public noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℂ (V j)]
  {E : ℕ → M → Type*}
  [∀ j, TopologicalSpace (TotalSpace (V j) (E j))] [∀ j x, NormedAddCommGroup (E j x)]
  [∀ j x, InnerProductSpace ℂ (E j x)] [∀ j, FiberBundle (V j) (E j)]
  [∀ j, VectorBundle ℝ (V j) (E j)] [∀ j, VectorBundle ℂ (V j) (E j)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The folded operator -/

section Definition

variable (N : ℕ)
  (d : ∀ j, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V j, E j⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V (j + 1), E (j + 1)⟯)
  (d' : ∀ j, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V (j + 1), E (j + 1)⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V j, E j⟯)

/-- **The folded operator** `d + d' : Γ(⊕ₖ E (2k)) → Γ(⊕ₖ E (2k + 1))`, `0 ≤ k ≤ N`, of the maps
`d j : Γ(E j) → Γ(E (j + 1))` and `d' j : Γ(E (j + 1)) → Γ(E j)`, which sends `(u₀, u₂, …, u_{2N})`
to the family with component `d u_{2k} + d' u_{2k + 2}` in degree `2k + 1 < 2N + 1`
(`TauCeti.projLinearMap_castSucc_foldedOperator`) and `d u_{2N}` in degree `2N + 1`
(`TauCeti.projLinearMap_last_foldedOperator`). For a complex `d` with formal adjoints `d'` it is the
operator into which Atiyah and Singer roll up the complex. -/
def foldedOperator :
    Cₛ^∞⟮I₀; ∀ k : Fin (N + 1), V (2 * k), HermitianPi ℂ fun k : Fin (N + 1) ↦ E (2 * k)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; ∀ k : Fin (N + 1), V (2 * k + 1),
        HermitianPi ℂ fun k : Fin (N + 1) ↦ E (2 * k + 1)⟯ :=
  ∑ k : Fin (N + 1), HermitianPi.singleLinearMap (fun k : Fin (N + 1) ↦ E (2 * k + 1))
      (fun k : Fin (N + 1) ↦ V (2 * k + 1)) I₀ ∞ k ∘ₗ d (2 * k) ∘ₗ
        HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
          (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ k +
    ∑ k : Fin N, HermitianPi.singleLinearMap (fun k : Fin (N + 1) ↦ E (2 * k + 1))
      (fun k : Fin (N + 1) ↦ V (2 * k + 1)) I₀ ∞ k.castSucc ∘ₗ d' (2 * k + 1) ∘ₗ
        HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
          (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ k.succ

variable {N d d'}

/-- The component of degree `2k + 1`, for `k < N`, of the folded operator is
`d u_{2k} + d' u_{2k + 2}`. -/
@[simp]
theorem projLinearMap_castSucc_foldedOperator (k : Fin N)
    (u : Cₛ^∞⟮I₀; ∀ k : Fin (N + 1), V (2 * k), HermitianPi ℂ fun k : Fin (N + 1) ↦ E (2 * k)⟯) :
    HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k + 1))
        (fun k : Fin (N + 1) ↦ V (2 * k + 1)) I₀ ∞ k.castSucc (foldedOperator N d d' u) =
      d (2 * k) (HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
          (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ k.castSucc u) +
        d' (2 * k + 1) (HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
          (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ k.succ u) := by
  simp only [foldedOperator, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    map_add, map_sum]
  congr 1
  · refine (Finset.sum_eq_single k.castSucc (fun l _ hl ↦
      HermitianPi.projLinearMap_singleLinearMap_of_ne hl.symm _) (by simp)).trans ?_
    exact HermitianPi.projLinearMap_singleLinearMap_self _ _
  · refine (Finset.sum_eq_single k (fun l _ hl ↦ HermitianPi.projLinearMap_singleLinearMap_of_ne
      ((Fin.castSucc_injective N).ne hl.symm) _) (by simp)).trans ?_
    exact HermitianPi.projLinearMap_singleLinearMap_self _ _

/-- The component of top degree `2N + 1` of the folded operator is `d u_{2N}`. -/
@[simp]
theorem projLinearMap_last_foldedOperator
    (u : Cₛ^∞⟮I₀; ∀ k : Fin (N + 1), V (2 * k), HermitianPi ℂ fun k : Fin (N + 1) ↦ E (2 * k)⟯) :
    HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k + 1))
        (fun k : Fin (N + 1) ↦ V (2 * k + 1)) I₀ ∞ (Fin.last N) (foldedOperator N d d' u) =
      d (2 * N) (HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
          (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ (Fin.last N) u) := by
  simp only [foldedOperator, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    map_add, map_sum]
  refine (congrArg₂ (· + ·) ((Finset.sum_eq_single (Fin.last N) (fun l _ hl ↦
    HermitianPi.projLinearMap_singleLinearMap_of_ne hl.symm _) (by simp)).trans
      (HermitianPi.projLinearMap_singleLinearMap_self _ _)) (Finset.sum_eq_zero fun l _ ↦
        HermitianPi.projLinearMap_singleLinearMap_of_ne (Fin.castSucc_lt_last l).ne' _)).trans
          (add_zero _)

end Definition

/-! ### Differentials between arbitrary degrees -/

section DegreeMap

variable
  (d : ∀ j, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V j, E j⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V (j + 1), E (j + 1)⟯)
  (d' : ∀ j, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V (j + 1), E (j + 1)⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V j, E j⟯)

/-- The differential `d i` as a map from degree `i` to degree `j`, zero unless `j = i + 1`. -/
private def degreeMap (i j : ℕ) : Cₛ^∞⟮I₀; V i, E i⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V j, E j⟯ :=
  if h : j = i + 1 then h ▸ d i else 0

/-- The map `d' i` as a map from degree `j` to degree `i`, zero unless `j = i + 1`. -/
private def degreeMapAdjoint (i j : ℕ) : Cₛ^∞⟮I₀; V j, E j⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V i, E i⟯ :=
  if h : j = i + 1 then h ▸ d' i else 0

/-- In degree `i + 1` the map `degreeMap d i` is `d i`. -/
private theorem degreeMap_succ (i : ℕ) : degreeMap d i (i + 1) = d i := dite_eq_left rfl

/-- In degree `i + 1` the map `degreeMapAdjoint d' i` is `d' i`. -/
private theorem degreeMapAdjoint_succ (i : ℕ) : degreeMapAdjoint d' i (i + 1) = d' i :=
  dite_eq_left rfl

private theorem degreeMap_of_ne {i j : ℕ} (h : j ≠ i + 1) : degreeMap d i j = 0 := dite_eq_right h

private theorem degreeMapAdjoint_of_ne {i j : ℕ} (h : j ≠ i + 1) : degreeMapAdjoint d' i j = 0 :=
  dite_eq_right h

variable {d d'}

/-- `degreeMap d` continues the complex after `d i`. -/
private theorem degreeMap_comp (hdd : ∀ j, d (j + 1) ∘ₗ d j = 0) (i j : ℕ) :
    degreeMap d (i + 1) j ∘ₗ d i = 0 := by
  rcases eq_or_ne j (i + 1 + 1) with rfl | h
  · rw [degreeMap_succ, hdd]
  · rw [degreeMap_of_ne d h, LinearMap.zero_comp]

/-- `degreeMap d` continues the complex before `d j`. -/
private theorem comp_degreeMap (hdd : ∀ j, d (j + 1) ∘ₗ d j = 0) (i j : ℕ) :
    d j ∘ₗ degreeMap d i j = 0 := by
  rcases eq_or_ne j (i + 1) with rfl | h
  · rw [degreeMap_succ, hdd]
  · rw [degreeMap_of_ne d h, LinearMap.comp_zero]

/-- `degreeMap d` and `degreeMapAdjoint d'` are formal adjoints when `d` and `d'` are. -/
private theorem integral_inner_degreeMap [MeasurableSpace M] {μ : Measure M}
    (hdd' : ∀ j u v, ∫ x, ⟪d j u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d' j v x⟫_ℂ ∂μ) (i j : ℕ)
    (u : Cₛ^∞⟮I₀; V i, E i⟯) (v : Cₛ^∞⟮I₀; V j, E j⟯) :
    ∫ x, ⟪degreeMap d i j u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, degreeMapAdjoint d' i j v x⟫_ℂ ∂μ := by
  rcases eq_or_ne j (i + 1) with rfl | h
  · rw [degreeMap_succ, degreeMapAdjoint_succ, hdd']
  · simp [degreeMap_of_ne d h, degreeMapAdjoint_of_ne d' h]

/-- The folded operator in the cyclic form of `GradedComplex`: the last summand of the second sum,
from degree `0` to the top degree, is zero. -/
private theorem foldedOperator_eq (N : ℕ) :
    foldedOperator N d d' =
      ∑ k : Fin (N + 1), HermitianPi.singleLinearMap (fun k : Fin (N + 1) ↦ E (2 * k + 1))
          (fun k : Fin (N + 1) ↦ V (2 * k + 1)) I₀ ∞ k ∘ₗ d (2 * k) ∘ₗ
            HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
              (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ k +
        ∑ k : Fin (N + 1), HermitianPi.singleLinearMap (fun k : Fin (N + 1) ↦ E (2 * k + 1))
          (fun k : Fin (N + 1) ↦ V (2 * k + 1)) I₀ ∞ k ∘ₗ
            degreeMapAdjoint d' (2 * k + 1) (2 * (finRotate (N + 1) k)) ∘ₗ
              HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
                (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ (finRotate (N + 1) k) := by
  rw [foldedOperator, Fin.sum_univ_castSucc (n := N) (f := fun k ↦
    HermitianPi.singleLinearMap (fun k : Fin (N + 1) ↦ E (2 * k + 1))
      (fun k : Fin (N + 1) ↦ V (2 * k + 1)) I₀ ∞ k ∘ₗ
        degreeMapAdjoint d' (2 * k + 1) (2 * (finRotate (N + 1) k)) ∘ₗ
          HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
            (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ (finRotate (N + 1) k)),
    degreeMapAdjoint_of_ne d' (by simp), LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : ∀ q : Fin (N + 1), q = k.succ → degreeMapAdjoint d' (2 * k + 1) (2 * q) ∘ₗ
      HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
        (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ q =
      d' (2 * k + 1) ∘ₗ HermitianPi.projLinearMap (fun k : Fin (N + 1) ↦ E (2 * k))
        (fun k : Fin (N + 1) ↦ V (2 * k)) I₀ ∞ k.succ := by
    rintro _ rfl
    exact congrArg (· ∘ₗ _) (degreeMapAdjoint_succ d' (2 * k + 1))
  exact congrArg _ (h _ (by simp)).symm

variable {i : ℕ}

/-- A property or quantity `C` of the differential into degree `j` can be computed on `d i` when
`j = i + 1`. -/
private theorem apply_degreeMap {β : Sort*}
    (C : ∀ j, (Cₛ^∞⟮I₀; V i, E i⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V j, E j⟯) → β) {j : ℕ} (h : j = i + 1) :
    C j (degreeMap d i j) = C (i + 1) (d i) := by
  subst h
  rw [degreeMap_succ]

/-- A property or quantity `C` of the differential into degree `0` can be computed on `0`. -/
private theorem apply_degreeMap_zero {β : Sort*}
    (C : ∀ j, (Cₛ^∞⟮I₀; V i, E i⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V j, E j⟯) → β) {j : ℕ} (h : j = 0) :
    C j (degreeMap d i j) = C 0 0 := by
  subst h
  rw [degreeMap_of_ne d (Nat.succ_ne_zero i).symm]

/-- The even term after the odd term of degree `2k + 1`, `k < N`, has degree `2k + 2`. -/
private theorem two_mul_finRotate_castSucc {N : ℕ} (k : Fin N) :
    2 * (finRotate (N + 1) k.castSucc : ℕ) = 2 * k + 1 + 1 := by
  simp [mul_add]

/-- After the top degree the cyclic complex returns to degree `0`. -/
private theorem two_mul_finRotate_last (N : ℕ) :
    2 * (finRotate (N + 1) (Fin.last N) : ℕ) = 0 := by
  simp

/-- The alternating sum of the dimensions of the cohomology of the cyclic form of the complex. -/
private theorem sum_finrank_degreeMap {N : ℕ} (hN : d (2 * N + 1) = 0) :
    ∑ k : Fin (N + 1), (finrank ℂ (LinearMap.ker (d (2 * (finRotate (N + 1) k))) ⧸
        (LinearMap.range (degreeMap d (2 * k + 1) (2 * (finRotate (N + 1) k)))).comap
          (LinearMap.ker (d (2 * (finRotate (N + 1) k)))).subtype) : ℤ) -
      ∑ k : Fin (N + 1), (finrank ℂ
        (LinearMap.ker (degreeMap d (2 * k + 1) (2 * (finRotate (N + 1) k))) ⧸
          (LinearMap.range (d (2 * k))).comap
            (LinearMap.ker (degreeMap d (2 * k + 1) (2 * (finRotate (N + 1) k)))).subtype) : ℤ) =
      finrank ℂ (LinearMap.ker (d 0)) + ∑ j ∈ Finset.range (2 * N + 1), (-1) ^ (j + 1) *
        (finrank ℂ (LinearMap.ker (d (j + 1)) ⧸
          (LinearMap.range (d j)).comap (LinearMap.ker (d (j + 1))).subtype) : ℤ) := by
  -- The alternating sum, separated into even and odd degrees.
  have halt (g : ℕ → ℤ) (N : ℕ) : ∑ j ∈ Finset.range (2 * N + 1), (-1) ^ (j + 1) * g j =
      ∑ k ∈ Finset.range N, g (2 * k + 1) - ∑ k ∈ Finset.range (N + 1), g (2 * k) := by
    rw [Finset.sum_range_two_mul_add_one]
    simp [pow_succ, pow_mul, sub_eq_neg_add]
  have hzero : finrank ℂ (LinearMap.ker (d 0) ⧸ (LinearMap.range
      (0 : Cₛ^∞⟮I₀; V (2 * N + 1), E (2 * N + 1)⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V 0, E 0⟯)).comap
        (LinearMap.ker (d 0)).subtype) = finrank ℂ (LinearMap.ker (d 0)) := by
    rw [LinearMap.range_zero]
    exact (Submodule.quotEquivOfEqBot _ (Submodule.ker_subtype _)).finrank_eq
  have htop : finrank ℂ (LinearMap.ker
      (0 : Cₛ^∞⟮I₀; V (2 * N + 1), E (2 * N + 1)⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V 0, E 0⟯) ⧸
        (LinearMap.range (d (2 * N))).comap (LinearMap.ker
          (0 : Cₛ^∞⟮I₀; V (2 * N + 1), E (2 * N + 1)⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V 0, E 0⟯)).subtype) =
      finrank ℂ (LinearMap.ker (d (2 * N + 1)) ⧸
        (LinearMap.range (d (2 * N))).comap (LinearMap.ker (d (2 * N + 1))).subtype) := by
    rw [hN, LinearMap.ker_zero, LinearMap.ker_zero]
  rw [halt, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := N) (f := fun k ↦ (finrank ℂ
      (LinearMap.ker (degreeMap d (2 * k + 1) (2 * (finRotate (N + 1) k))) ⧸
        (LinearMap.range (d (2 * k))).comap
          (LinearMap.ker (degreeMap d (2 * k + 1) (2 * (finRotate (N + 1) k)))).subtype) : ℤ)),
    Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have h₁ (k : Fin N) := apply_degreeMap (d := d) (i := 2 * k + 1) (fun j f ↦
    (finrank ℂ (LinearMap.ker (d j) ⧸
      (LinearMap.range f).comap (LinearMap.ker (d j)).subtype) : ℤ)) (two_mul_finRotate_castSucc k)
  have h₂ (k : Fin N) := apply_degreeMap (d := d) (i := 2 * k + 1) (fun j f ↦
    (finrank ℂ (LinearMap.ker f ⧸ (LinearMap.range (d (2 * k))).comap
      (LinearMap.ker f).subtype) : ℤ)) (two_mul_finRotate_castSucc k)
  have h₃ := apply_degreeMap_zero (d := d) (i := 2 * N + 1) (fun j f ↦
    (finrank ℂ (LinearMap.ker (d j) ⧸
      (LinearMap.range f).comap (LinearMap.ker (d j)).subtype) : ℤ)) (two_mul_finRotate_last N)
  have h₄ := apply_degreeMap_zero (d := d) (i := 2 * N + 1) (fun j f ↦
    (finrank ℂ (LinearMap.ker f ⧸ (LinearMap.range (d (2 * N))).comap
      (LinearMap.ker f).subtype) : ℤ)) (two_mul_finRotate_last N)
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ h₁ k)
    (h₃.trans (congrArg _ hzero))) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ h₂ k)
      (h₄.trans (congrArg _ htop)))).trans ?_
  ring

end DegreeMap

/-! ### Ellipticity and index -/

section Elliptic

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ j, FiniteDimensional ℂ (V j)]
  [∀ j, ContMDiffVectorBundle ∞ (V j) (E j) 𝓘(ℝ, CoordinateSpace n)]
  {N : ℕ}
  {d : ∀ j, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V j, E j⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V (j + 1), E (j + 1)⟯}
  {d' : ∀ j, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V (j + 1), E (j + 1)⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V j, E j⟯} {m : ℝ}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ j, FiniteDimensional ℂ (V j)] in
/-- `degreeMap d` has the order of `d`. -/
private theorem degreeMap_mem (hd : ∀ j, d j ∈ sectionClassicalPseudodifferentialOperators m)
    (i j : ℕ) : degreeMap d i j ∈ sectionClassicalPseudodifferentialOperators m := by
  rcases eq_or_ne j (i + 1) with rfl | h
  · rw [degreeMap_succ]
    exact hd i
  · rw [degreeMap_of_ne d h]
    exact Submodule.zero_mem _

/-- **The folded operator has the order of the complex.** If the maps `d j` and `d' j` are classical
pseudodifferential operators of order `m`, so is `d + d' : Γ(⊕ₖ E (2k)) → Γ(⊕ₖ E (2k + 1))`. -/
theorem foldedOperator_mem_sectionClassicalPseudodifferentialOperators
    (hd : ∀ j, d j ∈ sectionClassicalPseudodifferentialOperators m)
    (hd' : ∀ j, d' j ∈ sectionClassicalPseudodifferentialOperators m) :
    foldedOperator N d d' ∈ sectionClassicalPseudodifferentialOperators m :=
  add_mem (sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianPi.singleLinearMap_mem_sectionClassicalPseudodifferentialOperators (fun _ ↦ hd _)
      HermitianPi.projLinearMap_mem_sectionClassicalPseudodifferentialOperators)
    (sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators
      (fun k ↦ HermitianPi.singleLinearMap_mem_sectionClassicalPseudodifferentialOperators
        (E := fun k : Fin (N + 1) ↦ E (2 * k + 1)) (V := fun k : Fin (N + 1) ↦ V (2 * k + 1))
        k.castSucc)
      (fun _ ↦ hd' _)
      fun k ↦ HermitianPi.projLinearMap_mem_sectionClassicalPseudodifferentialOperators
        (E := fun k : Fin (N + 1) ↦ E (2 * k)) (V := fun k : Fin (N + 1) ↦ V (2 * k)) k.succ)

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] [∀ j, ContinuousFiberNorm (V j) (E j)]

/-- **The folded operator is elliptic exactly when the complex is.** On a compact manifold let
`d j : Γ(E j) → Γ(E (j + 1))` be classical pseudodifferential operators of order `m` forming a
complex which ends in degree `2N + 1`, that is, `d (2N + 1) = 0`, with formal adjoints `d' j` for
smooth Hermitian metrics and a measure with a smooth positive density. The operator
`d + d' : Γ(⊕ₖ E (2k)) → Γ(⊕ₖ E (2k + 1))` is elliptic of order `m` exactly when at every nonzero
covector `ξ` the symbol of `d 0` is injective and the symbol sequence is exact in the degrees
`1, …, 2N + 1`; in the top degree this says that the symbol of `d (2N)` is surjective. -/
theorem isSectionClassicalElliptic_foldedOperator_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ j, letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E j x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (V j) (E j))
    (hd : ∀ j, d j ∈ sectionClassicalPseudodifferentialOperators m)
    (hdd' : ∀ j u v, ∫ x, ⟪d j u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d' j v x⟫_ℂ ∂μ)
    (hdd : ∀ j, d (j + 1) ∘ₗ d j = 0) (hN : d (2 * N + 1) = 0) :
    IsSectionClassicalElliptic m (foldedOperator N d d') ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Injective (sectionClassicalPrincipalSymbol m (d 0) x ξ) ∧
          ∀ j ≤ 2 * N, Function.Exact (sectionClassicalPrincipalSymbol m (d j) x ξ)
            (sectionClassicalPrincipalSymbol m (d (j + 1)) x ξ) := by
  rw [foldedOperator_eq]
  refine (isSectionClassicalElliptic_sum_comp_comp_add_sum_comp_comp_iff
    (b := fun k : Fin (N + 1) ↦ degreeMap d (2 * k + 1) (2 * (finRotate (N + 1) k))) hμ
    (HermitianPi.isContMDiffRiemannianBundle fun k ↦ hE _)
    (HermitianPi.isContMDiffRiemannianBundle fun k ↦ hE _) (fun k ↦ hd _)
    (fun k ↦ degreeMap_mem hd _ _) (fun k ↦ hdd' _) (fun k ↦ integral_inner_degreeMap hdd' _ _)
    (fun k ↦ degreeMap_comp hdd _ _) (fun k ↦ comp_degreeMap hdd _ _)
    HermitianPi.singleLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.projLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.integral_inner_singleLinearMap
    (HermitianPi.isPiDecomposition_singleLinearMap_projLinearMap _ _ _ _)
    HermitianPi.singleLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.projLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.integral_inner_singleLinearMap
    (HermitianPi.isPiDecomposition_singleLinearMap_projLinearMap _ _ _ _)).trans ?_
  refine forall₃_congr fun x ξ _ ↦ ?_
  have hsucc (k : Fin N) := apply_degreeMap (d := d) (i := 2 * k + 1)
    (fun j f ↦ Function.Exact (sectionClassicalPrincipalSymbol m f x ξ)
      (sectionClassicalPrincipalSymbol m (d j) x ξ) ∧
        Function.Exact (sectionClassicalPrincipalSymbol m (d (2 * k)) x ξ)
          (sectionClassicalPrincipalSymbol m f x ξ)) (two_mul_finRotate_castSucc k)
  have hlast := apply_degreeMap_zero (d := d) (i := 2 * N + 1)
    (fun j f ↦ Function.Exact (sectionClassicalPrincipalSymbol m f x ξ)
      (sectionClassicalPrincipalSymbol m (d j) x ξ) ∧
        Function.Exact (sectionClassicalPrincipalSymbol m (d (2 * N)) x ξ)
          (sectionClassicalPrincipalSymbol m f x ξ)) (two_mul_finRotate_last N)
  have hzero : Function.Exact (sectionClassicalPrincipalSymbol m
      (0 : Cₛ^∞⟮I₀; V (2 * N + 1), E (2 * N + 1)⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V 0, E 0⟯) x ξ)
      (sectionClassicalPrincipalSymbol m (d 0) x ξ) ↔
        Function.Injective (sectionClassicalPrincipalSymbol m (d 0) x ξ) := by
    rw [sectionClassicalPrincipalSymbol_zero]
    exact LinearMap.exact_zero_iff_injective _ _
  have htop : Function.Exact (sectionClassicalPrincipalSymbol m (d (2 * N)) x ξ)
      (sectionClassicalPrincipalSymbol m
        (0 : Cₛ^∞⟮I₀; V (2 * N + 1), E (2 * N + 1)⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V 0, E 0⟯) x ξ) ↔
      Function.Exact (sectionClassicalPrincipalSymbol m (d (2 * N)) x ξ)
        (sectionClassicalPrincipalSymbol m (d (2 * N + 1)) x ξ) := by
    rw [hN, sectionClassicalPrincipalSymbol_zero, sectionClassicalPrincipalSymbol_zero]
    simp [Function.Exact]
  refine Fin.forall_fin_succ'.trans ((and_congr (forall_congr' fun k ↦ Iff.of_eq (hsucc k))
    ((Iff.of_eq hlast).trans (and_congr hzero htop))).trans
      ⟨fun ⟨h, h₀, hN⟩ ↦ ⟨h₀, fun j hj ↦ ?_⟩, fun ⟨h₀, h⟩ ↦
        ⟨fun k ↦ ⟨h _ (by lia), h _ (by lia)⟩, h₀, h _ le_rfl⟩⟩)
  obtain ⟨i, rfl | rfl⟩ := j.even_or_odd'
  · rcases eq_or_ne i N with rfl | hi
    · exact hN
    · exact (h ⟨i, by lia⟩).2
  · exact (h ⟨i, by lia⟩).1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization (∀ k : Fin (N + 1), V (2 * k))
    (π (∀ k : Fin (N + 1), V (2 * k)) (HermitianPi ℂ fun k : Fin (N + 1) ↦ E (2 * k)))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {bV : Module.Basis κ ℂ (∀ k : Fin (N + 1), V (2 * k))}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization (∀ k : Fin (N + 1), V (2 * k + 1))
    (π (∀ k : Fin (N + 1), V (2 * k + 1))
      (HermitianPi ℂ fun k : Fin (N + 1) ↦ E (2 * k + 1)))}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {bW : Module.Basis κ' ℂ (∀ k : Fin (N + 1), V (2 * k + 1))}

/-- **The index of the folded operator is the Euler characteristic of the complex.** On a compact
manifold let `d j : Γ(E j) → Γ(E (j + 1))` be classical pseudodifferential operators of order
`m > 0` forming a complex which ends in degree `2N + 1`, with formal adjoints `d' j` for smooth
Hermitian metrics and a measure with a smooth positive density. If the folded operator
`d + d' : Γ(⊕ₖ E (2k)) → Γ(⊕ₖ E (2k + 1))` is elliptic, then for every real `s` its extension
`H^s → H^{s - m}` has index

`∑_{j ≤ 2N + 1} (-1)ʲ dim Hʲ`, `H⁰ = ker (d 0)`, `Hʲ⁺¹ = ker (d (j + 1)) ⧸ range (d j)`,

the Euler characteristic of the complex of smooth sections. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_foldedOperator
    (hD : IsSectionClassicalElliptic m (foldedOperator N d d')) (hm : 0 < m)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ j, letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E j x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (V j) (E j))
    (hd : ∀ j, d j ∈ sectionClassicalPseudodifferentialOperators m)
    (hdd' : ∀ j u v, ∫ x, ⟪d j u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, d' j v x⟫_ℂ ∂μ)
    (hdd : ∀ j, d (j + 1) ∘ₗ d j = 0) (hN : d (2 * N + 1) = 0)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ bV he' φ t' χ hχ bW
        (foldedOperator N d d') s (s - m)).index =
      finrank ℂ (LinearMap.ker (d 0)) + ∑ j ∈ Finset.range (2 * N + 1), (-1) ^ (j + 1) *
        (finrank ℂ (LinearMap.ker (d (j + 1)) ⧸
          (LinearMap.range (d j)).comap (LinearMap.ker (d (j + 1))).subtype) : ℤ) := by
  rw [foldedOperator_eq] at hD ⊢
  rw [IsSectionClassicalElliptic.index_sectionChartSobolevExtension_sum_comp_comp_add_sum_comp_comp
    (b := fun k : Fin (N + 1) ↦ degreeMap d (2 * k + 1) (2 * (finRotate (N + 1) k))) hμ
    (HermitianPi.isContMDiffRiemannianBundle fun k ↦ hE _)
    (HermitianPi.isContMDiffRiemannianBundle fun k ↦ hE _) (fun k ↦ hd _)
    (fun k ↦ degreeMap_mem hd _ _) (fun k ↦ hdd' _) (fun k ↦ integral_inner_degreeMap hdd' _ _)
    (fun k ↦ degreeMap_comp hdd _ _) (fun k ↦ comp_degreeMap hdd _ _)
    HermitianPi.singleLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.projLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.integral_inner_singleLinearMap
    (HermitianPi.isPiDecomposition_singleLinearMap_projLinearMap _ _ _ _)
    HermitianPi.singleLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.projLinearMap_mem_sectionClassicalPseudodifferentialOperators
    HermitianPi.integral_inner_singleLinearMap
    (HermitianPi.isPiDecomposition_singleLinearMap_projLinearMap _ _ _ _) hD hm hψ hρψ hφ hχφ s,
    ← sum_finrank_degreeMap hN]

end Elliptic

end TauCeti
