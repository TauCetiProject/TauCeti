/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic

/-!
# Cofactors of square systems of differential operators

Let `D i j`, for `i j` in a finite type `ι` with `N` elements, be differential operators of order
at most `m` on the smooth functions of a manifold, in Grothendieck's sense
(`TauCeti.differentialOperators`). At a covector `ξ` their principal symbols
(`TauCeti.smoothPrincipalSymbol`) form the square matrix `σ(D)(ξ) = (σ_m(D i j)(ξ))ᵢⱼ`.

Operators do not commute, so the adjugate matrix of `D` itself is not defined. Principal symbols
do commute, and they multiply under composition (`TauCeti.smoothPrincipalSymbol_list_prod`). This
file constructs differential operators `C j k` of order at most `(N - 1) m` whose principal symbols
are the entries of the adjugate of `σ(D)(ξ)` at every covector
(`TauCeti.exists_smoothPrincipalSymbol_eq_adjugate`): `C j k` is the Leibniz formula for the
`(j, k)` cofactor, with the factors of each product composed in a fixed order. Consequently
`∑ j, D i j ∘ C j k` has order at most `m + (N - 1) m`, with principal symbol `det σ(D)(ξ)` for
`i = k` and `0` otherwise (`TauCeti.smoothPrincipalSymbol_sum_comp_of_eq_adjugate`), since
`A * adjugate A = det A • 1` (`Matrix.mul_adjugate`).

This reduces a square system whose principal symbol matrix is invertible at a covector to the
scalar operators `∑ j, D k j ∘ C j k`, which are elliptic there, modulo operators of lower order;
microlocal elliptic regularity for systems of differential operators uses it in this way.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {D : ι → ι → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- The factor at column `l` of the Leibniz term for the permutation `σ` in the `(j, k)` cofactor
of `D`: the entry at `(σ l, l)` of the matrix `D` with its row `k` replaced by the `j`-th unit row
vector. -/
private def cofactorFactor (D : ι → ι → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (σ : Equiv.Perm ι) (j k l : ι) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  if σ l = k then (if l = j then 1 else 0) else D (σ l) l

/-- The order of `cofactorFactor D σ j k l`: `0` in the replaced row, `m` elsewhere. -/
private def cofactorOrder (m : ℕ) (σ : Equiv.Perm ι) (k l : ι) : ℕ :=
  if σ l = k then 0 else m

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [Fintype ι] in
private theorem cofactorFactor_mem
    (hD : ∀ i j, D i j ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m)
    (σ : Equiv.Perm ι) (j k l : ι) :
    cofactorFactor D σ j k l ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ (cofactorOrder m σ k l) := by
  unfold cofactorFactor cofactorOrder
  split_ifs
  · exact SetLike.GradedOne.one_mem
  · exact zero_mem _
  · exact hD _ _

/-- Exactly one factor of every Leibniz term lies in the replaced row. -/
private theorem sum_cofactorOrder (m : ℕ) (σ : Equiv.Perm ι) (k : ι) :
    ((Finset.univ : Finset ι).toList.map (cofactorOrder m σ k)).sum =
      (Fintype.card ι - 1) * m := by
  rw [Finset.sum_map_toList]
  unfold cofactorOrder
  rw [Equiv.sum_comp σ fun l ↦ if l = k then 0 else m, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, smul_eq_mul]

/-- **Cofactors of a square system of differential operators.** If the operators `D i j` on the
smooth functions, for `i j` in a finite type `ι`, have order at most `m`, there are differential
operators `C j k` of order at most `(card ι - 1) m` whose principal symbols are, at every covector,
the entries of the adjugate of the matrix of the principal symbols of the `D i j`. -/
theorem exists_smoothPrincipalSymbol_eq_adjugate
    (hD : ∀ i j, D i j ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m) :
    ∃ (C : ι → ι → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) (hC : ∀ j k, C j k ∈
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯
          ((Fintype.card ι - 1) * m)),
      ∀ (x : M) (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (j k : ι),
        smoothPrincipalSymbol I hx ⟨C j k, hC j k⟩ ξ =
          (Matrix.of fun i j ↦ smoothPrincipalSymbol I hx ⟨D i j, hD i j⟩ ξ).adjugate j k := by
  -- The Leibniz term for `σ`: the factors `cofactorFactor D σ j k l` composed along a fixed
  -- enumeration of `ι`.
  set L := (Finset.univ : Finset ι).toList
  have hP (σ : Equiv.Perm ι) (j k : ι) : (L.map (cofactorFactor D σ j k)).prod ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯
        ((Fintype.card ι - 1) * m) :=
    sum_cofactorOrder m σ k ▸ SetLike.list_prod_map_mem_graded L _ _ fun l _ ↦
      cofactorFactor_mem hD σ j k l
  refine ⟨fun j k ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      (L.map (cofactorFactor D σ j k)).prod,
    fun j k ↦ Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (hP σ j k),
    fun x hx ξ j k ↦ ?_⟩
  have hsum : (⟨∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        (L.map (cofactorFactor D σ j k)).prod,
        Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (hP σ j k)⟩ :
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯
          ((Fintype.card ι - 1) * m)) =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) • ⟨_, hP σ j k⟩ :=
    Subtype.ext (by simp)
  rw [hsum, smoothPrincipalSymbol_sum, Matrix.adjugate_apply, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  -- Each Leibniz term has the product of the principal symbols of its factors as principal symbol.
  rw [smoothPrincipalSymbol_smul, smoothPrincipalSymbol_congr hx (sum_cofactorOrder m σ k).symm
      (D' := ⟨_, SetLike.list_prod_map_mem_graded L _ _ fun l _ ↦ cofactorFactor_mem hD σ j k l⟩)
      rfl ξ, smoothPrincipalSymbol_list_prod hx L (cofactorFactor_mem hD σ j k),
    Finset.prod_map_toList]
  refine congrArg _ (Finset.prod_congr rfl fun l _ ↦ ?_)
  by_cases hl : σ l = k
  · -- In the replaced row the factor is `1` or `0`, of order `0`.
    have h0 : cofactorFactor D σ j k l ∈
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 0 := by
      simpa [cofactorOrder, hl] using cofactorFactor_mem hD σ j k l
    refine (smoothPrincipalSymbol_congr hx (by simp [cofactorOrder, hl])
      (D := ⟨_, cofactorFactor_mem hD σ j k l⟩) (D' := ⟨_, h0⟩) rfl ξ).trans ?_
    rw [smoothPrincipalSymbol_eq_apply_one]
    simp only [Matrix.updateRow_apply, hl, ↓reduceIte, cofactorFactor]
    by_cases hlj : l = j
    · subst hlj
      simp
    · simp [hlj]
  · rw [Matrix.updateRow_ne hl]
    exact smoothPrincipalSymbol_congr hx (by simp [cofactorOrder, hl])
      (by simp [cofactorFactor, hl]) ξ

/-- **Composition with the cofactors.** If the principal symbols of the operators `C j k` of order
at most `m'` are the entries of the adjugate of the matrix `A` of the principal symbols of the
`D i j` at a covector `ξ`, then the principal symbol of `∑ j, D i j ∘ C j k` at `ξ` is `det A` for
`i = k` and `0` otherwise. -/
theorem smoothPrincipalSymbol_sum_comp_of_eq_adjugate
    (hD : ∀ i j, D i j ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m)
    {m' : ℕ} {C : ι → ι → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hC : ∀ j k, C j k ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m')
    {x : M} (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ}
    (hσ : ∀ j k, smoothPrincipalSymbol I hx ⟨C j k, hC j k⟩ ξ =
      (Matrix.of fun i j ↦ smoothPrincipalSymbol I hx ⟨D i j, hD i j⟩ ξ).adjugate j k)
    (i k : ι) :
    smoothPrincipalSymbol I hx ⟨∑ j, D i j ∘ₗ C j k, Submodule.sum_mem _ fun j _ ↦
        comp_mem_differentialOperators (hD i j) (hC j k)⟩ ξ =
      if i = k then (Matrix.of fun i j ↦ smoothPrincipalSymbol I hx ⟨D i j, hD i j⟩ ξ).det
      else 0 := by
  set A := Matrix.of fun i j ↦ smoothPrincipalSymbol I hx ⟨D i j, hD i j⟩ ξ
  have hsum : (⟨∑ j, D i j ∘ₗ C j k, Submodule.sum_mem _ fun j _ ↦
        comp_mem_differentialOperators (hD i j) (hC j k)⟩ :
        differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ (m + m')) =
      ∑ j, ⟨D i j ∘ₗ C j k, comp_mem_differentialOperators (hD i j) (hC j k)⟩ :=
    Subtype.ext (by simp)
  rw [hsum, smoothPrincipalSymbol_sum]
  simp_rw [smoothPrincipalSymbol_comp hx ⟨D i _, hD i _⟩ ⟨C _ k, hC _ k⟩, hσ]
  have h := congrFun (congrFun (Matrix.mul_adjugate A) i) k
  rw [Matrix.mul_apply] at h
  rw [show (∑ j, smoothPrincipalSymbol I hx ⟨D i j, hD i j⟩ ξ * A.adjugate j k) =
    ∑ j, A i j * A.adjugate j k from rfl, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

end TauCeti
