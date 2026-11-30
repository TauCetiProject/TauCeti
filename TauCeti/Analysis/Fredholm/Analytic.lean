/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Meromorphic.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The analytic Fredholm theorem

Given a compact-operator family `K : 𝕜 → V →L[𝕜] V` analytic on an open connected domain `U` in a
complete `IsRCLikeNormedField` `𝕜` (such as `ℂ` or `ℝ`), either `1 - K z` fails to be invertible at
every point of `U`, or its pointwise inverse `z ↦ Ring.inverse (1 - K z)` is meromorphic on `U`,
analytic on the invertible locus `{z ∈ U | IsUnit (1 - K z)}`, invertible on a punctured
neighborhood of every point of `U`, and admits at every point of `U` a Laurent expansion whose
principal part has finite-rank coefficients.

Locally around any point `z₀ ∈ U`, `1 - K z₀` is Fredholm of index `0` by Riesz--Schauder theory,
so adding a fixed finite-rank operator `ι ∘ P` makes it invertible. Near `z₀`, `(1 - K w + ι ∘ P)`
stays invertible with analytic inverse `A w`, reducing invertibility of `1 - K w` via the
rectangular Jacobson identity to invertibility of the finite-dimensional operator
`S w = 1 - P ∘ A w ∘ ι` on `W = range (ι ∘ P)`. Cramer's rule expresses the inverse of `S w`
through its determinant `d w` and adjugate `J w`, both analytic in `w`. On the connected open set
`U`, the vanishing and non-vanishing loci of `d` are disjoint open sets covering `U`. When `1 - K`
is somewhere invertible, dividing by the power-series factor `(w - z) ^ n` of `d` and expanding the
remaining analytic composition via iterated divided differences yields finite-rank Laurent
principal parts.

## Main results

* `AnalyticAt.det_clm`: the determinant of an analytic family of endomorphisms on a
  finite-dimensional normed space is analytic.
* `AnalyticAt.exists_adjugate_clm`: an analytic family of endomorphisms on a finite-dimensional
  normed space admits an analytic adjugate endomorphism family.
* `AnalyticAt.exists_analyticAt_bilinear_add_pow_smul`: finite-order Taylor expansion for a
  continuous bilinear pairing of two analytic functions.
* `TauCeti.analytic_fredholm_dichotomy`: the analytic Fredholm alternative on a preconnected open
  set over any complete `IsRCLikeNormedField`, using `Ring.inverse (1 - K ·)`.
* `TauCeti.analytic_fredholm`: the invertible-point analytic Fredholm continuation theorem over
  `ℂ`.
-/

public section

open Filter Set Topology

section Helpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section FiniteDimDetAdjugate

variable [CompleteSpace 𝕜]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

private theorem toMatrix_entry_analyticAt {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀)
    (b : Module.Basis (Fin (Module.finrank 𝕜 W)) 𝕜 W) (i j : Fin (Module.finrank 𝕜 W)) :
    AnalyticAt 𝕜 (fun z ↦ (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)) i j) z₀ := by
  let L : (W →L[𝕜] W) →L[𝕜] 𝕜 :=
    (b.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.apply 𝕜 W (b j))
  have hL : ∀ z, L (S z) = (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)) i j := fun z ↦ by
    simp [L, LinearMap.toMatrix_apply]
  simpa only [Function.comp_def, hL] using (L.analyticAt _).comp hS

/-- The determinant of an analytic family of continuous endomorphisms on a finite-dimensional
normed space over a complete nontrivially normed field is analytic. -/
theorem AnalyticAt.det_clm {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀) :
    AnalyticAt 𝕜 (fun z ↦ LinearMap.det (S z : W →ₗ[𝕜] W)) z₀ := by
  let b := Module.finBasis 𝕜 W
  have hdet_eq : ∀ z, LinearMap.det (S z : W →ₗ[𝕜] W) =
      ∑ σ : Equiv.Perm (Fin (Module.finrank 𝕜 W)),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)) (σ i) i :=
    fun z ↦ by rw [← LinearMap.det_toMatrix b (S z : W →ₗ[𝕜] W), Matrix.det_apply']
  simp_rw [hdet_eq]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ toMatrix_entry_analyticAt hS b (σ i) i)

private theorem adjugate_entry_analyticAt {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀)
    (b : Module.Basis (Fin (Module.finrank 𝕜 W)) 𝕜 W) (i j : Fin (Module.finrank 𝕜 W)) :
    AnalyticAt 𝕜 (fun z ↦ (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)).adjugate i j) z₀ := by
  let M : 𝕜 → Matrix (Fin (Module.finrank 𝕜 W)) (Fin (Module.finrank 𝕜 W)) 𝕜 :=
    fun z ↦ LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)
  have hEq : (fun z ↦ (M z).adjugate i j) = fun z ↦
      ∑ σ : Equiv.Perm (Fin (Module.finrank 𝕜 W)), ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
        ∏ k, if σ k = j then Pi.single i (1 : 𝕜) k else M z (σ k) k := by
    ext z
    simp only [Matrix.adjugate_apply, Matrix.det_apply', Matrix.updateRow_apply]
  rw [hEq]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun k _ ↦ ?_)
  by_cases hk : σ k = j
  · simp [hk, analyticAt_const]
  · simp only [hk, ↓reduceIte]
    exact toMatrix_entry_analyticAt hS b (σ k) k

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 W] in
private theorem eq_det_smul_one_of_toMatrix_adjugate
    (b : Module.Basis (Fin (Module.finrank 𝕜 W)) 𝕜 W) (S J : W →L[𝕜] W)
    (hJ : (J : W →ₗ[𝕜] W) = Matrix.toLin b b (LinearMap.toMatrix b b (S : W →ₗ[𝕜] W)).adjugate) :
    S.comp J = LinearMap.det (S : W →ₗ[𝕜] W) • 1 ∧
      J.comp S = LinearMap.det (S : W →ₗ[𝕜] W) • 1 := by
  constructor <;>
    · apply ContinuousLinearMap.coe_injective
      apply (LinearMap.toMatrix b b).injective
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b b b, hJ,
        LinearMap.toMatrix_toLin, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, map_smul,
        LinearMap.toMatrix_id, ← LinearMap.det_toMatrix b (S : W →ₗ[𝕜] W)]
      first | exact Matrix.mul_adjugate _ | exact Matrix.adjugate_mul _

/-- An analytic family of continuous endomorphisms on a finite-dimensional normed space over a
complete nontrivially normed field admits an analytic family of adjugate continuous endomorphisms
satisfying the Cramer identities on both sides. -/
theorem AnalyticAt.exists_adjugate_clm {S : 𝕜 → W →L[𝕜] W} {z₀ : 𝕜} (hS : AnalyticAt 𝕜 S z₀) :
    ∃ J : 𝕜 → W →L[𝕜] W, AnalyticAt 𝕜 J z₀ ∧
      ∀ z, (S z).comp (J z) = LinearMap.det (S z : W →ₗ[𝕜] W) • 1 ∧
        (J z).comp (S z) = LinearMap.det (S z : W →ₗ[𝕜] W) • 1 := by
  let b := Module.finBasis 𝕜 W
  let adjEntry : Fin (Module.finrank 𝕜 W) → Fin (Module.finrank 𝕜 W) → 𝕜 → 𝕜 :=
    fun i j z ↦ (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)).adjugate i j
  let Eij : Fin (Module.finrank 𝕜 W) → Fin (Module.finrank 𝕜 W) → W →L[𝕜] W :=
    fun i j ↦ (b.coord j).toContinuousLinearMap.smulRight (b i)
  let J : 𝕜 → W →L[𝕜] W := fun z ↦ ∑ i, ∑ j, adjEntry i j z • Eij i j
  have hJ_an : AnalyticAt 𝕜 J z₀ :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      (adjugate_entry_analyticAt hS b i j).smul analyticAt_const
  have hJ_eq : ∀ z, (J z : W →ₗ[𝕜] W) =
      Matrix.toLin b b (LinearMap.toMatrix b b (S z : W →ₗ[𝕜] W)).adjugate := by
    intro z
    apply b.ext
    intro k
    simp only [J, ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Eij,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Matrix.toLin_self]
    rw [Finset.sum_comm]
    simp [adjEntry, Finsupp.single_apply]
  exact ⟨J, hJ_an, fun z ↦ eq_det_smul_one_of_toMatrix_adjugate b (S z) (J z) (hJ_eq z)⟩

end FiniteDimDetAdjugate

section BilinearTaylor

private theorem bilinear_partial_sum_mul
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    (Φ : E₁ →L[𝕜] E₂ →L[𝕜] E₃) (c₁ : ℕ → E₁) (c₂ : ℕ → E₂) (z w : 𝕜) (n : ℕ) :
    Φ (∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i) (∑ j ∈ Finset.range n, (w - z) ^ j • c₂ j) =
      ∑ k ∈ Finset.range n, (w - z) ^ k •
        (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k),
          Φ (c₁ p.1) (c₂ p.2)) +
      (w - z) ^ n •
        ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2),
          (w - z) ^ (p.1 + p.2 - n) • Φ (c₁ p.1) (c₂ p.2) := by
  let F : ℕ × ℕ → E₃ := fun p ↦ (w - z) ^ (p.1 + p.2) • Φ (c₁ p.1) (c₂ p.2)
  have hS₁ : Φ (∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i) =
      ∑ i ∈ Finset.range n, (w - z) ^ i • Φ (c₁ i) := by
    simp
  have hSS : Φ (∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i)
      (∑ j ∈ Finset.range n, (w - z) ^ j • c₂ j) =
      ∑ p ∈ Finset.range n ×ˢ Finset.range n, F p := by
    rw [hS₁]
    simp only [sum_apply, smul_apply]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add]
    exact (Finset.sum_product (Finset.range n) (Finset.range n) F).symm
  have hpart : ∑ p ∈ Finset.range n ×ˢ Finset.range n, F p =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n), F p +
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2), F p := by
    have := (Finset.sum_filter_add_sum_filter_not
      (Finset.range n ×ˢ Finset.range n) (fun p ↦ p.1 + p.2 < n) F).symm
    simpa only [not_lt] using this
  have hlow :
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n), F p =
        ∑ k ∈ Finset.range n, (w - z) ^ k •
          ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k),
            Φ (c₁ p.1) (c₂ p.2) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n))
      (t := Finset.range n) (g := fun p ↦ p.1 + p.2)
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) F
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.smul_sum, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hk ⊢
      omega
    · obtain ⟨_, hpk⟩ := Finset.mem_filter.mp hp
      simp [F, hpk]
  have hhigh :
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2), F p =
        (w - z) ^ n •
          ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2),
            (w - z) ^ (p.1 + p.2 - n) • Φ (c₁ p.1) (c₂ p.2) := by
    simp only [Finset.smul_sum, F]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨_, hnp⟩ := Finset.mem_filter.mp hp
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hnp]
  rw [hSS, hpart, hlow, hhigh]

/-- Finite-order Taylor expansion for a continuous bilinear pairing of two analytic functions
around `z`: the terms of degree `< n` are finite sums of constant bilinear values, and the remainder
carries a factor `(w - z) ^ n` times an analytic function at `z`. -/
theorem AnalyticAt.exists_analyticAt_bilinear_add_pow_smul
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    (Φ : E₁ →L[𝕜] E₂ →L[𝕜] E₃) {f₁ : 𝕜 → E₁} {f₂ : 𝕜 → E₂} {z : 𝕜}
    (hf₁ : AnalyticAt 𝕜 f₁ z) (hf₂ : AnalyticAt 𝕜 f₂ z) (n : ℕ) :
    ∃ (C : ℕ → E₃) (g : 𝕜 → E₃),
      (∀ k, C k = ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k),
        Φ ((Function.swap dslope z)^[p.1] f₁ z) ((Function.swap dslope z)^[p.2] f₂ z)) ∧
      AnalyticAt 𝕜 g z ∧
      ∀ w, Φ (f₁ w) (f₂ w) = ∑ k ∈ Finset.range n, (w - z) ^ k • C k + (w - z) ^ n • g w := by
  let c₁ : ℕ → E₁ := fun i ↦ (Function.swap dslope z)^[i] f₁ z
  let c₂ : ℕ → E₂ := fun j ↦ (Function.swap dslope z)^[j] f₂ z
  let q₁ : 𝕜 → E₁ := (Function.swap dslope z)^[n] f₁
  let q₂ : 𝕜 → E₂ := (Function.swap dslope z)^[n] f₂
  let S₁ : 𝕜 → E₁ := fun w ↦ ∑ i ∈ Finset.range n, (w - z) ^ i • c₁ i
  let S₂ : 𝕜 → E₂ := fun w ↦ ∑ j ∈ Finset.range n, (w - z) ^ j • c₂ j
  let C : ℕ → E₃ := fun k ↦
    ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 = k), Φ (c₁ p.1) (c₂ p.2)
  let r : 𝕜 → E₃ := fun w ↦
    ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ n ≤ p.1 + p.2),
      (w - z) ^ (p.1 + p.2 - n) • Φ (c₁ p.1) (c₂ p.2)
  let g : 𝕜 → E₃ := fun w ↦ r w + Φ (S₁ w) (q₂ w) + Φ (q₁ w) (f₂ w)
  have hS₁ : AnalyticAt 𝕜 S₁ z :=
    Finset.analyticAt_fun_sum _ fun i _ ↦
      ((analyticAt_id.sub analyticAt_const).pow i).smul analyticAt_const
  have hr : AnalyticAt 𝕜 r z :=
    Finset.analyticAt_fun_sum _ fun p _ ↦
      ((analyticAt_id.sub analyticAt_const).pow (p.1 + p.2 - n)).smul analyticAt_const
  have hg : AnalyticAt 𝕜 g z :=
    (hr.add ((Φ.analyticAt_bilinear _).comp₂ hS₁ (hf₂.iterate_dslope n))).add
      ((Φ.analyticAt_bilinear _).comp₂ (hf₁.iterate_dslope n) hf₂)
  refine ⟨C, g, fun _ ↦ rfl, hg, fun w ↦ ?_⟩
  have h₁ : f₁ w = S₁ w + (w - z) ^ n • q₁ w :=
    (TauCeti.sum_add_pow_sub_smul_iterate_dslope f₁ z w n).symm
  have h₂ : f₂ w = S₂ w + (w - z) ^ n • q₂ w :=
    (TauCeti.sum_add_pow_sub_smul_iterate_dslope f₂ z w n).symm
  have hsplit : Φ (f₁ w) (f₂ w) =
      Φ (S₁ w) (S₂ w) + (w - z) ^ n • (Φ (S₁ w) (q₂ w) + Φ (q₁ w) (f₂ w)) := by
    calc Φ (f₁ w) (f₂ w)
        = Φ (S₁ w + (w - z) ^ n • q₁ w) (f₂ w) := by rw [← h₁]
      _ = Φ (S₁ w) (f₂ w) + (w - z) ^ n • Φ (q₁ w) (f₂ w) := by
          rw [map_add, map_smul, add_apply, smul_apply]
      _ = Φ (S₁ w) (S₂ w + (w - z) ^ n • q₂ w) + (w - z) ^ n • Φ (q₁ w) (f₂ w) := by rw [← h₂]
      _ = Φ (S₁ w) (S₂ w) + (w - z) ^ n • (Φ (S₁ w) (q₂ w) + Φ (q₁ w) (f₂ w)) := by
          rw [map_add, map_smul, smul_add, add_assoc]
  rw [hsplit, bilinear_partial_sum_mul Φ c₁ c₂ z w n]
  dsimp only [g, C, r]
  simp only [smul_add]
  abel

end BilinearTaylor

end Helpers

namespace TauCeti

section Dichotomy

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

private theorem sub_comp_inv_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (K T A : V →L[𝕜] V) (ι : W →L[𝕜] V) (P : V →L[𝕜] W)
    (hT : T = 1 - K + ι.comp P) (hTA : T.comp A = 1) (hAT : A.comp T = 1) :
    (1 - K).comp A = 1 - ι.comp (P.comp A) ∧ 1 - K = (1 - ι.comp (P.comp A)).comp T := by
  have hKA : (1 - K).comp A = 1 - ι.comp (P.comp A) := by
    have hsplit : (1 - K).comp A = T.comp A - (ι.comp P).comp A := by
      rw [← ContinuousLinearMap.sub_comp, hT, add_sub_cancel_right]
    rw [hsplit, hTA, ContinuousLinearMap.comp_assoc]
  refine ⟨hKA, ?_⟩
  calc 1 - K
      = (1 - K).comp 1 := by rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    _ = (1 - K).comp (A.comp T) := by rw [hAT]
    _ = ((1 - K).comp A).comp T := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = (1 - ι.comp (P.comp A)).comp T := by rw [hKA]

private theorem isUnit_sub_iff_det_ne_zero
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (K T A : V →L[𝕜] V) (ι : W →L[𝕜] V) (P : V →L[𝕜] W) (J : W →L[𝕜] W)
    (hT_unit : IsUnit T) (hK_from_B : 1 - K = (1 - ι.comp (P.comp A)).comp T)
    (hSJ : (1 - (P.comp A).comp ι).comp J =
      LinearMap.det ((1 - (P.comp A).comp ι : W →L[𝕜] W) : W →ₗ[𝕜] W) • 1)
    (hJS : J.comp (1 - (P.comp A).comp ι) =
      LinearMap.det ((1 - (P.comp A).comp ι : W →L[𝕜] W) : W →ₗ[𝕜] W) • 1) :
    IsUnit (1 - K) ↔ LinearMap.det ((1 - (P.comp A).comp ι : W →L[𝕜] W) : W →ₗ[𝕜] W) ≠ 0 := by
  let S : W →L[𝕜] W := 1 - (P.comp A).comp ι
  let d : 𝕜 := LinearMap.det (S : W →ₗ[𝕜] W)
  have h1 : IsUnit (1 - K) ↔ IsUnit (1 - ι.comp (P.comp A)) := by
    rw [hK_from_B, ← ContinuousLinearMap.mul_def]
    exact IsUnit.mul_right_iff hT_unit
  have h2 : IsUnit (1 - ι.comp (P.comp A)) ↔ IsUnit S :=
    ContinuousLinearMap.isUnit_one_sub_comp_comm ι (P.comp A)
  have h3 : IsUnit S ↔ d ≠ 0 := by
    constructor
    · intro hS hd0
      obtain ⟨u, hu⟩ := hS
      have hmul :
          LinearMap.det (S : W →ₗ[𝕜] W) * LinearMap.det ((↑u⁻¹ : W →L[𝕜] W) : W →ₗ[𝕜] W) = 1 := by
        rw [← map_mul, ← ContinuousLinearMap.toLinearMap_mul, ← hu, Units.mul_inv,
          ContinuousLinearMap.toLinearMap_one, map_one]
      rw [show LinearMap.det (S : W →ₗ[𝕜] W) = d from rfl, hd0, zero_mul] at hmul
      exact zero_ne_one hmul
    · intro hd
      let Q : W →L[𝕜] W := d⁻¹ • J
      have hSQ : S.comp Q = 1 := by
        rw [ContinuousLinearMap.comp_smul, hSJ, smul_smul, inv_mul_cancel₀ hd, one_smul]
      have hQS : Q.comp S = 1 := by
        rw [ContinuousLinearMap.smul_comp, hJS, smul_smul, inv_mul_cancel₀ hd, one_smul]
      exact ⟨⟨S, Q, hSQ, hQS⟩, rfl⟩
  exact h1.trans (h2.trans h3)

private theorem ring_inverse_sub_eq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (K T A : V →L[𝕜] V) (ι : W →L[𝕜] V) (P : V →L[𝕜] W) (J : W →L[𝕜] W) (d : 𝕜)
    (hAT : A.comp T = 1) (hKA : (1 - K).comp A = 1 - ι.comp (P.comp A))
    (hK_from_B : 1 - K = (1 - ι.comp (P.comp A)).comp T)
    (hSJ : (1 - (P.comp A).comp ι).comp J = d • 1)
    (hJS : J.comp (1 - (P.comp A).comp ι) = d • 1) (hd : d ≠ 0) :
    Ring.inverse (1 - K) = A + d⁻¹ • ((A.comp ι).comp (J.comp (P.comp A))) := by
  let B : V →L[𝕜] W := P.comp A
  let S : W →L[𝕜] W := 1 - B.comp ι
  let Q : W →L[𝕜] W := d⁻¹ • J
  have hSQ : S.comp Q = 1 := by
    rw [ContinuousLinearMap.comp_smul, hSJ, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hQS : Q.comp S = 1 := by
    rw [ContinuousLinearMap.smul_comp, hJS, smul_smul, inv_mul_cancel₀ hd, one_smul]
  let M : V →L[𝕜] V := 1 + ι.comp (Q.comp B)
  have hBM : (1 - ι.comp B).comp M = 1 := by
    ext x
    have hqx := sub_eq_zero.mpr (congrArg ι (DFunLike.congr_fun hSQ (B x)))
    simp only [M, S, ContinuousLinearMap.comp_apply, sub_apply, add_apply, one_apply_eq_self,
      map_add, map_sub] at hqx ⊢
    exact sub_eq_zero.mp (.trans (by abel) hqx)
  have hMB : M.comp (1 - ι.comp B) = 1 := by
    ext x
    have hqx := sub_eq_zero.mpr (congrArg ι (DFunLike.congr_fun hQS (B x)))
    simp only [M, S, ContinuousLinearMap.comp_apply, sub_apply, add_apply, one_apply_eq_self,
      map_sub] at hqx ⊢
    exact sub_eq_zero.mp (.trans (by abel) hqx)
  let Rw : V →L[𝕜] V := A.comp M
  have hKM : (1 - K).comp Rw = 1 := by
    calc (1 - K).comp Rw
        = ((1 - K).comp A).comp M := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (1 - ι.comp B).comp M := by rw [hKA]
      _ = 1 := hBM
  have hMK : Rw.comp (1 - K) = 1 := by
    calc Rw.comp (1 - K)
        = A.comp (M.comp ((1 - ι.comp B).comp T)) := by
          rw [hK_from_B, ContinuousLinearMap.comp_assoc]
      _ = A.comp ((M.comp (1 - ι.comp B)).comp T) := by rw [ContinuousLinearMap.comp_assoc]
      _ = A.comp T := by rw [hMB, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = 1 := hAT
  have hR_eq : Ring.inverse (1 - K) = Rw := by
    let u : (V →L[𝕜] V)ˣ := ⟨1 - K, Rw, hKM, hMK⟩
    simpa [u] using Ring.inverse_unit u
  rw [hR_eq]
  change A.comp (1 + ι.comp ((d⁻¹ • J).comp (P.comp A))) =
    A + d⁻¹ • ((A.comp ι).comp (J.comp (P.comp A)))
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_assoc]

variable [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace V]

/-- Local finite-dimensional reduction for `1 - K w` around a point `z` where `K` is analytic and
compact: near `z`, invertibility of `1 - K w` is equivalent to nonvanishing of an analytic scalar
function `d`, and wherever `d w ≠ 0`, `Ring.inverse (1 - K w)` equals an analytic operator plus
`(d w)⁻¹` times a composition factoring through a fixed finite-dimensional subspace `W`. -/
private theorem local_fredholm_model {K : 𝕜 → V →L[𝕜] V} {z : 𝕜}
    (hKz : AnalyticAt 𝕜 K z) (hcomp : IsCompactOperator (K z)) :
    ∃ (W : Submodule 𝕜 V), FiniteDimensional 𝕜 W ∧
      ∃ (A : 𝕜 → V →L[𝕜] V) (f₁ : 𝕜 → W →L[𝕜] V) (f₂ : 𝕜 → V →L[𝕜] W) (d : 𝕜 → 𝕜),
        AnalyticAt 𝕜 A z ∧ AnalyticAt 𝕜 f₁ z ∧ AnalyticAt 𝕜 f₂ z ∧ AnalyticAt 𝕜 d z ∧
        ∀ᶠ w in 𝓝 z, (IsUnit (1 - K w) ↔ d w ≠ 0) ∧
          (d w ≠ 0 → Ring.inverse (1 - K w) = A w + (d w)⁻¹ • ((f₁ w).comp (f₂ w))) := by
  obtain ⟨T₀, hT₀_inv, hF_rank⟩ :=
    (isFredholm_one_sub hcomp).exists_isInvertible_sub_hasFiniteRange_of_index_eq_zero
      (ContinuousLinearMap.index_one_sub_eq_zero hcomp)
  let F : V →L[𝕜] V := T₀ - (1 - K z)
  let W : Submodule 𝕜 V := LinearMap.range (F : V →ₗ[𝕜] V)
  have hW_fin : FiniteDimensional 𝕜 W := Module.Finite.of_fg hF_rank.fg_range
  let ι : W →L[𝕜] V := W.subtypeL
  let P : V →L[𝕜] W := F.codRestrict W (fun v ↦ LinearMap.mem_range_self _ v)
  have hιP : ι.comp P = F := ContinuousLinearMap.ext fun _ ↦ rfl
  let T : 𝕜 → V →L[𝕜] V := fun w ↦ 1 - K w + F
  have hTz_unit : IsUnit (T z) := by
    simpa [T, F] using ContinuousLinearMap.isInvertible_iff_isUnit.mp hT₀_inv
  have hT_an : AnalyticAt 𝕜 T z := (analyticAt_const.sub hKz).add analyticAt_const
  let A : 𝕜 → V →L[𝕜] V := fun w ↦ Ring.inverse (T w)
  have hA_an : AnalyticAt 𝕜 A z :=
    (analyticAt_inverse hTz_unit.unit).comp_of_eq hT_an (IsUnit.unit_spec hTz_unit)
  have hT_unit : ∀ᶠ w in 𝓝 z, IsUnit (T w) :=
    hT_an.continuousAt.eventually_mem (Units.isOpen.mem_nhds hTz_unit)
  let B : 𝕜 → V →L[𝕜] W := fun w ↦ P.comp (A w)
  have hB_an : AnalyticAt 𝕜 B z := ((ContinuousLinearMap.compL 𝕜 V V W P).analyticAt _).comp hA_an
  let S : 𝕜 → W →L[𝕜] W := fun w ↦ 1 - (B w).comp ι
  have hS_an : AnalyticAt 𝕜 S z :=
    analyticAt_const.sub (((ContinuousLinearMap.compL 𝕜 W V W).flip ι).analyticAt _ |>.comp hB_an)
  let d : 𝕜 → 𝕜 := fun w ↦ LinearMap.det (S w : W →ₗ[𝕜] W)
  obtain ⟨J, hJ_an, hSJ_JS⟩ := AnalyticAt.exists_adjugate_clm hS_an
  let f₁ : 𝕜 → W →L[𝕜] V := fun w ↦ (A w).comp ι
  let f₂ : 𝕜 → V →L[𝕜] W := fun w ↦ (J w).comp (B w)
  have hf₁_an : AnalyticAt 𝕜 f₁ z :=
    ((ContinuousLinearMap.compL 𝕜 W V V).flip ι).analyticAt _ |>.comp hA_an
  have hf₂_an : AnalyticAt 𝕜 f₂ z :=
    (ContinuousLinearMap.compL 𝕜 V W W).analyticAt_bilinear _ |>.comp₂ hJ_an hB_an
  refine ⟨W, hW_fin, A, f₁, f₂, d, hA_an, hf₁_an, hf₂_an, AnalyticAt.det_clm hS_an, ?_⟩
  filter_upwards [hT_unit] with w hwT
  have hTA : (T w).comp (A w) = 1 := Ring.mul_inverse_cancel (T w) hwT
  have hAT : (A w).comp (T w) = 1 := Ring.inverse_mul_cancel (T w) hwT
  obtain ⟨hKA, hK_from_B⟩ :=
    sub_comp_inv_eq (K w) (T w) (A w) ι P (by simp [T, hιP]) hTA hAT
  exact ⟨isUnit_sub_iff_det_ne_zero (K w) (T w) (A w) ι P (J w) hwT hK_from_B
      (hSJ_JS w).1 (hSJ_JS w).2,
    fun hdw ↦ ring_inverse_sub_eq (K w) (T w) (A w) ι P (J w) (d w) hAT hKA hK_from_B
      (hSJ_JS w).1 (hSJ_JS w).2 hdw⟩

private theorem analytic_fredholm_open_splitting
    (U : Set 𝕜) (hU : IsOpen U) (hconn : IsPreconnected U)
    (K : 𝕜 → V →L[𝕜] V) (hK : AnalyticOnNhd 𝕜 K U)
    (hcompact : ∀ z ∈ U, IsCompactOperator (K z)) :
    (∀ z ∈ U, ¬ IsUnit (1 - K z)) ∨ (∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w)) := by
  let A_set : Set 𝕜 := {z ∈ U | ∀ᶠ w in 𝓝 z, ¬ IsUnit (1 - K w)}
  let B_set : Set 𝕜 := {z ∈ U | ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w)}
  have hA_open : IsOpen A_set := by
    have hEq : A_set = U ∩ interior {w | ¬ IsUnit (1 - K w)} := by
      ext z
      simp [A_set, mem_interior_iff_mem_nhds, eventually_iff]
    exact hEq ▸ hU.inter isOpen_interior
  have hB_open : IsOpen B_set := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzB⟩
    obtain ⟨V₀, hV₀_mem, hV₀_sub⟩ :=
      (eventually_nhdsWithin_iff.mp hzB).and (hU.mem_nhds hzU) |>.exists_mem
    obtain ⟨W₀, hW₀_sub, hW₀_open, hzW₀⟩ := mem_nhds_iff.mp hV₀_mem
    refine mem_nhds_iff.mpr ⟨W₀, fun y hyW₀ ↦ ⟨(hV₀_sub y (hW₀_sub hyW₀)).2, ?_⟩, hW₀_open, hzW₀⟩
    rcases eq_or_ne y z with rfl | hyz
    · exact hzB
    · have hmem : W₀ \ {z} ∈ 𝓝 y := (hW₀_open.sdiff isClosed_singleton).mem_nhds ⟨hyW₀, hyz⟩
      exact eventually_nhdsWithin_of_eventually_nhds (mem_of_superset hmem fun w hw ↦
        (hV₀_sub w (hW₀_sub hw.1)).1 hw.2)
  have hAB_disj : Disjoint A_set B_set := by
    rw [Set.disjoint_iff]
    rintro z ⟨hzA, hzB⟩
    obtain ⟨w, hw1, hw2⟩ := ((hzA.2.filter_mono nhdsWithin_le_nhds).and hzB.2).exists
    exact hw1 hw2
  have hU_sub : U ⊆ A_set ∪ B_set := by
    intro z hzU
    obtain ⟨W, _, A, f₁, f₂, d, -, -, -, hd_an, hloc⟩ :=
      local_fredholm_model (hK z hzU) (hcompact z hzU)
    rcases hd_an.eventually_eq_zero_or_eventually_ne_zero with hd0 | hdne
    · left
      refine ⟨hzU, ?_⟩
      filter_upwards [hloc, hd0] with w hw1 hw2
      rw [hw1.1]
      exact not_not.mpr hw2
    · right
      refine ⟨hzU, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hloc, hdne] with w hw1 hw2
      exact hw1.1.mpr hw2
  rcases hconn.subset_or_subset hA_open hB_open hAB_disj hU_sub with hUA | hUB
  · exact Or.inl fun z hzU ↦ (hUA hzU).2.self_of_nhds
  · exact Or.inr fun z hzU ↦ (hUB hzU).2

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace V] in
private theorem pow_inv_sum_range_eq_rev (w z : 𝕜) (hwz : w - z ≠ 0) (n : ℕ)
    (C : ℕ → V →L[𝕜] V) :
    ((w - z) ^ n)⁻¹ • ∑ k ∈ Finset.range n, (w - z) ^ k • C k =
      ∑ j : Fin n, ((w - z) ^ (j.val + 1))⁻¹ • C (n - 1 - j.val) := by
  rw [Finset.smul_sum]
  have hsum_range :
      ∑ k ∈ Finset.range n, ((w - z) ^ n)⁻¹ • (w - z) ^ k • C k =
        ∑ k ∈ Finset.range n, ((w - z) ^ (n - k))⁻¹ • C k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_smul]
    congr 1
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    calc ((w - z) ^ n)⁻¹ * (w - z) ^ k
        = ((w - z) ^ (n - k) * (w - z) ^ k)⁻¹ * (w - z) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
      _ = ((w - z) ^ (n - k))⁻¹ * (((w - z) ^ k)⁻¹ * (w - z) ^ k) := by
          rw [mul_inv_rev, mul_comm ((w - z) ^ k)⁻¹ _, mul_assoc]
      _ = ((w - z) ^ (n - k))⁻¹ := by
          rw [inv_mul_cancel₀ (pow_ne_zero k hwz), mul_one]
  rw [hsum_range, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j.rev : ℕ) = n - (j.val + 1) := rfl
  have hj_lt : j.val < n := j.isLt
  have h2 : (j.rev : ℕ) = n - 1 - j.val := by omega
  have h1 : n - (n - 1 - j.val) = j.val + 1 := by omega
  simp only [Fin.revPerm_apply, h2, h1]

private theorem analytic_fredholm_laurent_at {K : 𝕜 → V →L[𝕜] V} {z : 𝕜}
    (hKz : AnalyticAt 𝕜 K z) (hcomp : IsCompactOperator (K z))
    (hB_loc : ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w)) :
    ∃ n : ℕ, ∃ A : Fin n → V →L[𝕜] V,
      (∀ j, Module.Finite 𝕜 (LinearMap.range (A j).toLinearMap)) ∧
      ∃ g : 𝕜 → V →L[𝕜] V, AnalyticAt 𝕜 g z ∧
        ∀ᶠ w in 𝓝[≠] z,
          Ring.inverse (1 - K w) = g w + ∑ j, (((w - z) ^ (j.val + 1))⁻¹ • A j) := by
  obtain ⟨W, hW_fin, A, f₁, f₂, d, hA_an, hf₁_an, hf₂_an, hd_an, hloc⟩ :=
    local_fredholm_model hKz hcomp
  have hd_ne : ∀ᶠ w in 𝓝[≠] z, d w ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hloc, hB_loc] with w hw hw_unit
    exact hw.1.mp hw_unit
  have hord : analyticOrderAt d z ≠ ⊤ := by
    intro h
    obtain ⟨w, hw1, hw2⟩ := (hd_ne.and (nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp h))).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hord
  obtain ⟨u, hu_an, hu_ne, hdu⟩ := hd_an.analyticOrderAt_eq_natCast.mp hn.symm
  let f₂' : 𝕜 → V →L[𝕜] W := fun w ↦ (u w)⁻¹ • f₂ w
  have hf₂'_an : AnalyticAt 𝕜 f₂' z := (hu_an.inv hu_ne).smul hf₂_an
  obtain ⟨C, g_rem, hC_def, hg_rem_an, hprod⟩ :=
    AnalyticAt.exists_analyticAt_bilinear_add_pow_smul
      (ContinuousLinearMap.compL 𝕜 V W V) hf₁_an hf₂'_an n
  let Acoeff : Fin n → V →L[𝕜] V := fun j ↦ C (n - 1 - j.val)
  have hAcoeff_fin : ∀ j : Fin n, Module.Finite 𝕜 (LinearMap.range (Acoeff j).toLinearMap) := by
    intro j
    have hC_fin : LinearMap.HasFiniteRange (C (n - 1 - j.val) : V →ₗ[𝕜] V) := by
      rw [hC_def]
      simp only [ContinuousLinearMap.toLinearMap_sum]
      refine Finset.sum_induction _ (fun (T : V →ₗ[𝕜] V) ↦ T.HasFiniteRange)
        (fun a b ha hb ↦ ha.add hb) LinearMap.HasFiniteRange.zero fun p _ ↦ ?_
      exact (LinearMap.HasFiniteRange.of_finite_dom).comp_right _
    exact Module.Finite.of_fg hC_fin.fg_range
  refine ⟨n, Acoeff, hAcoeff_fin, fun w ↦ A w + g_rem w, hA_an.add hg_rem_an, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hloc, nhdsWithin_le_nhds hdu, hB_loc,
    self_mem_nhdsWithin] with w hw hdw hw_unit hwz
  have hwz_sub : w - z ≠ 0 := sub_ne_zero.mpr hwz
  have hR_w : Ring.inverse (1 - K w) = A w + ((w - z) ^ n)⁻¹ • ((f₁ w).comp (f₂' w)) := by
    dsimp only [f₂']
    rw [hw.2 (hw.1.mp hw_unit), hdw, smul_eq_mul, mul_inv, mul_smul, ContinuousLinearMap.comp_smul]
  have hprod_w : (f₁ w).comp (f₂' w) =
      ∑ k ∈ Finset.range n, (w - z) ^ k • C k + (w - z) ^ n • g_rem w := by
    simpa only [ContinuousLinearMap.compL_apply] using hprod w
  rw [hR_w, hprod_w, smul_add, inv_smul_smul₀ (pow_ne_zero n hwz_sub),
    pow_inv_sum_range_eq_rev w z hwz_sub n C]
  abel

/-- **Analytic Fredholm dichotomy**: for an analytic family of compact operators `K` on an open
preconnected subset `U` of a complete `IsRCLikeNormedField` `𝕜` (such as `ℂ` or `ℝ`), either
`1 - K z` fails to be invertible at every point of `U`, or its pointwise inverse
`R z = Ring.inverse (1 - K z)` is meromorphic on `U`, analytic on `{z ∈ U | IsUnit (1 - K z)}`,
invertible on a punctured neighborhood of every point of `U`, and admits at every `z ∈ U` a
Laurent expansion whose polar coefficients have finite-dimensional ranges. -/
theorem analytic_fredholm_dichotomy
    (U : Set 𝕜) (hU : IsOpen U) (hconn : IsPreconnected U)
    (K : 𝕜 → V →L[𝕜] V) (hK : AnalyticOnNhd 𝕜 K U)
    (hcompact : ∀ z ∈ U, IsCompactOperator (K z)) :
    (∀ z ∈ U, ¬ IsUnit (1 - K z)) ∨
      (MeromorphicOn (fun z ↦ Ring.inverse (1 - K z)) U ∧
        AnalyticOnNhd 𝕜 (fun z ↦ Ring.inverse (1 - K z)) {z ∈ U | IsUnit (1 - K z)} ∧
        (∀ z ∈ U, IsUnit (1 - K z) →
          Ring.inverse (1 - K z) * (1 - K z) = 1 ∧
            (1 - K z) * Ring.inverse (1 - K z) = 1) ∧
        (∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w)) ∧
        ∀ z ∈ U, ∃ n : ℕ, ∃ A : Fin n → V →L[𝕜] V,
          (∀ j, Module.Finite 𝕜 (LinearMap.range (A j).toLinearMap)) ∧
          ∃ g : 𝕜 → V →L[𝕜] V, AnalyticAt 𝕜 g z ∧
            ∀ᶠ w in 𝓝[≠] z,
              Ring.inverse (1 - K w) = g w + ∑ j, (((w - z) ^ (j.val + 1))⁻¹ • A j)) := by
  rcases analytic_fredholm_open_splitting U hU hconn K hK hcompact with hno | hB_loc
  · exact Or.inl hno
  · right
    let R : 𝕜 → V →L[𝕜] V := fun z ↦ Ring.inverse (1 - K z)
    have hR_an : AnalyticOnNhd 𝕜 R {z ∈ U | IsUnit (1 - K z)} := by
      rintro z ⟨hzU, hzu⟩
      exact (analyticAt_inverse hzu.unit).comp_of_eq
        (analyticAt_const.sub (hK z hzU)) (IsUnit.unit_spec hzu)
    have hR_inv : ∀ z ∈ U, IsUnit (1 - K z) →
        R z * (1 - K z) = 1 ∧ (1 - K z) * R z = 1 :=
      fun _ _ hzu ↦ ⟨Ring.inverse_mul_cancel _ hzu, Ring.mul_inverse_cancel _ hzu⟩
    have hR_mero : MeromorphicOn R U := by
      intro z hzU
      obtain ⟨W, _, A, f₁, f₂, d, hA_an, hf₁_an, hf₂_an, hd_an, hloc⟩ :=
        local_fredholm_model (hK z hzU) (hcompact z hzU)
      have hm_rhs : MeromorphicAt (fun w ↦ A w + (d w)⁻¹ • ((f₁ w).comp (f₂ w))) z :=
        hA_an.meromorphicAt.add
          (hd_an.meromorphicAt.inv.smul (hf₁_an.meromorphicAt.clm_comp hf₂_an.meromorphicAt))
      refine hm_rhs.congr ?_
      filter_upwards [nhdsWithin_le_nhds hloc, hB_loc z hzU] with w hw hw_unit
      exact (hw.2 (hw.1.mp hw_unit)).symm
    exact ⟨hR_mero, hR_an, hR_inv, hB_loc, fun z hzU ↦
      analytic_fredholm_laurent_at (hK z hzU) (hcompact z hzU) (hB_loc z hzU)⟩

end Dichotomy

/-- **Analytic Fredholm theorem**: for a norm-holomorphic compact-operator family
`K : ℂ → V →L[ℂ] V` on a connected open subset `U ⊆ ℂ` such that `1 - K z₀` is invertible at some
`z₀ ∈ U`, there is a meromorphic operator family `R : ℂ → V →L[ℂ] V` on `U` that is analytic on
the invertible locus, inverts `1 - K z` wherever `1 - K z` is a unit, has isolated singularities
on `U`, and admits at every point of `U` a Laurent expansion with finite-rank principal part
coefficients. -/
theorem analytic_fredholm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (U : Set ℂ) (hU : IsOpen U) (hconn : IsConnected U)
    (K : ℂ → V →L[ℂ] V) (hK : AnalyticOnNhd ℂ K U)
    (hcompact : ∀ z ∈ U, IsCompactOperator (K z))
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (hinv : IsUnit (1 - K z₀)) :
    ∃ R : ℂ → V →L[ℂ] V, MeromorphicOn R U ∧
      AnalyticOnNhd ℂ R {z ∈ U | IsUnit (1 - K z)} ∧
      (∀ z ∈ U, IsUnit (1 - K z) →
        R z * (1 - K z) = 1 ∧ (1 - K z) * R z = 1) ∧
      (∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w)) ∧
      ∀ z ∈ U, ∃ n : ℕ, ∃ A : Fin n → V →L[ℂ] V,
        (∀ j, Module.Finite ℂ (LinearMap.range (A j).toLinearMap)) ∧
        ∃ g : ℂ → V →L[ℂ] V, AnalyticAt ℂ g z ∧
          ∀ᶠ w in 𝓝[≠] z,
            R w = g w + ∑ j, (((w - z) ^ (j.val + 1))⁻¹ • A j) := by
  rcases analytic_fredholm_dichotomy U hU hconn.isPreconnected K hK hcompact with hno | hyes
  · exact absurd hinv (hno z₀ hz₀)
  · exact ⟨fun z ↦ Ring.inverse (1 - K z), hyes⟩

end TauCeti
