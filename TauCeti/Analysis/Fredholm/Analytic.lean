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
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Analytic.BilinearTaylor
import TauCeti.Analysis.Analytic.Determinant
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Meromorphic.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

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
through its determinant `d w` and adjugate `J w`, both analytic in `w`
(`TauCeti.Analysis.Analytic.Determinant`). On the connected open set `U`, the vanishing and
non-vanishing loci of `d` are disjoint open sets covering `U`. When `1 - K` is somewhere
invertible, dividing by the power-series factor `(w - z) ^ n` of `d` and expanding the remaining
analytic composition via iterated divided differences
(`TauCeti.Analysis.Analytic.BilinearTaylor`) yields finite-rank Laurent principal parts.

## Main results

* `TauCeti.analytic_fredholm_dichotomy`: the analytic Fredholm alternative on a preconnected open
  set over any complete `IsRCLikeNormedField`, using `Ring.inverse (1 - K ·)`.
* `TauCeti.analytic_fredholm`: the invertible-point analytic Fredholm continuation theorem over
  `ℂ`.

## References

* [DZ22] S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Appendix C,
  §C.3, Definitions C.6--C.7 and Theorem C.8, pp. 521--523.
-/

public section

open Filter Set Topology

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

private theorem inv_of_comp_eq_smul_one
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {S J : W →L[𝕜] W} {d : 𝕜}
    (hSJ : S.comp J = d • 1) (hJS : J.comp S = d • 1) (hd : d ≠ 0) :
    S.comp (d⁻¹ • J) = 1 ∧ (d⁻¹ • J).comp S = 1 :=
  ⟨by rw [ContinuousLinearMap.comp_smul, hSJ, smul_smul, inv_mul_cancel₀ hd, one_smul],
   by rw [ContinuousLinearMap.smul_comp, hJS, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩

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
  have h1 : IsUnit (1 - K) ↔ IsUnit (1 - ι.comp (P.comp A)) := by
    rw [hK_from_B, ← ContinuousLinearMap.mul_def]
    exact IsUnit.mul_right_iff hT_unit
  have h2 : IsUnit (1 - ι.comp (P.comp A)) ↔ IsUnit S :=
    ContinuousLinearMap.isUnit_one_sub_comp_comm ι (P.comp A)
  have h3 : IsUnit S ↔ LinearMap.det (S : W →ₗ[𝕜] W) ≠ 0 := by
    constructor
    · intro hS hd0
      obtain ⟨u, hu⟩ := hS
      have hmul :
          LinearMap.det (S : W →ₗ[𝕜] W) * LinearMap.det ((↑u⁻¹ : W →L[𝕜] W) : W →ₗ[𝕜] W) = 1 := by
        rw [← map_mul, ← ContinuousLinearMap.toLinearMap_mul, ← hu, Units.mul_inv,
          ContinuousLinearMap.toLinearMap_one, map_one]
      rw [hd0, zero_mul] at hmul
      exact zero_ne_one hmul
    · intro hd
      obtain ⟨hSQ, hQS⟩ := inv_of_comp_eq_smul_one hSJ hJS hd
      exact ⟨⟨S, (LinearMap.det (S : W →ₗ[𝕜] W))⁻¹ • J, hSQ, hQS⟩, rfl⟩
  exact h1.trans (h2.trans h3)

private theorem ring_inverse_sub_eq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (K T A : V →L[𝕜] V) (ι : W →L[𝕜] V) (P : V →L[𝕜] W) (J : W →L[𝕜] W) (d : 𝕜)
    (hTA : T.comp A = 1) (hAT : A.comp T = 1)
    (hK_from_B : 1 - K = (1 - ι.comp (P.comp A)).comp T)
    (hSJ : (1 - (P.comp A).comp ι).comp J = d • 1)
    (hJS : J.comp (1 - (P.comp A).comp ι) = d • 1) (hd : d ≠ 0) :
    Ring.inverse (1 - K) = A + d⁻¹ • ((A.comp ι).comp (J.comp (P.comp A))) := by
  obtain ⟨hSQ, hQS⟩ := inv_of_comp_eq_smul_one hSJ hJS hd
  let uS : (W →L[𝕜] W)ˣ := ⟨1 - (P.comp A).comp ι, d⁻¹ • J, hSQ, hQS⟩
  have hS_unit : IsUnit (1 - (P.comp A).comp ι) := ⟨uS, rfl⟩
  have hS_inv : Ring.inverse (1 - (P.comp A).comp ι) = d⁻¹ • J := by
    simpa [uS] using Ring.inverse_unit uS
  have hB_unit : IsUnit (1 - ι.comp (P.comp A)) :=
    (ContinuousLinearMap.isUnit_one_sub_comp_comm ι (P.comp A)).mpr hS_unit
  let M : V →L[𝕜] V := Ring.inverse (1 - ι.comp (P.comp A))
  have hBM : (1 - ι.comp (P.comp A)).comp M = 1 := Ring.mul_inverse_cancel _ hB_unit
  have hMB : M.comp (1 - ι.comp (P.comp A)) = 1 := Ring.inverse_mul_cancel _ hB_unit
  let uK : (V →L[𝕜] V)ˣ :=
    ⟨1 - K, A.comp M,
      by rw [hK_from_B, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc T, hTA, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ← ContinuousLinearMap.one_def, hBM],
      by rw [hK_from_B, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc M, hMB, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ← ContinuousLinearMap.one_def, hAT]⟩
  have hR_eq : Ring.inverse (1 - K) = A.comp M := by
    simpa [uK] using Ring.inverse_unit uK
  have hM_eq : M = 1 + ι.comp ((d⁻¹ • J).comp (P.comp A)) := by
    simpa [M, hS_inv] using ContinuousLinearMap.ringInverse_one_sub_comp ι (P.comp A) hS_unit
  rw [hR_eq, hM_eq]
  simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.one_def]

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
  obtain ⟨_, hK_from_B⟩ :=
    sub_comp_inv_eq (K w) (T w) (A w) ι P (by simp [T, hιP]) hTA hAT
  exact ⟨isUnit_sub_iff_det_ne_zero (K w) (T w) (A w) ι P (J w) hwT hK_from_B
      (hSJ_JS w).1 (hSJ_JS w).2,
    fun hdw ↦ ring_inverse_sub_eq (K w) (T w) (A w) ι P (J w) (d w) hTA hAT hK_from_B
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
  have hj_lt : j.val < n := j.isLt
  have h2 : (j.rev : ℕ) = n - 1 - j.val := by rw [Fin.val_rev]; omega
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
