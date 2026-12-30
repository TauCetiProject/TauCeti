/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.LinearAlgebra.Matrix.Idempotent.RightRange
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.StarProjection.Range

/-!
# Common kernels and spectral gaps of commuting positive semidefinite matrices

A positive semidefinite matrix `A` over `𝕜 = ℝ` or `ℂ` satisfies the quadratic gap condition
`A² ≥ γ A` exactly when its spectrum lies in `{0} ∪ [γ, ∞)`
(`Matrix.PosSemidef.posSemidef_mul_self_sub_smul_iff_spectrum_subset`), equivalently when
`γ (1 - P_A) ≤ A` in the Loewner order
(`Matrix.PosSemidef.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le`), where
`P_A = cfc (Set.indicator {0} (1 : ℝ → ℝ)) A` is the zero-eigenspace projector of `A`.
This quadratic positivity condition is preserved by every `𝕜`-linear `⋆`-algebra homomorphism
between finite matrix algebras (`Matrix.PosSemidef.map_mul_self_sub_smul`).

For a finite family of positive semidefinite matrices `G i` (`i ∈ s`), if each term satisfies
`G i ^ 2 ≥ γ • G i`, then `∑ i ∈ s, G i ≥ γ • ∑ i ∈ s, (1 - P_(G i))`, with no commutativity
needed (`Matrix.smul_sum_one_sub_cfc_indicator_zero_le_sum`). When the terms pairwise commute,
the zero-eigenspace projector of the sum is the product `∏ i ∈ s, P_(G i)`
(`Matrix.cfc_indicator_zero_sum_eq_noncommProd`), and the sum inherits the gap
`γ (1 - ∏ i ∈ s, P_(G i)) ≤ ∑ i ∈ s, G i`
(`Matrix.smul_one_sub_noncommProd_cfc_indicator_zero_le_sum`), the quadratic gap
(`Matrix.posSemidef_sum_mul_self_sub_smul`), and spectrum in `{0} ∪ [γ, ∞)`
(`Matrix.spectrum_sum_subset_zero_union_Ici`).

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

noncomputable section

open Function
open scoped ComplexOrder MatrixOrder

namespace Matrix

section GapCharacterization

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- A positive semidefinite matrix satisfies `A² ≥ γ A` iff its real spectrum lies in
`{0} ∪ [γ, ∞)`. -/
theorem PosSemidef.posSemidef_mul_self_sub_smul_iff_spectrum_subset (hA : A.PosSemidef) (γ : ℝ) :
    (A * A - γ • A).PosSemidef ↔ spectrum ℝ A ⊆ {0} ∪ Set.Ici γ := by
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := 𝕜)
  rw [← nonneg_iff_posSemidef, sub_nonneg, ← pow_two,
    ← cfc_const_mul_id γ A hA.1.isSelfAdjoint, ← cfc_pow_id (R := ℝ) A 2 hA.1.isSelfAdjoint,
    cfc_le_iff (γ * ·) (· ^ 2) A (continuousOn_const.mul continuousOn_id)
      (continuousOn_id.pow 2) hA.1.isSelfAdjoint]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have hnn := h x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_Ici.2 (by nlinarith))
  · rcases h hx with rfl | hγ
    · simp
    · have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
      nlinarith [Set.mem_Ici.1 hγ]

/-- A positive semidefinite matrix satisfies `A² ≥ γ A` iff `γ (1 - P_A) ≤ A`, where `P_A` is
the zero-eigenspace projector of `A`. -/
theorem PosSemidef.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le (hA : A.PosSemidef) (γ : ℝ) :
    (A * A - γ • A).PosSemidef ↔
      γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) A) ≤ A := by
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := 𝕜)
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hc : cfc (fun x : ℝ => γ * (1 - Set.indicator {0} (1 : ℝ → ℝ) x)) A =
      γ • (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) A) := by
    rw [cfc_const_mul γ (fun x => 1 - Set.indicator {0} (1 : ℝ → ℝ) x) A (hcont _),
      cfc_sub (fun _ => (1 : ℝ)) (Set.indicator {0} (1 : ℝ → ℝ)) A (hcont _) (hcont _),
      cfc_const_one ℝ A hA.1.isSelfAdjoint]
  rw [hA.posSemidef_mul_self_sub_smul_iff_spectrum_subset]
  conv_rhs => rw [← hc]; arg 2; rw [← cfc_id' ℝ A hA.1.isSelfAdjoint]
  rw [cfc_le_iff _ (fun x : ℝ => x) A (hcont _) (hcont _) hA.1.isSelfAdjoint]
  refine forall₂_congr fun x _ => ?_
  by_cases hx : x = 0 <;> simp [hx, Set.mem_Ici]

/-- A unital `⋆`-algebra homomorphism between finite matrix algebras preserves the quadratic gap
condition `A * A - γ • A ≥ 0`. -/
theorem PosSemidef.map_mul_self_sub_smul {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m 𝕜} {γ : ℝ} (hB : (B * B - γ • B).PosSemidef)
    (φ : Matrix m m 𝕜 →⋆ₐ[𝕜] Matrix n n 𝕜) :
    (φ B * φ B - γ • φ B).PosSemidef := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← map_mul, ← map_smul, ← map_sub,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact nonneg_iff_posSemidef.mp (map_nonneg φ hB.nonneg)

end GapCharacterization

section CommutingPosSemidef

variable {n ι 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The zero-eigenspace projector of a sum of pairwise commuting positive semidefinite matrices
is the product of the zero-eigenspace projectors of its summands. -/
theorem cfc_indicator_zero_sum_eq_noncommProd (s : Finset ι) {G : ι → Matrix n n 𝕜}
    (hG : ∀ i ∈ s, (G i).PosSemidef) (hC : (s : Set ι).Pairwise (Commute on G)) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) (∑ i ∈ s, G i) =
      s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
        (TauCeti.pairwise_commute_cfc_real hC _) := by
  have hS : (∑ i ∈ s, G i).PosSemidef := posSemidef_sum s hG
  have hP : ∀ i ∈ s, IsStarProjection (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) :=
    fun i _ => TauCeti.isStarProjection_cfc_indicator (G i) _
  have hCp := TauCeti.pairwise_commute_cfc_real hC (fun _ => Set.indicator {0} (1 : ℝ → ℝ))
  refine (TauCeti.isStarProjection_cfc_indicator _ _).eq_of_forall_mulVec_eq_self_iff
    (TauCeti.isStarProjection_noncommProd s _ hP hCp) fun v => ?_
  rw [hS.1.mulVec_cfc_indicator_zero_eq_self_iff,
    noncommProd_mulVec_eq_self_iff s _ (fun i hi => (hP i hi).isIdempotentElem) hCp,
    sum_mulVec_eq_zero_iff_of_posSemidef s hG]
  exact forall₂_congr fun i hi => ((hG i hi).1.mulVec_cfc_indicator_zero_eq_self_iff v).symm

/-- Lower bound by the sum of complementary zero-eigenspace projectors: if each positive
semidefinite term `G i` satisfies `G i ^ 2 ≥ γ • G i`, then
`γ • ∑ i ∈ s, (1 - P_(G i)) ≤ ∑ i ∈ s, G i`. -/
theorem smul_sum_one_sub_cfc_indicator_zero_le_sum (s : Finset ι)
    {G : ι → Matrix n n 𝕜} {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    γ • ∑ i ∈ s, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) ≤ ∑ i ∈ s, G i := by
  rw [Finset.smul_sum]
  exact Finset.sum_le_sum fun i hi =>
    ((hG i hi).posSemidef_mul_self_sub_smul_iff_smul_one_sub_le γ).1 (hgap i hi)

/-- Lower bound by the complement of the common-kernel projector: if pairwise commuting positive
semidefinite terms `G i` satisfy `G i ^ 2 ≥ γ • G i`, then
`γ • (1 - ∏ i ∈ s, P_(G i)) ≤ ∑ i ∈ s, G i`. -/
theorem smul_one_sub_noncommProd_cfc_indicator_zero_le_sum (s : Finset ι)
    {G : ι → Matrix n n 𝕜} {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef)
    (hC : (s : Set ι).Pairwise (Commute on G))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
      (TauCeti.pairwise_commute_cfc_real hC _)) ≤ ∑ i ∈ s, G i := by
  have hP : ∀ i ∈ s, IsStarProjection (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) :=
    fun i _ => TauCeti.isStarProjection_cfc_indicator (G i) _
  by_cases hγ : 0 ≤ γ
  · calc γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
            (TauCeti.pairwise_commute_cfc_real hC _))
        ≤ γ • ∑ i ∈ s, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i)) := by
          rw [le_iff, ← smul_sub]
          exact ((le_iff.1 (TauCeti.one_sub_noncommProd_le_sum_one_sub s _ hP _)).smul
            (RCLike.ofReal_nonneg.2 hγ))
      _ ≤ ∑ i ∈ s, G i :=
          smul_sum_one_sub_cfc_indicator_zero_le_sum s hG hgap
  · push Not at hγ
    have hprod := TauCeti.isStarProjection_noncommProd s _ hP
      (TauCeti.pairwise_commute_cfc_real hC _)
    have hneg : γ • (1 - s.noncommProd (fun i => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G i))
        (TauCeti.pairwise_commute_cfc_real hC _)) ≤ 0 := by
      rw [le_iff, zero_sub, ← neg_smul]
      exact (nonneg_iff_posSemidef.1 hprod.one_sub.nonneg).smul
        (neg_nonneg.2 hγ.le)
    exact hneg.trans (posSemidef_sum s hG).nonneg

omit [DecidableEq n] in
/-- A sum of pairwise commuting positive semidefinite matrices satisfying `G i ^ 2 ≥ γ • G i`
inherits the quadratic gap `(∑ G i)² ≥ γ • ∑ G i`. -/
theorem posSemidef_sum_mul_self_sub_smul (s : Finset ι) {G : ι → Matrix n n 𝕜} {γ : ℝ}
    (hG : ∀ i ∈ s, (G i).PosSemidef) (hC : (s : Set ι).Pairwise (Commute on G))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    ((∑ i ∈ s, G i) * (∑ i ∈ s, G i) - γ • ∑ i ∈ s, G i).PosSemidef := by
  classical
  have hS : (∑ i ∈ s, G i).PosSemidef := posSemidef_sum s hG
  rw [hS.posSemidef_mul_self_sub_smul_iff_smul_one_sub_le,
    cfc_indicator_zero_sum_eq_noncommProd s hG hC]
  exact smul_one_sub_noncommProd_cfc_indicator_zero_le_sum s hG hC hgap

/-- A sum of pairwise commuting positive semidefinite matrices satisfying `G i ^ 2 ≥ γ • G i` has
real spectrum in `{0} ∪ [γ, ∞)`. -/
theorem spectrum_sum_subset_zero_union_Ici (s : Finset ι) {G : ι → Matrix n n 𝕜}
    {γ : ℝ} (hG : ∀ i ∈ s, (G i).PosSemidef) (hC : (s : Set ι).Pairwise (Commute on G))
    (hgap : ∀ i ∈ s, (G i * G i - γ • G i).PosSemidef) :
    spectrum ℝ (∑ i ∈ s, G i) ⊆ {0} ∪ Set.Ici γ :=
  ((posSemidef_sum s hG).posSemidef_mul_self_sub_smul_iff_spectrum_subset γ).1
    (posSemidef_sum_mul_self_sub_smul s hG hC hgap)

end CommutingPosSemidef

end Matrix
