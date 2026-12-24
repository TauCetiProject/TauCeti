/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn.RankOne

/-!
# The vacuum sum over the places, its Euler product, and its rank-one local factors

For coefficients `c : G_f → ℂ` on the finite adelic unitary group `G_f = U(1_n)(𝔸_f)` of a CM
field `E` and a set `A` of finite places, the **vacuum sum** is
`vacuumSum c A = ∑' q : G_f ⧸ K_A, c (cosetRep q)`, the value of the series of translates
`rallisSeries c A` on the constant function `1` (`vacuumSum_eq_rallisSeries_one`).

This file establishes:
* **Multiplicativity and finite approximations** (`vacuumSum_empty`, `vacuumSum_union`,
  `tendsto_vacuumSum_inter`): `vacuumSum c ∅ = c 1`; for `A₂` disjoint from `A₁ ∪ conj A₁`,
  `vacuumSum c (A₁ ∪ A₂) = vacuumSum c A₁ * vacuumSum c A₂`; and when `‖c(r(q))‖` is summable and
  `c` is right invariant under `K₀ ∩ G_f^A`, the sums `vacuumSum c (A ∩ S)` over finite sets `S`
  of places converge to `vacuumSum c A`.
* **Euler product assembly** (`vacuumSum_eq_of_hasProd`): if `A` is stable under conjugation,
  `c 1 = 1`, `c` is multiplicative on disjoint supports and right invariant under `K₀ ∩ G_f^A`,
  `‖c(r(q))‖` is summable, and `ℓ` has unconditional product `P` with `ℓ w = 1` for `w ∉ A` and
  `vacuumSum c {w, conj w} = ∏ u ∈ {w, conj w}, ℓ u` for `w ∈ A`, then `vacuumSum c A = P`.
* **Rank-one local factors** (`vacuumSum_pair_of_conjPlace_eq`,
  `vacuumSum_pair_of_conjPlace_ne`): when `Unique ι` (rank one), at a place `w` fixed by
  conjugation there is a single coset (`integralOn_pair_eq_top_of_conjPlace_eq`) and
  `vacuumSum c {w, conj w} = c 1`; at a split place `conj w ≠ w` with uniformiser `ϖ`, the cosets
  are indexed by `ℤ` via powers of the split-place element `g_w` with `ϖ` at `w`, and if
  `c (g_w ^ n) = a ^ n` and `c (g_w ^ (-n)) = b ^ n` with `‖a‖ < 1` and `‖b‖ < 1`, then
  `vacuumSum c {w, conj w} = (1 - a * b) / ((1 - a) * (1 - b))`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` (`New.SiegelWeil.vacuumSum`,
`New.SiegelWeil.vacuumSum_union`, `New.SiegelWeil.tendsto_vacuumSum_inter`,
`New.SiegelWeil.vacuumSum_eq_of_hasProd`) and `src/Lib/SiegelWeil/RallisInner/SharpData.lean`
(`New.vacuumSum_pair`). Generalized here to arbitrary coefficient functions `c` on `G_f`.
-/

public section
noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.IsCMField
open scoped NumberField.AdeleRing Topology

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The **vacuum sum** `∑' q : G_f ⧸ K_A, c (cosetRep q)` of coefficients `c` over the cosets of
the level `K_A`. -/
def vacuumSum (c : finiteAdelicUnitaryGroup E ι → ℂ) (A : Set (HeightOneSpectrum (𝓞 E))) : ℂ :=
  ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, c (cosetRep q)

/-- The defining sum of `vacuumSum`. -/
theorem vacuumSum_def (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) :
    vacuumSum c A = ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, c (cosetRep q) := (rfl)

/-- The vacuum sum is the value of `rallisSeries` on the constant function `1`. -/
theorem vacuumSum_eq_rallisSeries_one {s : ι → ℤˣ} (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (g : adelicUnitaryGroup E s) :
    vacuumSum c A = rallisSeries c A (fun _ ↦ 1) g := by
  simp only [vacuumSum_def, rallisSeries_def, mul_one]

/-- When the level `K_A` is all of `G_f`, the quotient has a single coset and `vacuumSum c A` is
the value of `c` on the representative of the trivial coset. -/
theorem vacuumSum_eq_of_integralOn_eq_top (c : finiteAdelicUnitaryGroup E ι → ℂ)
    {A : Set (HeightOneSpectrum (𝓞 E))} (hA : integralOn E ι A = ⊤) :
    vacuumSum c A = c (cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) := by
  have h_eq (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :
      q = ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    exact QuotientGroup.eq.2 (by rw [hA]; trivial)
  have : Subsingleton (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :=
    ⟨fun q₁ q₂ ↦ (h_eq q₁).trans (h_eq q₂).symm⟩
  have : Fintype (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :=
    Fintype.ofSubsingleton ((1 : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)
  have h_univ : (Finset.univ : Finset (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) =
      {((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)} := by
    ext q; simp [h_eq q]
  rw [vacuumSum_def, tsum_fintype, h_univ, Finset.sum_singleton]

/-- The vacuum sum over the empty set of places is `c 1`. -/
@[simp]
theorem vacuumSum_empty (c : finiteAdelicUnitaryGroup E ι → ℂ) :
    vacuumSum c ∅ = c 1 := by
  rw [vacuumSum_eq_of_integralOn_eq_top c integralOn_empty]
  have hmem := cosetRep_mem_supportedOn ((1 : finiteAdelicUnitaryGroup E ι) :
    finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι ∅)
  rw [Set.preimage_empty, Set.union_empty, supportedOn_empty, Subgroup.mem_bot] at hmem
  rw [hmem]

/-! ### Multiplicativity and finite approximations -/

/-- **Multiplicativity of the vacuum sum.** If `A₂` is disjoint from `A₁ ∪ conj A₁`, `c` is
multiplicative on products from `G_f^{A₁}` and `G_f^{A₂}`, `c` is right invariant under
`K₀ ∩ G_f^{A₁ ∪ A₂}` on `G_f^{A₁ ∪ A₂}`, and `‖c(r(q))‖` is summable over `G_f/K_{A₁}` and
`G_f/K_{A₂}`, then `vacuumSum c (A₁ ∪ A₂) = vacuumSum c A₁ * vacuumSum c A₂`. -/
theorem vacuumSum_union {c : finiteAdelicUnitaryGroup E ι → ℂ}
    {A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))} (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂)
    (hc_mul : ∀ u₁ ∈ supportedOn E ι (A₁ ∪ conjPlace ⁻¹' A₁),
      ∀ u₂ ∈ supportedOn E ι (A₂ ∪ conjPlace ⁻¹' A₂), c (u₁ * u₂) = c u₁ * c u₂)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)),
      ∀ u ∈ supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)), c (u * k) = c u)
    (hc₁ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁ ↦ ‖c (cosetRep q)‖)
    (hc₂ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂ ↦ ‖c (cosetRep q)‖) :
    vacuumSum c (A₁ ∪ A₂) = vacuumSum c A₁ * vacuumSum c A₂ := by
  have hS₁ : A₁ ∪ conjPlace ⁻¹' A₁ ⊆ (A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂) :=
    Set.union_subset_union Set.subset_union_left (Set.preimage_mono Set.subset_union_left)
  have hS₂ : A₂ ∪ conjPlace ⁻¹' A₂ ⊆ (A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂) :=
    Set.union_subset_union Set.subset_union_right (Set.preimage_mono Set.subset_union_right)
  have h_term (p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
      (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂)) :
      c (cosetRep (Equiv.ofBijective _ (bijective_mk_cosetRep_mul h) p)) =
        c (cosetRep p.1) * c (cosetRep p.2) := by
    have hu_supp : cosetRep p.1 * cosetRep p.2 ∈
        supportedOn E ι ((A₁ ∪ A₂) ∪ conjPlace ⁻¹' (A₁ ∪ A₂)) :=
      mul_mem (supportedOn_mono hS₁ (cosetRep_mem_supportedOn p.1))
        (supportedOn_mono hS₂ (cosetRep_mem_supportedOn p.2))
    rw [Equiv.ofBijective_apply]
    set u := cosetRep p.1 * cosetRep p.2
    set r := cosetRep ((u : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂))
    have hk_mem := inv_mul_cosetRep_mem hu_supp
    have hrep : u * (u⁻¹ * r) = r := mul_inv_cancel_left u r
    calc c r = c (u * (u⁻¹ * r)) := congrArg c hrep.symm
      _ = c u := hc_right _ hk_mem u hu_supp
      _ = c (cosetRep p.1) * c (cosetRep p.2) :=
        hc_mul _ (cosetRep_mem_supportedOn p.1) _ (cosetRep_mem_supportedOn p.2)
  have h_prod : Summable fun p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
      (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂) ↦ c (cosetRep p.1) * c (cosetRep p.2) :=
    Summable.of_norm_bounded
      (hc₁.mul_of_nonneg hc₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      fun p ↦ by rw [norm_mul]
  rw [vacuumSum_def, vacuumSum_def, vacuumSum_def]
  calc ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂), c (cosetRep q)
      = ∑' p, c (cosetRep (Equiv.ofBijective _ (bijective_mk_cosetRep_mul h) p)) :=
        ((Equiv.ofBijective _ (bijective_mk_cosetRep_mul h)).tsum_eq
          fun q ↦ c (cosetRep q)).symm
    _ = ∑' p : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁) ×
          (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂),
            c (cosetRep p.1) * c (cosetRep p.2) := tsum_congr h_term
    _ = (∑' q₁, c (cosetRep q₁)) * ∑' q₂, c (cosetRep q₂) :=
        (Summable.tsum_mul_tsum hc₁.of_norm hc₂.of_norm h_prod).symm

/-- **Finite approximations to the vacuum sum.** If `‖c(r(q))‖` is summable over `G_f / K_A` and
`c` is right invariant under `K₀ ∩ G_f^A` on `G_f^A`, then `vacuumSum c (A ∩ S)` converges to
`vacuumSum c A` as the finite set `S` of places grows. -/
theorem tendsto_vacuumSum_inter {c : finiteAdelicUnitaryGroup E ι → ℂ}
    {A : Set (HeightOneSpectrum (𝓞 E))}
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u)
    (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖) :
    Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 E)) ↦ vacuumSum c (A ∩ (S : Set _)))
      atTop (𝓝 (vacuumSum c A)) := by
  classical
  let cf : (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) → ℂ := fun q ↦ c (cosetRep q)
  -- For any `B ⊆ A`, `vacuumSum c B` is the sum of `cf` restricted to the embedded cosets.
  have h_sub_eq (B : Set (HeightOneSpectrum (𝓞 E))) (hBA : B ⊆ A) :
      vacuumSum c B = ∑' q, (Set.range fun qB : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦
        ((cosetRep qB : finiteAdelicUnitaryGroup E ι) :
          finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)).indicator cf q := by
    have hemb_c (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B) :
        cf ((cosetRep q : finiteAdelicUnitaryGroup E ι) :
          finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) = c (cosetRep q) := by
      have hu := supportedOn_mono (Set.union_subset_union hBA (Set.preimage_mono hBA))
        (cosetRep_mem_supportedOn q)
      dsimp only [cf]
      have hrep : cosetRep q * ((cosetRep q)⁻¹ * cosetRep
          ((cosetRep q : finiteAdelicUnitaryGroup E ι) :
            finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) =
          cosetRep ((cosetRep q : finiteAdelicUnitaryGroup E ι) :
            finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) :=
        mul_inv_cancel_left _ _
      rw [← hrep, hc_right _ (inv_mul_cosetRep_mk_cosetRep_mem_of_subset hBA q) _ hu]
    calc vacuumSum c B
        = ∑' q, cf ((cosetRep q : finiteAdelicUnitaryGroup E ι) :
            finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
          rw [vacuumSum_def]; exact tsum_congr fun q ↦ (hemb_c q).symm
      _ = ∑' q : Set.range fun qB : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦
            ((cosetRep qB : finiteAdelicUnitaryGroup E ι) :
              finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A), cf q.val :=
          (tsum_range cf (injective_mk_cosetRep_of_subset hBA)).symm
      _ = ∑' q, (Set.range fun qB : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι B ↦
            ((cosetRep qB : finiteAdelicUnitaryGroup E ι) :
              finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)).indicator cf q :=
          tsum_subtype _ cf
  -- Match the partial sums against `vacuumSum c A` via `Metric.tendsto_atTop`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q₀, hQ₀⟩ := (Metric.tendsto_atTop.1 hc.hasSum) ε hε
  have h_bound (R : Set (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A))
      (hQR : ∀ q ∈ Q₀, q ∈ R) : ‖(∑' q, R.indicator cf q) - ∑' q, cf q‖ < ε := by
    have hcf : Summable fun q ↦ ‖cf q‖ := hc
    have h_sum_R := hcf.of_norm.indicator R
    have h_tail_sum := hcf.indicator (Q₀ : Set _)ᶜ
    rw [← h_sum_R.tsum_sub hcf.of_norm]
    have h_diff_bound : ‖∑' q, (R.indicator cf q - cf q)‖ ≤
        ∑' q, (Q₀ : Set _)ᶜ.indicator (fun q ↦ ‖cf q‖) q := by
      refine tsum_of_norm_bounded h_tail_sum.hasSum fun q ↦ ?_
      by_cases hq : q ∈ Q₀
      · rw [Set.indicator_of_mem (hQR q hq), sub_self, norm_zero,
          Set.indicator_of_notMem (by simp [hq])]
      · have hq' : q ∈ (Q₀ : Set _)ᶜ := by simpa using hq
        rw [Set.indicator_of_mem hq']
        by_cases hr : q ∈ R
        · rw [Set.indicator_of_mem hr, sub_self, norm_zero]; exact norm_nonneg _
        · rw [Set.indicator_of_notMem hr, zero_sub, norm_neg]
    have h_tail_lt : ∑' q, (Q₀ : Set _)ᶜ.indicator (fun q ↦ ‖cf q‖) q < ε := by
      have hsplit : (∑ q ∈ Q₀, ‖cf q‖) + ∑' q, (Q₀ : Set _)ᶜ.indicator (fun q ↦ ‖cf q‖) q =
          ∑' q, ‖cf q‖ := by
        rw [← tsum_subtype (Q₀ : Set _)ᶜ (fun q ↦ ‖cf q‖)]
        exact hc.sum_add_tsum_compl (s := Q₀)
      have hdist := hQ₀ Q₀ Finset.Subset.rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hc.sum_le_tsum Q₀ fun _ _ ↦ norm_nonneg _)),
        neg_sub] at hdist
      linarith
    exact lt_of_le_of_lt h_diff_bound h_tail_lt
  have h_fin_ev : ∃ S₀ : Finset (HeightOneSpectrum (𝓞 E)),
      ∀ S : Finset (HeightOneSpectrum (𝓞 E)), S₀ ⊆ S → ∀ q ∈ Q₀,
        q ∈ Set.range fun qS : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A ∩ (S : Set _)) ↦
          ((cosetRep qS : finiteAdelicUnitaryGroup E ι) :
            finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A) := by
    clear hQ₀ h_bound
    induction Q₀ using Finset.induction_on with
    | empty => exact ⟨∅, fun _ _ _ hq ↦ (Finset.notMem_empty _ hq).elim⟩
    | @insert q Q _ ih =>
      obtain ⟨Sq, hSq⟩ := exists_finset_mk_cosetRep_inter_eq q
      obtain ⟨SQ, hSQ⟩ := ih
      refine ⟨Sq ∪ SQ, fun S hS q' hq' ↦ ?_⟩
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact hSq S (Finset.subset_union_left.trans hS)
      · exact hSQ S (Finset.subset_union_right.trans hS) q' hq'
  obtain ⟨S₀, hS₀⟩ := h_fin_ev
  refine ⟨S₀, fun S hS ↦ ?_⟩
  rw [dist_eq_norm, h_sub_eq (A ∩ (S : Set _)) Set.inter_subset_left, vacuumSum_def]
  exact h_bound _ (hS₀ S hS)

/-- **Euler product for the vacuum sum.** Let `A` be stable under conjugation, `c 1 = 1`, `c`
multiplicative on disjoint supports in `G_f^A` and right invariant under `K₀ ∩ G_f^A` on `G_f^A`,
and `‖c(r(q))‖` summable over `G_f / K_A`. If `ℓ` has unconditional product `P`, `ℓ w = 1` for
`w ∉ A`, and `vacuumSum c {w, conj w} = ∏ u ∈ {w, conj w}, ℓ u` for every `w ∈ A`, then
`vacuumSum c A = P`. -/
theorem vacuumSum_eq_of_hasProd [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {c : finiteAdelicUnitaryGroup E ι → ℂ} {A : Set (HeightOneSpectrum (𝓞 E))}
    (hA : conjPlace ⁻¹' A = A) (hc₁ : c 1 = 1)
    (hc_mul : ∀ {u₁ u₂ : finiteAdelicUnitaryGroup E ι},
      u₁ ∈ supportedOn E ι A → u₂ ∈ supportedOn E ι A →
      (∀ w, proj E ι w u₁ = 1 ∨ proj E ι w u₂ = 1) → c (u₁ * u₂) = c u₁ * c u₂)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι A,
      ∀ u ∈ supportedOn E ι A, c (u * k) = c u)
    (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖)
    {ℓ : HeightOneSpectrum (𝓞 E) → ℂ} {P : ℂ} (hℓ : HasProd ℓ P)
    (hℓ_out : ∀ w ∉ A, ℓ w = 1)
    (hℓ_pair : ∀ w ∈ A, vacuumSum c {w, conjPlace w} = ∏ u ∈ ({w, conjPlace w} : Finset _), ℓ u) :
    vacuumSum c A = P := by
  have hA_eq : A ∪ conjPlace ⁻¹' A = A := by rw [hA, Set.union_self]
  have hc_right' : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (A ∪ conjPlace ⁻¹' A),
      ∀ u ∈ supportedOn E ι (A ∪ conjPlace ⁻¹' A), c (u * k) = c u := by
    rwa [hA_eq]
  have hconj_inj : Function.Injective (conjPlace (E := E)) :=
    Function.Involutive.injective conjPlace_conjPlace
  -- On every conjugation-closed finite set `S`, `vacuumSum c (A ∩ S) = ∏ w ∈ S, ℓ w`.
  have h_fin : ∀ n (S : Finset (HeightOneSpectrum (𝓞 E))), S.card ≤ n →
      (∀ w ∈ S, conjPlace w ∈ S) → vacuumSum c (A ∩ (S : Set _)) = ∏ w ∈ S, ℓ w := by
    intro n
    induction n with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      simp [hS, hc₁]
    | succ n ih =>
      intro S hcard hS_conj
      -- Successor step: peel off the conjugation orbit `O = {w, conjPlace w}` of a chosen
      -- `w ∈ S`; the remainder `S' = S \ O` is conjugation-closed of smaller cardinality,
      -- so the induction hypothesis applies to it.
      rcases S.eq_empty_or_nonempty with rfl | ⟨w, hwS⟩
      · simp [hc₁]
      · let O : Finset (HeightOneSpectrum (𝓞 E)) := {w, conjPlace w}
        let S' : Finset (HeightOneSpectrum (𝓞 E)) := S \ O
        have hO_sub : O ⊆ S := by
          intro u hu
          simp only [O, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hwS
          · exact hS_conj w hwS
        have hS'_conj : ∀ u ∈ S', conjPlace u ∈ S' := by
          intro u hu
          rw [Finset.mem_sdiff] at hu ⊢
          refine ⟨hS_conj u hu.1, fun hmem ↦ hu.2 ?_⟩
          simp only [O, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h2
          · exact Or.inr (by rw [← h1, conjPlace_conjPlace])
          · exact Or.inl (hconj_inj h2)
        have hcard' : S'.card ≤ n := by
          have hwO : w ∈ O := Finset.mem_insert_self w _
          have hlt : S'.card < S.card :=
            Finset.card_lt_card (Finset.sdiff_ssubset hO_sub ⟨w, hwO⟩)
          omega
        have h_ih := ih S' hcard' hS'_conj
        have hS_union : O ∪ S' = S := Finset.union_sdiff_of_subset hO_sub
        have hdisj_fin : Disjoint O S' := disjoint_sdiff_self_right
        have hprod : ∏ u ∈ S, ℓ u = (∏ u ∈ O, ℓ u) * ∏ u ∈ S', ℓ u := by
          rw [← hS_union, Finset.prod_union hdisj_fin]
        rw [hprod, ← h_ih]
        -- Case split on whether the peeled orbit lies in `A`.
        by_cases hwA : w ∈ A
        · have hcwA : conjPlace w ∈ A := Set.mem_preimage.1 (hA.symm ▸ hwA)
          have hset : A ∩ (S : Set _) = ({w, conjPlace w} : Set _) ∪ (A ∩ (S' : Set _)) := by
            ext u
            simp only [Set.mem_inter_iff, Finset.mem_coe, ← hS_union, Finset.mem_union,
              Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, O, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨huA, (h1 | h2) | huS'⟩
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr ⟨huA, huS'⟩
            · rintro ((rfl | rfl) | ⟨huA, huS'⟩)
              · exact ⟨hwA, Or.inl (Or.inl rfl)⟩
              · exact ⟨hcwA, Or.inl (Or.inr rfl)⟩
              · exact ⟨huA, Or.inr huS'⟩
          have hO_conj : conjPlace ⁻¹' ({w, conjPlace w} : Set _) = {w, conjPlace w} := by
            ext u
            simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [← h1, conjPlace_conjPlace]))
              (fun h2 ↦ Or.inl (hconj_inj h2)),
              fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [h1]))
              (fun h2 ↦ Or.inl (by rw [h2, conjPlace_conjPlace]))⟩
          have hdisj_set : Disjoint (({w, conjPlace w} : Set _) ∪ conjPlace ⁻¹' {w, conjPlace w})
              (A ∩ (S' : Set _)) := by
            rw [hO_conj, Set.union_self]
            refine Set.disjoint_left.2 fun u huO huAS' ↦ ?_
            exact Finset.disjoint_left.1 hdisj_fin (by simpa [O] using huO) huAS'.2
          have hO_sub_A : ({w, conjPlace w} : Set _) ⊆ A :=
            Set.insert_subset_iff.2 ⟨hwA, Set.singleton_subset_iff.2 hcwA⟩
          have hAS_sub_A : ({w, conjPlace w} : Set _) ∪ (A ∩ (S' : Set _)) ⊆ A :=
            Set.union_subset hO_sub_A Set.inter_subset_left
          have hAS_conj : (({w, conjPlace w} : Set _) ∪ (A ∩ (S' : Set _))) ∪
              conjPlace ⁻¹' (({w, conjPlace w} : Set _) ∪ (A ∩ (S' : Set _))) ⊆ A :=
            Set.union_subset hAS_sub_A ((Set.preimage_mono hAS_sub_A).trans hA.le)
          have hS'_sub_A : (A ∩ (S' : Set _)) ∪ conjPlace ⁻¹' (A ∩ (S' : Set _)) ⊆ A :=
            Set.union_subset Set.inter_subset_left
              ((Set.preimage_mono Set.inter_subset_left).trans hA.le)
          rw [hset, vacuumSum_union hdisj_set
            (fun u₁ hu₁ u₂ hu₂ ↦ hc_mul
              (supportedOn_mono (by rw [hO_conj, Set.union_self]; exact hO_sub_A) hu₁)
              (supportedOn_mono hS'_sub_A hu₂) fun u ↦ by
                by_cases hu : u ∈ ({w, conjPlace w} : Set _)
                · refine Or.inr (mem_supportedOn_iff.1 hu₂ u fun hmem ↦ ?_)
                  have huO : u ∈ O := by simpa [O] using hu
                  rcases hmem with h1 | h2
                  · exact Finset.disjoint_left.1 hdisj_fin huO h1.2
                  · have hcuO : conjPlace u ∈ O := by
                      simp only [O, Finset.mem_insert, Finset.mem_singleton] at huO ⊢
                      rcases huO with h1 | h2
                      · exact Or.inr (by rw [h1])
                      · exact Or.inl (by rw [h2, conjPlace_conjPlace])
                    exact Finset.disjoint_left.1 hdisj_fin hcuO h2.2
                · exact Or.inl (mem_supportedOn_iff.1 hu₁ u (by rwa [hO_conj, Set.union_self])))
            (fun k hk u hu ↦ hc_right k ⟨hk.1, supportedOn_mono hAS_conj hk.2⟩ u
              (supportedOn_mono hAS_conj hu))
            (summable_norm_cosetRep_of_subset hO_sub_A hc_right' hc)
            (summable_norm_cosetRep_of_subset Set.inter_subset_left hc_right' hc),
            hℓ_pair w hwA]
        · -- Case `w ∉ A`: then `conjPlace w ∉ A` as well, so the orbit contributes
          -- nothing to `A ∩ S`, and its `ℓ`-product is `1` by `hℓ_out`.
          have hcwA : conjPlace w ∉ A := fun hmem ↦ hwA (by
            have : conjPlace (conjPlace w) ∈ A := Set.mem_preimage.1 (hA.symm ▸ hmem)
            rwa [conjPlace_conjPlace] at this)
          have hset : A ∩ (S : Set _) = A ∩ (S' : Set _) := by
            ext u
            simp only [Set.mem_inter_iff, Finset.mem_coe, ← hS_union, Finset.mem_union, O,
              Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨huA, hu⟩ ↦ ⟨huA, hu.resolve_left fun hO ↦ ?_⟩,
              fun ⟨huA, huS'⟩ ↦ ⟨huA, Or.inr huS'⟩⟩
            rcases hO with rfl | rfl
            · exact hwA huA
            · exact hcwA huA
          have hprodO : ∏ u ∈ O, ℓ u = 1 := Finset.prod_eq_one fun u hu ↦ by
            simp only [O, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h1 | h2
            · rw [h1]; exact hℓ_out w hwA
            · rw [h2]; exact hℓ_out (conjPlace w) hcwA
          rw [hset, hprodO, one_mul]
  -- Take limits along the cofinal family of conjugation-closed finsets `S ↦ S ∪ S.image conjPlace`.
  let cl (S : Finset (HeightOneSpectrum (𝓞 E))) : Finset (HeightOneSpectrum (𝓞 E)) :=
    S ∪ S.image conjPlace
  have hcl_tendsto : Tendsto cl atTop atTop :=
    tendsto_atTop_atTop.2 fun S ↦ ⟨S, fun T hT ↦ hT.trans Finset.subset_union_left⟩
  have hcl_conj (S : Finset (HeightOneSpectrum (𝓞 E))) : ∀ w ∈ cl S, conjPlace w ∈ cl S := by
    intro w hw
    simp only [cl, Finset.mem_union, Finset.mem_image] at hw ⊢
    rcases hw with hw | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩
    · exact Or.inl (by rwa [conjPlace_conjPlace])
  have h1 := (tendsto_vacuumSum_inter hc_right' hc).comp hcl_tendsto
  have h2 := hℓ.comp hcl_tendsto
  refine tendsto_nhds_unique h1 (h2.congr fun S ↦ ?_)
  exact (h_fin (cl S).card (cl S) le_rfl (hcl_conj S)).symm

/-! ### Rank-one local factors -/

/-- **Rank-one vacuum sum at a place fixed by conjugation.** In rank one (`Unique ι`), if
`conj w = w` and `c` is right invariant under `K₀ ∩ G_f^{{w, conj w}}`, then
`vacuumSum c {w, conj w} = c 1`. -/
theorem vacuumSum_pair_of_conjPlace_eq [Unique ι] {c : finiteAdelicUnitaryGroup E ι → ℂ}
    {w : HeightOneSpectrum (𝓞 E)} (hw : conjPlace w = w)
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ({w, conjPlace w} ∪ conjPlace ⁻¹' {w, conjPlace w}),
      ∀ u ∈ supportedOn E ι ({w, conjPlace w} ∪ conjPlace ⁻¹' {w, conjPlace w}), c (u * k) = c u) :
    vacuumSum c {w, conjPlace w} = c 1 := by
  rw [vacuumSum_eq_of_integralOn_eq_top c (integralOn_pair_eq_top_of_conjPlace_eq (E := E) hw)]
  have hk : cosetRep ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, conjPlace w}) ∈
      integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ({w, conjPlace w} ∪ conjPlace ⁻¹' {w, conjPlace w}) :=
    ⟨(cosetRep_mem_integralAdelicUnitaryGroup_iff _).2 rfl, cosetRep_mem_supportedOn _⟩
  simpa only [one_mul] using hc_right _ hk 1 (one_mem _)

/-- **Rank-one vacuum sum at a split place.** In rank one (`Unique ι`), let `w` be a split place
(`conj w ≠ w`), `ϖ` a uniformiser at `w`, and `g_w = ofSplitPlace E ι w hw (diagonal ϖ)` the
split-place element with component `ϖ` at `w`. If `c` is right invariant under
`K₀ ∩ G_f^{{w, conj w}}` on `G_f^{{w, conj w}}`, and `c (g_w ^ n) = a ^ n`,
`c (g_w ^ (-n)) = b ^ n` for all `n : ℕ` with `‖a‖ < 1` and `‖b‖ < 1`, then
`vacuumSum c {w, conj w} = (1 - a * b) / ((1 - a) * (1 - b))`. -/
theorem vacuumSum_pair_of_conjPlace_ne [Unique ι] {c : finiteAdelicUnitaryGroup E ι → ℂ}
    {w : HeightOneSpectrum (𝓞 E)} (hw : conjPlace w ≠ w) {ϖ : w.adicCompletion E}
    (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ))
    (hc_right : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ({w, conjPlace w} ∪ conjPlace ⁻¹' {w, conjPlace w}),
      ∀ u ∈ supportedOn E ι ({w, conjPlace w} ∪ conjPlace ⁻¹' {w, conjPlace w}), c (u * k) = c u)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hϖ_ne : ϖ ≠ 0 := by intro h; simp [h] at hϖ)
    (hc_pos : ∀ n : ℕ,
      c (ofSplitPlace E ι w hw (GeneralLinearGroup.diagonal fun _ ↦ Units.mk0 ϖ hϖ_ne) ^
        (n : ℤ)) = a ^ n)
    (hc_neg : ∀ n : ℕ,
      c (ofSplitPlace E ι w hw (GeneralLinearGroup.diagonal fun _ ↦ Units.mk0 ϖ hϖ_ne) ^
        (-(n : ℤ))) = b ^ n) :
    vacuumSum c {w, conjPlace w} = (1 - a * b) / ((1 - a) * (1 - b)) := by
  let d : GL ι (w.adicCompletion E) := GeneralLinearGroup.diagonal fun _ ↦ Units.mk0 ϖ hϖ_ne
  let g_w : finiteAdelicUnitaryGroup E ι := ofSplitPlace E ι w hw d
  have hd_zpow (z : ℤ) : ((d ^ z : GL ι (w.adicCompletion E)) :
      Matrix ι ι (w.adicCompletion E)) default default = ϖ ^ z := by
    have hpow : d ^ z = GeneralLinearGroup.diagonal fun _ ↦ (Units.mk0 ϖ hϖ_ne) ^ z :=
      (map_zpow (GeneralLinearGroup.diagonal (R := w.adicCompletion E) (n := ι)) _ z).symm
    rw [hpow]
    simp [GeneralLinearGroup.diagonal]
  -- The map `z ↦ (g_w ^ z : G_f ⧸ K_{{w, conj w}})` is a bijection `ℤ → G_f ⧸ K_{{w, conj w}}`.
  let φ : ℤ → finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, conjPlace w} :=
    fun z ↦ ((g_w ^ z : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, conjPlace w})
  have hφ_bij : Function.Bijective φ := by
    constructor
    · -- Injectivity: if `g_w ^ (z₂ - z₁) ∈ K_{{w, conj w}}`, the diagonal entries of both
      -- it and its inverse have valuation `≤ 1`, forcing `z₂ - z₁ = 0`.
      intro z₁ z₂ hq
      have hmem : g_w ^ (z₂ - z₁) ∈ integralOn E ι {w, conjPlace w} := by
        have h0 := QuotientGroup.eq.1 hq
        rwa [← _root_.zpow_neg, ← _root_.zpow_add, neg_add_eq_sub] at h0
      rw [integralOn_pair_eq_comap_proj, Subgroup.mem_comap] at hmem
      have hmem' :=
        (GeneralLinearGroup.mem_range_map_subtype_iff (w.adicCompletionIntegers E).toSubring).1 hmem
      have hproj : proj E ι w (g_w ^ (z₂ - z₁)) = d ^ (z₂ - z₁) := by
        rw [map_zpow, proj_ofSplitPlace_self]
      have hle1 : Valued.v (ϖ ^ (z₂ - z₁)) ≤ 1 := by
        have := hmem'.1 default default
        rwa [hproj, hd_zpow] at this
      have hle2 : Valued.v (ϖ ^ (-(z₂ - z₁))) ≤ 1 := by
        have := hmem'.2 default default
        rwa [hproj, ← _root_.zpow_neg, hd_zpow] at this
      rw [map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_zero] at hle1 hle2
      have h1 : -(z₂ - z₁) ≤ 0 := by simpa [zsmul_eq_mul] using WithZero.exp_le_exp.1 hle1
      have h2 : z₂ - z₁ ≤ 0 := by simpa [zsmul_eq_mul] using WithZero.exp_le_exp.1 hle2
      omega
    · -- Surjectivity: the diagonal entry of `proj E ι w g` is nonzero of valuation
      -- `ϖ ^ m` for a unique `m : ℤ`, and then `g_w ^ (-m) * g ∈ K_{{w, conj w}}`.
      intro q
      induction q using QuotientGroup.induction_on with | H g => ?_
      set u := (((proj E ι w g : GL ι (w.adicCompletion E)) :
        Matrix ι ι (w.adicCompletion E)) default default)
      have hu_ne : u ≠ 0 := by
        intro hu0
        have h1 : (((proj E ι w g)⁻¹ : GL ι (w.adicCompletion E)) :
            Matrix ι ι (w.adicCompletion E)) *
            ((proj E ι w g : GL ι (w.adicCompletion E)) :
              Matrix ι ι (w.adicCompletion E)) = 1 :=
          congrArg Units.val (inv_mul_cancel (proj E ι w g))
        have h2 : (((proj E ι w g)⁻¹ : GL ι (w.adicCompletion E)) :
            Matrix ι ι (w.adicCompletion E)) default default * u = 1 := by
          simpa only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] using
            congrFun (congrFun h1 default) default
        rw [hu0, mul_zero] at h2
        exact zero_ne_one h2
      have hv_ne : Valued.v u ≠ 0 := (Valuation.ne_zero_iff _).2 hu_ne
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 hv_ne
      let m : ℤ := Multiplicative.toAdd k
      refine ⟨-m, ?_⟩
      refine QuotientGroup.eq.2 ?_
      rw [integralOn_pair_eq_comap_proj, Subgroup.mem_comap]
      have hval_u : Valued.v u = WithZero.exp m := by
        simpa [m, WithZero.exp] using hk.symm
      have hproj : proj E ι w ((g_w ^ (-m))⁻¹ * g) = d ^ m * proj E ι w g := by
        rw [map_mul, map_inv, map_zpow, proj_ofSplitPlace_self, ← _root_.zpow_neg, neg_neg]
      have hval_prod : Valued.v (ϖ ^ m * u) = 1 := by
        rw [map_mul, map_zpow₀, hϖ, hval_u, ← WithZero.exp_zsmul, ← WithZero.exp_add]
        simp
      have hval_inv : Valued.v ((ϖ ^ m * u)⁻¹) = 1 := by rw [map_inv₀, hval_prod, inv_one]
      have hentry : ((d ^ m * proj E ι w g : GL ι (w.adicCompletion E)) :
          Matrix ι ι (w.adicCompletion E)) default default = ϖ ^ m * u := by
        simp only [Units.val_mul, Matrix.mul_apply, Fintype.sum_unique, hd_zpow, u]
      refine (GeneralLinearGroup.mem_range_map_subtype_iff (w.adicCompletionIntegers E).toSubring).2
        ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [Unique.eq_default i, Unique.eq_default j, hproj, hentry]
        exact le_of_eq hval_prod
      · rw [Unique.eq_default i, Unique.eq_default j, hproj]
        have hdet : (((d ^ m * proj E ι w g)⁻¹ : GL ι (w.adicCompletion E)) :
            Matrix ι ι (w.adicCompletion E)) default default = (ϖ ^ m * u)⁻¹ := by
          have h1 : (((d ^ m * proj E ι w g)⁻¹ : GL ι (w.adicCompletion E)) :
              Matrix ι ι (w.adicCompletion E)) *
              ((d ^ m * proj E ι w g : GL ι (w.adicCompletion E)) :
                Matrix ι ι (w.adicCompletion E)) = 1 :=
            congrArg Units.val (inv_mul_cancel (d ^ m * proj E ι w g))
          have h2 : (((d ^ m * proj E ι w g)⁻¹ : GL ι (w.adicCompletion E)) :
              Matrix ι ι (w.adicCompletion E)) default default * (ϖ ^ m * u) = 1 := by
            have := congrFun (congrFun h1 default) default
            simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at this
            rwa [hentry] at this
          exact eq_inv_of_mul_eq_one_left h2
        rw [hdet]
        exact le_of_eq hval_inv
  -- Identify `c (cosetRep (φ z))` with `c (g_w ^ z)` and sum the two geometric series.
  have hS_sub : ({w, conjPlace w} : Set _) ⊆ {w, conjPlace w} ∪ conjPlace ⁻¹' {w, conjPlace w} :=
    Set.subset_union_left
  have hc_term (z : ℤ) : c (cosetRep (φ z)) = c (g_w ^ z) := by
    have hu : g_w ^ z ∈ supportedOn E ι ({w, conjPlace w} ∪ conjPlace ⁻¹' {w, conjPlace w}) :=
      zpow_mem (supportedOn_mono hS_sub (ofSplitPlace_mem_supportedOn hw d)) z
    have hk := inv_mul_cosetRep_mem hu
    have hrep : g_w ^ z * ((g_w ^ z)⁻¹ * cosetRep (φ z)) = cosetRep (φ z) :=
      mul_inv_cancel_left _ _
    calc c (cosetRep (φ z)) = c (g_w ^ z * ((g_w ^ z)⁻¹ * cosetRep (φ z))) :=
          congrArg c hrep.symm
      _ = c (g_w ^ z) := hc_right _ hk _ hu
  have h_sum_pos : Summable fun n : ℕ ↦ a ^ n := summable_geometric_of_norm_lt_one ha
  have h_sum_neg : Summable fun n : ℕ ↦ b ^ (n + 1) :=
    (summable_geometric_of_norm_lt_one hb).comp_injective Nat.succ_injective
  have hc_neg' (n : ℕ) : c (g_w ^ (-(n + 1 : ℤ))) = b ^ (n + 1) := by
    simpa [g_w, d] using hc_neg (n + 1)
  -- Split the sum over `ℤ` at `0` into the two geometric series in `a` and `b`.
  have h_eval : ∑' z : ℤ, c (g_w ^ z) = (∑' n : ℕ, a ^ n) + ∑' n : ℕ, b ^ (n + 1) := by
    rw [tsum_of_nat_of_neg_add_one (h_sum_pos.congr fun n ↦ (hc_pos n).symm)
      (h_sum_neg.congr fun n ↦ (hc_neg' n).symm)]
    congr 1
    · exact tsum_congr hc_pos
    · exact tsum_congr hc_neg'
  have ha1 : 1 - a ≠ 0 := sub_ne_zero.2 fun h ↦ by linarith [h ▸ norm_one (α := ℂ) ▸ ha]
  have hb1 : 1 - b ≠ 0 := sub_ne_zero.2 fun h ↦ by linarith [h ▸ norm_one (α := ℂ) ▸ hb]
  -- Rewrite `vacuumSum` along the bijection `φ`, evaluate both geometric series, and
  -- simplify to the closed form.
  rw [vacuumSum_def, ← (Equiv.ofBijective φ hφ_bij).tsum_eq,
    tsum_congr fun z ↦ by rw [Equiv.ofBijective_apply, hc_term], h_eval,
    tsum_geometric_of_norm_lt_one ha]
  have hb_shift : ∑' n : ℕ, b ^ (n + 1) = b * (1 - b)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_norm_lt_one hb]
  rw [hb_shift]
  field_simp [ha1, hb1]
  ring

end TauCeti.finiteAdelicUnitaryGroup

end
