/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.NormSum
public import TauCeti.RepresentationTheory.Compact.WeylCriterion
import TauCeti.RepresentationTheory.Continuous.Unitary.Eigenvalues

/-!
# Equidistribution in norm order from determinant Euler products

Following K. S. Kedlaya, *Notes on analytic number theory*, §§24.1–24.3, we write the
continuation of an Euler product as `(s - 1) ^ (-c) * M s`, with `M` analytic and nonzero
on the closed right half-plane starting at one. Thus a pole contributes a positive `c`.

`ContRepresentation.exists_character_eq_sum_and_det_eq_prod` gives the local roots for
`TauCeti.tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub`. This gives the character
asymptotic for arbitrary index sets. In a sequence sorted by norm, a bounded multiplicity
hypothesis controls the difference between a prefix and a complete norm cutoff. Dividing by
the scalar asymptotic and applying the compact-group Weyl criterion gives equidistribution.
-/

public section

open Filter MeasureTheory Finset
open scoped Topology BigOperators

namespace ContRepresentation

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The character sum up to norm `x` equals `c * x / log x + o(x / log x)`, where the
determinant Euler product has order `-c` at one and the scalar Euler product has a simple
pole. The indexing family need not be ordered. -/
theorem tendsto_finsum_character_mul_log_div_of_hasProd_det (π : ContRepresentation ℂ G V)
    (hπ : Continuous π) (hu : π.IsUnitary) {I : Type*} {x : I → G} {N : I → ℕ}
    (hN : ∀ i, N i ≠ 0)
    {M₀ : ℂ → ℂ} (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s)
    (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (LinearMap.det (1 - (N i : ℂ) ^ (-s) • (π (x i) : V →ₗ[ℂ] V)))⁻¹)
        ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun r : ℝ ↦ (∑ᶠ (i) (_ : (N i : ℝ) ≤ r), π.character hπ (x i)) *
      (Real.log r : ℂ) / r) atTop (𝓝 c) := by
  choose α hα hχ hdet using fun i ↦ π.exists_character_eq_sum_and_det_eq_prod hπ hu (x i)
  simp_rw [hχ]
  refine TauCeti.tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub hN
    (fun i j ↦ (hα i j).le) hM₀ hM₀0 hprod₀ hM hM0 ?_
  intro s hs
  simpa only [hdet] using hprod s hs

end ContRepresentation

namespace TauCeti

variable {N : ℕ → ℕ} {B : ℕ}

/-- At the norm of the first omitted index, completing the tie adds at most `B` terms. -/
theorem norm_finsum_sub_sum_range_le {E : Type*} [SeminormedAddCommGroup E]
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B))
    {f : ℕ → E} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) (n : ℕ) :
    ‖(∑ᶠ (i) (_ : (N i : ℝ) ≤ N n), f i) - ∑ i ∈ range n, f i‖ ≤ B * C := by
  let S := (range (n + B)).filter fun i ↦ N i ≤ N n
  have hmem (i : ℕ) : i ∈ S ↔ (N i : ℝ) ≤ N n := by
    simp only [S, mem_filter, mem_range, Nat.cast_le]
    exact and_iff_right_of_imp fun hi ↦ lt_of_not_ge fun h ↦ (hB n).not_ge ((hmono h).trans hi)
  have hsub : range n ⊆ S := fun i hi ↦ (hmem i).mpr (by
    exact_mod_cast hmono (mem_range.mp hi).le)
  have hcard : #(S \ range n) ≤ B := by
    rw [card_sdiff_of_subset hsub, card_range]
    have hle : #S ≤ n + B := (card_filter_le _ _).trans_eq (card_range _)
    omega
  have heq : (∑ᶠ (i) (_ : (N i : ℝ) ≤ N n), f i) = ∑ i ∈ S, f i := by
    rw [← finsum_mem_coe_finset]
    exact finsum_congr fun i ↦ by rw [mem_coe, hmem]
  rw [heq, ← sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ hf i).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ((norm_nonneg _).trans (hf 0))

/-- For bounded summands in norm order with bounded ties, the limiting constant in the
`x / log x` asymptotic is unchanged when passing from full norm cutoffs to prefixes. -/
theorem tendsto_sum_range_mul_log_div_of_monotone
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B))
    {f : ℕ → ℂ} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) {c : ℂ}
    (h : Tendsto (fun r : ℝ ↦ (∑ᶠ (i) (_ : (N i : ℝ) ≤ r), f i) * (Real.log r : ℂ) / r)
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (∑ i ∈ range n, f i) * (Real.log (N n) / (N n : ℂ))) atTop (𝓝 c) := by
  have hN : Tendsto N atTop atTop := by
    refine (tendsto_atTop_atTop_iff_of_monotone hmono).mpr fun b ↦ ?_
    induction b with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i + B, Nat.succ_le_of_lt (hi.trans_lt (hB i))⟩
  have hNr : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlog : Tendsto (fun n ↦ (Real.log (N n) : ℂ) / (N n : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hNr)
  have herr := isBoundedUnder_le_mul_tendsto_zero
    (f := fun n ↦ (∑ᶠ (i) (_ : (N i : ℝ) ≤ N n), f i) - ∑ i ∈ range n, f i)
    (isBoundedUnder_of ⟨B * C, norm_finsum_sub_sum_range_le hmono hB hf⟩) hlog
  simpa only [Function.comp_def, Complex.ofReal_natCast, sub_mul, mul_div_assoc,
    sub_sub_cancel, sub_zero] using (h.comp hNr).sub herr

end TauCeti

open TauCeti

variable {N : ℕ → ℕ} {B : ℕ} {M₀ : ℂ → ℂ}

/-- With bounded norm multiplicities, the prefix averages of a unitary character in norm
order converge to the negative of the order of its determinant Euler product at one. -/
theorem ContRepresentation.tendsto_expect_character_of_hasProd_det
    {G : Type*} [Monoid G] [TopologicalSpace G] {x : ℕ → G}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hu : π.IsUnitary)
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B)) (hN : ∀ i, N i ≠ 0)
    (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s) (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (LinearMap.det (1 - (N i : ℂ) ^ (-s) • (π (x i) : V →ₗ[ℂ] V)))⁻¹)
        ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun n ↦ 𝔼 i ∈ range n, π.character hπ (x i)) atTop (𝓝 c) := by
  have hχ := tendsto_sum_range_mul_log_div_of_monotone hmono hB
    (fun i ↦ π.norm_character_apply_le hπ hu (x i))
    (π.tendsto_finsum_character_mul_log_div_of_hasProd_det hπ hu hN hM₀ hM₀0 hprod₀ hM hM0 hprod)
  have hcount : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Real.log (N n) / (N n : ℂ))) atTop (𝓝 1) := by
    have h := tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub hN
      (α := fun _ (_ : Unit) ↦ (1 : ℂ)) (by simp) hM₀ hM₀0 hprod₀ hM₀ hM₀0 (c := 1)
      fun s hs ↦ by simpa using hprod₀ s hs
    simpa using tendsto_sum_range_mul_log_div_of_monotone hmono hB (f := fun _ ↦ 1)
      (fun _ ↦ le_refl ‖(1 : ℂ)‖) (by simpa using h : Tendsto _ _ (𝓝 (1 : ℂ)))
  have ht := hχ.div hcount one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hcount.eventually_ne one_ne_zero] with n hn
  rw [Pi.div_apply, mul_div_mul_right _ _ (right_ne_zero_of_mul hn), expect_eq_sum_div_card,
    card_range]

namespace TauCeti

/-- **Equidistribution from L-functions in norm order.** Suppose the scalar Euler product has
a simple pole at one and every nontrivial irreducible determinant product has order `-c m`
there, with the remaining factors analytic and nonvanishing on `1 ≤ re s`. For a nondecreasing
sequence of norms, `hB` says that at most `B` indices share a norm. The conjugacy classes
then equidistribute for Haar probability exactly when all these orders vanish. -/
theorem tendsto_expect_conjClasses_iff_of_hasProd_det
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {x : ℕ → G}
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B)) (hN : ∀ i, N i ≠ 0)
    (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s) (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {c : IrrepModel ℂ G → ℤ}
    (hprod : ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ →
      ∃ M : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) ∧
        (∀ s : ℂ, 1 ≤ s.re → M s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun i ↦ (LinearMap.det
            (1 - (N i : ℂ) ^ (-s) • (m.rep (x i)).toLinearMap))⁻¹) ((s - 1) ^ (-c m) * M s)) :
    (∀ f : C(ConjClasses G, ℂ),
      Tendsto (fun n ↦ 𝔼 i ∈ range n, f (ConjClasses.mk (x i))) atTop
        (𝓝 (∫ a, f a ∂(conjLaw G : Measure (ConjClasses G))))) ↔
    ∀ m : IrrepModel ℂ G, m.rep.toRepresentation ≠ Representation.trivial ℂ G _ → c m = 0 := by
  rw [tendsto_expect_conjClasses_iff range x
    ((eventually_gt_atTop 0).mono fun _ hn ↦ nonempty_range_iff.mpr hn.ne')]
  refine forall_congr' fun m ↦ forall_congr' fun hm ↦ ?_
  obtain ⟨M, hM, hM0, hp⟩ := hprod m hm
  have ht := m.rep.tendsto_expect_character_of_hasProd_det
    m.continuous_rep m.isUnitary hmono hB hN hM₀ hM₀0 hprod₀ hM hM0 hp
  exact ⟨fun h ↦ Int.cast_eq_zero.mp (tendsto_nhds_unique ht h), fun h ↦ by simpa [h] using ht⟩

end TauCeti
