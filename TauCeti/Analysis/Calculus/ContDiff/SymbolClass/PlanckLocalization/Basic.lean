/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Semiclassical
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Dyadic Planck-scale localization of semiclassical symbols

For a type `0 ≤ δ` and a parameter `h ∈ (0, 1]`, a symbol in `S^m_δ` may vary on the frequency
scale `h ^ δ ⟨ξ⟩`, where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`. This file cuts the frequency space `E`, a
finite-dimensional real inner product space, into pieces of exactly that size, and decomposes every
symbol accordingly.

The pieces are indexed by `p = (k, j) ∈ ℕ × ℤⁿ`, `n = dim E`, independently of `δ` and `h`. The
index `k` selects a dyadic shell `⟨ξ⟩ ≈ 2 ^ k` through the inhomogeneous Littlewood–Paley
partition `ψ₀, ψ₁, …` of a fixed bump function, and inside that shell the index `j` selects a cell
of the cubic lattice of spacing `r_k = h ^ δ 2 ^ k / (8 (√n + 1))` (`TauCeti.planckScale`), in the
coordinates of the standard orthonormal basis of `E`, through the smooth partition of unity
`TauCeti.latticeBump` by integer translates. The cutoff of index `p` is the product

`χ_p(ξ) = ψ_k(ξ) χ(r_k⁻¹ ξ - j)` (`TauCeti.planckCutoff`),

and its centre is the lattice point `ω_p = r_k j` (`TauCeti.planckCenter`). The cutoffs form a
smooth partition of unity of `E` (`TauCeti.hasSum_planckCutoff`), each supported in the ball
`U_p` of radius `h ^ δ ⟨ω_p⟩ / 2` about its centre (`TauCeti.planckBall`,
`TauCeti.tsupport_planckCutoff_subset_planckBall`); the weights `⟨ω_p⟩` of intersecting balls are
comparable (`TauCeti.one_add_norm_sq_planckCenter_le_of_mem_planckBall`), at most a fixed number of
cutoffs is nonzero at any point (`TauCeti.exists_card_filter_planckCutoff_ne_zero_le`), and only
finitely many meet a bounded set (`TauCeti.exists_finset_forall_planckCutoff_eq_zero`). As
families in `h`, the cutoffs lie in `S^0_δ` with seminorms bounded independently of the index
(`TauCeti.exists_semiclassicalSymbolSeminorm_planckCutoff_le`): a derivative of `ψ_k` costs
`2 ^ (-k) ≲ ⟨ξ⟩⁻¹` and a derivative of the lattice factor costs `r_k⁻¹ ≲ h ^ (-δ) ⟨ξ⟩⁻¹` on the
support of `ψ_k`.

For `0 < h ^ δ ≤ 1`, the balls with active cutoffs cover `E` (`TauCeti.exists_mem_planckBall`).
On these indices the centre weight is comparable to the dyadic size
(`TauCeti.two_pow_le_four_mul_sqrt_one_add_norm_sq_planckCenter`,
`TauCeti.sqrt_one_add_norm_sq_planckCenter_le_four_mul_two_pow`).

Every family `a ∈ S^m_δ` then decomposes as `a = ∑_p ⟨ω_p⟩ ^ m a_p` (`TauCeti.hasSum_planckPiece`)
with pieces `a_p = ⟨ω_p⟩ ^ (-m) χ_p a` (`TauCeti.planckPiece`) supported in `U_p` and bounded in
`S^0_δ` uniformly in `p`, each seminorm controlled by finitely many seminorms of `a`
(`TauCeti.exists_semiclassicalSymbolSeminorm_planckPiece_le`,
`TauCeti.IsSemiclassicalSymbol.planckPiece`). Such pieces are the input of the almost-orthogonality
arguments for the quantization of symbols of order zero. The factor `⟨ω_p⟩ ^ (-m)` is exchanged
for the order `m` because `⟨ξ⟩` and `⟨ω_p⟩` are comparable on `U_p`
(`TauCeti.symbolSeminorm_smul_le_of_tsupport_subset`,
`TauCeti.semiclassicalSymbolSeminorm_planckPiece_le`); the uniform bounds on the cutoffs then
enter through the Leibniz rule.

## References

* P. D. Nelson and A. Venkatesh, *The orbit method and analysis of automorphic forms*,
  Acta Math. 226 (2021), Definition 7.9 and Lemmas 7.10–7.12.
-/

public section

open Finset Metric Module Set
open scoped ContDiff ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The cutoffs -/

/-- The bump function with `rIn = 1` and `rOut = 2` whose inhomogeneous Littlewood–Paley partition
selects the dyadic shells of the Planck partition. -/
noncomputable def planckBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem planckBump_rIn : (planckBump (E := E)).rIn = 1 :=
  (rfl)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem planckBump_rOut : (planckBump (E := E)).rOut = 2 :=
  (rfl)

/-- The lattice spacing `r_k = h ^ δ 2 ^ k / (8 (√n + 1))` of the cutoffs in the `k`-th dyadic
shell, `n = dim E`. -/
noncomputable def planckScale (E : Type*) [AddCommGroup E] [Module ℝ E] (δ h : ℝ) (k : ℕ) : ℝ :=
  h ^ δ * 2 ^ k / (8 * (√(finrank ℝ E) + 1))

/-- The centre `ω_p = r_k j` of the Planck cutoff of index `p = (k, j)`, in the coordinates of the
standard orthonormal basis of `E`. -/
noncomputable def planckCenter (δ : ℝ) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ) : E :=
  (stdOrthonormalBasis ℝ E).repr.symm (planckScale E δ h p.1 • latticePoint p.2)

/-- The **Planck cutoff** `χ_p(ξ) = ψ_k(ξ) χ(r_k⁻¹ ξ - j)` of index `p = (k, j)`: the `k`-th piece
of the inhomogeneous Littlewood–Paley partition of `TauCeti.planckBump` times the translate to
`j` of the lattice bump `TauCeti.latticeBump`, rescaled by the spacing `r_k` of
`TauCeti.planckScale`, in the coordinates of the standard orthonormal basis of `E`. -/
noncomputable def planckCutoff (δ : ℝ) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ) (ξ : E) : ℝ :=
  (planckBump (E := E)).inhomogeneousLittlewoodPaley p.1 ξ *
    latticeBump (finrank ℝ E)
      ((planckScale E δ h p.1)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ - latticePoint p.2)

/-- The **Planck ball** `U_p`: the closed ball of radius `h ^ δ ⟨ω_p⟩ / 2` about the centre
`ω_p = TauCeti.planckCenter δ p h`, which, when `0 < h ^ δ ≤ 1`, contains the support of the cutoff
of index `p` (`TauCeti.tsupport_planckCutoff_subset_planckBall`). -/
noncomputable def planckBall (δ : ℝ) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ) : Set E :=
  closedBall (planckCenter δ p h) (h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) / 2)

theorem planckCutoff_def (δ : ℝ) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ) (ξ : E) :
    planckCutoff δ p h ξ = (planckBump (E := E)).inhomogeneousLittlewoodPaley p.1 ξ *
      latticeBump (finrank ℝ E)
        ((planckScale E δ h p.1)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ - latticePoint p.2) :=
  (rfl)

theorem planckCenter_def (δ : ℝ) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ) :
    planckCenter δ p h =
      (stdOrthonormalBasis ℝ E).repr.symm (planckScale E δ h p.1 • latticePoint p.2) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
theorem planckScale_def (δ h : ℝ) (k : ℕ) :
    planckScale E δ h k = h ^ δ * 2 ^ k / (8 * (√(finrank ℝ E) + 1)) :=
  (rfl)

@[simp]
theorem mem_planckBall_iff {δ : ℝ} {p : ℕ × (Fin (finrank ℝ E) → ℤ)} {h : ℝ} {ξ : E} :
    ξ ∈ planckBall δ p h ↔
      ‖ξ - planckCenter δ p h‖ ≤ h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) / 2 :=
  mem_closedBall_iff_norm

omit [FiniteDimensional ℝ E] in
theorem planckScale_pos {δ h : ℝ} (hpos : 0 < h ^ δ) (k : ℕ) : 0 < planckScale E δ h k := by
  rw [planckScale_def]
  positivity

/-- The lattice factor `ξ ↦ χ(r_k⁻¹ ξ - j)` of the Planck cutoff of index `(k, j)`. -/
private noncomputable def planckLatticeFactor (δ : ℝ) (k : ℕ) (j : Fin (finrank ℝ E) → ℤ)
    (h : ℝ) (ξ : E) : ℝ :=
  latticeBump (finrank ℝ E)
    ((planckScale E δ h k)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ - latticePoint j)

private theorem planckLatticeFactor_def (δ : ℝ) (k : ℕ) (j : Fin (finrank ℝ E) → ℤ) (h : ℝ)
    (ξ : E) : planckLatticeFactor δ k j h ξ = latticeBump (finrank ℝ E)
      ((planckScale E δ h k)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ - latticePoint j) :=
  (rfl)

/-- A Planck cutoff is a Littlewood–Paley piece times a lattice factor. -/
private theorem planckCutoff_eq_mul (δ : ℝ) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ) :
    planckCutoff δ p h = fun ξ ↦ (planckBump (E := E)).inhomogeneousLittlewoodPaley p.1 ξ *
      planckLatticeFactor δ p.1 p.2 h ξ :=
  funext fun ξ ↦ by rw [planckCutoff_def, planckLatticeFactor_def]

/-- A Planck cutoff is nonzero exactly where both its Littlewood–Paley piece and its lattice
factor are. -/
private theorem planckCutoff_ne_zero_iff {δ : ℝ} {p : ℕ × (Fin (finrank ℝ E) → ℤ)} {h : ℝ}
    {ξ : E} : planckCutoff δ p h ξ ≠ 0 ↔
      (planckBump (E := E)).inhomogeneousLittlewoodPaley p.1 ξ ≠ 0 ∧ latticeBump (finrank ℝ E)
        ((planckScale E δ h p.1)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ - latticePoint p.2) ≠ 0 := by
  rw [planckCutoff_def, mul_ne_zero_iff]

/-- The lattice factor of a Planck cutoff is smooth. -/
private theorem contDiff_planckLatticeFactor {n : ℕ∞} (δ : ℝ) (k : ℕ)
    (j : Fin (finrank ℝ E) → ℤ) (h : ℝ) : ContDiff ℝ n (planckLatticeFactor (E := E) δ k j h) := by
  rw [funext (planckLatticeFactor_def δ k j h)]
  exact (contDiff_latticeBump_sub j).comp <|
    (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.const_smul
      _

/-- The Planck cutoffs are smooth. -/
theorem contDiff_planckCutoff {n : ℕ∞} (δ : ℝ) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ) :
    ContDiff ℝ n (planckCutoff δ p h) := by
  rw [planckCutoff_eq_mul]
  exact (planckBump.contDiff_inhomogeneousLittlewoodPaley p.1).mul
    (contDiff_planckLatticeFactor δ p.1 p.2 h)

/-! ### Finiteness and the partition of unity -/

/-- **Local finiteness.** Only finitely many Planck cutoffs meet a bounded set. -/
theorem exists_finset_forall_planckCutoff_eq_zero (δ h : ℝ) {K : Set E}
    (hK : Bornology.IsBounded K) :
    ∃ P : Finset (ℕ × (Fin (finrank ℝ E) → ℤ)), ∀ p ∉ P, ∀ ξ ∈ K, planckCutoff δ p h ξ = 0 := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
  -- In each shell `k ≤ N`, finitely many lattice translates meet the rescaled image of `K`.
  choose T hT using fun k : ℕ ↦ exists_finset_forall_latticeBump_sub_eq_zero
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (r := |(planckScale E δ h k)⁻¹| * R))
  refine ⟨range (N + 1) ×ˢ (range (N + 1)).biUnion T, fun p hp ξ hξ ↦ ?_⟩
  have hξR : ‖ξ‖ ≤ R := mem_closedBall_zero_iff.1 (hR hξ)
  rw [planckCutoff_def]
  by_cases hk : p.1 < N + 1
  · refine mul_eq_zero_of_right _ (hT p.1 _ ?_ p.2 fun hj ↦ hp ?_)
    · rw [mem_closedBall_zero_iff, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      gcongr
    · exact mem_product.2 ⟨mem_range.2 hk, mem_biUnion.2 ⟨p.1, mem_range.2 hk, hj⟩⟩
  · refine mul_eq_zero_of_left (planckBump.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le
      (N := N) (by omega) ?_) _
    rw [planckBump_rIn, mul_one]
    linarith

/-- **The Planck cutoffs form a partition of unity:** `∑_p χ_p(ξ) = 1` for every `ξ`. Only finitely
many terms are nonzero, by `TauCeti.exists_finset_forall_planckCutoff_eq_zero`. -/
theorem hasSum_planckCutoff (δ h : ℝ) (ξ : E) :
    HasSum (fun p : ℕ × (Fin (finrank ℝ E) → ℤ) ↦ planckCutoff δ p h ξ) 1 := by
  obtain ⟨P, hP⟩ := exists_finset_forall_planckCutoff_eq_zero δ h
    (Bornology.isBounded_singleton (x := ξ))
  have hsum : HasSum (fun p : ℕ × (Fin (finrank ℝ E) → ℤ) ↦ planckCutoff δ p h ξ)
      (∑' p, planckCutoff δ p h ξ) :=
    (hasSum_sum_of_ne_finset_zero fun p hp ↦ hP p hp ξ rfl).summable.hasSum
  -- Summing over the lattice index first leaves the Littlewood–Paley partition.
  have hfib : HasSum (fun k ↦ (planckBump (E := E)).inhomogeneousLittlewoodPaley k ξ)
      (∑' p, planckCutoff δ p h ξ) :=
    hsum.prod_fiberwise fun k ↦ by
      simpa only [planckCutoff_def, mul_one] using (hasSum_latticeBump_sub
        ((planckScale E δ h k)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ)).mul_left
          ((planckBump (E := E)).inhomogeneousLittlewoodPaley k ξ)
  rwa [hfib.unique (planckBump.hasSum_inhomogeneousLittlewoodPaley ξ)] at hsum

open Classical in
/-- **Bounded overlap.** There is `N`, depending only on `E`, such that at every point at most `N`
Planck cutoffs are nonzero, for every type `δ`, parameter `h` and finite set of indices. -/
theorem exists_card_filter_planckCutoff_ne_zero_le :
    ∃ N : ℕ, ∀ (δ h : ℝ) (s : Finset (ℕ × (Fin (finrank ℝ E) → ℤ))) (ξ : E),
      #{p ∈ s | planckCutoff δ p h ξ ≠ 0} ≤ N := by
  obtain ⟨L, hL⟩ := (planckBump (E := E)).exists_card_filter_inhomogeneousLittlewoodPaley_ne_zero_le
  refine ⟨3 ^ finrank ℝ E * L, fun δ h s ξ ↦ ?_⟩
  set t := {p ∈ s | planckCutoff δ p h ξ ≠ 0}
  have hmem {p} (hp : p ∈ t) := planckCutoff_ne_zero_iff.1 (mem_filter.1 hp).2
  refine (card_le_mul_card_image (f := Prod.fst) t _ fun k _ ↦ ?_).trans (Nat.mul_le_mul_left _ ?_)
  · -- In a fixed shell, the lattice indices form a set of overlapping lattice translates.
    refine (card_le_card_of_injOn Prod.snd (t := {j ∈ s.image Prod.snd |
      (planckScale E δ h k)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ - latticePoint j ∈
        tsupport (latticeBump (finrank ℝ E))}) (fun p hp ↦ ?_) ?_).trans
      (card_filter_sub_latticePoint_mem_tsupport_le _ _)
    · obtain ⟨hpt, rfl⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 hpt).1,
        subset_tsupport _ (hmem hpt).2⟩
    · intro p hp q hq hpq
      exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) hpq
  · refine (card_le_card fun k hk ↦ ?_).trans (hL (s.image Prod.fst) ξ)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
    exact mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 hp).1, (hmem hp).1⟩

/-! ### Supports -/

/-- Where the cutoff of index `p = (k, j)` is nonzero, `ξ` lies within `h ^ δ 2 ^ k / 8` of the
centre `ω_p`. -/
theorem norm_sub_planckCenter_le {δ h : ℝ} (hpos : 0 < h ^ δ) {p : ℕ × (Fin (finrank ℝ E) → ℤ)}
    {ξ : E} (hξ : planckCutoff δ p h ξ ≠ 0) : ‖ξ - planckCenter δ p h‖ ≤ h ^ δ * 2 ^ p.1 / 8 := by
  have hr := planckScale_pos (E := E) hpos p.1
  have hlat := mem_closedBall_iff_norm.1
    (mem_closedBall_of_latticeBump_sub_ne_zero (planckCutoff_ne_zero_iff.1 hξ).2)
  have hsub : (stdOrthonormalBasis ℝ E).repr ξ - planckScale E δ h p.1 • latticePoint p.2 =
      planckScale E δ h p.1 • ((planckScale E δ h p.1)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ -
        latticePoint p.2) := by
    rw [smul_sub, smul_inv_smul₀ hr.ne']
  calc ‖ξ - planckCenter δ p h‖
      = planckScale E δ h p.1 *
          ‖(planckScale E δ h p.1)⁻¹ • (stdOrthonormalBasis ℝ E).repr ξ - latticePoint p.2‖ := by
        rw [planckCenter_def, ← (stdOrthonormalBasis ℝ E).repr.norm_map, map_sub,
          LinearIsometryEquiv.apply_symm_apply, hsub, norm_smul, Real.norm_of_nonneg hr.le]
    _ ≤ planckScale E δ h p.1 * √(finrank ℝ E) := by gcongr
    _ ≤ h ^ δ * 2 ^ p.1 / 8 := by
        rw [planckScale_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 0 ≤ h ^ δ * 2 ^ p.1 := by positivity
        nlinarith [Real.sqrt_nonneg (finrank ℝ E : ℝ)]

/-- Where the cutoff of index `p = (k, j)` is nonzero, the dyadic size `2 ^ k` is at most four
times the weight `⟨ω_p⟩` of the centre, when `0 < h ^ δ ≤ 1`. -/
theorem two_pow_le_four_mul_sqrt_one_add_norm_sq_planckCenter {δ h : ℝ} (hpos : 0 < h ^ δ)
    (hδ1 : h ^ δ ≤ 1) {p : ℕ × (Fin (finrank ℝ E) → ℤ)} {ξ : E} (hξ : planckCutoff δ p h ξ ≠ 0) :
    (2 : ℝ) ^ p.1 ≤ 4 * √(1 + ‖planckCenter δ p h‖ ^ 2) := by
  have hdist := norm_sub_planckCenter_le hpos hξ
  have hω : ‖planckCenter δ p h‖ ≤ √(1 + ‖planckCenter δ p h‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hone : 1 ≤ √(1 + ‖planckCenter δ p h‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  rcases p with ⟨_ | k, j⟩
  · rw [pow_zero]
    linarith
  · -- In the shell `k + 1` the point has norm at least `2 ^ k`.
    have hψ := (planckCutoff_ne_zero_iff.1 hξ).1
    have hk := (planckBump.tsupport_inhomogeneousLittlewoodPaley_succ_subset k
      (subset_tsupport _ hψ)).1
    rw [planckBump_rIn, mul_one] at hk
    have htri := norm_le_norm_add_norm_sub' ξ (planckCenter δ (k + 1, j) h)
    simp only [pow_succ (2 : ℝ) k] at hdist ⊢
    have h2 : h ^ δ * (2 ^ k * 2) / 8 ≤ 2 ^ k / 4 := by
      have : (0 : ℝ) ≤ 2 ^ k := by positivity
      nlinarith
    linarith

/-- On an occupied shell, the weight of the centre is bounded by four times the dyadic
size. Together with `two_pow_le_four_mul_sqrt_one_add_norm_sq_planckCenter` this compares
the lattice spacing with the ball radius. -/
theorem sqrt_one_add_norm_sq_planckCenter_le_four_mul_two_pow {δ h : ℝ}
    {p : ℕ × (Fin (finrank ℝ E) → ℤ)} (hpos : 0 < h ^ δ)
    (hδ : h ^ δ ≤ 1) {ξ : E} (hp : planckCutoff δ p h ξ ≠ 0) :
    √(1 + ‖planckCenter δ p h‖ ^ 2) ≤ 4 * 2 ^ p.1 := by
  have hd := norm_sub_planckCenter_le hpos hp
  rw [planckCutoff_def, mul_ne_zero_iff] at hp
  have hx := mem_closedBall_zero_iff.1
    (planckBump.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall p.1
      (subset_tsupport _ hp.1))
  rw [planckBump_rOut] at hx
  have hpow : (1 : ℝ) ≤ 2 ^ p.1 := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 1 + ‖planckCenter δ p h‖ := sqrt_one_add_norm_sq_le _
    _ ≤ _ := by
      linarith [norm_le_norm_add_norm_sub ξ (planckCenter δ p h),
        mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 ^ p.1) hδ]

/-- **The Planck cutoffs are supported in the Planck balls**: when `0 < h ^ δ ≤ 1`, the cutoff of
index `p` is supported in the ball of radius `h ^ δ ⟨ω_p⟩ / 2` about `ω_p`. -/
theorem tsupport_planckCutoff_subset_planckBall {δ h : ℝ} (hpos : 0 < h ^ δ) (hδ1 : h ^ δ ≤ 1)
    (p : ℕ × (Fin (finrank ℝ E) → ℤ)) : tsupport (planckCutoff δ p h) ⊆ planckBall δ p h := by
  refine closure_minimal (fun ξ hξ ↦ mem_planckBall_iff.2 ?_) isClosed_closedBall
  have h4 := two_pow_le_four_mul_sqrt_one_add_norm_sq_planckCenter hpos hδ1 hξ
  calc ‖ξ - planckCenter δ p h‖ ≤ h ^ δ * 2 ^ p.1 / 8 := norm_sub_planckCenter_le hpos hξ
    _ ≤ h ^ δ * (4 * √(1 + ‖planckCenter δ p h‖ ^ 2)) / 8 := by gcongr
    _ = h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) / 2 := by ring

/-- Every frequency belongs to a Planck ball whose cutoff is nonzero there. -/
theorem exists_mem_planckBall {δ h : ℝ} (hpos : 0 < h ^ δ) (hδ : h ^ δ ≤ 1)
    (x : E) :
    ∃ p, planckCutoff δ p h x ≠ 0 ∧ x ∈ planckBall δ p h := by
  by_contra! hnone
  have hz : ∀ p, planckCutoff δ p h x = 0 := by
    intro p
    by_contra hp
    exact hnone p hp (tsupport_planckCutoff_subset_planckBall hpos hδ p (subset_tsupport _ hp))
  simpa [hz] using (hasSum_planckCutoff δ h x).tsum_eq

/-- When `h ^ δ ≤ 1`, a point of a Planck ball lies within `⟨ω_p⟩ / 2` of its centre, where the
weights `⟨ξ⟩` and `⟨ω_p⟩` are comparable (`TauCeti.one_add_norm_sq_le_four_mul_of_norm_sub_le`). -/
theorem norm_sub_planckCenter_le_of_mem_planckBall {δ h : ℝ} (hδ1 : h ^ δ ≤ 1)
    {p : ℕ × (Fin (finrank ℝ E) → ℤ)} {ξ : E} (hξ : ξ ∈ planckBall δ p h) :
    ‖ξ - planckCenter δ p h‖ ≤ √(1 + ‖planckCenter δ p h‖ ^ 2) / 2 := by
  refine (mem_planckBall_iff.1 hξ).trans ?_
  gcongr
  exact mul_le_of_le_one_left (by positivity) hδ1

/-- **Comparable weights on intersecting Planck balls**: when `h ^ δ ≤ 1`, if the balls of indices
`p` and `q` meet, then `⟨ω_p⟩ ^ 2 ≤ 16 ⟨ω_q⟩ ^ 2`. -/
theorem one_add_norm_sq_planckCenter_le_of_mem_planckBall {δ h : ℝ} (hδ1 : h ^ δ ≤ 1)
    {p q : ℕ × (Fin (finrank ℝ E) → ℤ)} {ξ : E} (hp : ξ ∈ planckBall δ p h)
    (hq : ξ ∈ planckBall δ q h) :
    1 + ‖planckCenter δ p h‖ ^ 2 ≤ 16 * (1 + ‖planckCenter δ q h‖ ^ 2) := by
  have h₁ := (one_add_norm_sq_le_four_mul_of_norm_sub_le
    (norm_sub_planckCenter_le_of_mem_planckBall hδ1 hp)).2
  have h₂ := (one_add_norm_sq_le_four_mul_of_norm_sub_le
    (norm_sub_planckCenter_le_of_mem_planckBall hδ1 hq)).1
  linarith

/-! ### Symbol estimates for the cutoffs -/

/-- The derivatives of the lattice factor `ξ ↦ χ(r_k⁻¹ ξ - j)` of a Planck cutoff cost a factor
`r_k⁻¹` each, uniformly in `j`. -/
private theorem norm_iteratedFDeriv_planckLatticeFactor_le {i : ℕ} {B : ℝ}
    (hB : ∀ (j : Fin (finrank ℝ E) → ℤ) y,
      ‖iteratedFDeriv ℝ i (fun y ↦ latticeBump (finrank ℝ E) (y - latticePoint j)) y‖ ≤ B)
    {δ h : ℝ} (hh : 0 < h) (k : ℕ) (j : Fin (finrank ℝ E) → ℤ) (ξ : E) :
    ‖iteratedFDeriv ℝ i (planckLatticeFactor δ k j h) ξ‖ ≤ (planckScale E δ h k)⁻¹ ^ i * B := by
  have hr := planckScale_pos (E := E) (Real.rpow_pos_of_pos hh δ) k
  have hcomp := (stdOrthonormalBasis ℝ E).repr.norm_iteratedFDeriv_comp_right
    (fun y ↦ latticeBump (finrank ℝ E) ((planckScale E δ h k)⁻¹ • y - latticePoint j)) ξ i
  rw [Function.comp_def] at hcomp
  rw [funext (planckLatticeFactor_def δ k j h), hcomp,
    iteratedFDeriv_comp_const_smul (f := fun y ↦ latticeBump (finrank ℝ E) (y - latticePoint j))
      _ (contDiff_latticeBump_sub j), norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  gcongr
  exact hB j _

/-- On the shell where `⟨ξ⟩ ≤ c₀ 2 ^ k`, each derivative of the lattice factor of a Planck cutoff in
the `k`-th shell costs at most `8 (√n + 1) c₀ h ^ (-δ) ⟨ξ⟩⁻¹`. -/
private theorem pow_mul_pow_mul_norm_iteratedFDeriv_planckLatticeFactor_le {i k : ℕ}
    {B c₀ δ h : ℝ}
    (hB : ∀ (j : Fin (finrank ℝ E) → ℤ) y,
      ‖iteratedFDeriv ℝ i (fun y ↦ latticeBump (finrank ℝ E) (y - latticePoint j)) y‖ ≤ B)
    (hh : 0 < h) (j : Fin (finrank ℝ E) → ℤ) {ξ : E} (hW : √(1 + ‖ξ‖ ^ 2) ≤ c₀ * 2 ^ k) :
    (h ^ δ) ^ i * (√(1 + ‖ξ‖ ^ 2) ^ i * ‖iteratedFDeriv ℝ i (planckLatticeFactor δ k j h) ξ‖) ≤
      (8 * (√(finrank ℝ E) + 1) * c₀) ^ i * B := by
  have hr := planckScale_pos (E := E) (Real.rpow_pos_of_pos hh δ) k
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB j 0)
  have hrt : h ^ δ * (planckScale E δ h k)⁻¹ = 8 * (√(finrank ℝ E) + 1) / 2 ^ k := by
    rw [planckScale_def]
    have : 0 < h ^ δ := Real.rpow_pos_of_pos hh δ
    field_simp
  have hle : h ^ δ * √(1 + ‖ξ‖ ^ 2) * (planckScale E δ h k)⁻¹ ≤ 8 * (√(finrank ℝ E) + 1) * c₀ := by
    rw [mul_right_comm, hrt]
    calc 8 * (√(finrank ℝ E) + 1) / 2 ^ k * √(1 + ‖ξ‖ ^ 2)
        ≤ 8 * (√(finrank ℝ E) + 1) / 2 ^ k * (c₀ * 2 ^ k) := by gcongr
      _ = 8 * (√(finrank ℝ E) + 1) * c₀ := by field_simp
  calc (h ^ δ) ^ i * (√(1 + ‖ξ‖ ^ 2) ^ i * ‖iteratedFDeriv ℝ i _ ξ‖)
      ≤ (h ^ δ) ^ i * (√(1 + ‖ξ‖ ^ 2) ^ i * ((planckScale E δ h k)⁻¹ ^ i * B)) := by
        gcongr
        exact norm_iteratedFDeriv_planckLatticeFactor_le hB hh k j ξ
    _ = (h ^ δ * √(1 + ‖ξ‖ ^ 2) * (planckScale E δ h k)⁻¹) ^ i * B := by ring
    _ ≤ (8 * (√(finrank ℝ E) + 1) * c₀) ^ i * B := by gcongr

/-- One term of the Leibniz expansion of `D^i χ_p`, `p = (k, j)`: the weight `h ^ (δ i) ⟨ξ⟩ ^ i`
splits between `D^l ψ_k`, which costs `⟨ξ⟩⁻¹` per derivative, and the derivative of degree `i - l`
of the lattice factor, which costs `h ^ (-δ) ⟨ξ⟩⁻¹` per derivative on the support of `ψ_k`. -/
private theorem pow_mul_pow_mul_norm_iteratedFDeriv_mul_le {i l k : ℕ} (hl : l ≤ i)
    {c₀ Bψ Bχ δ h : ℝ} (hc₀0 : 0 ≤ c₀)
    (hc₀ : ∀ ξ ∈ tsupport ((planckBump (E := E)).inhomogeneousLittlewoodPaley k),
      √(1 + ‖ξ‖ ^ 2) ≤ c₀ * 2 ^ k)
    (hBψ : ∀ ξ, ‖iteratedFDeriv ℝ l ((planckBump (E := E)).inhomogeneousLittlewoodPaley k) ξ‖ *
      √(1 + ‖ξ‖ ^ 2) ^ l ≤ Bψ)
    (hBχ : ∀ (j : Fin (finrank ℝ E) → ℤ) y,
      ‖iteratedFDeriv ℝ (i - l) (fun y ↦ latticeBump (finrank ℝ E) (y - latticePoint j)) y‖ ≤ Bχ)
    (hδ : 0 ≤ δ) (h0 : 0 < h) (h1 : h ≤ 1) (j : Fin (finrank ℝ E) → ℤ) (ξ : E) :
    (h ^ δ) ^ i * (√(1 + ‖ξ‖ ^ 2) ^ i *
      (‖iteratedFDeriv ℝ l ((planckBump (E := E)).inhomogeneousLittlewoodPaley k) ξ‖ *
        ‖iteratedFDeriv ℝ (i - l) (planckLatticeFactor δ k j h) ξ‖)) ≤
      Bψ * ((8 * (√(finrank ℝ E) + 1) * c₀) ^ (i - l) * Bχ) := by
  have hBψ0 : 0 ≤ Bψ := (by positivity : (0 : ℝ) ≤ _).trans (hBψ 0)
  have hBχ0 : 0 ≤ Bχ := (norm_nonneg _).trans (hBχ j 0)
  by_cases hξ : ξ ∈ tsupport ((planckBump (E := E)).inhomogeneousLittlewoodPaley k)
  · have hg := pow_mul_pow_mul_norm_iteratedFDeriv_planckLatticeFactor_le (δ := δ) hBχ h0 j
      (hc₀ ξ hξ)
    have htl : (h ^ δ) ^ l ≤ 1 := pow_le_one₀ (by positivity) (Real.rpow_le_one h0.le h1 hδ)
    have hψ := hBψ ξ
    calc _ = (h ^ δ) ^ l *
          (‖iteratedFDeriv ℝ l ((planckBump (E := E)).inhomogeneousLittlewoodPaley k) ξ‖ *
            √(1 + ‖ξ‖ ^ 2) ^ l) * ((h ^ δ) ^ (i - l) * (√(1 + ‖ξ‖ ^ 2) ^ (i - l) *
              ‖iteratedFDeriv ℝ (i - l) (planckLatticeFactor δ k j h) ξ‖)) := by
          rw [← pow_mul_pow_sub (h ^ δ) hl, ← pow_mul_pow_sub √(1 + ‖ξ‖ ^ 2) hl]
          ring
      _ ≤ 1 * Bψ * ((8 * (√(finrank ℝ E) + 1) * c₀) ^ (i - l) * Bχ) := by gcongr
      _ = Bψ * ((8 * (√(finrank ℝ E) + 1) * c₀) ^ (i - l) * Bχ) := by rw [one_mul]
  · rw [Function.notMem_support.1 fun h ↦ hξ (support_iteratedFDeriv_subset l h), norm_zero,
      zero_mul, mul_zero, mul_zero]
    positivity

/-- **The Planck cutoffs are uniformly in `S^0_δ`.** For every degree `i` there is a constant `C`,
depending only on `i` and `E`, bounding the seminorm of degree `i` of the family
`h ↦ χ_p` over `h ∈ (0, 1]`, for every type `δ ≥ 0` and every index `p`. -/
theorem exists_semiclassicalSymbolSeminorm_planckCutoff_le (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ p : ℕ × (Fin (finrank ℝ E) → ℤ),
      semiclassicalSymbolSeminorm (Ioc 0 1) δ 0 i (planckCutoff δ p) ≤ ENNReal.ofReal C := by
  obtain ⟨c₀, hc₀0, hc₀⟩ :=
    ContDiffBump.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley
      (planckBump (E := E)) 1
  choose Bψ hBψ0 hBψ using
    (planckBump (E := E)).exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_mul_rpow_le
  choose Bχ hBχ using exists_norm_iteratedFDeriv_latticeBump_sub_le (n := finrank ℝ E)
  have hBχ0 (l : ℕ) : 0 ≤ Bχ l := (norm_nonneg _).trans (hBχ l 0 0)
  have hsqrt (ξ : E) (t : ℝ) : (1 + ‖ξ‖ ^ 2) ^ (t / 2) = √(1 + ‖ξ‖ ^ 2) ^ t :=
    Real.rpow_div_two_eq_sqrt _ (by positivity)
  refine ⟨∑ l ∈ range (i + 1), (i.choose l : ℝ) *
      (Bψ l * ((8 * (√(finrank ℝ E) + 1) * c₀) ^ (i - l) * Bχ (i - l))),
    sum_nonneg fun l _ ↦ by have := hBψ0 l; have := hBχ0 (i - l); positivity,
    fun δ hδ p ↦ semiclassicalSymbolSeminorm_le_ofReal fun h hh ξ ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hh
  rw [sub_zero, hsqrt, Real.rpow_natCast, Real.rpow_mul_natCast h0.le, planckCutoff_eq_mul]
  -- Expand by the Leibniz rule and bound each term.
  have hleib := norm_iteratedFDeriv_mul_le (n := i)
    ((planckBump (E := E)).contDiff_inhomogeneousLittlewoodPaley (n := ⊤) p.1)
    (contDiff_planckLatticeFactor (n := ⊤) δ p.1 p.2 h) ξ (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleib (by positivity))
    (by positivity)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun l hl ↦ ?_
  have hterm := pow_mul_pow_mul_norm_iteratedFDeriv_mul_le (Nat.lt_succ_iff.1 (mem_range.1 hl))
    hc₀0 (fun ξ hξ ↦ by simpa only [hsqrt, Real.rpow_one] using hc₀ p.1 ξ hξ)
    (fun ξ ↦ by simpa only [hsqrt, Real.rpow_natCast] using hBψ l p.1 ξ) (hBχ (i - l)) hδ h0 h1
    p.2 ξ
  calc _ = (i.choose l : ℝ) * ((h ^ δ) ^ i * (√(1 + ‖ξ‖ ^ 2) ^ i *
        (‖iteratedFDeriv ℝ l ((planckBump (E := E)).inhomogeneousLittlewoodPaley p.1) ξ‖ *
          ‖iteratedFDeriv ℝ (i - l) (planckLatticeFactor δ p.1 p.2 h) ξ‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)

/-- For `0 ≤ δ`, each Planck cutoff, as a family over `h ∈ (0, 1]`, lies in `S^0_δ`. -/
theorem isSemiclassicalSymbol_planckCutoff {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    IsSemiclassicalSymbol (Ioc 0 1) δ 0 (planckCutoff δ p) :=
  isSemiclassicalSymbol_def.2 ⟨fun h _ ↦ contDiff_planckCutoff δ p h, fun i ↦
    let ⟨_, _, hC⟩ := exists_semiclassicalSymbolSeminorm_planckCutoff_le (E := E) i
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC hδ p)⟩

/-! ### Planck pieces of a symbol -/

/-- The **Planck piece** `a_p = ⟨ω_p⟩ ^ (-m) χ_p a` of index `p` of a family of symbols `a`, as a
family in the parameter `h`. A family in `S^m_δ` is the sum `∑_p ⟨ω_p⟩ ^ m a_p`
(`TauCeti.hasSum_planckPiece`) of pieces bounded in `S^0_δ`
(`TauCeti.exists_semiclassicalSymbolSeminorm_planckPiece_le`). -/
noncomputable def planckPiece (δ m : ℝ) (a : ℝ → E → F) (p : ℕ × (Fin (finrank ℝ E) → ℤ))
    (h : ℝ) (ξ : E) : F :=
  ((1 + ‖planckCenter δ p h‖ ^ 2) ^ (-m / 2) * planckCutoff δ p h ξ) • a h ξ

theorem planckPiece_def (δ m : ℝ) (a : ℝ → E → F) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) (h : ℝ)
    (ξ : E) : planckPiece δ m a p h ξ =
      ((1 + ‖planckCenter δ p h‖ ^ 2) ^ (-m / 2) * planckCutoff δ p h ξ) • a h ξ :=
  (rfl)

/-- The Planck pieces of a family of smooth maps are smooth. -/
theorem contDiff_planckPiece {n : ℕ∞} (δ m : ℝ) {a : ℝ → E → F} {h : ℝ}
    (ha : ContDiff ℝ n (a h)) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    ContDiff ℝ n (planckPiece δ m a p h) := by
  rw [funext (planckPiece_def δ m a p h)]
  exact (contDiff_const.mul (contDiff_planckCutoff δ p h)).smul ha

/-- **The Planck pieces are supported in the Planck balls**: when `0 < h ^ δ ≤ 1`, the piece of
index `p` is supported in the ball of radius `h ^ δ ⟨ω_p⟩ / 2` about `ω_p`. -/
theorem tsupport_planckPiece_subset_planckBall {δ h : ℝ} (hpos : 0 < h ^ δ) (hδ1 : h ^ δ ≤ 1)
    (m : ℝ) (a : ℝ → E → F) (p : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    tsupport (planckPiece δ m a p h) ⊆ planckBall δ p h := by
  rw [funext (planckPiece_def δ m a p h)]
  exact (tsupport_smul_subset_left _ _).trans <|
    tsupport_mul_subset_right.trans (tsupport_planckCutoff_subset_planckBall hpos hδ1 p)

/-- **The Planck decomposition**: `a_h(ξ) = ∑_p ⟨ω_p⟩ ^ m a_p(ξ)` for every `h` and `ξ`. Only
finitely many terms are nonzero, by `TauCeti.exists_finset_forall_planckCutoff_eq_zero`. -/
theorem hasSum_planckPiece (δ m : ℝ) (a : ℝ → E → F) (h : ℝ) (ξ : E) :
    HasSum (fun p : ℕ × (Fin (finrank ℝ E) → ℤ) ↦
      (1 + ‖planckCenter δ p h‖ ^ 2) ^ (m / 2) • planckPiece δ m a p h ξ) (a h ξ) := by
  convert (hasSum_planckCutoff δ h ξ).smul_const (a h ξ) using 1
  · ext p
    rw [planckPiece_def, smul_smul, ← mul_assoc, neg_div, Real.rpow_neg (by positivity),
      mul_inv_cancel₀ (by positivity), one_mul]
  · rw [one_smul]

/-- **Order exchange for the Planck pieces.** For `0 ≤ δ` and parameters in `(0, 1]`, the seminorm
of degree `i` of the piece `a_p = ⟨ω_p⟩ ^ (-m) χ_p a` in `S^0_δ` is at most `2 ^ |m|` times that of
`χ_p a` in `S^m_δ`, because `⟨ξ⟩` and `⟨ω_p⟩` are comparable on the support of `χ_p`. -/
theorem semiclassicalSymbolSeminorm_planckPiece_le {δ m : ℝ} (hδ : 0 ≤ δ) {I : Set ℝ}
    (hI : I ⊆ Ioc 0 1) {i : ℕ} {a : ℝ → E → F} (ha : ∀ h ∈ I, ContDiff ℝ i (a h))
    (p : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    semiclassicalSymbolSeminorm I δ 0 i (planckPiece δ m a p) ≤ ENNReal.ofReal (2 ^ |m|) *
      semiclassicalSymbolSeminorm I δ m i (fun h ξ ↦ planckCutoff δ p h ξ • a h ξ) := by
  refine semiclassicalSymbolSeminorm_le_iff.2 fun h hh ↦ ?_
  obtain ⟨h0, h1⟩ := hI hh
  have hpos : 0 < h ^ δ := Real.rpow_pos_of_pos h0 δ
  have hδ1 : h ^ δ ≤ 1 := Real.rpow_le_one h0.le h1 hδ
  have hpiece : planckPiece δ m a p h =
      fun ξ ↦ (1 + ‖planckCenter δ p h‖ ^ 2) ^ (-m / 2) • (planckCutoff δ p h ξ • a h ξ) :=
    funext fun ξ ↦ by rw [planckPiece_def, mul_smul]
  have hsupp : tsupport (fun ξ ↦ planckCutoff δ p h ξ • a h ξ) ⊆
      closedBall (planckCenter δ p h) (√(1 + ‖planckCenter δ p h‖ ^ 2) / 2) :=
    fun ξ hξ ↦ mem_closedBall_iff_norm.2 (norm_sub_planckCenter_le_of_mem_planckBall hδ1
      (tsupport_planckCutoff_subset_planckBall hpos hδ1 p (tsupport_smul_subset_left _ _ hξ)))
  rw [hpiece]
  calc ENNReal.ofReal (h ^ (δ * i)) * symbolSeminorm 0 i
        (fun ξ ↦ (1 + ‖planckCenter δ p h‖ ^ 2) ^ (-m / 2) • (planckCutoff δ p h ξ • a h ξ))
      ≤ ENNReal.ofReal (h ^ (δ * i)) * (ENNReal.ofReal (2 ^ |m|) *
          symbolSeminorm m i (fun ξ ↦ planckCutoff δ p h ξ • a h ξ)) := by
        gcongr
        exact symbolSeminorm_smul_le_of_tsupport_subset
          ((contDiff_planckCutoff δ p h).smul (ha h hh)) hsupp m
    _ = ENNReal.ofReal (2 ^ |m|) * (ENNReal.ofReal (h ^ (δ * i)) *
          symbolSeminorm m i (fun ξ ↦ planckCutoff δ p h ξ • a h ξ)) :=
        mul_left_comm _ _ _
    _ ≤ _ := by
        gcongr
        exact ofReal_mul_symbolSeminorm_le_semiclassicalSymbolSeminorm
          (a := fun h ξ ↦ planckCutoff δ p h ξ • a h ξ) hh

/-- **The Planck pieces are uniformly in `S^0_δ`.** For every order `m` and degree `i` there is a
constant `C`, independent of `δ`, `I`, `a` and `p`, such that for every type `δ ≥ 0`, every set
`I` of parameters in `(0, 1]`, every family `a` of `C^i` maps and every index `p`, the seminorm
of degree `i` of the piece `a_p` in `S^0_δ` is at most `C` times the sum of the seminorms of
degrees `≤ i` of `a` in `S^m_δ`. -/
theorem exists_semiclassicalSymbolSeminorm_planckPiece_le (m : ℝ) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃I : Set ℝ⦄, I ⊆ Ioc 0 1 → ∀ (a : ℝ → E → F),
      (∀ h ∈ I, ContDiff ℝ i (a h)) → ∀ p : ℕ × (Fin (finrank ℝ E) → ℤ),
        semiclassicalSymbolSeminorm I δ 0 i (planckPiece δ m a p) ≤
          ENNReal.ofReal C * ∑ l ∈ range (i + 1), semiclassicalSymbolSeminorm I δ m l a := by
  choose Cχ hCχ0 hCχ using exists_semiclassicalSymbolSeminorm_planckCutoff_le (E := E)
  set D := ∑ l ∈ range (i + 1), (i.choose l : ℝ) * Cχ l
  have hD : 0 ≤ D := sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCχ0 l)
  refine ⟨2 ^ |m| * D, by positivity, fun δ hδ I hI a ha p ↦ ?_⟩
  -- The Leibniz bound for `χ_p a`, with the uniform seminorms of the cutoff.
  have hleib : semiclassicalSymbolSeminorm I δ m i (fun h ξ ↦ planckCutoff δ p h ξ • a h ξ) ≤
      ∑ l ∈ range (i + 1), (i.choose l : ℝ≥0∞) * ENNReal.ofReal (Cχ l) *
        semiclassicalSymbolSeminorm I δ m (i - l) a := by
    have h := semiclassicalSymbolSeminorm_bilinear_le (δ := δ) (m := 0) (n := m)
      (fun h hh ↦ (hI hh).1) (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun h _ ↦ contDiff_planckCutoff (n := i) δ p h) ha
    simp only [zero_add, ContinuousLinearMap.lsmul_apply] at h
    refine h.trans ?_
    have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
    calc _ ≤ 1 * ∑ l ∈ range (i + 1), (i.choose l : ℝ≥0∞) *
          semiclassicalSymbolSeminorm I δ 0 l (planckCutoff δ p) *
            semiclassicalSymbolSeminorm I δ m (i - l) a := by gcongr
      _ ≤ _ := by
          rw [one_mul]
          gcongr with l
          exact (semiclassicalSymbolSeminorm_mono hI).trans (hCχ l hδ p)
  -- Each seminorm of `a` of degree `≤ i` is at most their sum.
  calc semiclassicalSymbolSeminorm I δ 0 i (planckPiece δ m a p)
      ≤ ENNReal.ofReal (2 ^ |m|) * ∑ l ∈ range (i + 1), (i.choose l : ℝ≥0∞) *
          ENNReal.ofReal (Cχ l) * ∑ l' ∈ range (i + 1), semiclassicalSymbolSeminorm I δ m l' a := by
        refine (semiclassicalSymbolSeminorm_planckPiece_le hδ hI ha p).trans
          (mul_le_mul_right (hleib.trans (sum_le_sum fun l _ ↦ ?_)) _)
        gcongr
        exact single_le_sum (f := fun l' ↦ semiclassicalSymbolSeminorm I δ m l' a)
          (fun _ _ ↦ zero_le) (mem_range.2 (by omega))
    _ = ENNReal.ofReal (2 ^ |m| * D) *
          ∑ l ∈ range (i + 1), semiclassicalSymbolSeminorm I δ m l a := by
        rw [← sum_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCχ0 l)]
        simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- For `0 ≤ δ` and parameters in `(0, 1]`, each Planck piece of a family in `S^m_δ` lies in
`S^0_δ`; its seminorms are bounded independently of the index by
`TauCeti.exists_semiclassicalSymbolSeminorm_planckPiece_le`. -/
theorem IsSemiclassicalSymbol.planckPiece {δ m : ℝ} {I : Set ℝ} {a : ℝ → E → F}
    (ha : IsSemiclassicalSymbol I δ m a) (hδ : 0 ≤ δ) (hI : I ⊆ Ioc 0 1)
    (p : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    IsSemiclassicalSymbol I δ 0 (TauCeti.planckPiece δ m a p) := by
  refine isSemiclassicalSymbol_def.2 ⟨fun h hh ↦ ?_, fun i ↦ ?_⟩
  · exact contDiff_planckPiece δ m (ha.contDiff hh) p
  · obtain ⟨C, -, hC⟩ := exists_semiclassicalSymbolSeminorm_planckPiece_le (E := E) (F := F) m i
    refine ne_top_of_le_ne_top ?_ (hC hδ hI a (fun h hh ↦ (ha.contDiff hh).of_le
      (by exact_mod_cast le_top)) p)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun l _ ↦ ha.semiclassicalSymbolSeminorm_ne_top l)

end TauCeti
