/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ReifenbergFlat
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.FlatComparison
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.FlatSpreading
import TauCeti.MeasureTheory.Integral.MaximalFunction.Localization
import TauCeti.Topology.Frontier

/-!
# Spreading of the level sets of the gradient's maximal function at the boundary

Let `Ω ⊆ ℝ^{n+1}` be open and of finite measure, let `a` be measurable and uniformly elliptic on
`Ω` with constants `0 < λ ≤ Λ ≤ K λ`, and let `u ∈ H¹₀(Ω)` solve

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`.

Let `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)` be the centred maximal functions
(`TauCeti.maximalFunction`) of the squared gradient and datum, extended by zero outside `Ω`. This
file proves that the level sets of `f` spread at the balls near the boundary of `Ω`, where `Ω` is
flat and `a` has small mean oscillation. There is `N > 1`, depending only on `n` and `K`, such
that for every `ε > 0` some `δ > 0`, depending only on `n`, `K`, `ε` and an exterior density
constant `κ`, has the following property: if `B(x, r)` lies within `4 r` of a point `x₀` at which
`Ω` is trapped between two hyperplanes at distance `δ · 80 r` from `x₀` inside `B(x₀, 80 r)`, if
`a` deviates in mean by at most `δ λ` from a constant elliptic matrix on `Ω ∩ B(x₀, 40 r)`, and if
some `y ∈ B(x, r)` has `f(y) ≤ t` and `g(y) ≤ δ λ² t`, then

`|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`

(`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt_of_inner_sub_lt`). The
exterior of `Ω` is asked to have density at least `κ` in every ball centred outside `Ω` up to a
scale `r₀ ≥ 80 r`.

On a `(δ, R)`-Reifenberg-flat domain (`Set.IsReifenbergFlat`) with `δ` this small, both
geometric hypotheses hold at every frontier point and every scale up to `R`. So the spreading
holds at every ball `B(x, r)` with `x ∈ Ω`, `80 r ≤ R` and `B(x, 4 r) ⊄ Ω`, as soon as `a` deviates
in mean by at most `δ λ` from a constant elliptic matrix on `Ω ∩ B(x₀, 40 r)` for every frontier
point `x₀`
(`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat`).
The balls with `B(x, 4 r) ⊆ Ω` are those of the interior spreading
`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt`. Between them the two cover
every ball centred in `Ω` of radius at most `R / 80`, which is the spreading hypothesis of the
covering lemma `TauCeti.setLIntegral_rpow_le_of_forall_ball` that turns it into `Lᵖ` bounds for
`∇u`, `p > 2`, in the method of Byun and Wang.

## The argument

* **Comparison with a flat problem.** The comparison at a flat boundary piece (in `TauCeti.PDE`,
  `exists_ae_eq_zero_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le`)
  at scale `R = 80 r` gives `v ∈ H¹(B(x₀, 20 r))`, zero below a hyperplane and solving
  `-div(A ∇v) = 0` above it, with
  `⨍_{B(x₀, 20 r)} ‖1_Ω ∇u - ∇v‖² ≤ C ((osc / λ)^γ + δ^γ) ⨍_{B(x₀, 80 r)} ‖1_Ω ∇u‖² + …`.
  Since `y ∈ B(x₀, 80 r)`, the bounds on `f(y)` and `g(y)` bound the averages over `B(x₀, 80 r)`
  by `2ᵈ t` and `2ᵈ δ λ² t` (`TauCeti.setAverage_norm_rpow_le_of_maximalFunction_le`), so the
  comparison error is at most `η t` with `η = 2 C⁺ 2ᵈ (δ^γ + δ)`.
* **Spreading near the flat solution.** The matrix `A / λ` has ellipticity constants `1` and `K`,
  and `v` solves its equation too. The spreading near a flat-boundary solution
  (`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero`)
  applies with `F = 1_Ω ∇u` on `B(x₀, 20 r)`, since `dist x x₀ + r ≤ 5 r`, and bounds the measure
  of `{f > N t} ∩ B(x, r)` by `8ᵈ η |B(x₀, 10 r)| = 80ᵈ η |B(x, r)|`, which is below
  `ε |B(x, r)|` for small `δ`.
* **Reifenberg-flat domains.** For `x ∈ Ω` with `B(x, 4 r) ⊄ Ω`, the preconnected ball `B(x, 4 r)`
  meets the frontier of `Ω` at some `x₀`. Reifenberg flatness at `x₀` and scale `80 r` gives the
  two hyperplanes, and for `δ ≤ 1/2` the exterior density `κ = 8^{-d}` up to `2 R`
  (`Set.IsReifenbergFlat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem`).

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, the proof of Theorem 1.5.
* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- For `γ > 0` there is `0 < δ < 1/2` making `η = c (δ ^ γ + δ)` at most `1` and `80ᵈ η` below
any given `ε > 0`, since `η → 0` as `δ → 0`. -/
private theorem exists_pos_lt_and_mul_rpow_add_le_one_and_lt {γ c ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ c * (δ ^ γ + δ) ≤ 1 ∧ 80 ^ (n + 1) * (c * (δ ^ γ + δ)) < ε := by
  have h80 : (0 : ℝ) < 80 ^ (n + 1) := by positivity
  have h0 : Tendsto (fun δ : ℝ => c * (δ ^ γ + δ)) (𝓝 0) (𝓝 (c * ((0 : ℝ) ^ γ + 0))) :=
    (continuousAt_const.mul
      ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).add continuousAt_id)).tendsto
  rw [Real.zero_rpow hγ.ne', add_zero, mul_zero] at h0
  obtain ⟨δ, hδε, hδ⟩ := (((h0.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (lt_min one_pos (div_pos hε h80)))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨δ, hδ.1, hδ.2, hδε.le.trans (min_le_left _ _), ?_⟩
  have := hδε.trans_le (min_le_right _ _)
  rwa [lt_div_iff₀ h80, mul_comm] at this

/-- The arithmetic of the comparison step: with `T ≤ δ`, `U ≤ 2ᵈ τ` and `G ≤ 2ᵈ δ λ² τ`, the
right side `C ((T^γ + δ^γ) U + G / λ²)` of the comparison at a flat boundary piece is at most
`2 C⁺ 2ᵈ (δ^γ + δ) τ`. -/
private theorem mul_rpow_add_rpow_mul_add_div_sq_le {C T U Gv δ γ τ lam : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hT0 : 0 ≤ T) (hT : T ≤ δ) (hU0 : 0 ≤ U) (hU : U ≤ 2 ^ (n + 1) * τ)
    (hGv0 : 0 ≤ Gv) (hGv : Gv ≤ 2 ^ (n + 1) * (δ * lam ^ 2 * τ)) :
    C * ((T ^ γ + δ ^ γ) * U + Gv / lam ^ 2) ≤ max C 0 * 2 ^ (n + 1) * 2 * (δ ^ γ + δ) * τ := by
  have hδ : 0 ≤ δ := hT0.trans hT
  have hτ : 0 ≤ τ := nonneg_of_mul_nonneg_right (hU0.trans hU) (by positivity)
  have hX : 0 ≤ (T ^ γ + δ ^ γ) * U + Gv / lam ^ 2 := by positivity
  have hTγ : T ^ γ ≤ δ ^ γ := Real.rpow_le_rpow hT0 hT hγ.le
  have hGl : Gv / lam ^ 2 ≤ 2 ^ (n + 1) * δ * τ :=
    (div_le_iff₀ (by positivity)).2 (hGv.trans_eq (by ring))
  calc C * ((T ^ γ + δ ^ γ) * U + Gv / lam ^ 2)
      ≤ max C 0 * ((T ^ γ + δ ^ γ) * U + Gv / lam ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    _ ≤ max C 0 * (2 * δ ^ γ * (2 ^ (n + 1) * τ) + 2 ^ (n + 1) * δ * τ) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (by linarith) hU hU0 (by positivity)) hGl) (le_max_right _ _)
    _ ≤ max C 0 * (2 * δ ^ γ * (2 ^ (n + 1) * τ) + 2 * (2 ^ (n + 1) * δ * τ)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right
          (le_mul_of_one_le_left (by positivity) one_le_two) _) (le_max_right _ _)
    _ = max C 0 * 2 ^ (n + 1) * 2 * (δ ^ γ + δ) * τ := by ring

/-- **The comparison step.** Let `y ∈ B(c, ρ)`, let `M(‖F‖²)(y) ≤ t` and `M(‖G‖²)(y) ≤ δ λ² t`
with `t` finite, and let `0 ≤ T ≤ δ λ`. Then the right side
`C (((T / λ)^γ + δ^γ) ⨍_{B(c, ρ)} ‖F‖² + λ⁻² ⨍_{B(c, ρ)} ‖G‖²)` of the comparison at a flat boundary
piece is at most `2 C⁺ 2ᵈ (δ^γ + δ) t`. -/
private theorem mul_rpow_add_rpow_mul_add_div_sq_le_of_maximalFunction_le {C γ δ lam T ρ : ℝ}
    {F G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c y : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ≥0∞} (hγ : 0 < γ) (hlam : 0 < lam) (ht : t ≠ ∞)
    (hy : y ∈ ball c ρ) (hT0 : 0 ≤ T) (hT : T ≤ δ * lam)
    (hMF : maximalFunction volume (fun z => ‖F z‖ₑ ^ (2 : ℝ)) y ≤ t)
    (hMG : maximalFunction volume (fun z => ‖G z‖ₑ ^ (2 : ℝ)) y ≤
      ENNReal.ofReal (δ * lam ^ 2) * t) :
    C * (((T / lam) ^ γ + δ ^ γ) * (⨍ z in ball c ρ, ‖F z‖ ^ 2) +
        (⨍ z in ball c ρ, ‖G z‖ ^ 2) / lam ^ 2) ≤
      max C 0 * 2 ^ (n + 1) * 2 * (δ ^ γ + δ) * t.toReal := by
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left (hT0.trans hT) hlam
  have hF := setAverage_norm_rpow_le_of_maximalFunction_le volume (s := univ) (f := F) zero_le_two
    (subset_univ _) hy ht (by simpa only [indicator_univ] using hMF)
  have hG := setAverage_norm_rpow_le_of_maximalFunction_le volume (s := univ) (f := G) zero_le_two
    (subset_univ _) hy (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht)
    (by simpa only [indicator_univ] using hMG)
  simp only [Real.rpow_two, finrank_euclideanSpace_fin] at hF hG
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hG
  exact mul_rpow_add_rpow_mul_add_div_sq_le hγ hlam (div_nonneg hT0 hlam.le)
    ((div_le_iff₀ hlam).2 hT) (average_nonneg fun z => by positivity) hF
    (average_nonneg fun z => by positivity) hG

/-- If `B(x₀, ρ) ∩ {z | δ ρ < ⟪z - x₀, ν⟫} ⊆ S` for a unit vector `ν` and `δ < 1/2`, then the point
`x₀ + (ρ / 2) ν` lies in `S`. -/
private theorem add_smul_mem_of_ball_inter_subset {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {δ ρ : ℝ} (hρ : 0 < ρ) (hδ : δ < 1 / 2) (hν : ‖ν‖ = 1)
    (hS : ball x₀ ρ ∩ {z | δ * ρ < ⟪z - x₀, ν⟫_ℝ} ⊆ S) : x₀ + (ρ / 2) • ν ∈ S := by
  refine hS ⟨?_, (?_ : δ * ρ < ⟪x₀ + (ρ / 2) • ν - x₀, ν⟫_ℝ)⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    nlinarith

/-- A constant matrix `A`, uniformly elliptic on a set containing a point with constants
`λ ≤ Λ ≤ K λ`, has ellipticity constants `1` and `K` once divided by `λ`. -/
private theorem one_mul_le_toQuadraticForm'_inv_smul_and_abs_dotProduct_le
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam K : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hA : UniformlyEllipticOn S (fun _ => A) lam Lam) (hK : Lam ≤ K * lam) (hz : z ∈ S) :
    (∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), 1 * ‖ξ‖ ^ 2 ≤ (lam⁻¹ • A).toQuadraticForm' ξ) ∧
      ∀ ζ ξ : EuclideanSpace ℝ (Fin (n + 1)), |ζ ⬝ᵥ ((lam⁻¹ • A) *ᵥ ξ)| ≤ K * ‖ζ‖ * ‖ξ‖ := by
  have hlam := hA.pos
  have hA' := hA.const_smul (inv_pos.2 hlam)
  refine ⟨fun ξ => ?_, fun ζ ξ => (hA'.upper_bound hz ζ ξ).trans ?_⟩
  · simpa only [inv_mul_cancel₀ hlam.ne', Pi.smul_apply] using hA'.lower_bound hz ξ
  · gcongr
    exact (inv_mul_le_iff₀ hlam).2 (by linarith)

/-- A weak solution of `-div(A ∇v) = 0` with a constant matrix `A` also solves
`-div((c A) ∇v) = 0`. -/
private theorem energyFormH1_const_smul_eq_zero {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (c : ℝ) {v w : W1p volume U 2}
    (h : energyFormH1 (fun _ => A) 0 0 v w = 0) : energyFormH1 (fun _ => c • A) 0 0 v w = 0 := by
  have hc := energyFormH1_smul_coefficients (fun _ => A) 0 0 c v w
  simp only [Pi.smul_def, smul_zero] at hc
  rw [hc, h, mul_zero]

/-- The measure bound of the spreading near a flat solution at scale `20 r`, in terms of
`|B(x, r)|`: `8ᵈ η |B(x₀, 10 r)| = 80ᵈ η |B(x, r)|`. -/
private theorem ofReal_mul_volume_ball_eq {η r : ℝ} (hη : 0 ≤ η)
    (x₀ x : EuclideanSpace ℝ (Fin (n + 1))) :
    ENNReal.ofReal (8 ^ Fintype.card (Fin (n + 1)) * η) * volume (ball x₀ (80 * r / 4 / 2)) =
      ENNReal.ofReal (80 ^ (n + 1) * η) * volume (ball x r) := by
  rw [show 80 * r / 4 / 2 = 10 * r by ring,
    Measure.addHaar_ball_mul volume x₀ (by norm_num : (0 : ℝ) ≤ 10),
    ← Measure.addHaar_ball_center volume x, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    finrank_euclideanSpace_fin, Fintype.card_fin, show (80 : ℝ) = 8 * 10 by norm_num, mul_pow]
  ring_nf

/-- **Spreading of the level sets of the gradient's maximal function, at the boundary.** For a
bound `K` on the ellipticity ratio and an exterior density `κ > 0` there is `N > 1`, depending
only on `n` and `K`, such that for every `ε > 0` some `δ > 0`, depending only on `n`, `K`, `κ` and
`ε`, has the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure, with exterior
density at least `κ` up to the scale `r₀`, let `a` be measurable and uniformly elliptic on `Ω` with
constants `0 < λ ≤ Λ ≤ K λ`, let `A` be a constant matrix, uniformly elliptic on `Ω` with the same
constants, and let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. Let `80 r ≤ r₀`, let
`Ω` be trapped inside `B(x₀, 80 r)` between the hyperplanes at signed distance `± δ · 80 r` from
`x₀` along a unit normal `ν`, and let the mean deviation of `a` from `A` on `Ω ∩ B(x₀, 40 r)` be at
most `δ λ`. Let `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)`. If `dist x x₀ < 4 r` and some
`y ∈ B(x, r)` has `f(y) ≤ t` and `g(y) ≤ δ λ² t`, then

`|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`. -/
theorem exists_forall_volume_lt_maximalFunction_inter_ball_lt_of_inner_sub_lt (K : ℝ) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ N : ℝ≥0∞, 1 < N ∧ N ≠ ∞ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {r₀ : ℝ} {x₀ ν x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
        {t : ℝ≥0∞},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ ρ, 0 < ρ → ρ ≤ r₀ →
        κ * volume.real (ball z ρ) ≤
          volume.real (ball z ρ \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      80 * r ≤ r₀ → ‖ν‖ = 1 →
      ball x₀ (80 * r) ∩ {z | δ * (80 * r) < ⟪z - x₀, ν⟫_ℝ} ⊆
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      ball x₀ (80 * r) ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        {z | -(δ * (80 * r)) < ⟪z - x₀, ν⟫_ℝ} →
      ⨍ z in ball x₀ (40 * r), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) z ≤ δ * lam →
      dist x x₀ < 4 * r → y ∈ ball x r →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        G z‖ₑ ^ (2 : ℝ)) y ≤ ENNReal.ofReal (δ * lam ^ 2) * t →
      volume ({z | N * t < maximalFunction volume
          (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
        ENNReal.ofReal ε * volume (ball x r) := by
  obtain ⟨γ, hγ, C, hcomp⟩ :=
    exists_ae_eq_zero_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le
      (n := n) K hκ
  obtain ⟨N, hN, hNt, hspread⟩ :=
    exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero
      (ι := Fin (n + 1)) (Lam := K) one_pos
  refine ⟨N, hN, hNt, fun ε hε => ?_⟩
  set c := max C 0 * 2 ^ (n + 1) * 2
  obtain ⟨δ, hδ, hδ2, hη1, hηε⟩ :=
    exists_pos_lt_and_mul_rpow_add_le_one_and_lt (n := n) (c := c) hγ hε
  refine ⟨δ, hδ, ?_⟩
  intro Omega a A lam Lam G u r₀ x₀ ν x y r t ha hK ham hA hΩ hG hu hext hr₀ hν hup hlow hosc
    hx hy hMu hMG
  have hr : 0 < r := pos_of_mem_ball hy
  have hlam : 0 < lam := ha.pos
  have hV0 : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
  rcases eq_or_ne t ∞ with rfl | ht
  · -- At `t = ∞` the superlevel set is empty.
    rw [ENNReal.mul_top (by positivity)]
    simp only [not_top_lt, ofPred_false, empty_inter, measure_empty]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε).ne' hV0
  -- The comparison with a flat problem at scale `80 r`, on the side `H` of the upper hyperplane.
  set H : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨{z | δ * (80 * r) < ⟪z - x₀, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hH : ∀ z, z ∈ H ↔ δ * (80 * r) < ⟪z - x₀, ν⟫_ℝ := fun _ => Iff.rfl
  obtain ⟨v, hv0, hv, hvu⟩ := hcomp (H := H) ha hK ham hA hΩ hG hu hext hr₀ hν hH hup hlow
  rw [show 80 * r / 2 = 40 * r by ring] at hvu
  -- The bounds on `f(y)` and `g(y)` at `y ∈ B(x₀, 80 r)` bound the comparison error.
  have hy80 : y ∈ ball x₀ (80 * r) := by
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x x₀]
  have hdiff := hvu.trans (mul_rpow_add_rpow_mul_add_div_sq_le_of_maximalFunction_le hγ hlam ht
    hy80 (average_nonneg fun z => indicator_nonneg
      (fun w _ => norm_nonneg (matrixBilinearForm (a w) - matrixBilinearForm A)) z) hosc hMu hMG)
  -- The matrix `A / λ`, with ellipticity constants `1` and `K` read at a point of `Ω`, has `v` as
  -- a solution too.
  obtain ⟨hAlo, hAup⟩ := one_mul_le_toQuadraticForm'_inv_smul_and_abs_dotProduct_le hA hK
    (add_smul_mem_of_ball_inter_subset (by positivity) (by linarith) hν hup)
  -- The spreading near the flat solution `v` on `B(x₀, 20 r)`.
  have hH' : ∀ z, z ∈ H ↔ δ * (80 * r) + ⟪x₀, ν⟫_ℝ < ⟪z, ν⟫_ℝ := fun z => by
    rw [hH, inner_sub_left]
    constructor <;> intro h <;> linarith
  calc _ ≤ _ := hspread hAlo hAup (fun h0 => by simp [h0] at hν) hH' hv0
        (fun w => energyFormH1_const_smul_eq_zero lam⁻¹ (hv w))
        (((memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
          (Lp.memLp _)).restrict _) (by linarith) hy hMu hη1 hdiff
    _ = ENNReal.ofReal (80 ^ (n + 1) * (c * (δ ^ γ + δ))) * volume (ball x r) :=
        ofReal_mul_volume_ball_eq (by positivity) x₀ x
    _ < ENNReal.ofReal ε * volume (ball x r) :=
        ENNReal.mul_lt_mul_left hV0 measure_ball_lt_top.ne ((ENNReal.ofReal_lt_ofReal_iff hε).2 hηε)

/-- **Spreading of the level sets of the gradient's maximal function at the boundary of a
Reifenberg-flat domain.** For a bound `K` on the ellipticity ratio there is `N > 1`, depending
only on `n` and `K`, such that for every `ε > 0` some `δ > 0`, depending only on `n`, `K` and `ε`,
has the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure and `(δ, R)`-Reifenberg
flat, let `a` be measurable and uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ ≤ K λ`, and let
`u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. Let `80 r ≤ R`, and suppose that at every
frontier point `x₀` the mean deviation of `a` on `Ω ∩ B(x₀, 40 r)` from some constant matrix,
uniformly elliptic on `Ω` with the same constants, is at most `δ λ`. Let `f = M(‖1_Ω ∇u‖²)` and
`g = M(‖1_Ω G‖²)`. If `x ∈ Ω`, `B(x, 4 r) ⊄ Ω`, and some `y ∈ B(x, r)` has `f(y) ≤ t` and
`g(y) ≤ δ λ² t`, then

`|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`.

The balls `B(x, r)` with `B(x, 4 r) ⊆ Ω` are covered by the interior spreading
`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt`. -/
theorem exists_forall_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat (K : ℝ) :
    ∃ N : ℝ≥0∞, 1 < N ∧ N ≠ ∞ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ} {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R : ℝ} {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
        {t : ℝ≥0∞},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R →
      (∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ z in ball x₀ (40 * r), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) z ≤ δ * lam) →
      80 * r ≤ R → x ∈ Omega → ¬ ball x (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      y ∈ ball x r →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        G z‖ₑ ^ (2 : ℝ)) y ≤ ENNReal.ofReal (δ * lam ^ 2) * t →
      volume ({z | N * t < maximalFunction volume
          (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
        ENNReal.ofReal ε * volume (ball x r) := by
  obtain ⟨N, hN, hNt, hspread⟩ :=
    exists_forall_volume_lt_maximalFunction_inter_ball_lt_of_inner_sub_lt (n := n) K
      (κ := (1 / 8) ^ (n + 1)) (by positivity)
  refine ⟨N, hN, hNt, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hspread⟩ := hspread ε hε
  -- Flatness `δ' ≤ 1/2` gives exterior density `8^{-d}`.
  set δ' := min δ (1 / 2)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ', lt_min hδ (by norm_num), ?_⟩
  intro Omega a lam Lam G u R x y r t ha hK ham hΩ hG hu hflat hosc hR hx hball hy hMu hMG
  have hr : 0 < r := pos_of_mem_ball hy
  have hδ'0 : 0 ≤ δ' := (lt_min hδ (by norm_num)).le
  -- The ball `B(x, 4 r)` meets `Ω` at `x` and its complement, so it meets the frontier of `Ω`.
  obtain ⟨x₀, hx₀b, hx₀⟩ : (ball x (4 * r) ∩
      frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty := by
    obtain ⟨z, hz, hzΩ⟩ := not_subset.1 hball
    exact IsPreconnected.inter_frontier_nonempty (convex_ball x (4 * r)).isPreconnected
      ⟨x, mem_ball_self (by positivity), hx⟩ ⟨z, hz, hzΩ⟩
  obtain ⟨ν, hν, hup, hlow⟩ := Set.isReifenbergFlat_iff.1 hflat x₀ hx₀ (80 * r) (by positivity) hR
  obtain ⟨A, hA, hoscA⟩ := hosc x₀ hx₀
  have hext : ∀ z ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ ρ, 0 < ρ → ρ ≤ R →
      (1 / 8) ^ (n + 1) * volume.real (ball z ρ) ≤
        volume.real (ball z ρ \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    fun z hz ρ hρ hρR => by
      have h := hflat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem volume hδ'0
        (by linarith) hz hρ (by linarith [hr])
      rw [finrank_euclideanSpace_fin] at h
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        measureReal_nonneg).trans h
  -- The hypotheses at the flatness `δ' ≤ δ` give those at `δ`.
  have h80 : δ' * (80 * r) ≤ δ * (80 * r) := mul_le_mul_of_nonneg_right hδ'δ (by positivity)
  exact hspread ha hK ham hA hΩ hG hu hext hR hν
    (fun z hz => hup ⟨hz.1, h80.trans_lt hz.2⟩) (fun z hz => (neg_le_neg h80).trans_lt (hlow hz))
    (hoscA.trans (mul_le_mul_of_nonneg_right hδ'δ ha.pos.le)) (mem_ball'.1 hx₀b) hy hMu
    (hMG.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hδ'δ (sq_nonneg _))) t))

end PDE

end TauCeti
