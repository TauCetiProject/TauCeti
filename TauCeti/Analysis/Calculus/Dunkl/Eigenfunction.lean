/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Dunkl.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Sphere.Basic
import TauCeti.Analysis.ODE.Gronwall.Forcing
import TauCeti.Analysis.RCLike.Involution
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic

/-!
# Joint eigenfunctions of the type-A Dunkl operators

A joint eigenfunction of the Dunkl operators with spectral parameter `z` is a differentiable
function `f` with `Dᵢ f = zᵢ f` for every `i`. For multiplicities `k` with `0 ≤ re k` this file
bounds such a function by its value at the origin, on every open set which is star-shaped about the
origin and invariant under the permutations of the coordinates. In particular it is determined by
that value. This is the uniqueness statement for the Dunkl kernel, the normalized joint
eigenfunction, and its growth estimate.

The reflection terms of `∑ᵢ xᵢ Dᵢ` form, on the values of `f` on the orbit `σ ↦ f (x ∘ σ)` of a
point, `k` times a positive semidefinite operator. Along a ray they therefore only decrease the sum
of the squares of these values.

## Main results

* `TauCeti.two_mul_sum_mul_dunklFun`: the operator `∑ᵢ xᵢ Dᵢ` is the Euler field plus the
  reflection terms `k ∑_{i < j} (1 - sᵢⱼ)`.
* `TauCeti.two_mul_fderiv_comp_perm_self`: the resulting expression of the Euler field at the
  permutations of a point, from the values of the `Dᵢ f` there.
* `TauCeti.norm_le_exp_mul_of_dunklFun_eq`: a sharp growth bound for real nonnegative
  multiplicity by maximizing over the orbit.
* `TauCeti.sum_re_conj_mul_le`: the energy inequality on an orbit, expressing that these reflection
  terms are positive semidefinite on functions on the symmetric group.
* `TauCeti.norm_le_of_dunklFun_eq`: the growth estimate for a joint eigenfunction.
* `TauCeti.eqOn_of_dunklFun_eq`: a joint eigenfunction is determined by its value at the origin.

## References

* M. Rösler, *Dunkl operators: theory and applications*, arXiv:math/0210366v1 (2002), §2.
* M. F. E. de Jeu, *The Dunkl transform*, Invent. Math. 113 (1993), 147–162, for the energy
  estimate along rays and the factor `√n!`.
* E. M. Opdam, *Dunkl operators, Bessel functions and the discriminant of a finite Coxeter group*,
  Compositio Math. 85 (1993), 333–373, §6, for the joint eigenvalue problem.
-/

public section

open Set Equiv
open scoped ComplexConjugate

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `∑ᵢ xᵢ Dᵢ` is the Euler field plus `k` times the sum of the terms `f - sᵢⱼ f`.
Both sides are doubled, so that the sum runs over ordered pairs and no division by `2` occurs. -/
theorem two_mul_sum_mul_dunklFun {𝕜 : Type*} [NontriviallyNormedField 𝕜] (k : 𝕜)
    (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) :
    2 * ∑ i, x i * dunklFun k i f x =
      2 * fderiv 𝕜 f x x + k * ∑ i, ∑ j, (f x - f (x ∘ swap i j)) := by
  have hx : ∑ i, x i * fderiv 𝕜 f x (Pi.single i 1) = fderiv 𝕜 f x x :=
    (congrFun (fderiv 𝕜 f x).coe_eq_sum_mul_apply_single x).symm
  have hr : ∑ i, ∑ j, (f x - f (x ∘ swap i j)) =
      2 * ∑ i, ∑ j, x i * swapDividedDiff i j f x := by
    simp_rw [← sub_mul_swapDividedDiff, sub_mul, Finset.sum_sub_distrib]
    rw [two_mul, sub_eq_add_neg, Finset.sum_comm (f := fun i j ↦ x j * swapDividedDiff i j f x)]
    simp_rw [← Finset.sum_neg_distrib, ← mul_neg, ← swapDividedDiff_anticomm]
  rw [hr, ← hx]
  simp only [dunklFun_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Euler field at a permutation `x ∘ σ` of `x`, for a function `f` with
`Dᵢ f (x ∘ σ) = zᵢ c` for every `i`: it is the pairing of `z` with `x ∘ σ`, times `c`, up to the
reflection terms, which are differences of values of `f` on the orbit of `x`. -/
theorem two_mul_fderiv_comp_perm_self {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k c : 𝕜}
    {f : (ι → 𝕜) → 𝕜} {z x : ι → 𝕜} {σ : Perm ι}
    (h : ∀ i, dunklFun k i f (x ∘ σ) = z i * c) :
    2 * fderiv 𝕜 f (x ∘ σ) (x ∘ σ) = 2 * ((∑ i, z i * x (σ i)) * c) -
      k * ∑ i, ∑ j, (f (x ∘ σ) - f (x ∘ (σ * swap i j : Perm ι))) := by
  have h1 := two_mul_sum_mul_dunklFun k f (x ∘ σ)
  have h2 : ∑ i, (x ∘ σ) i * (z i * c) = (∑ i, z i * x (σ i)) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.comp_apply]; ring
  simp only [h, h2, Function.comp_assoc, ← Perm.coe_mul] at h1
  linear_combination -h1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The energy inequality.** If `d` and `w` differ by the reflection terms of `u`, then dropping
these terms can only increase the real part of the pairing with `u`. The hypothesis is the form in
which `TauCeti.two_mul_sum_mul_dunklFun` compares the Euler field with `∑ᵢ xᵢ Dᵢ` on the orbit of a
point. -/
theorem sum_re_conj_mul_le {k : 𝕜} (hk : 0 ≤ RCLike.re k) {u d w : Perm ι → 𝕜}
    (h : ∀ σ, 2 * d σ = 2 * w σ - k * ∑ i, ∑ j, (u σ - u (σ * swap i j))) :
    ∑ σ, RCLike.re (conj (u σ) * d σ) ≤ ∑ σ, RCLike.re (conj (u σ) * w σ) := by
  have key : ((2 : ℝ) : 𝕜) * ∑ σ, conj (u σ) * d σ = ((2 : ℝ) : 𝕜) * ∑ σ, conj (u σ) * w σ -
      ∑ σ, conj (u σ) * (k * ∑ i, ∑ j, (u σ - u (σ * swap i j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    push_cast
    linear_combination conj (u σ) * h σ
  have hre := congrArg RCLike.re key
  rw [map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, map_sum, map_sum] at hre
  -- Right multiplication by a transposition is an involution of the symmetric group.
  have hnonneg := re_sum_conj_mul_sum_sub_comp_nonneg hk (Finset.univ : Finset (ι × ι))
    (e := fun p σ ↦ σ * swap p.1 p.2) (fun p _ σ ↦ by simp [mul_assoc]) u
  simp only [Fintype.sum_prod_type] at hnonneg
  linarith

/-- The sum of the squares of a function over the orbit of `t • x` under the permutations of the
coordinates. -/
private def orbitSq (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) (t : ℝ) : ℝ :=
  ∑ σ : Perm ι, ‖f (t • (x ∘ σ))‖ ^ 2

/-- The Dunkl equations at `t • (x ∘ σ)` determine the radial derivative there up to the reflection
terms. -/
private theorem radial_fderiv_eq {k : 𝕜} {f : (ι → 𝕜) → 𝕜} {z x : ι → 𝕜} {t : ℝ} {σ : Perm ι}
    (h : ∀ i, dunklFun k i f (t • (x ∘ σ)) = z i * f (t • (x ∘ σ))) :
    2 * ((t : 𝕜) * fderiv 𝕜 f (t • (x ∘ σ)) (x ∘ σ)) =
      2 * (t * ((∑ i, z i * x (σ i)) * f (t • (x ∘ σ)))) -
        k * ∑ i, ∑ j, (f (t • (x ∘ σ)) - f (t • (x ∘ (σ * swap i j : Perm ι)))) := by
  have h1 := two_mul_fderiv_comp_perm_self (x := t • x) (σ := σ)
    (by simpa only [Pi.smul_comp] using h)
  have h2 : fderiv 𝕜 f (t • (x ∘ σ)) (t • (x ∘ σ)) =
      (t : 𝕜) * fderiv 𝕜 f (t • (x ∘ σ)) (x ∘ σ) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) t (x ∘ σ), map_smul, smul_eq_mul]
  have h3 : ∑ i, z i * (t • x) (σ i) = t * ∑ i, z i * x (σ i) := by
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum, mul_left_comm]
  -- Rewrite under the binders of the reflection terms as well.
  simp only [Pi.smul_comp] at h1
  rwa [h2, h3, mul_assoc] at h1

/-- Along a ray the logarithmic derivative of the orbit sum of a joint eigenfunction is bounded by
twice the real part of the eigenvalue: the reflection terms have the favourable sign. -/
private theorem hasDerivAt_orbitSq_le {k : 𝕜} (hk : 0 ≤ RCLike.re k) {f : (ι → 𝕜) → 𝕜}
    {z x : ι → 𝕜} {M t : ℝ} (ht : 0 < t)
    (hf : ∀ σ : Perm ι, DifferentiableAt 𝕜 f (t • (x ∘ σ)))
    (h : ∀ (σ : Perm ι) i, dunklFun k i f (t • (x ∘ σ)) = z i * f (t • (x ∘ σ)))
    (hM : ∀ σ : Perm ι, RCLike.re (∑ i, z i * x (σ i)) ≤ M) :
    ∃ S', HasDerivAt (orbitSq f x) S' t ∧ S' ≤ 2 * M * orbitSq f x t := by
  unfold orbitSq
  let u : Perm ι → 𝕜 := fun σ ↦ f (t • (x ∘ σ))
  let d : Perm ι → 𝕜 := fun σ ↦ fderiv 𝕜 f (t • (x ∘ σ)) (x ∘ σ)
  refine ⟨∑ σ, 2 * RCLike.re (conj (u σ) * d σ), HasDerivAt.fun_sum fun σ _ ↦
    (hf σ).hasDerivAt_norm_sq_smul, ?_⟩
  have hle : ∑ σ, RCLike.re (conj (u σ) * (t * d σ)) ≤
      ∑ σ, RCLike.re (conj (u σ) * (t * ((∑ i, z i * x (σ i)) * u σ))) :=
    sum_re_conj_mul_le hk fun σ ↦ radial_fderiv_eq (h σ)
  have hre (a b : 𝕜) : RCLike.re (a * (t * b)) = t * RCLike.re (a * b) := by
    rw [mul_left_comm, RCLike.re_ofReal_mul]
  simp only [hre, ← Finset.mul_sum] at hle ⊢
  have hbound (σ : Perm ι) :
      RCLike.re (conj (u σ) * ((∑ i, z i * x (σ i)) * u σ)) ≤ M * ‖u σ‖ ^ 2 := by
    rw [mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal]
    exact mul_le_mul_of_nonneg_right (hM σ) (sq_nonneg _)
  have hsum := (le_of_mul_le_mul_left hle ht).trans
    (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hbound σ)
  rw [← Finset.mul_sum] at hsum
  simpa only [u, mul_assoc] using mul_le_mul_of_nonneg_left hsum zero_le_two

variable {k : 𝕜} {U : Set (ι → 𝕜)} {f g : (ι → 𝕜) → 𝕜} {z x : ι → 𝕜}

/-- At a largest orbit value the reflection term is dissipative even before summing over
the orbit, provided the multiplicity is real and nonnegative. -/
private theorem radial_deriv_le_of_max {a M t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    {σ : Perm ι} (hd : DifferentiableAt 𝕜 f (t • (x ∘ σ)))
    (h : ∀ i, dunklFun (a : 𝕜) i f (t • (x ∘ σ)) = z i * f (t • (x ∘ σ)))
    (hM : RCLike.re (∑ i, z i * x (σ i)) ≤ M)
    (hmax : ∀ τ : Perm ι, ‖f (t • (x ∘ τ))‖ ≤ ‖f (t • (x ∘ σ))‖) :
    ∃ d, HasDerivAt (fun s : ℝ ↦ ‖f (s • (x ∘ σ))‖ ^ 2) d t ∧
      d ≤ 2 * M * ‖f (t • (x ∘ σ))‖ ^ 2 := by
  let u := fun τ : Perm ι ↦ f (t • (x ∘ τ))
  let v := fderiv 𝕜 f (t • (x ∘ σ)) (x ∘ σ)
  let w := ∑ i, z i * x (σ i)
  refine ⟨_, hd.hasDerivAt_norm_sq_smul, ?_⟩
  have hs : 0 ≤ RCLike.re (conj (u σ) * ∑ i, ∑ j, (u σ - u (σ * swap i j))) := by
    simp only [Finset.mul_sum, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hout := inner_sub_self_nonneg_of_norm_le (hmax (σ * swap i j))
    rw [real_inner_comm, real_inner_eq_re_inner 𝕜, RCLike.inner_apply'] at hout
    exact hout
  have he : (t : 𝕜) * (2 * (conj (u σ) * v)) =
      (t : 𝕜) * (2 * (w * (conj (u σ) * u σ))) -
        (a : 𝕜) * (conj (u σ) * ∑ i, ∑ j, (u σ - u (σ * swap i j))) := by
    dsimp only [v, w, u]
    linear_combination conj (f (t • (x ∘ σ))) * radial_fderiv_eq (σ := σ) (x := x) h
  have hr := congrArg RCLike.re he
  simp only [map_sub, RCLike.re_ofReal_mul, two_mul, map_add, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.re_mul_ofReal] at hr
  have hw : RCLike.re w ≤ M := hM
  apply le_of_mul_le_mul_left _ ht
  linarith only [hr, mul_nonneg ha hs,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (sq_nonneg ‖u σ‖)) ht.le]

/-- For nonnegative real multiplicity, the growth bound for a joint Dunkl eigenfunction
has constant one. Along each ray to a permutation of `x`, continuity suffices at the
two endpoints. Differentiability and the equations are required only in the interior. -/
theorem norm_le_exp_mul_of_dunklFun_eq {a M : ℝ} (ha : 0 ≤ a)
    (hcont : ∀ σ : Perm ι, ContinuousOn (fun s : ℝ ↦ f (s • (x ∘ σ))) (Icc 0 1))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ σ : Perm ι, DifferentiableAt 𝕜 f (t • (x ∘ σ)))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (σ : Perm ι) i,
      dunklFun (a : 𝕜) i f (t • (x ∘ σ)) = z i * f (t • (x ∘ σ)))
    (hM : ∀ σ : Perm ι, RCLike.re (∑ i, z i * x (σ i)) ≤ M) :
    ‖f x‖ ≤ Real.exp M * ‖f 0‖ := by
  by_contra! hlt
  have hsq := pow_lt_pow_left₀ hlt (by positivity) (show 2 ≠ 0 by decide)
  rw [mul_pow, ← Real.exp_natCast_mul] at hsq
  norm_num at hsq
  obtain ⟨ε, hε, hgap⟩ := exists_between
    (sub_pos.mpr ((lt_div_iff₀' (Real.exp_pos _)).mpr hsq))
  -- The small linear penalty forces every space-time maximum to occur at time zero.
  let g (σ : Perm ι) (s : ℝ) := ‖f (s • (x ∘ σ))‖ ^ 2 / Real.exp (2 * M * s) - ε * s
  have hc (σ : Perm ι) : ContinuousOn (g σ) (Icc 0 1) :=
    (((hcont σ).norm.pow 2).div (by fun_prop) (fun _ _ ↦ (Real.exp_pos _).ne')).sub
      (by fun_prop)
  have h01 : g 1 0 < g 1 1 := by
    simp [g]
    linarith
  obtain ⟨y, hy, hy'⟩ := exists_between h01
  obtain ⟨c, hc', rfl⟩ := intermediate_value_Ioo zero_le_one (hc 1) ⟨hy, hy'⟩
  choose r hr hmr using fun σ ↦ isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc'.1.le)
    ((hc σ).mono (Icc_subset_Icc_right hc'.2.le))
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun τ ↦ g τ (r τ)
  have hmax (τ) {s} (hs : s ∈ Icc (0 : ℝ) c) : g τ s ≤ g σ (r σ) :=
    (hmr τ hs).trans (hσ τ)
  have ht : 0 < r σ := by
    refine (hr σ).1.lt_of_ne fun he ↦ ?_
    have hb := hy.trans_le (hmax 1 (right_mem_Icc.mpr hc'.1.le))
    simp [← he, g] at hb
  have hu (τ : Perm ι) : ‖f (r σ • (x ∘ τ))‖ ≤ ‖f (r σ • (x ∘ σ))‖ := by
    have hb := (sub_le_sub_iff_right _).mp (hmax τ (hr σ))
    exact le_of_sq_le_sq ((div_le_div_iff_of_pos_right (Real.exp_pos _)).mp hb) (norm_nonneg _)
  have hr' : r σ ∈ Ioo (0 : ℝ) 1 := ⟨ht, (hr σ).2.trans_lt hc'.2⟩
  obtain ⟨d, hd, hle⟩ := radial_deriv_le_of_max ha ht (hf _ hr' σ) (h _ hr' σ) (hM σ) hu
  have he := Real.hasDerivAt_exp_mul (2 * M) (r σ)
  have hg := (hd.div he (Real.exp_pos _).ne').sub (hasDerivAt_const_mul ε)
  have hleft : IsLocalMaxOn (g σ) (Iic (r σ)) (r σ) :=
    Filter.mem_of_superset (Icc_mem_nhdsLE_of_mem ⟨ht, (hr σ).2⟩) fun _ hs ↦ hmax σ hs
  have hn := hleft.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt
  exact (not_lt_of_ge hn) (sub_neg.mpr (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith only [mul_le_mul_of_nonneg_right hle (Real.exp_pos (2 * M * r σ)).le])
    (sq_nonneg _)) hε))

/-- **Growth of a joint eigenfunction of the Dunkl operators.** Let `0 ≤ re k` and let `U` be an
open set which is star-shaped about the origin and invariant under the permutations of the
coordinates. If `f` is differentiable on `U` and `Dᵢ f = zᵢ f` there for every `i`, then for `x` in
`U` the value `|f x|` is at most `√n! e^M |f 0|`, where `n` is the number of coordinates and `M`
bounds the real parts of the pairings `∑ᵢ zᵢ x_{σ i}` of `z` with the permutations of `x`. -/
theorem norm_le_of_dunklFun_eq (hk : 0 ≤ RCLike.re k) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hperm : ∀ σ : Perm ι, ∀ y ∈ U, y ∘ σ ∈ U) (hf : DifferentiableOn 𝕜 f U)
    (h : ∀ i, ∀ y ∈ U, dunklFun k i f y = z i * f y) (hx : x ∈ U) {M : ℝ}
    (hM : ∀ σ : Perm ι, RCLike.re (∑ i, z i * x (σ i)) ≤ M) :
    ‖f x‖ ≤ √(Fintype.card ι).factorial * Real.exp M * ‖f 0‖ := by
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ : Perm ι) : t • (x ∘ σ) ∈ U :=
    hstar.smul_mem (hperm σ x hx) ht.1 ht.2
  have hdiff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ : Perm ι) :
      DifferentiableAt 𝕜 f (t • (x ∘ σ)) := hf.differentiableAt (hU.mem_nhds (hmem ht σ))
  have hcont : ContinuousOn (orbitSq f x) (Icc 0 1) := by
    unfold orbitSq
    exact continuousOn_finsetSum _ fun σ _ ↦
      ((hf.continuousOn.comp' (by fun_prop) fun t ht ↦ hmem ht σ).norm).pow 2
  have hd {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) := hasDerivAt_orbitSq_le hk ht.1
    (hdiff (Ioo_subset_Icc_self ht)) (fun σ i ↦ h i _ (hmem (Ioo_subset_Icc_self ht) σ)) hM
  have h01 : orbitSq f x 1 ≤ orbitSq f x 0 * Real.exp (2 * M) := by
    simpa using le_mul_exp_add_integral_of_hasDerivWithinAt_le (f' := deriv (orbitSq f x))
      (δ := 0) (K := 2 * M) zero_le_one hcont
      (fun t ht ↦ by
        obtain ⟨S', hS', -⟩ := hd ht
        exact hS'.differentiableAt.hasDerivAt.hasDerivWithinAt)
      MeasureTheory.integrableOn_zero fun t ht ↦ by
        obtain ⟨S', hS', hle⟩ := hd ht
        simpa [hS'.deriv] using hle
  have h0 : orbitSq f x 0 = (Fintype.card ι).factorial * ‖f 0‖ ^ 2 := by
    simp [orbitSq, Fintype.card_perm]
  have h1 : ‖f x‖ ^ 2 ≤ orbitSq f x 1 := by
    rw [orbitSq]
    refine le_trans (by simp) (Finset.single_le_sum
      (f := fun σ : Perm ι ↦ ‖f ((1 : ℝ) • (x ∘ σ))‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ 1))
  refine le_of_sq_le_sq ((h1.trans h01).trans_eq ?_) (by positivity)
  rw [h0, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  push_cast
  ring

/-- **Uniqueness of joint eigenfunctions of the Dunkl operators.** For `0 ≤ re k`, two
differentiable solutions of the equations `Dᵢ f = zᵢ f`, for every `i`, on an open set `U` which is
star-shaped about the origin and invariant under the permutations of the coordinates agree on `U` as
soon as they agree at the origin. -/
theorem eqOn_of_dunklFun_eq (hk : 0 ≤ RCLike.re k) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hperm : ∀ σ : Perm ι, ∀ y ∈ U, y ∘ σ ∈ U) (hf : DifferentiableOn 𝕜 f U)
    (hg : DifferentiableOn 𝕜 g U) (hf' : ∀ i, ∀ y ∈ U, dunklFun k i f y = z i * f y)
    (hg' : ∀ i, ∀ y ∈ U, dunklFun k i g y = z i * g y) (h0 : f 0 = g 0) : EqOn f g U := by
  intro x hx
  have h := norm_le_of_dunklFun_eq (f := f - g) hk hU hstar hperm (hf.sub hg)
    (fun i y hy ↦ by
      rw [dunklFun_sub k i (hf.differentiableAt (hU.mem_nhds hy))
        (hg.differentiableAt (hU.mem_nhds hy)), hf' i y hy, hg' i y hy, Pi.sub_apply, mul_sub])
    hx (fun σ ↦ (RCLike.re_le_norm _).trans <|
      Finset.single_le_sum (f := fun σ : Perm ι ↦ ‖∑ i, z i * x (σ i)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ))
  simpa [h0, sub_eq_zero] using h

end TauCeti
