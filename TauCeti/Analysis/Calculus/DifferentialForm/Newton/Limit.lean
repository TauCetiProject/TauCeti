/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Newton.Remainder
public import TauCeti.Analysis.Complex.Wirtinger.CoefficientCompactness
public import TauCeti.Analysis.Complex.Wirtinger.Regularity.CoefficientEquation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of the Newton coefficients of the slices of closed two-forms

Let `T n` be smooth two-forms on `ℂ × ℂ`, with base coordinate `z` and normal coordinate `w`,
vanishing outside `ℂ × K` for a compact set `K` of the closed disc of radius `R`. Over a base
point `z` the normal slice `μ_z = T n (z, w)(∂_x, ∂_y) dw` has moments `M_k = ∫ wᵏ dμ_z`
(`TauCeti.sliceMoment`), and these have Newton coefficients `b_j`, the coefficients of the monic
polynomial `P_z` of degree `m` whose roots have power sums `M_1, …, M_m`. In Taubes's passage from
Seiberg–Witten solutions to pseudoholomorphic curves, `T n` is the dilated cutoff curvature form
of a sequence of solutions in a tube about a curve, the roots of `P_z` are the candidate positions
of the limiting curve over `z`, and the limit curve is reconstructed from the limits of the `b_j`.

This file proves that, under the inputs that the coupled equations supply, the Newton coefficients
converge along a subsequence, and that their limits satisfy the equation of the elementary
symmetric functions of `m` solutions of a real Cauchy–Riemann operator. Let
`D_n = \bar∂ + ν_n W + μ_n \bar W` be real Cauchy–Riemann operators on the normal line over an open
set `U` of the base, and `L_n(z, w)` the complex structures of `ℂ × ℂ` whose holomorphic graphs
solve `D_n`, as in
`TauCeti.exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment_le`.
Suppose that over `U` the forms `T n` are closed, their slices have flux `m`, their negative parts
have mass tending to zero uniformly, their Newton variances `∫ |P_z|² dμ_z⁺` tend to zero uniformly
on compact sets, and the fibre integral `Δ_n(z) = ∫ ‖T n (z, w) - L_n(z, w)^* T n (z, w)‖ dw` of
twice their part anti-invariant under `L_n` tends to zero in `Lᵖ` on compact sets, for some
`p > 2`. Suppose finally that `ν_n` and `μ_n` are continuous, uniformly bounded, and converge
locally uniformly to `ν₀` and `μ₀`. Then:

* the remainder `\bar∂ b_j + j ν_n b_j + μ_n ∑_{V ∈ R_z} \bar V e_{j-1}(R_z ∖ V)` of the equation
  of the Newton coefficients, `R_z` the roots of `P_z`, tends to zero in `Lᵖ` on every compact set
  (`TauCeti.tendsto_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment`); this needs only
  `p ≥ 1`;
* a subsequence of the Newton coefficients converges locally uniformly on `U` to functions `c_j`,
  Hölder continuous of exponent `1 - 2 / p` on compact sets, which are the elementary symmetric
  functions of `m` roots `R₀(z)` and solve, in the weak sense,

  `\bar∂ c_j + j ν₀ c_j + μ₀ ∑_{V ∈ R₀(z)} \bar V e_{j-1}(R₀(z) ∖ V) = 0`,  `1 ≤ j ≤ m`

  (`TauCeti.exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment`).

The first statement combines the `Lᵖ` bound of the remainder by `Δ_n`
(`TauCeti.exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment_le`) with the
smallness of the negative parts and the Newton variances. For the second, the roots of `P_z` stay
in the closed disc of radius `2 (m + 2 δ + 1) R` once the negative parts have mass at most `δ`
(`TauCeti.norm_le_of_mem_roots_newtonPolynomial_sliceMoment`), the Newton coefficients are smooth
(`TauCeti.contDiff_newtonCoeff_sliceMoment`) and are the elementary symmetric functions of the
roots, and the remainders are bounded in `Lᵖ` and tend to zero in `L¹` on compact sets. These are
the hypotheses of the compactness and limit theorem for coefficients solving the equation of
elementary symmetric functions up to small remainders
(`TauCeti.exists_strictMono_hasWeakConjWirtingerDerivOn_of_esymm`). The `Lᵖ` estimate of `Δ_n`
itself, the smallness of the negative parts and of the Newton variances, and the convergence of
the coefficients of `D_n` remain inputs here.

**The slices converge to the roots.** A slice of flux `m` whose negative part and Newton variance
are small integrates every continuous weight `g` to nearly `∑_{w ∈ R_z} g(w)`, by the compact
moment lemma (`TauCeti.exists_forall_norm_sliceMoment_sub_sum_roots_le`, from
`TauCeti.exists_forall_norm_integral_sub_sum_roots_le`). Since a continuous function of the roots
converges with their elementary symmetric functions
(`TauCeti.tendstoLocallyUniformlyOn_comp_of_esymm`), along the subsequence the slices converge to
the counting measures of the `R₀(z)`: `∫ g dμ_z → ∑_{w ∈ R₀(z)} g(w)` locally uniformly on `U`
(`TauCeti.tendstoLocallyUniformlyOn_sliceMoment_sum_map`). When `ν₀` and `μ₀` are Hölder of
exponent `(1 - 2 / p) / m` on compact sets, as smooth forms are, the limits `c_j` are moreover `C¹`
and solve the limiting equation classically
(`TauCeti.exists_strictMono_contDiffOn_newtonCoeff_sliceMoment`, by
`TauCeti.contDiffOn_and_conjWirtingerDeriv_add_add_eq_zero_of_esymm`): this is the input of the
normalization of their root multigraph by pseudoholomorphic discs.

## Main results

* `TauCeti.contDiff_newtonCoeff_sliceMoment`: the Newton coefficients of the slices of a `Cⁿ` form
  are `Cⁿ` in the base point.
* `TauCeti.norm_le_of_mem_roots_newtonPolynomial_sliceMoment`: the roots of the Newton polynomial
  of a slice of flux `m` with negative part of bounded mass lie in a fixed disc.
* `TauCeti.tendsto_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment`: the remainders of the
  equation of the Newton coefficients tend to zero in `Lᵖ` on compact sets.
* `TauCeti.exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment`: a subsequence
  of the Newton coefficients converges locally uniformly to Hölder continuous weak solutions of the
  limiting equation.
* `TauCeti.exists_forall_norm_sliceMoment_sub_sum_roots_le`,
  `TauCeti.tendstoUniformlyOn_sliceMoment_sub_sum_roots`: the compact moment lemma for slices, a
  slice of flux `m` with small negative part and small Newton variance integrates a continuous
  weight to nearly its sum over the roots of the Newton polynomial.
* `TauCeti.tendstoLocallyUniformlyOn_sliceMoment_sum_map`: when moreover the Newton coefficients
  converge, the slices converge to the counting measures of the limiting roots.
* `TauCeti.exists_strictMono_contDiffOn_newtonCoeff_sliceMoment`: when the limit forms are Hölder,
  the limits of the Newton coefficients are `C¹` classical solutions of the limiting equation, and
  the slices converge to the counting measures of their roots.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §6.
-/

public section

noncomputable section

open MeasureTheory Filter Complex Metric Finset Topology Polynomial
open scoped ComplexConjugate ENNReal NNReal ContDiff

namespace TauCeti

variable {K : Set ℂ} {R : ℝ}

/-! ### One form -/

section Form

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Smoothness of the Newton coefficients of the slices.** If `T` is `Cⁿ` and vanishes outside
`V × K` for a compact set `K`, then the `j`-th Newton coefficient of the moments
`M_k = ∫ wᵏ dμ_z` of its slices is a `Cⁿ` function of the base point `z`. -/
theorem contDiff_newtonCoeff_sliceMoment {n : ℕ∞} (hK : IsCompact K) (hTc : ContDiff ℝ n T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (j : ℕ) :
    ContDiff ℝ n fun z ↦ newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) j :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_newtonCoeff
    (fun k ↦ (contDiff_sliceMoment hK hTc (contDiff_id.pow k) hT).contDiffAt) j

/-- **The roots of the Newton polynomial of a slice lie in a fixed disc.** Let `T` be a continuous
two-form vanishing outside `V × K`, for a compact set `K` of the closed disc of radius `R ≥ 0`. If
the slice of `T` over `z` has flux `m` and its negative part has mass at most `δ`, then every root
of the Newton polynomial of degree `m` of its moments has norm at most `2 (m + 2 δ + 1) R`. -/
theorem norm_le_of_mem_roots_newtonPolynomial_sliceMoment (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R) (hR : 0 ≤ R) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V} {m : ℕ} {δ : ℝ}
    (hm : ∫ w, T (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∫ w, max (-T (z, w) ![(0, 1), (0, I)]) 0 ≤ δ) {x : ℂ}
    (hx : x ∈ (newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots) :
    ‖x‖ ≤ 2 * ((m + 2 * δ + 1) * R) := by
  -- The moments are bounded by the total variation of the slice, which is at most `m + 2 δ`.
  have hM (k : ℕ) (_ : k ≠ 0) (_ : k ≤ m) :
      ‖sliceMoment T (· ^ k) z‖ ≤ (∫ w, |T (z, w) ![(0, 1), (0, I)]|) * R ^ k :=
    norm_sliceMoment_le_integral_abs_mul hK hTc hT z fun w hw ↦ by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 (hKR hw)) k
  refine (norm_le_of_mem_roots_newtonPolynomial (integral_nonneg fun _ ↦ abs_nonneg _) hR hM
    hx).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) zero_le_two)
  linarith [integral_abs_slice_le hK hTc hT z hm hneg]

end Form

/-! ### Slices and the roots of their Newton polynomials -/

section Roots

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝕜 : Type*} [RCLike 𝕜]

/-- **The compact moment lemma for slices.** Fix a degree `m`, a radius `R`, a continuous weight
`g` and `ε > 0`. There is `δ > 0` with the following property. Let `T` be a continuous two-form on
`V × ℂ` vanishing outside the product of `V` with the closed disc of radius `R`, and let the
slice `μ_z` of `T` over `z` have flux `m`, negative part of mass at most `δ` and Newton
variance `∫ |P_z|² dμ_z⁺` at most `δ`, where `P_z` is the Newton polynomial of degree `m` of the
moments `M_k = ∫ wᵏ dμ_z`. Then `∫ g dμ_z` is within `ε` of `∑_{w ∈ R_z} g(w)`, the sum over the
roots of `P_z` counted with multiplicity. -/
theorem exists_forall_norm_sliceMoment_sub_sum_roots_le (m : ℕ) (R : ℝ) {g : ℂ → 𝕜}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {T : V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {z : V},
      Continuous T → (∀ z, ∀ w ∉ closedBall (0 : ℂ) R, T (z, w) = 0) →
      ∫ w, T (z, w) ![(0, 1), (0, I)] = m →
      ∫ w, max (-T (z, w) ![(0, 1), (0, I)]) 0 ≤ δ →
      ∫ w, max (T (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).eval w‖ ^ 2 ≤ δ →
      ‖sliceMoment T g z -
        ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.map g).sum‖ ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := exists_forall_norm_integral_sub_sum_roots_le m R hg hε
  refine ⟨δ, hδ, fun {T z} hTc hT hm hneg hvar ↦ ?_⟩
  have hK := isCompact_closedBall (0 : ℂ) R
  -- The slice is the difference of the measures with densities its positive and negative parts.
  set σ : Measure ℂ := volume.withDensity fun w ↦ ENNReal.ofReal (T (z, w) ![(0, 1), (0, I)])
  set τ : Measure ℂ := volume.withDensity fun w ↦ ENNReal.ofReal (-T (z, w) ![(0, 1), (0, I)])
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal
    (integrable_comp_slice hK hTc hT z continuous_id' rfl).hasFiniteIntegral
  have : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal
    (integrable_comp_slice hK hTc hT z continuous_neg neg_zero).hasFiniteIntegral
  have hM : (fun k ↦ ∫ w, w ^ k ∂σ - ∫ w, w ^ k ∂τ) = fun k ↦ sliceMoment T (· ^ k) z :=
    funext fun k ↦ integral_withDensity_sub_integral_withDensity_eq_sliceMoment hK hTc hT z
      (continuous_pow k)
  have hreal (ρ : Measure ℂ) [IsFiniteMeasure ρ] : ρ.real Set.univ = ∫ _, (1 : ℝ) ∂ρ := by simp
  have hc := continuous_apply_prodMk_right hTc z ![(0, 1), (0, I)]
  have key := H σ τ
    (withDensity_slice_compl_closedBall_eq_zero (f := fun r ↦ r) subset_rfl hT z rfl)
    (withDensity_slice_compl_closedBall_eq_zero (f := Neg.neg) subset_rfl hT z neg_zero)
    (by
      rw [hreal, hreal, integral_withDensity_sub_integral_withDensity_eq_sliceMoment hK hTc hT z
        continuous_const, sliceMoment_def, ← hm]
      simp)
    (by
      rw [hreal, MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul
        (ρ := fun w ↦ -T (z, w) ![(0, 1), (0, I)]) hc.neg.aemeasurable]
      simpa using hneg)
    (by
      rw [hM, MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul hc.aemeasurable]
      simpa [smul_eq_mul] using hvar)
  rwa [hM, integral_withDensity_sub_integral_withDensity_eq_sliceMoment hK hTc hT z hg] at key

/-- **Slices close to atomic converge to the roots of their Newton polynomials.** Along a filter
`l`, let `T n` be continuous two-forms on `V × ℂ` vanishing outside the product of `V` with the
closed disc of radius `R`, whose slices over a set `S` of base points have flux `m` and
whose negative parts and Newton variances tend to zero uniformly on `S`. Then for every continuous
weight `g`, the difference between `∫ g dμ_z` and the sum of `g` over the roots of the Newton
polynomial of `μ_z`, counted with multiplicity, tends to zero uniformly on `S`. -/
theorem tendstoUniformlyOn_sliceMoment_sub_sum_roots {ι : Type*} {l : Filter ι} {m : ℕ}
    {T : ι → V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {S : Set V} (hTc : ∀ n, Continuous (T n))
    (hT : ∀ n z, ∀ w ∉ closedBall (0 : ℂ) R, T n (z, w) = 0)
    (hm : ∀ n, ∀ z ∈ S, ∫ w, T n (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∀ δ > 0, ∀ᶠ n in l, ∀ z ∈ S, ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ n in l, ∀ z ∈ S, ∫ w, max (T n (z, w) ![(0, 1), (0, I)]) 0 *
      ‖(newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).eval w‖ ^ 2 ≤ δ)
    {g : ℂ → 𝕜} (hg : Continuous g) :
    TendstoUniformlyOn (fun n z ↦ sliceMoment (T n) g z -
      ((newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).roots.map g).sum) 0 l S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, H⟩ := exists_forall_norm_sliceMoment_sub_sum_roots_le (V := V) m R hg
    (half_pos hε)
  filter_upwards [hneg δ hδ, hvar δ hδ] with n hn hv z hz
  rw [Pi.zero_apply, dist_zero_left]
  exact (H (hTc n) (hT n) (hm n z hz) (hn z hz) (hv z hz)).trans_lt (half_lt_self hε)

/-- **The slices converge to the counting measures of the limiting roots.** Along a filter `l`,
let `T n` be continuous two-forms on `V × ℂ`, for a locally compact base `V`, vanishing outside the
product of `V` with the closed disc of radius `R`, whose slices over an open set `U`
of base points have flux `m` and whose negative parts and Newton variances tend to zero uniformly
on compact subsets of `U`. Suppose that the Newton coefficients `b_j` of the slices converge
locally uniformly on `U` to the elementary symmetric functions `e_j(R₀ z)` of multisets `R₀ z` of
`m` complex numbers, continuous on `U`, for `1 ≤ j ≤ m`. Then the slices converge to the counting
measures of the `R₀ z`: for every continuous weight `g`, `∫ g dμ_z` converges locally uniformly on
`U` to `∑_{w ∈ R₀ z} g(w)`. -/
theorem tendstoLocallyUniformlyOn_sliceMoment_sum_map [LocallyCompactSpace V] {ι : Type*}
    {l : Filter ι} {m : ℕ} {T : ι → V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {U : Set V}
    (hU : IsOpen U) (hTc : ∀ n, Continuous (T n))
    (hT : ∀ n z, ∀ w ∉ closedBall (0 : ℂ) R, T n (z, w) = 0)
    (hm : ∀ n, ∀ z ∈ U, ∫ w, T n (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∀ S ⊆ U, IsCompact S → ∀ δ > 0, ∀ᶠ n in l, ∀ z ∈ S,
      ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ δ)
    (hvar : ∀ S ⊆ U, IsCompact S → ∀ δ > 0, ∀ᶠ n in l, ∀ z ∈ S,
      ∫ w, max (T n (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).eval w‖ ^ 2 ≤ δ)
    {R₀ : V → Multiset ℂ} (hcard₀ : ∀ z ∈ U, Multiset.card (R₀ z) = m)
    (hb : ∀ j ∈ Icc 1 m, TendstoLocallyUniformlyOn
      (fun n z ↦ newtonCoeff (fun k ↦ sliceMoment (T n) (· ^ k) z) j) (fun z ↦ (R₀ z).esymm j) l U)
    (hR₀ : ∀ j ∈ Icc 1 m, ContinuousOn (fun z ↦ (R₀ z).esymm j) U) {g : ℂ → 𝕜}
    (hg : Continuous g) :
    TendstoLocallyUniformlyOn (fun n z ↦ sliceMoment (T n) g z) (fun z ↦ ((R₀ z).map g).sum) l
      U := by
  -- The sums of `g` over the roots of the Newton polynomials converge with their coefficients.
  have hroots := tendstoLocallyUniformlyOn_comp_of_esymm (Φ := fun s ↦ (s.map g).sum)
    (Sym.continuous_sum_map hg) hU
    (R := fun n z ↦ (newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).roots)
    (fun n z _ ↦ card_roots_newtonPolynomial _ m) hcard₀
    (fun j hj ↦ (hb j hj).congr fun n z _ ↦
      (esymm_roots_newtonPolynomial _ (Finset.mem_Icc.1 hj).2).symm) hR₀
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun S hSU hS ↦ ?_
  have hdiff := tendstoUniformlyOn_sliceMoment_sub_sum_roots hTc hT
    (fun n z hz ↦ hm n z (hSU hz)) (hneg S hSU hS) (hvar S hSU hS) hg
  exact ((hdiff.add ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hroots S hSU hS)).congr
    (.of_forall fun n z _ ↦ sub_add_cancel _ _)).congr_right fun z _ ↦ zero_add _

end Roots

/-! ### Forms on `ℂ × ℂ` -/

variable {T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ} {S : Set ℂ}

/-- The remainder of the equation of the Newton coefficients of the slices of a `C¹` form is
continuous wherever the coefficients `ν` and `μ` are. -/
private theorem continuousOn_conjWirtingerDeriv_newtonCoeff_add_add (hK : IsCompact K)
    (hTc : ContDiff ℝ 1 T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hν : ContinuousOn ν S)
    (hμ : ContinuousOn μ S) (m j : ℕ) :
    ContinuousOn (fun z ↦
      conjWirtingerDeriv (fun y ↦ newtonCoeff (fun k ↦ sliceMoment T (· ^ k) y) j) z +
        (j * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) j) • ν z +
        ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.map fun w ↦
          conj w * ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.erase
            w).esymm (j - 1)).sum • μ z) S := by
  have hb (i : ℕ) := contDiff_newtonCoeff_sliceMoment (n := 1) hK hTc hT i
  -- The zeroth-order term is a continuous function of the Newton coefficients.
  have hroots := continuousOn_sum_map_conj_mul_esymm_erase (k := j - 1) (U := S)
    (R₀ := fun z ↦ (newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots)
    (fun z _ ↦ card_roots_newtonPolynomial _ m) fun i hi ↦
      (hb i).continuous.continuousOn.congr fun z _ ↦
        esymm_roots_newtonPolynomial _ (Finset.mem_Icc.1 hi).2
  exact (((hb j).continuous_conjWirtingerDeriv.continuousOn.add
    ((continuousOn_const.mul (hb j).continuous.continuousOn).smul hν)).add (hroots.smul hμ))

/-- The remainder of the equation of the Newton coefficients, evaluated on `1`, is continuous
wherever the coefficients `ν` and `μ` are. -/
private theorem continuousOn_conjWirtingerDeriv_newtonCoeff_add_add_apply_one (hK : IsCompact K)
    (hTc : ContDiff ℝ 1 T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hν : ContinuousOn ν S)
    (hμ : ContinuousOn μ S) (m j : ℕ) :
    ContinuousOn (fun z ↦ (
      conjWirtingerDeriv (fun y ↦ newtonCoeff (fun k ↦ sliceMoment T (· ^ k) y) j) z +
        (j * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) j) • ν z +
        ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.map fun w ↦
          conj w * ((newtonPolynomial (fun k ↦ sliceMoment T (· ^ k) z) m).roots.erase
            w).esymm (j - 1)).sum • μ z) 1) S :=
  (continuous_eval_const (1 : ℂ)).comp_continuousOn'
    (continuousOn_conjWirtingerDeriv_newtonCoeff_add_add hK hTc hT hν hμ m j)

/-- The Newton combination of the defects of the moment equations of the slices of a `C¹` form is
continuous wherever the coefficients `ν` and `μ` are. -/
private theorem continuousOn_sum_newtonCoeff_sliceMoment_smul (hK : IsCompact K)
    (hTc : ContDiff ℝ 1 T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hν : ContinuousOn ν S)
    (hμ : ContinuousOn μ S) (j : ℕ) :
    ContinuousOn (fun z ↦ ∑ k ∈ Icc 1 j,
      ((-1) ^ (k - 1) * newtonCoeff (fun k ↦ sliceMoment T (· ^ k) z) (j - k) / k) •
        (conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν z +
          (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ z)) S := by
  refine continuousOn_finsetSum _ fun k _ ↦ ?_
  have hM := contDiff_sliceMoment hK hTc (contDiff_id.pow k) hT
  have hQ := contDiff_sliceMoment (n := 0) hK (hTc.of_le (by simp))
    (contDiff_zero.2 ((continuous_pow (k - 1)).mul continuous_conj)) hT
  have hb := (contDiff_newtonCoeff_sliceMoment (n := 1) hK hTc hT (j - k)).continuous
  exact ((continuousOn_const.mul hb.continuousOn).div_const _).smul
    ((hM.continuous_conjWirtingerDeriv.continuousOn.add
      ((continuousOn_const.mul hM.continuous.continuousOn).smul hν)).add
      ((continuousOn_const.mul hQ.continuous.continuousOn).smul hμ))

variable {m : ℕ}

/-- **The remainders of the equation of the Newton coefficients tend to zero.** Let `T n` be `C¹`
two-forms on `ℂ × ℂ` vanishing outside `ℂ × K`, for a compact set `K` of the closed disc of radius
`R ≥ 0`, and closed over a compact set `S` of the base, over which their slices have flux `m`.
Let `L n (z, w)` be the complex structures whose holomorphic graphs solve
`\bar∂ + ν n W + μ n \bar W`, with `ν n` and `μ n` continuous on `S` and `‖μ n‖ ≤ Λ` there. If
the negative parts and the Newton variances of the slices over `S` tend to zero uniformly, and the
fibre integral `Δ_n(z) = ∫ ‖T n (z, w) - L n (z, w)^* T n (z, w)‖ dw` of twice the part of `T n`
anti-invariant under `L n` tends to zero in `Lᵖ(S)` for some `p ≥ 1`, then, for every
`0 < j ≤ m`, the remainder `\bar∂ b_j + j ν n b_j + μ n ∑_{V ∈ R_z} \bar V e_{j-1}(R_z ∖ V)` of
the equation of the Newton coefficients `b_j` of the slices, `R_z` the roots of their Newton
polynomial of degree `m`, tends to zero in `Lᵖ(S)`, for every measure finite on compact sets. -/
theorem tendsto_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R) (hR : 0 ≤ R) {Λ : ℝ} {T : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ν μ : ℕ → ℂ → ℂ →L⋆[ℂ] ℂ}
    (hTc : ∀ n, ContDiff ℝ 1 (T n)) (hT : ∀ n z, ∀ w ∉ K, T n (z, w) = 0) (hS : IsCompact S)
    (hdT : ∀ n, ∀ z ∈ S, ∀ w, extDeriv (T n) (z, w) = 0)
    (hL₁ : ∀ n z w v, L n (z, w) (v, 0) = (I • v, 2 * I * (ν n z v * w + μ n z v * conj w)))
    (hL₂ : ∀ n z w v, L n (z, w) (0, v) = (0, I * v)) (hνc : ∀ n, ContinuousOn (ν n) S)
    (hμc : ∀ n, ContinuousOn (μ n) S) (hμΛ : ∀ n, ∀ z ∈ S, ‖μ n z‖ ≤ Λ)
    (hm : ∀ n, ∀ z ∈ S, ∫ w, T n (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ S, ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ δ)
    (hvar : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ S, ∫ w, max (T n (z, w) ![(0, 1), (0, I)]) 0 *
      ‖(newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).eval w‖ ^ 2 ≤ δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : Measure ℂ) [IsFiniteMeasureOnCompacts ρ]
    (hΔ : Tendsto (fun n ↦ eLpNorm (fun z ↦
      ∫ w, ‖T n (z, w) - (T n (z, w)).compContinuousLinearMap (L n (z, w))‖) p (ρ.restrict S))
        atTop (𝓝 0))
    {j : ℕ} (hj : 0 < j) (hjm : j ≤ m) :
    Tendsto (fun n ↦ eLpNorm (fun z ↦
      conjWirtingerDeriv (fun y ↦ newtonCoeff (fun k ↦ sliceMoment (T n) (· ^ k) y) j) z +
        (j * newtonCoeff (fun k ↦ sliceMoment (T n) (· ^ k) z) j) • ν n z +
        ((newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).roots.map fun w ↦
          conj w * ((newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).roots.erase
            w).esymm (j - 1)).sum • μ n z) p (ρ.restrict S)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  rcases eq_or_ne ε (∞ : ℝ≥0∞) with rfl | -
  · exact Eventually.of_forall fun _ ↦ le_top
  have hε₂ : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  -- Choose the error `η` of the remainder bound so that `ρ(S)^(1/p) η ≤ ε / 2`.
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (hS.measure_lt_top (μ := ρ)).ne) hε₂
  obtain ⟨δ, hδ, H⟩ := exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment_le
    (V := ℂ) m hR Λ (ε := η) (by exact_mod_cast hη) hj hjm
  -- Eventually the term of the bound coming from `Δ_n` is at most `ε / 2` as well.
  have hΔ' := ENNReal.Tendsto.const_mul hΔ
    (Or.inr (ENNReal.ofReal_ne_top (r := j * ((m + 3) * R) ^ (j - 1))))
  rw [mul_zero] at hΔ'
  have hΔε := ENNReal.tendsto_nhds_zero.1 hΔ' (ε / 2) (pos_iff_ne_zero.2 hε₂)
  filter_upwards [hneg δ hδ, hvar δ hδ, hΔε] with n hn hv hnΔ
  refine (H hK hKR (hTc n) (hT n) hS.measurableSet (hdT n) (hL₁ n) (hL₂ n) (hm n) hn hv (hμΛ n)
    hp ρ ((continuousOn_conjWirtingerDeriv_newtonCoeff_add_add hK (hTc n) (hT n) (hνc n) (hμc n) m
      j).aestronglyMeasurable hS.measurableSet)
    ((continuousOn_sum_newtonCoeff_sliceMoment_smul hK (hTc n) (hT n) (hνc n) (hμc n)
      j).aestronglyMeasurable hS.measurableSet)).trans ?_
  calc _ ≤ ε / 2 + ε / 2 := add_le_add hnΔ (by
        rw [ENNReal.ofReal_coe_nnreal, mul_comm]
        exact hηε.le)
    _ = ε := ENNReal.add_halves ε

/-- The statement of
`TauCeti.exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment` for sequences whose
negative parts have mass at most one over `U` from the start. -/
private theorem exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment_of_le_one
    {p : ℝ≥0} (hp : 2 < p) {U : Set ℂ} (hU : IsOpen U) (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R) (hR : 0 ≤ R) {Λ : ℝ≥0} {T : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ν μ : ℕ → ℂ → ℂ →L⋆[ℂ] ℂ}
    {ν₀ μ₀ : ℂ → ℂ →L⋆[ℂ] ℂ} (hTc : ∀ n, ContDiff ℝ ∞ (T n))
    (hT : ∀ n z, ∀ w ∉ K, T n (z, w) = 0) (hdT : ∀ n, ∀ z ∈ U, ∀ w, extDeriv (T n) (z, w) = 0)
    (hL₁ : ∀ n z w v, L n (z, w) (v, 0) = (I • v, 2 * I * (ν n z v * w + μ n z v * conj w)))
    (hL₂ : ∀ n z w v, L n (z, w) (0, v) = (0, I * v)) (hνc : ∀ n, ContinuousOn (ν n) U)
    (hμc : ∀ n, ContinuousOn (μ n) U) (hνΛ : ∀ n, ∀ z ∈ U, ‖ν n z‖ ≤ Λ)
    (hμΛ : ∀ n, ∀ z ∈ U, ‖μ n z‖ ≤ Λ) (hν : TendstoLocallyUniformlyOn ν ν₀ atTop U)
    (hμ : TendstoLocallyUniformlyOn μ μ₀ atTop U)
    (hm : ∀ n, ∀ z ∈ U, ∫ w, T n (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ U, ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ δ)
    (hneg₁ : ∀ n, ∀ z ∈ U, ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ 1)
    (hvar : ∀ S ⊆ U, IsCompact S → ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      ∫ w, max (T n (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).eval w‖ ^ 2 ≤ δ)
    (hΔ : ∀ S ⊆ U, IsCompact S → Tendsto (fun n ↦ eLpNorm (fun z ↦
      ∫ w, ‖T n (z, w) - (T n (z, w)).compContinuousLinearMap (L n (z, w))‖) p
        (volume.restrict S)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℂ → ℂ, ∃ R₀ : ℂ → Multiset ℂ,
      (∀ j ∈ Icc 1 m, TendstoLocallyUniformlyOn
          (fun n z ↦ newtonCoeff (fun k ↦ sliceMoment (T (φ n)) (· ^ k) z) j) (c j) atTop U ∧
        ∀ S, IsCompact S → S ⊆ U → ∃ C : ℝ≥0, HolderOnWith C (1 - 2 / p) (c j) S) ∧
      (∀ z ∈ U, Multiset.card (R₀ z) = m ∧ ∀ j ∈ Icc 1 m, c j z = (R₀ z).esymm j) ∧
      ∀ j ∈ Icc 1 m, HasWeakConjWirtingerDerivOn volume ⟨U, hU⟩ (c j) fun z ↦
        -((j * c j z) • ν₀ z +
          ((R₀ z).map fun w ↦ conj w * ((R₀ z).erase w).esymm (j - 1)).sum • μ₀ z) 1 := by
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast one_le_two.trans hp.le
  -- The remainders, evaluated on `1`, are continuous on `U` and tend to zero in `Lᵖ` on compact
  -- subsets of `U`.
  have hcont (n j : ℕ) := continuousOn_conjWirtingerDeriv_newtonCoeff_add_add_apply_one hK
    ((hTc n).of_le (by simp)) (hT n) (hνc n) (hμc n) m j
  have hrem (S : Set ℂ) (hSU : S ⊆ U) (hS : IsCompact S) (j : ℕ) (hj : j ∈ Icc 1 m) :
      Tendsto (fun n ↦ eLpNorm (fun z ↦ (conjWirtingerDeriv
          (fun y ↦ newtonCoeff (fun k ↦ sliceMoment (T n) (· ^ k) y) j) z +
        (j * newtonCoeff (fun k ↦ sliceMoment (T n) (· ^ k) z) j) • ν n z +
        ((newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).roots.map fun w ↦
          conj w * ((newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).roots.erase
            w).esymm (j - 1)).sum • μ n z) 1) p (volume.restrict S)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_conjWirtingerDeriv_add_esymm_erase_sliceMoment hK hKR hR
        (fun n ↦ (hTc n).of_le (by simp)) hT hS (fun n z hz ↦ hdT n z (hSU hz)) hL₁ hL₂
        (fun n ↦ (hνc n).mono hSU) (fun n ↦ (hμc n).mono hSU) (fun n z hz ↦ hμΛ n z (hSU hz))
        (fun n z hz ↦ hm n z (hSU hz))
        (fun δ hδ ↦ (hneg δ hδ).mono fun n h z hz ↦ h z (hSU hz)) (hvar S hSU hS)
        hp₁ volume (hΔ S hSU hS) (zero_lt_one.trans_le (Finset.mem_Icc.1 hj).1)
        (Finset.mem_Icc.1 hj).2) (fun _ ↦ bot_le)
      fun n ↦ eLpNorm_mono (((hcont n j).mono hSU).aestronglyMeasurable hS.measurableSet)
        fun z ↦ ?_
    exact (ContinuousLinearMap.le_opNorm _ 1).trans_eq (by rw [norm_one, mul_one])
  refine exists_strictMono_hasWeakConjWirtingerDerivOn_of_esymm hp hU
    (ρ := Real.toNNReal (2 * ((m + 2 * 1 + 1) * R))) (Λ := Λ)
    (b := fun n j z ↦ newtonCoeff (fun k ↦ sliceMoment (T n) (· ^ k) z) j)
    (R := fun n z ↦ (newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).roots)
    (fun n j _ ↦ (contDiff_newtonCoeff_sliceMoment hK (hTc n) (hT n) j).contDiffOn)
    (fun n z _ ↦ card_roots_newtonPolynomial _ m)
    (fun n j hj z _ ↦ (esymm_roots_newtonPolynomial _ (Finset.mem_Icc.1 hj).2).symm)
    (fun n z hz w hw ↦ (norm_le_of_mem_roots_newtonPolynomial_sliceMoment hK hKR hR
      (hTc n).continuous (hT n) (hm n z hz) (hneg₁ n z hz) hw).trans (Real.le_coe_toNNReal _))
    hνΛ hμΛ hν (hν.continuousOn (Frequently.of_forall hνc)) hμ
    (hμ.continuousOn (Frequently.of_forall hμc)) (fun S hSU hS ↦ ?_) fun S hSU hS j hj ↦ ?_
  · -- The remainders are bounded on `S`, so finite in `Lᵖ(S)`, and their sum over `j` tends to
    -- zero; so they are uniformly bounded in `Lᵖ(S)`.
    have hsum := tendsto_finsetSum (Icc 1 m) (hrem S hSU hS)
    rw [sum_const_zero] at hsum
    obtain ⟨B, hB⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hsum).bddAbove_range
    refine ⟨B, fun n j hj ↦ (single_le_sum (fun _ _ ↦ bot_le) hj).trans
      ((ENNReal.coe_toNNReal (ENNReal.sum_ne_top.2 fun i _ ↦ ?_)).symm.trans_le
        (ENNReal.coe_le_coe.2 (hB ⟨n, rfl⟩)))⟩
    exact (((hcont n i).mono hSU).memLp_restrict_of_subset_isCompact hS hS.measurableSet
      subset_rfl _).eLpNorm_ne_top
  · -- On the compact set `S`, convergence in `Lᵖ` gives convergence in `L¹`.
    have := isFiniteMeasure_restrict.2 (hS.measure_lt_top (μ := volume)).ne
    exact (MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm hp₁
      (hrem S hSU hS j hj)).congr fun n ↦ eLpNorm_one_eq_lintegral_eNorm
        (((hcont n j).mono hSU).aestronglyMeasurable hS.measurableSet)

/-- **Limits of the Newton coefficients of the slices of closed two-forms.** Let `T n` be smooth
two-forms on `ℂ × ℂ` vanishing outside `ℂ × K`, for a compact set `K` of the closed disc of radius
`R ≥ 0`, closed over an open set `U` of the base, over which their slices have flux `m`. Let
`L n (z, w)` be the complex structures whose holomorphic graphs solve
`\bar∂ + ν n W + μ n \bar W`, with `ν n` and `μ n` continuous on `U`, bounded there by `Λ` and
converging locally uniformly on `U` to `ν₀` and `μ₀`. Suppose that the negative parts
of the slices over `U` have mass tending to zero uniformly, that their Newton variances tend to zero
uniformly on compact subsets of `U`, and that the fibre integral
`Δ_n(z) = ∫ ‖T n (z, w) - L n (z, w)^* T n (z, w)‖ dw` tends to zero in `Lᵖ` on compact subsets of
`U`, for some `p > 2`.

Then a subsequence of the Newton coefficients `b_j` of the slices converges locally uniformly on
`U` to functions `c j`, `1 ≤ j ≤ m`, which are Hölder continuous of exponent `1 - 2 / p` on compact
sets, are the elementary symmetric functions of `m` points `R₀ z`, and solve in the weak sense

`\bar∂ c_j + j ν₀ c_j + μ₀ ∑_{V ∈ R₀ z} \bar V e_{j-1}(R₀ z ∖ V) = 0`,

the equation of the elementary symmetric functions of `m` solutions of `\bar∂ + ν₀ W + μ₀ \bar W`.
-/
theorem exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment {p : ℝ≥0}
    (hp : 2 < p) {U : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKR : K ⊆ closedBall 0 R)
    (hR : 0 ≤ R) {Λ : ℝ≥0} {T : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ν μ : ℕ → ℂ → ℂ →L⋆[ℂ] ℂ}
    {ν₀ μ₀ : ℂ → ℂ →L⋆[ℂ] ℂ} (hTc : ∀ n, ContDiff ℝ ∞ (T n))
    (hT : ∀ n z, ∀ w ∉ K, T n (z, w) = 0) (hdT : ∀ n, ∀ z ∈ U, ∀ w, extDeriv (T n) (z, w) = 0)
    (hL₁ : ∀ n z w v, L n (z, w) (v, 0) = (I • v, 2 * I * (ν n z v * w + μ n z v * conj w)))
    (hL₂ : ∀ n z w v, L n (z, w) (0, v) = (0, I * v)) (hνc : ∀ n, ContinuousOn (ν n) U)
    (hμc : ∀ n, ContinuousOn (μ n) U) (hνΛ : ∀ n, ∀ z ∈ U, ‖ν n z‖ ≤ Λ)
    (hμΛ : ∀ n, ∀ z ∈ U, ‖μ n z‖ ≤ Λ) (hν : TendstoLocallyUniformlyOn ν ν₀ atTop U)
    (hμ : TendstoLocallyUniformlyOn μ μ₀ atTop U)
    (hm : ∀ n, ∀ z ∈ U, ∫ w, T n (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ U, ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ δ)
    (hvar : ∀ S ⊆ U, IsCompact S → ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      ∫ w, max (T n (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).eval w‖ ^ 2 ≤ δ)
    (hΔ : ∀ S ⊆ U, IsCompact S → Tendsto (fun n ↦ eLpNorm (fun z ↦
      ∫ w, ‖T n (z, w) - (T n (z, w)).compContinuousLinearMap (L n (z, w))‖) p
        (volume.restrict S)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℂ → ℂ, ∃ R₀ : ℂ → Multiset ℂ,
      (∀ j ∈ Icc 1 m, TendstoLocallyUniformlyOn
          (fun n z ↦ newtonCoeff (fun k ↦ sliceMoment (T (φ n)) (· ^ k) z) j) (c j) atTop U ∧
        ∀ S, IsCompact S → S ⊆ U → ∃ C : ℝ≥0, HolderOnWith C (1 - 2 / p) (c j) S) ∧
      (∀ z ∈ U, Multiset.card (R₀ z) = m ∧ ∀ j ∈ Icc 1 m, c j z = (R₀ z).esymm j) ∧
      ∀ j ∈ Icc 1 m, HasWeakConjWirtingerDerivOn volume ⟨U, hU⟩ (c j) fun z ↦
        -((j * c j z) • ν₀ z +
          ((R₀ z).map fun w ↦ conj w * ((R₀ z).erase w).esymm (j - 1)).sum • μ₀ z) 1 := by
  -- From some index `N` on, the negative parts have mass at most one; apply the statement for
  -- such sequences from `N` on.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hneg 1 one_pos)
  have hN' := tendsto_add_atTop_nat N
  obtain ⟨φ, hφ, c, R₀, hc, hR₀, hweak⟩ :=
    exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment_of_le_one hp hU hK hKR
      hR (T := fun n ↦ T (n + N)) (L := fun n ↦ L (n + N)) (ν := fun n ↦ ν (n + N))
      (μ := fun n ↦ μ (n + N)) (fun n ↦ hTc _) (fun n ↦ hT _) (fun n ↦ hdT _) (fun n ↦ hL₁ _)
      (fun n ↦ hL₂ _) (fun n ↦ hνc _) (fun n ↦ hμc _) (fun n ↦ hνΛ _) (fun n ↦ hμΛ _)
      (hν.comp_tendsto hN') (hμ.comp_tendsto hN') (fun n ↦ hm _)
      (fun δ hδ ↦ hN'.eventually (hneg δ hδ)) (fun n ↦ hN _ (Nat.le_add_left N n))
      (fun S hSU hS δ hδ ↦ hN'.eventually (hvar S hSU hS δ hδ))
      fun S hSU hS ↦ (hΔ S hSU hS).comp hN'
  exact ⟨fun n ↦ φ n + N, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N, c, R₀, hc, hR₀,
    hweak⟩

/-- **The limits of the Newton coefficients are classical, and the slices converge to their
roots.** Under the hypotheses of
`TauCeti.exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment`, suppose moreover
that the limit forms `ν₀` and `μ₀` are Hölder of exponent `(1 - 2 / p) / m` on every compact subset
of `U`, as smooth forms are. Then along a subsequence:

* the Newton coefficients `b_j` of the slices converge locally uniformly on `U` to `C¹` functions
  `c_j`, the elementary symmetric functions of multisets `R₀(z)` of `m` complex numbers;
* the `c_j` solve `\bar∂ c_j + j ν₀ c_j + μ₀ ∑_{V ∈ R₀(z)} \bar V e_{j-1}(R₀(z) ∖ V) = 0` at every
  point of `U`, the equation of the elementary symmetric functions of `m` solutions of
  `\bar∂ + ν₀ W + μ₀ \bar W`;
* the slices converge to the counting measures of the `R₀(z)`: for every continuous weight `g`,
  `∫ g dμ_z` converges locally uniformly on `U` to `∑_{w ∈ R₀(z)} g(w)`. -/
theorem exists_strictMono_contDiffOn_newtonCoeff_sliceMoment {p : ℝ≥0}
    (hp : 2 < p) {U : Set ℂ} (hU : IsOpen U) {Λ : ℝ≥0}
    {T : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {ν μ : ℕ → ℂ → ℂ →L⋆[ℂ] ℂ} {ν₀ μ₀ : ℂ → ℂ →L⋆[ℂ] ℂ} (hTc : ∀ n, ContDiff ℝ ∞ (T n))
    (hT : ∀ n z, ∀ w ∉ closedBall (0 : ℂ) R, T n (z, w) = 0)
    (hdT : ∀ n, ∀ z ∈ U, ∀ w, extDeriv (T n) (z, w) = 0)
    (hL₁ : ∀ n z w v, L n (z, w) (v, 0) = (I • v, 2 * I * (ν n z v * w + μ n z v * conj w)))
    (hL₂ : ∀ n z w v, L n (z, w) (0, v) = (0, I * v)) (hνc : ∀ n, ContinuousOn (ν n) U)
    (hμc : ∀ n, ContinuousOn (μ n) U) (hνΛ : ∀ n, ∀ z ∈ U, ‖ν n z‖ ≤ Λ)
    (hμΛ : ∀ n, ∀ z ∈ U, ‖μ n z‖ ≤ Λ) (hν : TendstoLocallyUniformlyOn ν ν₀ atTop U)
    (hν₀ : ∀ S ⊆ U, IsCompact S → ∃ C, HolderOnWith C ((1 - 2 / p) / m) ν₀ S)
    (hμ : TendstoLocallyUniformlyOn μ μ₀ atTop U)
    (hμ₀ : ∀ S ⊆ U, IsCompact S → ∃ C, HolderOnWith C ((1 - 2 / p) / m) μ₀ S)
    (hm : ∀ n, ∀ z ∈ U, ∫ w, T n (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ U, ∫ w, max (-T n (z, w) ![(0, 1), (0, I)]) 0 ≤ δ)
    (hvar : ∀ S ⊆ U, IsCompact S → ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      ∫ w, max (T n (z, w) ![(0, 1), (0, I)]) 0 *
        ‖(newtonPolynomial (fun k ↦ sliceMoment (T n) (· ^ k) z) m).eval w‖ ^ 2 ≤ δ)
    (hΔ : ∀ S ⊆ U, IsCompact S → Tendsto (fun n ↦ eLpNorm (fun z ↦
      ∫ w, ‖T n (z, w) - (T n (z, w)).compContinuousLinearMap (L n (z, w))‖) p
        (volume.restrict S)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℂ → ℂ, ∃ R₀ : ℂ → Multiset ℂ,
      (∀ j ∈ Icc 1 m, TendstoLocallyUniformlyOn
          (fun n z ↦ newtonCoeff (fun k ↦ sliceMoment (T (φ n)) (· ^ k) z) j) (c j) atTop U ∧
        ContDiffOn ℝ 1 (c j) U) ∧
      (∀ z ∈ U, Multiset.card (R₀ z) = m ∧ ∀ j ∈ Icc 1 m, c j z = (R₀ z).esymm j) ∧
      (∀ j ∈ Icc 1 m, ∀ z ∈ U, conjWirtingerDeriv (c j) z + (j * c j z) • ν₀ z +
        ((R₀ z).map fun w ↦ conj w * ((R₀ z).erase w).esymm (j - 1)).sum • μ₀ z = 0) ∧
      ∀ g : ℂ → ℂ, Continuous g → TendstoLocallyUniformlyOn
        (fun n z ↦ sliceMoment (T (φ n)) g z) (fun z ↦ ((R₀ z).map g).sum) atTop U := by
  have hp0 : (0 : ℝ≥0) < p := zero_lt_two.trans hp
  -- The forms vanish outside the closed disc of radius `max R 0`, whose radius is nonnegative.
  obtain ⟨φ, hφ, c, R₀, hc, hR₀, hweak⟩ :=
    exists_strictMono_hasWeakConjWirtingerDerivOn_newtonCoeff_sliceMoment hp hU
      (isCompact_closedBall 0 (max R 0)) subset_rfl (le_max_right R 0) hTc
      (fun n z w hw ↦ hT n z w fun h ↦ hw (closedBall_subset_closedBall (le_max_left R 0) h)) hdT
      hL₁ hL₂ hνc hμc hνΛ hμΛ hν hμ hm hneg hvar hΔ
  -- The weak limits are `C¹` classical solutions, by the Schauder estimate for `\bar∂`.
  have hreg := contDiffOn_and_conjWirtingerDeriv_add_add_eq_zero_of_esymm
    (tsub_pos_of_lt ((div_lt_one hp0).2 hp)) (tsub_lt_self one_pos (div_pos two_pos hp0)) hU hR₀
    (fun j hj S hSU hS ↦ (hc j hj).2 S hS hSU) hν₀ hμ₀ hweak
  refine ⟨φ, hφ, c, R₀, fun j hj ↦ ⟨(hc j hj).1, (hreg j hj).1⟩, hR₀, fun j hj ↦ (hreg j hj).2.1,
    fun g hg ↦ ?_⟩
  -- Along the subsequence the slices satisfy the hypotheses of the convergence to the roots.
  have hφt := hφ.tendsto_atTop
  refine tendstoLocallyUniformlyOn_sliceMoment_sum_map hU (fun n ↦ (hTc (φ n)).continuous)
    (fun n ↦ hT (φ n)) (fun n ↦ hm (φ n))
    (fun S hSU _ δ hδ ↦ (hφt.eventually (hneg δ hδ)).mono fun n hn z hz ↦ hn z (hSU hz))
    (fun S hSU hS δ hδ ↦ hφt.eventually (hvar S hSU hS δ hδ)) (fun z hz ↦ (hR₀ z hz).1)
    (fun j hj ↦ ((hc j hj).1).congr_right fun z hz ↦ (hR₀ z hz).2 j hj)
    (fun j hj ↦ ((hreg j hj).1.continuousOn).congr fun z hz ↦ ((hR₀ z hz).2 j hj).symm) hg

end TauCeti
