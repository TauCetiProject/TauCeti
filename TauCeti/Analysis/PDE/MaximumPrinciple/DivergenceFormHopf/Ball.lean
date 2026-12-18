/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.DivergenceFormHopf
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds
import TauCeti.Topology.Instances.Matrix

/-!
# Hopf's boundary-point lemma for divergence-form equations with Hölder coefficients

Let `B = ball y R` be a ball in an open set `Ω ⊆ ℝ^{n+1}` and let `x₀` lie on its bounding sphere.
Let `a` be uniformly elliptic on `B` with constants `0 < λ ≤ Λ`, not necessarily symmetric, and
`α`-Hölder on `closedBall y R` for some `α > 0`, and let `b` be a measurable drift, bounded on `B`.
Let `u ∈ H¹(Ω)` be a weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu ≥ 0` in `Ω`, that is
`energyFormH1 a b 0 u v ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`; when the drift pairing
`∫_Ω (b · ∇u) v` is integrable, this is the usual weak inequality `a(u, v) + ∫_Ω (b · ∇u) v ≥ 0`
(`TauCeti.PDE.energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner_of_integrable`). Suppose
that `u` agrees almost everywhere on `B` with a function `g` continuous on `closedBall y R`,
`g x₀ < g x` on `B`.
**Hopf's lemma** (`TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg`) says that
`g` leaves `x₀` at a positive linear rate along the inward normal `-ν`, `ν = (x₀ - y) / R`:
`ε t ≤ g (x₀ - t ν) - g x₀` for some `ε > 0` and all small `t > 0`.

The same holds with lower-order terms. For a drift `β ∈ L^q(B)` with a finite exponent
`max(2, n + 1) < q < ∞`, and a zeroth-order coefficient `c ≥ 0` in `L^{q/2}(B)` and in the Morrey
space `L^{1, n + γ}(B)` for some `γ > 0`, a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + βⁱ ∂ᵢu + c u ≥ 0`, in the same sense `energyFormH1 a β c u v ≥ 0`, satisfies the
same conclusion as soon as `c g(x₀) ≤ 0`
(`TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp`). In Rosales's sign
convention these are the terms `cⁱ Dᵢu` with `cⁱ ∈ L^q` and `d u` with `d ≤ 0` in
`L^{q/2} ∩ L^{1,α}`. This is the class of his Theorem 4.1 with no lower-order term inside the
divergence, except that `q > 2` is also required, which matters only in dimension one. A bounded
coefficient lies in both spaces. With a bounded drift, a bounded `c` of either sign is allowed when
`g x₀ = 0`
(`TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_nonpos`). The sign condition
is needed: on `(0, 2)`, `cosh` solves `-u'' + u = 0` and has its minimum `1` over `[0, 2)` only at
`0`, where its derivative vanishes. The Hölder continuity of `a` cannot be dropped, by Meyers'
example (`TauCeti.Analysis.PDE.MaximumPrinciple.HalfDisk`); in non-divergence form no regularity
of the coefficients is needed
(`TauCeti.PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`).

The proofs rescale a small ball tangent to `B` at `x₀` to the unit annulus and apply Hopf's lemma
in normal form there (`TauCeti.Analysis.PDE.MaximumPrinciple.DivergenceFormHopf`). Under
the blow-up the drift and the mass become small in `L^q` and `L^{q/2}` because `q > n + 1`, and
the Morrey norm of the mass is multiplied by a positive power of `ε`.

The first-order term inside the divergence is treated in
`TauCeti.Analysis.PDE.MaximumPrinciple.DivergenceFormHopf.Flux`: for supersolutions of
`-∂ᵢ(aⁱʲ ∂ⱼu + eⁱ u) + βⁱ ∂ᵢu + c u ≥ 0` with a Hölder flux coefficient `e`, under the sign
condition `-∂ᵢeⁱ + c ≥ 0` and `g x₀ ≤ 0`, the same conclusion holds
(`TauCeti.PDE.exists_pos_mul_le_sub_of_forall_energyFormH1_add_setIntegral_flux_nonneg`). That
proof reduces to the results here by the change of unknown `v = e^H (u - g x₀)`, which removes
the flux term. Together they cover the class of Rosales's Theorem 4.1 on a ball, again with `q > 2`.

## References

* L. Rosales, *Generalizing Hopf's boundary point lemma*, Canad. Math. Bull. **62** (2019),
  arXiv:1806.07003, Theorem 4.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 3.4 (the classical boundary-point lemma), Theorem 8.1 and the remark after Theorem 8.16
  (the weak maximum principle with drifts in `L^q`).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace MeasureTheory TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Hopf's lemma -/

/-- **Rescaled coefficients.** For a point `y + R ν` of the sphere `∂B(y, R)` and `0 < ε ≤ R`, the
homothety `T z = ε z + y + (R - ε) ν` maps the closed unit ball into `closedBall y R`, with
`T ν = y + R ν`, and the open unit ball into `ball y R`. The coefficients `a ∘ T` keep the
ellipticity constants, are `α`-Hölder with constant `K_a ε^α`, and stay within `K_a (2 ε)^α` of the
frozen coefficient `a (y + R ν)`. -/
private theorem rescaled_coefficient {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {y ν : E}
    {R lam Lam : ℝ} {α Ka : ℝ≥0} (hν : ‖ν‖ = 1)
    (hell : UniformlyEllipticOn (closedBall y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R)) {ε : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    MapsTo (fun z : E => ε • z + (y + (R - ε) • ν)) (closedBall 0 1) (closedBall y R) ∧
      MapsTo (fun z : E => ε • z + (y + (R - ε) • ν)) (ball 0 1) (ball y R) ∧
      UniformlyEllipticOn (closedBall (0 : E) 1) (fun z => a (ε • z + (y + (R - ε) • ν))) lam
        Lam ∧
      HolderOnWith (Ka * ε.toNNReal ^ (α : ℝ)) α
        (fun z => matrixBilinearForm (a (ε • z + (y + (R - ε) • ν)))) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : E) 1, ‖matrixBilinearForm (a (ε • z + (y + (R - ε) • ν))) -
        matrixBilinearForm (a (y + R • ν))‖ ≤ Ka * (2 * ε) ^ (α : ℝ) := by
  -- `‖T z - y‖ ≤ ε ‖z‖ + (R - ε)`.
  have hnorm : ∀ z : E, dist (ε • z + (y + (R - ε) • ν)) y ≤ ε * ‖z‖ + (R - ε) := fun z => by
    have hsub : ε • z + (y + (R - ε) • ν) - y = ε • z + (R - ε) • ν := by abel
    rw [dist_eq_norm, hsub]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, hν, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hε, abs_of_nonneg (by linarith)]
  have hmaps : MapsTo (fun z : E => ε • z + (y + (R - ε) • ν)) (closedBall 0 1)
      (closedBall y R) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    exact (hnorm z).trans (by nlinarith)
  have hmapsO : MapsTo (fun z : E => ε • z + (y + (R - ε) • ν)) (ball 0 1) (ball y R) :=
    fun z hz => by
      rw [mem_ball_zero_iff] at hz
      exact (hnorm z).trans_lt (by nlinarith)
  have hdist : ∀ z w : E, dist (ε • z + (y + (R - ε) • ν)) (ε • w + (y + (R - ε) • ν)) =
      ε * dist z w := fun z w => by
    rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hε]
  obtain ⟨he1, he2, he3⟩ := uniformlyEllipticOn_iff.1 hell
  refine ⟨hmaps, hmapsO, uniformlyEllipticOn_iff.2 ⟨he1, he2, fun z hz => he3 (hmaps hz)⟩,
    HolderOnWith.of_dist_le fun z hz w hw => ?_, fun z hz => ?_⟩
  · refine (hhol.dist_le (hmaps hz) (hmaps hw)).trans_eq ?_
    rw [hdist, Real.mul_rpow hε.le dist_nonneg, NNReal.coe_mul, NNReal.coe_rpow,
      Real.coe_toNNReal _ hε.le, mul_assoc]
  · have hν1 : ν ∈ closedBall (0 : E) 1 := by rw [mem_closedBall_zero_iff, hν]
    have hTν : ε • ν + (y + (R - ε) • ν) = y + R • ν := by
      rw [sub_smul]
      abel
    have h := hhol.dist_le (hmaps hz) (hmaps hν1)
    simp only at h
    rw [dist_eq_norm, hdist, hTν] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ α.coe_nonneg)
      Ka.coe_nonneg)
    have hzν : dist z ν ≤ 2 := (dist_le_norm_add_norm z ν).trans (by
      rw [mem_closedBall_zero_iff] at hz
      linarith)
    nlinarith

/-- A scale `ε ∈ (0, R]` at which `η = K (2 ε)^α` satisfies `η ≤ 1` and `C η ≤ m / 2`. -/
private theorem exists_scale {K C m R α : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hm : 0 < m) (hR : 0 < R)
    (hα : 0 < α) : ∃ ε, 0 < ε ∧ ε ≤ R ∧ K * (2 * ε) ^ α ≤ 1 ∧ C * (K * (2 * ε) ^ α) ≤ m / 2 := by
  set δ := min 1 (m / (2 * (C + 1)))
  have hδ : 0 < δ := by positivity
  set r := (δ / (K + 1)) ^ α⁻¹
  refine ⟨min R (r / 2), lt_min hR (by positivity), min_le_left _ _, ?_⟩
  have hpow : (2 * min R (r / 2)) ^ α ≤ δ / (K + 1) :=
    (Real.rpow_le_rpow (by positivity) (by linarith [min_le_right R (r / 2)]) hα.le).trans
      (Real.rpow_inv_rpow (by positivity) hα.ne').le
  have hη : K * (2 * min R (r / 2)) ^ α ≤ δ :=
    calc K * (2 * min R (r / 2)) ^ α ≤ K * (δ / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK
      _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have h2 := hη.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  exact ⟨hη.trans (min_le_left _ _), by nlinarith [mul_nonneg hK (Real.rpow_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * min R (r / 2)) α)]⟩

/-- **Undoing the rescaling.** Linear growth of `g` along `t ↦ x₀ - ε t ν` for `0 < t < τ` is linear
growth along `s ↦ x₀ - s ν` for `0 < s < ε τ`. -/
private theorem exists_pos_mul_le_sub_of_rescaled {g : E → ℝ} {x₀ ν : E} {ε τ c : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hc : 0 < c)
    (h : ∀ t ∈ Ioo 0 τ, g x₀ + c * t ≤ g (x₀ - (ε * t) • ν)) :
    ∃ ε' > 0, ∃ δ > 0, ∀ s ∈ Ioo 0 δ, ε' * s ≤ g (x₀ - s • ν) - g x₀ := by
  refine ⟨c / ε, div_pos hc hε, ε * τ, mul_pos hε hτ, fun s hs => ?_⟩
  have ht := h (s / ε) ⟨div_pos hs.1 hε, (div_lt_iff₀' hε).2 hs.2⟩
  rw [mul_div_cancel₀ _ hε.ne'] at ht
  have hrw : c / ε * s = c * (s / ε) := by ring
  linarith

/-- **Boundary values on the annulus.** If `g` is continuous on `closedBall y R`, larger on
`ball y R` than at the point `y + R ν` of its sphere, and `T` maps the closed unit ball into
`closedBall y R` and the open unit ball into `ball y R`, then `g ∘ T` is at least `g (y + R ν)` on
the unit sphere, and at least `g (y + R ν) + θ Φ` on the sphere of radius `1/2`, for some `θ > 0`
and every `κ > 0`. -/
private theorem exists_pos_add_mul_gaussBarrier_le {g : E → ℝ} {y x₀ : E} {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (closedBall y R)) (hmin : ∀ x ∈ ball y R, g x₀ < g x) {T : E → E}
    (hT : Continuous T) (hTc : MapsTo T (closedBall 0 1) (closedBall y R))
    (hTo : MapsTo T (ball 0 1) (ball y R)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ θ > 0, (∀ z ∈ sphere (0 : E) 1, g x₀ ≤ g (T z)) ∧
      ∀ z ∈ sphere (0 : E) (1 / 2), g x₀ + θ * gaussBarrier κ z ≤ g (T z) := by
  have hge : ∀ x ∈ closedBall y R, g x₀ ≤ g x := by
    rw [← closure_ball y hR.ne']
    exact le_on_closure (fun x hx => (hmin x hx).le) continuousOn_const
      (by rwa [closure_ball y hR.ne'])
  have hgT : ContinuousOn (fun z => g (T z)) (sphere (0 : E) (1 / 2)) :=
    hg.comp hT.continuousOn fun z hz => hTc (sphere_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)) hz)
  obtain ⟨z₀, hz₀, hmin₀⟩ := (isCompact_sphere (0 : E) (1 / 2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 (by norm_num)) hgT
  have hz₀b : T z₀ ∈ ball y R :=
    hTo (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)) hz₀)
  set m₀ := Real.exp (-κ * (1 / 2) ^ 2) - Real.exp (-κ)
  have hm₀ : 0 < m₀ := sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith))
  refine ⟨(g (T z₀) - g x₀) / m₀, div_pos (sub_pos.2 (hmin _ hz₀b)) hm₀,
    fun z hz => hge _ (hTc (sphere_subset_closedBall hz)), fun z hz => ?_⟩
  have hΦ : gaussBarrier κ z = m₀ := by rw [gaussBarrier_apply, mem_sphere_zero_iff_norm.1 hz]
  rw [hΦ, div_mul_cancel₀ _ hm₀.ne']
  linarith [isMinOn_iff.1 hmin₀ z hz]

/-- **Rescaled `L^q` functions.** If `F ∈ L^q(B(y, R))` and the homothety `T z = ε z + p`, `ε > 0`,
maps the annulus into `B(y, R)`, then for `s ≥ 0` the function `s (F ∘ T)` lies in `L^q` of the
annulus, with norm at most `s ε^{-(n + 1) / q} ‖F‖_{L^q}`. -/
private theorem memLp_rescaled {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}
    {y p : E} {R ε s : ℝ} {q : ℝ≥0∞} (hF : MemLp F q (volume.restrict (ball y R))) (hε : 0 < ε)
    (hs : 0 ≤ s)
    (hmaps : MapsTo (fun z : E => ε • z + p) (unitAnnulus (n := n) : Set E) (ball y R)) :
    MemLp (fun z => s • F (ε • z + p)) q (volume.restrict (unitAnnulus (n := n) : Set E)) ∧
      (eLpNorm (fun z => s • F (ε • z + p)) q
        (volume.restrict (unitAnnulus (n := n) : Set E))).toReal ≤
        s * ε ^ (-((n : ℝ) + 1) / q.toReal) *
          (eLpNorm F q (volume.restrict (ball y R))).toReal := by
  have hcov := Wkp.IsChangeOfVariables.smul_add_const (k := 1) hε p (U := unitAnnulus (n := n))
    (V := ⟨ball y R, isOpen_ball⟩) hmaps
  have hD := (unitAnnulus (n := n)).isOpen.measurableSet
  have hm := hcov.memLp_comp hD subset_rfl hmaps hF
  refine ⟨hm.const_smul s, ?_⟩
  refine (hcov.lpNorm_le_of_ae_le_mul_comp hD subset_rfl hmaps hs
    (hm.aestronglyMeasurable.const_smul s) hF (ae_of_all _ fun z => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs])).trans_eq ?_
  rw [finrank_euclideanSpace_fin, one_div, ENNReal.toReal_inv, ← mul_assoc]
  congr 2
  rw [show -((n : ℝ) + 1) / q.toReal = (-((n + 1 : ℕ) : ℝ)) * q.toReal⁻¹ by push_cast; ring,
    Real.rpow_mul hε.le, Real.rpow_neg hε.le, Real.rpow_natCast]

/-- **Rescaled mass coefficient in a Morrey space.** If the homothety `T z = ε z + p`, `ε > 0`, maps
the annulus into `B(y, R)`, then the Morrey norm `‖·‖_{L^{1, n + α}}` of `ε² c ∘ T` on the annulus
is at most `ε^{1 + α}` times that of `c` on `B(y, R)`. -/
private theorem morreyNormPow_rescaled_le {c : E → ℝ} {y p : E} {R ε : ℝ} {α : ℝ≥0} (hε : 0 < ε)
    (hmaps : MapsTo (fun z : E => ε • z + p) (unitAnnulus (n := n) : Set E) (ball y R)) :
    morreyNormPow volume (unitAnnulus (n := n) : Set E) 1 (n + α)
        (fun z => ε ^ 2 * c (ε • z + p)) ≤
      ENNReal.ofReal (ε ^ (1 + (α : ℝ))) * morreyNormPow volume (ball y R) 1 (n + α) c := by
  have hfun : (fun z => ε ^ 2 * c (ε • z + p)) = (ε ^ 2) • fun z => c (p + ε • z) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, add_comm]
  have hsub : (unitAnnulus (n := n) : Set E) ⊆ (fun z => p + ε • z) ⁻¹' ball y R :=
    fun z hz => by simpa only [mem_preimage, add_comm] using hmaps hz
  rw [hfun, morreyNormPow_smul zero_le_one, ENNReal.rpow_one]
  calc ‖ε ^ 2‖ₑ * morreyNormPow volume (unitAnnulus (n := n) : Set E) 1 (n + α)
        (fun z => c (p + ε • z))
      ≤ ‖ε ^ 2‖ₑ * morreyNormPow volume ((fun z => p + ε • z) ⁻¹' ball y R) 1 (n + α)
        (fun z => c (p + ε • z)) := by
        gcongr
        exact morreyNormPow_mono_set hsub
    _ = ‖ε ^ 2‖ₑ * (ENNReal.ofReal (ε ^ ((n : ℝ) + α - Module.finrank ℝ E)) *
        morreyNormPow volume (ball y R) 1 (n + α) c) := by
        rw [morreyNormPow_comp_add_smul p hε]
    _ = _ := by
        rw [← mul_assoc, Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_add hε, finrank_euclideanSpace_fin]
        congr 3
        push_cast
        ring

/-- For `δ > 0`, `K ≥ 0` and `m > 0`, every small enough `ε > 0` has `ε^δ K ≤ m`. -/
private theorem exists_pos_forall_rpow_mul_le {δ K m : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hm : 0 < m) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ε ^ δ * K ≤ m := by
  refine ⟨(m / (K + 1)) ^ δ⁻¹, by positivity, fun ε hε hεε₀ => ?_⟩
  have h : ε ^ δ ≤ m / (K + 1) :=
    (Real.rpow_le_rpow hε.le hεε₀ hδ.le).trans_eq (Real.rpow_inv_rpow (by positivity) hδ.ne')
  calc ε ^ δ * K ≤ m / (K + 1) * K := by gcongr
    _ ≤ m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

/-- A scale `ε ∈ (0, R]` as in `exists_scale` at which moreover
`D (ε^{δ₁} N₁ + ε^{δ₂} N₂ + ε^{δ₃} N₃) ≤ m` for exponents `δᵢ > 0` and `Nᵢ ≥ 0`. -/
private theorem exists_scale_of_rpow {K C m R α D δ₁ δ₂ δ₃ N₁ N₂ N₃ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hm : 0 < m) (hR : 0 < R) (hα : 0 < α) (hD : 0 ≤ D) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hδ₃ : 0 < δ₃) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hN₃ : 0 ≤ N₃) :
    ∃ ε, 0 < ε ∧ ε ≤ R ∧ K * (2 * ε) ^ α ≤ 1 ∧ C * (K * (2 * ε) ^ α) ≤ m ∧
      D * (ε ^ δ₁ * N₁ + ε ^ δ₂ * N₂ + ε ^ δ₃ * N₃) ≤ m := by
  have hm' : 0 < m / (3 * (D + 1)) := by positivity
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_pos_forall_rpow_mul_le hδ₁ hN₁ hm'
  obtain ⟨ε₂, hε₂, H₂⟩ := exists_pos_forall_rpow_mul_le hδ₂ hN₂ hm'
  obtain ⟨ε₃, hε₃, H₃⟩ := exists_pos_forall_rpow_mul_le hδ₃ hN₃ hm'
  obtain ⟨ε, hε, hεR, hη1, hCη⟩ := exists_scale hK hC (by positivity : 0 < 2 * m)
    (lt_min hR (lt_min hε₁ (lt_min hε₂ hε₃))) hα
  refine ⟨ε, hε, hεR.trans (min_le_left _ _), hη1, by linarith, ?_⟩
  have h1 := H₁ ε hε (hεR.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 := H₂ ε hε
    (hεR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 := H₃ ε hε
    (hεR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  calc D * (ε ^ δ₁ * N₁ + ε ^ δ₂ * N₂ + ε ^ δ₃ * N₃) ≤ D * (3 * (m / (3 * (D + 1)))) := by
        gcongr
        linarith
    _ = D * m / (D + 1) := by field_simp
    _ ≤ m := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- **The rescaled lower-order terms.** Let `β ∈ L^q(B(y, R))` and `c ∈ L^{q/2}(B(y, R))` with
Morrey norm `‖c‖_{L^{1, n + α}} ≤ M`, and let the homothety `T z = ε z + p`, `ε > 0`, map the
annulus into `B(y, R)`. Then on the annulus `ε β ∘ T ∈ L^q`, `ε² c ∘ T ∈ L^{q/2}` with Morrey norm
at most `ε^{1 + α} M`, and the sum of the three norms is at most
`ε^{1 - (n + 1)/q} ‖β‖_{L^q} + ε^{2 - 2 (n + 1)/q} ‖c‖_{L^{q/2}} + ε^{1 + α} M`. -/
private theorem rescaled_lower_order {β : E → E} {c : E → ℝ} {y p : E} {R ε : ℝ} {q : ℝ≥0∞}
    {α M : ℝ≥0} (hβ : MemLp β q (volume.restrict (ball y R)))
    (hcq : MemLp c (q / 2) (volume.restrict (ball y R)))
    (hcM : morreyNormPow volume (ball y R) 1 (n + α) c ≤ M) (hε : 0 < ε)
    (hmaps : MapsTo (fun z : E => ε • z + p) (unitAnnulus (n := n) : Set E) (ball y R)) :
    MemLp (fun z => ε • β (ε • z + p)) q (volume.restrict (unitAnnulus (n := n) : Set E)) ∧
      MemLp (fun z => ε ^ 2 * c (ε • z + p)) (q / 2)
        (volume.restrict (unitAnnulus (n := n) : Set E)) ∧
      morreyNormPow volume (unitAnnulus (n := n) : Set E) 1 (n + α)
        (fun z => ε ^ 2 * c (ε • z + p)) ≤ ((ε ^ (1 + (α : ℝ))).toNNReal * M : ℝ≥0) ∧
      (eLpNorm (fun z => ε • β (ε • z + p)) q
          (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
        (eLpNorm (fun z => ε ^ 2 * c (ε • z + p)) (q / 2)
          (volume.restrict (unitAnnulus (n := n) : Set E))).toReal +
        (((ε ^ (1 + (α : ℝ))).toNNReal * M : ℝ≥0) : ℝ) ≤
      ε ^ (1 - ((n : ℝ) + 1) / q.toReal) * (eLpNorm β q (volume.restrict (ball y R))).toReal +
        ε ^ (2 - ((n : ℝ) + 1) / (q / 2).toReal) *
          (eLpNorm c (q / 2) (volume.restrict (ball y R))).toReal +
        ε ^ (1 + (α : ℝ)) * M := by
  obtain ⟨hβε, hβεn⟩ := memLp_rescaled hβ hε hε.le hmaps
  obtain ⟨hcε, hcεn⟩ := memLp_rescaled hcq hε (sq_nonneg ε) hmaps
  simp only [smul_eq_mul] at hcε hcεn
  refine ⟨hβε, hcε, (morreyNormPow_rescaled_le hε hmaps).trans ?_, ?_⟩
  · rw [ENNReal.coe_mul, ENNReal.ofReal]
    gcongr
  · -- The scaling exponents: `ε ε^{-(n+1)/q} = ε^{1 - (n+1)/q}` and similarly for `ε²`.
    rw [show ε * ε ^ (-((n : ℝ) + 1) / q.toReal) = ε ^ (1 - ((n : ℝ) + 1) / q.toReal) by
        rw [sub_eq_add_neg, ← neg_div, Real.rpow_add hε, Real.rpow_one]] at hβεn
    rw [show ε ^ 2 * ε ^ (-((n : ℝ) + 1) / (q / 2).toReal) =
        ε ^ (2 - ((n : ℝ) + 1) / (q / 2).toReal) by
        rw [sub_eq_add_neg, ← neg_div, Real.rpow_add hε, Real.rpow_two]] at hcεn
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    linarith

/- Outline of the proof of `exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp`. For
small `ε` the homothety `T z = ε z + y + (R - ε) ν` maps the closed unit ball into
`closedBall y R` and `ν` to `x₀`, and `u ∘ T` is a weak supersolution on the annulus
`D = {1/2 < ‖z‖ < 1}` for coefficients `a ∘ T` close to the frozen matrix `A = a x₀`, the drift
`ε β ∘ T`, and the mass `ε² c ∘ T`. The exponents enter through scaling: `q > n + 1` makes the
drift `ε β ∘ T` small in `L^q(D)` and the mass `ε² c ∘ T` small in `L^{q/2}(D)` as `ε → 0`, and the
Morrey norm `‖ε² c ∘ T‖_{L^{1, n + α}}` is `ε^{1 + α}` times that of `c`
(`TauCeti.MeasureTheory.morreyNormPow_comp_add_smul`). Hopf's lemma on the annulus
(`TauCeti.PDE.exists_add_mul_le_of_forall_energyFormH1_nonneg_unitAnnulus`) then gives linear
growth of `u ∘ T` along the inward normal at `ν`, which is linear growth of `g` at `x₀`. -/
/-- **Hopf's lemma with a drift and a mass term, under the sign condition `c g(x₀) ≤ 0`.** Let
`B = ball y R ⊆ Ω ⊆ ℝⁿ⁺¹` and let `x₀` lie on its bounding sphere. Let `a` be uniformly elliptic on
`B` with constants `λ, Λ`, not necessarily symmetric, and `α`-Hölder on `closedBall y R`, `α > 0`,
let the drift `β` lie in `L^q(B)` for a finite exponent `max(2, n + 1) < q < ∞`, and let the mass
coefficient `c ≥ 0` lie in `L^{q/2}(B)` and in the Morrey space `L^{1, n + γ}(B)` for some
`γ > 0`. Let `u ∈ H¹(Ω)` be a weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + βⁱ ∂ᵢu + c u ≥ 0` in `Ω`, in
the sense that `energyFormH1 a β c u v ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`, which is the usual
split weak inequality when the drift and mass pairings are integrable. Let `u` be equal almost
everywhere on `B` to a function `g` continuous on `closedBall y R` with `g x₀ < g x` for every
`x ∈ B`, and suppose that `c g(x₀) ≤ 0` on `B`, for instance `g x₀ ≤ 0`. Then, with
`ν = (x₀ - y) / R` the outer unit normal of `B` at `x₀`, `ε t ≤ g (x₀ - t ν) - g x₀` for some
`ε > 0` and all small `t > 0`.

This is Rosales's Theorem 4.1 in the case with no lower-order term inside the divergence: in his
sign convention the drift is `cⁱ ∈ L^q` and the zeroth-order coefficient is `d = -c ≤ 0` in
`L^{q/2} ∩ L^{1, n + γ}`, his `L^{q/2} ∩ L^{1,α}` in dimension `n + 1`. The bound `q > n + 1` is a
scaling condition, and `q > 2`, which matters only in dimension one, is a hypothesis of the weak
comparison principle with a drift in `L^q`. The sign condition cannot be dropped: on the interval
`(0, 2)`, `cosh` solves `-u'' + u = 0`, and its minimum `cosh 0 = 1` over `[0, 2)` is attained
only at the boundary point `0`, where its derivative vanishes. -/
theorem exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp {Ω : Opens E}
    {u : W1p volume Ω 2} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {β : E → E}
    {c g : E → ℝ} {y x₀ : E} {R lam Lam : ℝ} {α γ Ka : ℝ≥0} {q : ℝ≥0∞} (hα : 0 < α)
    (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R) (hB : ball y R ⊆ Ω)
    (hell : UniformlyEllipticOn (ball y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (hβ : MemLp β q (volume.restrict (ball y R))) (hq2 : 2 < q) (hqn : (n : ℝ) + 1 < q.toReal)
    (hcq : MemLp c (q / 2) (volume.restrict (ball y R))) (hc0 : ∀ x ∈ ball y R, 0 ≤ c x)
    (hγ : 0 < γ) (hcM : morreyNormPow volume (ball y R) 1 (n + γ) c ≠ ⊤)
    (hu : ∀ v : W1p0 volume Ω 2, (∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value (v : W1p volume Ω 2) x) → 0 ≤ energyFormH1 a β c u (v : W1p volume Ω 2))
    (hg : ContinuousOn g (closedBall y R))
    (hug : W1p.value u =ᵐ[volume.restrict (ball y R)] g)
    (hmin : ∀ x ∈ ball y R, g x₀ < g x) (hcg : ∀ x ∈ ball y R, c x * g x₀ ≤ 0) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ε * t ≤ g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀ := by
  have hq0 : 0 < q.toReal := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- Ellipticity extends to the closed ball, by continuity of the coefficients.
  replace hell : UniformlyEllipticOn (closedBall y R) a lam Lam := by
    have h := hell.closure_of_continuousOn
      (by rw [closure_ball y hR.ne']; exact hhol.continuousOn hα)
    rwa [closure_ball y hR.ne'] at h
  -- A common exponent `α₁ ≤ 1/2` for the coefficients and the Morrey norm of the mass.
  set α₁ : ℝ≥0 := min (min α γ) (1 / 2)
  have hα₁ : 0 < α₁ := lt_min (lt_min hα hγ) (by norm_num)
  have hα₁1 : α₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K₁, hhol₁⟩ : ∃ K₁ : ℝ≥0,
      HolderOnWith K₁ α₁ (fun x => matrixBilinearForm (a x)) (closedBall y R) :=
    ⟨_, hhol.of_le_of_norm_le (D := Lam.toNNReal) (fun x hx =>
      (hell.opNorm_matrixBilinearForm_le hx).trans (Real.le_coe_toNNReal _))
      ((min_le_left _ _).trans (min_le_left _ _)) one_pos⟩
  have hcM₁ : morreyNormPow volume (ball y R) 1 (n + α₁) c ≠ ⊤ := by
    have hαγ : (α₁ : ℝ) ≤ γ := NNReal.coe_le_coe.2 ((min_le_left _ _).trans (min_le_right _ _))
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcM)
      (morreyNormPow_le_ofReal_rpow_mul_of_le isBounded_ball (diam_ball hR.le) (by positivity)
        (by positivity) (by linarith))
  set Mc : ℝ≥0 := (morreyNormPow volume (ball y R) 1 (n + α₁) c).toNNReal
  have hMc : morreyNormPow volume (ball y R) 1 (n + α₁) c = Mc := (ENNReal.coe_toNNReal hcM₁).symm
  -- The normal, the frozen matrix and the exponent of the barrier.
  set ν : E := R⁻¹ • (x₀ - y)
  have hxy : ‖x₀ - y‖ = R := by rw [← dist_eq_norm]; exact hx₀
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, hxy, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_cancel₀ hR.ne']
  have hx₀ν : y + R • ν = x₀ := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  obtain ⟨hlam, -, hell₃⟩ := uniformlyEllipticOn_iff.1 hell
  have hA := (hell₃ (sphere_subset_closedBall hx₀)).1
  set κ := 2 * |(a x₀).trace| / lam + 1
  have hκ : 0 < κ := by positivity
  have hκ1 : 1 ≤ κ := le_add_of_nonneg_left (by positivity)
  have hκT : 2 * |(a x₀).trace| ≤ lam * κ := by
    rw [mul_add, mul_div_cancel₀ _ hlam.ne', mul_one]
    exact le_add_of_nonneg_right hlam.le
  obtain ⟨C, D, hC, hD, HF⟩ := exists_add_mul_le_of_forall_energyFormH1_nonneg_unitAnnulus
    (n := n) ν hν hα₁ hα₁1 hq2 hqn hlam Lam hκ1
  -- A scale `ε` at which the rescaled coefficients are close enough to the frozen matrix and at
  -- which the rescaled drift and mass are small: their norms scale like positive powers of `ε`.
  set m₁ := min 1 (κ * Real.exp (-κ) / 4)
  have hδβ : 0 < 1 - ((n : ℝ) + 1) / q.toReal := by
    rw [sub_pos, div_lt_one hq0]
    exact hqn
  have hδc : 0 < 2 - ((n : ℝ) + 1) / (q / 2).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨ε, hε, hεR, hη1, hCη, hsmall⟩ := exists_scale_of_rpow K₁.coe_nonneg hC
    (lt_min one_pos (by positivity) : 0 < m₁) hR (NNReal.coe_pos.2 hα₁) hD hδβ hδc
    (by positivity : 0 < 1 + (α₁ : ℝ)) (N₁ := (eLpNorm β q (volume.restrict (ball y R))).toReal)
    (N₂ := (eLpNorm c (q / 2) (volume.restrict (ball y R))).toReal) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg Mc.coe_nonneg
  set p : E := y + (R - ε) • ν
  obtain ⟨hmaps, hmapsO, hbell, hbh, hbA⟩ := rescaled_coefficient hν hell hhol₁ hε hεR
  have hT : Continuous fun z : E => ε • z + p := (continuous_id.const_smul ε).add continuous_const
  have hmapsD : MapsTo (fun z : E => ε • z + p) (unitAnnulus (n := n) : Set E) (ball y R) :=
    fun z hz => hmapsO (unitAnnulus_subset_ball hz)
  -- The rescaled supersolution on the annulus, its continuous representative and boundary values.
  obtain ⟨uε, huεv, huε⟩ := exists_supersolution_comp_smul_add_const hu hε p unitAnnulus
    (fun z hz => hB (hmapsD hz))
  have hcov := Wkp.IsChangeOfVariables.smul_add_const (k := 1) hε p (U := unitAnnulus)
    (V := ⟨ball y R, isOpen_ball⟩) hmapsD
  have huĝ : W1p.value uε =ᵐ[volume.restrict (unitAnnulus (n := n) : Set E)]
      fun z => g (ε • z + p) := by
    filter_upwards [huεv, hcov.ae_comp hug] with z h1 h2
    rw [h1, h2]
  obtain ⟨θ, hθ, h1, h2⟩ := exists_pos_add_mul_gaussBarrier_le hR hg hmin hT hmaps hmapsO hκ
  have hKb : ((K₁ * ε.toNNReal ^ (α₁ : ℝ) : ℝ≥0) : ℝ) ≤ K₁ * (2 * ε) ^ (α₁ : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ hε.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le (by linarith) α₁.coe_nonneg)
      K₁.coe_nonneg
  -- The rescaled drift `ε β ∘ T` and mass `ε² c ∘ T`, small at this scale.
  obtain ⟨hβε, hcε, hcεM, hnorm⟩ := rescaled_lower_order hβ hcq hMc.le hε hmapsD
  have hlin := HF hbell hbh hKb hη1 (by rw [hx₀ν] at hbA; exact hbA) hCη hβε hcε
    (fun z hz => mul_nonneg (sq_nonneg ε) (hc0 _ (hmapsD hz))) hcεM
    ((mul_le_mul_of_nonneg_left hnorm hD).trans hsmall) hA (le_abs_self _)
    (by rwa [abs_abs]) huε (hg.comp hT.continuousOn hmaps) huĝ
    (fun z hz => by
      rw [mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (hcg _ (hmapsD hz))) hθ.le h1 h2
  -- Undo the rescaling: the point `(1 - t) ν` of the annulus is `x₀ - ε t ν`.
  refine exists_pos_mul_le_sub_of_rescaled (c := θ * (κ * Real.exp (-κ) / 2))
    (τ := 1 / 2) hε (by norm_num) (by positivity) fun t ht => ?_
  have hpt : ε • ((1 - t) • ν) + p = x₀ - (ε * t) • ν := by
    rw [← hx₀ν, smul_smul, mul_sub, mul_one]
    simp only [p, sub_smul]
    abel
  have h := hlin t ht
  rwa [Function.comp_apply, hpt] at h

/-- A measurable coefficient bounded on `ball y R` lies in `L^{(n + 3)/2}` there and in the Morrey
space `L^{1, n + 1/2}` there. -/
private theorem memLp_and_morreyNormPow_ne_top_of_bound {c : E → ℝ} {y : E} {R M : ℝ}
    (hcm : AEStronglyMeasurable c (volume.restrict (ball y R)))
    (hcM : ∀ x ∈ ball y R, |c x| ≤ M) :
    MemLp c (((n + 3 : ℕ) : ℝ≥0∞) / 2) (volume.restrict (ball y R)) ∧
      morreyNormPow volume (ball y R) 1 (n + ((1 / 2 : ℝ≥0) : ℝ)) c ≠ ⊤ := by
  have : IsFiniteMeasure (volume.restrict (ball y R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hc : MemLp c ⊤ (volume.restrict (ball y R)) :=
    memLp_top_of_bound hcm M ((ae_restrict_iff' measurableSet_ball).2
      (ae_of_all _ fun x hx => (Real.norm_eq_abs _).trans_le (hcM x hx)))
  refine ⟨hc.mono_exponent le_top, ne_top_of_le_ne_top ?_ (morreyNormPow_le_eLpNorm_rpow_mul
    (p := 1) (q := 2 * ((n : ℝ) + 1)) one_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    hcm |>.trans_eq' ?_)⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_one
      (hc.mono_exponent le_top).eLpNorm_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) measure_closedBall_lt_top.ne)
  · congr 1
    rw [finrank_euclideanSpace_fin]
    push_cast
    field_simp
    ring

/-- A drift bounded on `ball y R` lies in `L^{n+3}` there, and `n + 3 > max 2 (n + 1)`. -/
private theorem memLp_exponent_add_three {b : E → E} {y : E} {R Bb : ℝ}
    (hbm : AEStronglyMeasurable b (volume.restrict (ball y R))) (hbB : ∀ x ∈ ball y R, ‖b x‖ ≤ Bb) :
    MemLp b ((n + 3 : ℕ) : ℝ≥0∞) (volume.restrict (ball y R)) ∧ 2 < ((n + 3 : ℕ) : ℝ≥0∞) ∧
      (n : ℝ) + 1 < ((n + 3 : ℕ) : ℝ≥0∞).toReal := by
  have : IsFiniteMeasure (volume.restrict (ball y R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact ⟨(memLp_top_of_bound hbm Bb ((ae_restrict_iff' measurableSet_ball).2
    (ae_of_all _ hbB))).mono_exponent le_top, by exact_mod_cast (by omega : 2 < n + 3),
    by rw [ENNReal.toReal_natCast]; push_cast; linarith⟩

/-- **Hopf's boundary-point lemma for divergence-form equations with Hölder coefficients.** Let
`B = ball y R ⊆ Ω` and let `x₀` lie on its bounding sphere. Let `a` be uniformly elliptic on `B`
with constants `λ, Λ`, not necessarily symmetric, and `α`-Hölder on `closedBall y R`, `α > 0`, and
let `b` be a measurable drift with `‖b‖ ≤ B_b` on `B`. Let `u ∈ H¹(Ω)` be a weak supersolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu ≥ 0` in `Ω`, that is `energyFormH1 a b 0 u v ≥ 0` for every nonnegative
`v ∈ H¹₀(Ω)`, equal almost everywhere on `B` to a function `g` continuous on `closedBall y R` with
`g x₀ < g x` for every `x ∈ B`. Then `g` leaves its minimum `x₀` at a positive linear rate along
the inward normal: with `ν = (x₀ - y) / R` the outer unit normal of `B` at `x₀`,
`ε t ≤ g (x₀ - t ν) - g x₀` for some `ε > 0` and all small `t > 0`. -/
theorem exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg {Ω : Opens E}
    {u : W1p volume Ω 2} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {g : E → ℝ}
    {y x₀ : E} {R lam Lam Bb : ℝ} {α Ka : ℝ≥0} (hα : 0 < α) (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R)
    (hB : ball y R ⊆ Ω) (hell : UniformlyEllipticOn (ball y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (hbm : AEStronglyMeasurable b (volume.restrict (ball y R)))
    (hbB : ∀ x ∈ ball y R, ‖b x‖ ≤ Bb)
    (hu : ∀ v : W1p0 volume Ω 2, (∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value (v : W1p volume Ω 2) x) → 0 ≤ energyFormH1 a b 0 u (v : W1p volume Ω 2))
    (hg : ContinuousOn g (closedBall y R))
    (hug : W1p.value u =ᵐ[volume.restrict (ball y R)] g)
    (hmin : ∀ x ∈ ball y R, g x₀ < g x) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ε * t ≤ g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀ :=
  have hb := memLp_exponent_add_three hbm hbB
  exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp (γ := 1) hα hR hx₀ hB hell hhol
    hb.1 hb.2.1 hb.2.2 MemLp.zero (fun _ _ => le_rfl) one_pos
    (by rw [morreyNormPow_zero one_pos]; exact ENNReal.zero_ne_top) hu hg hug hmin
    (fun _ _ => by simp)

/-- **Hopf's boundary-point lemma for divergence-form equations with a drift and a mass term.**
Let `B = ball y R ⊆ Ω` and let `x₀` lie on its bounding sphere. Let `a` be uniformly elliptic on
`B` with constants `λ, Λ`, not necessarily symmetric, and `α`-Hölder on `closedBall y R`, `α > 0`,
let `b` be a measurable drift with `‖b‖ ≤ B_b` on `B`, and let `c` be measurable with `|c| ≤ M` on
`B`. Let `u ∈ H¹(Ω)` be a weak supersolution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u ≥ 0` in `Ω`, that is
`a(u, v) + ∫ (b · ∇u) v + ∫ c u v ≥ 0` for every nonnegative `v ∈ H¹₀(Ω)`, equal almost everywhere
on `B` to a function `g` continuous on `closedBall y R` with `g x₀ < g x` for every `x ∈ B` and
`g x₀ ≤ 0`. Suppose moreover that `c ≥ 0` on `B` or `g x₀ = 0`. Then, with `ν = (x₀ - y) / R` the
outer unit normal of `B` at `x₀`, `ε t ≤ g (x₀ - t ν) - g x₀` for some `ε > 0` and all small
`t > 0`.

When `g x₀ = 0`, `u ≥ 0` on `B`, so the negative part of `c` may be dropped and `c` may have
either sign. The sign condition `g x₀ ≤ 0` cannot be dropped: on the interval `(0, 2)`, `cosh`
solves `-u'' + u = 0`, and its minimum `cosh 0 = 1` over `[0, 2)` is attained only at the boundary
point `0`, where its derivative vanishes. -/
theorem exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_nonpos {Ω : Opens E}
    {u : W1p volume Ω 2} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E}
    {c g : E → ℝ} {y x₀ : E} {R lam Lam Bb M : ℝ} {α Ka : ℝ≥0} (hα : 0 < α) (hR : 0 < R)
    (hx₀ : x₀ ∈ sphere y R) (hB : ball y R ⊆ Ω) (hell : UniformlyEllipticOn (ball y R) a lam Lam)
    (hhol : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall y R))
    (hbm : AEStronglyMeasurable b (volume.restrict (ball y R)))
    (hbB : ∀ x ∈ ball y R, ‖b x‖ ≤ Bb)
    (hcm : AEStronglyMeasurable c (volume.restrict (ball y R)))
    (hcM : ∀ x ∈ ball y R, |c x| ≤ M)
    (hu : ∀ v : W1p0 volume Ω 2, (∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value (v : W1p volume Ω 2) x) → 0 ≤ energyFormH1 a b c u (v : W1p volume Ω 2))
    (hg : ContinuousOn g (closedBall y R))
    (hug : W1p.value u =ᵐ[volume.restrict (ball y R)] g)
    (hmin : ∀ x ∈ ball y R, g x₀ < g x) (hg₀ : g x₀ ≤ 0)
    (hsign : (∀ x ∈ ball y R, 0 ≤ c x) ∨ g x₀ = 0) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ε * t ≤ g (x₀ - t • (R⁻¹ • (x₀ - y))) - g x₀ := by
  obtain ⟨hb, hq2, hqn⟩ := memLp_exponent_add_three hbm hbB
  rcases hsign with hc0 | hg0
  · obtain ⟨hcq, hcM'⟩ := memLp_and_morreyNormPow_ne_top_of_bound hcm hcM
    exact exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp hα hR hx₀ hB hell hhol hb
      hq2 hqn hcq hc0 (by norm_num) hcM' hu hg hug hmin
      fun x hx => mul_nonpos_of_nonneg_of_nonpos (hc0 x hx) hg₀
  -- When `g x₀ = 0`, `u ≥ 0` on `B`, so on `B` the mass coefficient may be replaced by `c⁺`.
  set U : Opens E := ⟨ball y R, isOpen_ball⟩
  have hU : U ≤ Ω := hB
  have hcm' : AEStronglyMeasurable (fun x => max (c x) 0) (volume.restrict (ball y R)) :=
    hcm.sup aestronglyMeasurable_const
  have ham : AEStronglyMeasurable a (volume.restrict (ball y R)) :=
    ((continuousOn_of_continuousOn_matrixBilinearForm (hhol.continuousOn hα)).mono
      ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have ha := memLp_energyIntegrand_of_bounds (b := b) (c := 0) (beta := Bb) (gamma := 0)
    (Omega := U) hell.upper_nonneg ham hbm aestronglyMeasurable_const
    (fun _x hx eta xi => hell.upper_bound hx eta xi) hbB (fun _ _ => by simp)
  have hu0 : ∀ᵐ x ∂volume.restrict (ball y R), 0 ≤ W1p.value u x := by
    filter_upwards [hug, ae_restrict_mem measurableSet_ball] with x h hx
    rw [h, ← hg0]
    exact (hmin x hx).le
  obtain ⟨hcq, hcM'⟩ := memLp_and_morreyNormPow_ne_top_of_bound hcm' fun x hx => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hcM x hx)) ((abs_nonneg _).trans (hcM x hx))
  exact exists_pos_mul_le_sub_of_forall_energyFormH1_nonneg_of_memLp (Ω := U) hα hR hx₀ le_rfl
    hell hhol hb hq2 hqn hcq (fun _ _ => le_max_right _ _) (by norm_num) hcM'
    (energyFormH1_restrictL_max_nonneg hU ha (memLp_top_of_bound hcm M
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx =>
        (Real.norm_eq_abs _).trans_le (hcM x hx)))) hu hu0) hg
    ((W1p.value_restrictL_ae hU u).trans hug) hmin fun x _ => by rw [hg0, mul_zero]

end PDE

end TauCeti
