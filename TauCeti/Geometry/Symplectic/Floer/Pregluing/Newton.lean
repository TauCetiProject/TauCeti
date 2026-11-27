/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Gluing Floer cylinders broken at an orbit

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a
family of endomorphisms, both of period one in `t`, and consider the Floer operator of the
cylindrical datum `K = H_t dt`, `F(w) = ∂s w + J_t(w) (∂t w - X_{H_t}(w))`. A broken Floer
trajectory is a pair of Floer cylinders `u` and `v` asymptotic to the same one-periodic orbit `x`,
`u` as `s → +∞` and `v` as `s → -∞`. This file glues such a pair: for every large gluing parameter
`R` it corrects the pre-glued map `w_R` (`TauCeti.Floer.preglue`) to an actual solution
`w_R + ξ_R`, with `ξ_R` exponentially small in `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`.

The proof combines three estimates.

* **The defect.** If `u` and `v` converge to `x` exponentially in `C¹`, at the rate `κ`, the
  Floer operator `F(w_R)` of the pre-glued map has `Lᵖ` norm `O(e^{-κ R})`
  (`TauCeti.SymplecticForm.`
  `exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`).
* **Uniformly bounded right inverses.** If the linearized operators `D_u` and `D_v`, from
  `W^{1,p}` to `Lᵖ`, have bounded right inverses `Q_u` and `Q_v`, as they do along regular
  trajectories, then for every large `R` the linearized operator `D_{w_R}` has a right inverse of
  norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`).
* **The Newton step.** For the quasilinear section `S` of the Floer operator around `w_R`, the
  Floer section `TauCeti.SymplecticForm.floerSection`, a defect `c` with `2 ‖Q‖² Λ ‖c‖ < 1` is
  corrected by a zero `ξ` of `c + S` of norm at most `2 ‖Q‖ ‖c‖`
  (`TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero`). Here `Λ` depends only on
  bounds for `J`, its derivative, the derivative of the zeroth-order term
  `G = -J X_H` and `∂t w_R`, which are uniform in `R`.

The linearization of the Floer section at `0`, which the Newton step inverts, is the linearized
operator `D_{w_R}` (`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerSobolevOperator` at
the reference map). For a single approximate solution `w` the Newton step is
`TauCeti.SymplecticForm.exists_norm_le_ae_floer_of_comp_eq_id`: a right inverse `Q` of `D_w` with
`2 ‖Q‖² Λ ‖F(w)‖ < 1` gives a solution `w + ξ` with `‖ξ‖ ≤ 2 ‖Q‖ ‖F(w)‖`.

**The glued solutions.** Since the defect is `O(e^{-κ R})` and the constants of the Newton step are
uniform in `R`, the Newton condition holds for every large `R`, and the correction satisfies
`‖ξ_R‖ ≤ C e^{-κ R}`. The equation `F(w_R) + S ξ_R = 0` in `Lᵖ` says that `w_R + ξ_R` solves the
Floer equation `∂s u + J_t(u) (∂t u - X_{H_t}(u)) = 0` almost everywhere on the strip, with the
weak derivatives of `ξ_R`
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue`).
When `J_t` is a complex structure and the data are of class `C^ℓ`, elliptic regularity
(`TauCeti.SymplecticForm.contDiff_add_continuousValue_of_ae_floer`) makes the glued map
`w_R + ξ_R` of class `C^ℓ`
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_contDiff_ae_floer_preglue`). This is the
existence half of the gluing theorem for broken Floer trajectories. Two complements are not
treated here: the uniqueness of the correction in the range of a right inverse of `D_{w_R}`, which
the Newton step supplies (`TauCeti.eq_of_add_quasilinearSection_eq_zero`), and the surjectivity of
gluing, that the glued solutions exhaust the solutions near the broken trajectory.

The Newton step needs global bounds: `J`, its derivative `J'` and the derivative `G'` of the
zeroth-order term bounded, and `J'` and `G'` Lipschitz in the value, uniformly in the domain point,
as for data that are constant outside a compact set. The `t`-derivatives of `u` and `v` are bounded.

## Main results

* `TauCeti.SymplecticForm.exists_norm_le_ae_floer_of_comp_eq_id`: the Newton step at one
  approximate solution of the Floer equation.
* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue`: for every large `R`
  there is `ξ_R ∈ W^{1,p}` with `‖ξ_R‖ ≤ C e^{-κ R}` such that `w_R + ξ_R` solves the Floer
  equation almost everywhere.
* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_contDiff_ae_floer_preglue`: for `C^ℓ`
  data with `J_t² = -1`, the glued maps `w_R + ξ_R` are moreover of class `C^ℓ`.

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813, on gluing Floer trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on gluing by the Newton iteration.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At the reference map, the linearization of the Floer coefficients on `W^{1,p}` of the cylinder
is the linearized operator `D_w`. -/
private theorem quasilinearLinearization_zero_eq_floerSobolevOperator (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ × ℝ → V → V →L[ℝ] V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {G' : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V} {B C : ℝ} {K L : ℝ≥0}
    (hJc : Continuous (uncurry J)) (hJ'c : Continuous (uncurry J'))
    (hG'c : Continuous (uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    quasilinearLinearization (continuousValue p) J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 =
      ω.floerSobolevOperator p J Ks Kt w := by
  have hv : w + ⇑(continuousValue p (0 : CylinderSobolev.W1p V p)) = w := by simp
  have h := quasilinearLinearization_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K (B' := B) 0 (fun z ↦ by simpa using hJ z (w z)) (fun z ↦ by simpa using hG z (w z))
    (by simpa using hKs) (by simpa using hKt) ?_ ?_
  · rwa [hv] at h
  · filter_upwards [Lp.coeFn_zero (V × V × V) p stripMeasure] with z hz
    simp only [hv, Submodule.coe_zero, hz, Pi.zero_apply, Prod.snd_zero, add_zero]
  · simpa [hv] using Eventually.of_forall hwB

/-- The zeroth-order term `G(z, y) = -J_t(y) X_{H_t}(y)` of the Floer operator of the cylindrical
datum `K = H_t dt` is jointly continuous when `J` is continuous and `H` is `C¹`. -/
private theorem continuous_uncurry_floerZerothOrder (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V}
    {H : ℝ → V → ℝ} (hJ : Continuous (uncurry J)) (hH : ContDiff ℝ 1 (uncurry H)) :
    Continuous (uncurry (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2))) := by
  have hpt : Continuous fun q : (ℝ × ℝ) × V ↦ (q.1.2, q.2) :=
    continuous_fst.snd.prodMk continuous_snd
  have hG : uncurry (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)) =
      fun q : (ℝ × ℝ) × V ↦ -(J q.1.2 q.2 (ω.hamiltonianVectorField (H q.1.2) q.2)) := by
    funext ⟨z, y⟩
    simp [floerZerothOrder_def]
  rw [hG]
  exact ((hJ.comp hpt).clm_apply ((ω.contDiff_hamiltonianVectorField_uncurry (n := 0)
    (by simpa using hH)).continuous.comp hpt)).neg

/-- **The Newton step at one approximate solution.** Let `w` be a `C¹` map with `∂t w` bounded by
`B`, whose Floer operator for the datum `K = H_t dt` has `Lᵖ` norm at most `δ`. If the linearized
operator `D_w : W^{1,p} → Lᵖ` has a right inverse `Q` with `2 ‖Q‖² Λ δ < 1`, where
`Λ = ‖e‖ (2 K + M B + N)` is formed from the norm of the Sobolev embedding `e`, the bound `K` and
the Lipschitz constant `M` of `J'`, and the Lipschitz constant `N` of `G'`, then there is a jet
`(ξ, ξ_s, ξ_t) ∈ W^{1,p}` of norm at most `2 ‖Q‖ δ` for which `w + ξ` solves the Floer equation
almost everywhere. -/
theorem exists_norm_le_ae_floer_of_comp_eq_id (ω : SymplecticForm V) (hp : 2 < p)
    (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {H : ℝ → V → ℝ}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V} {B CJ δ : ℝ} {K L M N : ℝ≥0}
    (hJc : Continuous (uncurry J)) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'c : Continuous (uncurry J')) (hJC : ∀ t y, ‖J t y‖ ≤ CJ) (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t)) (hH : ContDiff ℝ 2 (uncurry H))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)
      (G' z y) y)
    (hG'c : Continuous (uncurry G')) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z)) (hw : ContDiff ℝ 1 w)
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hδ : 0 ≤ δ)
    (hF : eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) p
      stripMeasure ≤ ENNReal.ofReal δ)
    {Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).comp Q =
      ContinuousLinearMap.id ℝ _)
    (hQc : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * δ < 1) :
    ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ 2 * ‖Q‖ * δ ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (w z + continuousValue p ξ z)) = 0 := by
  set Jz : ℝ × ℝ → V → V →L[ℝ] V := fun z ↦ J z.2
  set Hz : ℝ × ℝ → V → ℝ := fun z ↦ H z.2
  have hJzc : Continuous (uncurry Jz) := hJc.comp (continuous_fst.snd.prodMk continuous_snd)
  have hJ'zc : Continuous (uncurry fun z : ℝ × ℝ ↦ J' z.2) :=
    hJ'c.comp (continuous_fst.snd.prodMk continuous_snd)
  have hGc := ω.continuous_uncurry_floerZerothOrder hJc (hH.of_le (by norm_num))
  -- The defect `c = F(w)` as an element of `Lᵖ`, of norm at most `δ`.
  have hmem : MemLp (ω.floerOperator Jz (fun _ _ ↦ 0) Hz w) p stripMeasure :=
    hF.trans_lt ENNReal.ofReal_lt_top
  have hc : ‖hmem.toLp _‖ ≤ δ := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ hF
  -- The right inverse `Q` of `D_w` is a right inverse of the linearization of the Floer section.
  have hlin := quasilinearLinearization_zero_eq_floerSobolevOperator ω hp hpt hJzc hJ'zc hG'c
    hw.continuous.aestronglyMeasurable hwB (fun z ↦ hJC z.2) (fun z ↦ hJ'K z.2) hG'K
    (fun z ↦ hJ' z.2) hG (fun _ ↦ by simp)
    (fun z ↦ ((ω.contDiff_hamiltonianVectorField (n := 1)
      (hH.comp (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero) _)
  obtain ⟨ξ, -, hξn, hξ0⟩ := exists_mem_range_norm_le_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hp hpt) hJzc hGc hJ'zc hG'c hw.continuous.aestronglyMeasurable
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable hwB
    (fun z ↦ hJC z.2) (fun z ↦ hJ' z.2) (fun z ↦ hJ'K z.2) (fun z ↦ hJ'L z.2) hG hG'K hG'L
    (Q := Q) (by rw [hlin]; exact hQ) (c := hmem.toLp _)
    (hQc.trans_le' (mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity)
      (mul_nonneg (norm_nonneg (continuousValue (V := V) p)) (add_nonneg (add_nonneg (by positivity)
        (mul_nonneg M.coe_nonneg ((norm_nonneg _).trans (hwB 0)))) N.coe_nonneg)))))
  refine ⟨ξ, hξn.trans (mul_le_mul_of_nonneg_left hc (by positivity)), ?_⟩
  -- The equation `c + S ξ = 0` in `Lᵖ` is the Floer equation for `w + ξ` almost everywhere.
  rw [← floerSection_def] at hξ0
  have hzero := (Lp.coeFn_add _ _).symm.trans (hξ0 ▸ Lp.coeFn_zero V p stripMeasure)
  filter_upwards [hzero, hmem.coeFn_toLp, floerSection_apply_ae (fst_ae_eq_continuousValue hp hpt)
    hJzc hGc hw.continuous.aestronglyMeasurable hwB (fun z ↦ hJC z.2)
    (fun z ↦ lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hJ' z.2 y).differentiableAt) fun y ↦ by
      rw [(hJ' z.2 y).fderiv]; exact_mod_cast hJ'K z.2 y)
    (fun z ↦ lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hG z y).differentiableAt) fun y ↦ by
      rw [(hG z y).fderiv]; exact_mod_cast hG'K z y) ξ] with z h h₁ h₂
  rw [Pi.add_apply, h₁, h₂, floerOperator_eq_add_floerZerothOrder, Pi.zero_apply] at h
  rw [← h]
  simp only [Jz, Hz, floerZerothOrder_def, hamiltonianVectorField_const, Pi.zero_apply, map_sub]
  abel

omit [FiniteDimensional ℝ V] in
/-- A map of the cylinder of period one in `t` that converges, together with its derivative, to an
orbit `x` and the derivative of the stationary cylinder over it, at a rate `a s → 0` on the
fundamental domain `t ∈ [0, 1]`, converges uniformly in every `t`, together with its derivative. -/
private theorem tendstoUniformly_and_fderiv_of_norm_le {l : Filter ℝ} {u : ℝ × ℝ → V}
    {x X : ℝ → V} {a : ℝ → ℝ} (hup : ∀ s t, u (s, t + 1) = u (s, t)) (hxp : Periodic x 1)
    (hXp : Periodic X 1) (ha : Tendsto a l (𝓝 0))
    (hux : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ a s)
    (hdux : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ a s) :
    TendstoUniformly (fun s t ↦ u (s, t)) x l ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦ (snd ℝ ℝ ℝ).smulRight (X t)) l :=
  ⟨Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc (fun s t ↦ hup s t) hxp one_pos
      (tendstoUniformlyOn_of_dist_le ha (by simpa only [dist_eq_norm] using hux)),
    Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc
      (fun s t ↦ fderiv_add_snd_of_periodic_snd hup s t) (fun t ↦ by simp only [hXp t]) one_pos
      (tendstoUniformlyOn_of_dist_le ha (by simpa only [dist_eq_norm] using hdux))⟩

/-- **Gluing Floer cylinders broken at an orbit.** Let `2 < p < ∞`. Let `J_t` be a `C¹` family of
endomorphisms and `H_t` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of
`X_{H_t}` of period one. Suppose that `J`, its derivative `J'` in the value and the derivative `G'`
of the zeroth-order term `G = -J X_H` of the Floer operator are bounded, with `J'` and `G'`
Lipschitz in the value, uniformly in the domain point. Let `u` and `v` be `C¹` Floer cylinders of
the datum `K = H_t dt`, of period one in `t` with bounded `t`-derivatives, converging to `x`
exponentially in `C¹` at the rate `κ > 0`, `u` as `s → +∞` and `v` as `s → -∞`, and suppose that
their linearized operators `D_u`, `D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ` have bounded right inverses.
Then for every large gluing parameter `R` there is `ξ_R = (ξ, ξ_s, ξ_t)` in `W^{1,p}` with
`‖ξ_R‖ ≤ C e^{-κ R}` such that `w_R + ξ`, for the pre-glued map `w_R`, solves the Floer equation
`∂s w_R + ξ_s + J_t(w_R + ξ) (∂t w_R + ξ_t - X_{H_t}(w_R + ξ)) = 0` almost everywhere on the strip,
with the continuous representative `ξ` of `ξ_R`. -/
theorem exists_eventually_exists_norm_le_ae_floer_preglue (ω : SymplecticForm V) (hp : 2 < p)
    (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {H : ℝ → V → ℝ}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V} {B CJ C κ : ℝ}
    {K L M N : ℝ≥0} (hJ : ContDiff ℝ 1 (uncurry J)) (hJp : Periodic J 1)
    (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y) (hJ'c : Continuous (uncurry J'))
    (hJC : ∀ t y, ‖J t y‖ ≤ CJ) (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t)) (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)
      (G' z y) y)
    (hG'c : Continuous (uncurry G')) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2)
                (preglue x u v R z + continuousValue p ξ z)) = 0 := by
  -- The ends converge uniformly in `t`, as the right inverses along `w_R` require: they do on the
  -- fundamental domain `t ∈ [0, 1]`, at the rate `C e^{∓κ s}`, and all maps have period one in `t`.
  have hexp : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  have hexp' : Tendsto (fun s ↦ C * Real.exp (κ * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  have hX₀p : Periodic (fun t ↦ ω.hamiltonianVectorField (H t) (x t)) 1 :=
    fun t ↦ by simp only [hHp t, hxp t]
  obtain ⟨hux', hdux'⟩ := tendstoUniformly_and_fderiv_of_norm_le hup hxp hX₀p hexp hux hdux
  obtain ⟨hvx', hdvx'⟩ := tendstoUniformly_and_fderiv_of_norm_le hvp hxp hX₀p hexp' hvx hdvx
  have hQ := ω.eventually_exists_rightInverse_floerSobolevOperator_preglue (q := p) hJ hH hJp hHp
    hx hxp hu hv hux' hdux' hvx' hdvx' hQu hQv
  -- The defect `F(w_R)` is `O(e^{-κ R})` in `Lᵖ`.
  obtain ⟨C₁, hC₁⟩ := ω.exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero
    hH hJ.continuous hx hκ hu.continuous hv.continuous
    (Eventually.of_forall fun _ _ _ ↦ (hu.differentiable one_ne_zero) _) hux hdux
    (Eventually.of_forall fun _ _ _ ↦ (hv.differentiable one_ne_zero) _) hvx hdvx huF hvF
  -- `∂t w_R` is bounded uniformly in `R`, since the orbit is `C¹` with bounded velocity.
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx
  obtain ⟨Bx, hBx⟩ := hX₀p.exists_forall_norm_le one_ne_zero
    ((ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le (by norm_num))).continuous.comp
      (continuous_id.prodMk hx1.continuous))
  have hwB (R : ℝ) (z : ℝ × ℝ) : ‖fderiv ℝ (preglue x u v R) z (0, 1)‖ ≤ 2 * B + 3 * Bx :=
    norm_fderiv_preglue_apply_le hx (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero) huB hvB hBx
  -- With `‖Q_R‖ ≤ 8 K₀` and `‖F(w_R)‖ ≤ C₂ e^{-κ R}`, the Newton condition holds for large `R`.
  set K₀ := ‖Qu‖ + ‖Qv‖
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * (2 * B + 3 * Bx) + N)
  set C₂ := max C₁ 0
  have hsmall : ∀ᶠ R in atTop, 2 * (8 * K₀) ^ 2 * Λ * (C₂ * Real.exp (-(κ * R))) < 1 := by
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C₂).const_mul (2 * (8 * K₀) ^ 2 * Λ)
    simp only [mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  refine ⟨2 * (8 * K₀) * C₂, ?_⟩
  filter_upwards [hC₁, hQ, hsmall] with R hR ⟨Q, hQ, hQn⟩ hRs
  have hΛ : 0 ≤ Λ := by
    have : 0 ≤ 2 * B + 3 * Bx := (norm_nonneg _).trans (hwB 0 0)
    positivity
  obtain ⟨ξ, hξn, hξ⟩ := exists_norm_le_ae_floer_of_comp_eq_id ω hp hpt hJ.continuous hJ' hJ'c hJC
    hJ'K hJ'L hH hG hG'c hG'K hG'L (contDiff_preglue hx1 hu hv) (hwB R)
    (δ := C₂ * Real.exp (-(κ * R))) (by positivity)
    ((hR p Fact.out).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))) hQ
    (hRs.trans_le' (by gcongr))
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * (C₂ * Real.exp (-(κ * R))) ≤ 2 * (8 * K₀) * (C₂ * Real.exp (-(κ * R))) := by
        gcongr
    _ = _ := by ring

/-- **Glued Floer cylinders are regular.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue`, with `J` of class
`C^ℓ`, `1 ≤ ℓ ≤ ∞`, a complex structure on every fibre (`J_t(y)² = -1`), `H` of class `C^(ℓ+1)`
and `u`, `v` of class `C^ℓ`, the glued maps `w_R + ξ`, for every large `R`, are moreover of class
`C^ℓ` on the plane. -/
theorem exists_eventually_exists_norm_le_contDiff_ae_floer_preglue (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {J : ℝ → V → V →L[ℝ] V}
    {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {H : ℝ → V → ℝ} {G' : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {B CJ C κ : ℝ} {K L M N : ℝ≥0} (hJ : ContDiff ℝ ℓ (uncurry J))
    (hJp : Periodic J 1) (hJ2 : ∀ t y, J t y * J t y = -1)
    (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y) (hJ'c : Continuous (uncurry J'))
    (hJC : ∀ t y, ‖J t y‖ ≤ CJ) (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t)) (hH : ContDiff ℝ (ℓ + 1) (uncurry H))
    (hHp : Periodic H 1)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)
      (G' z y) y)
    (hG'c : Continuous (uncurry G')) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ContDiff ℝ ℓ (fun z ↦ preglue x u v R z + continuousValue p ξ z) ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2)
                (preglue x u v R z + continuousValue p ξ z)) = 0 := by
  have hℓ2 : (2 : WithTop ℕ∞) ≤ ℓ + 1 := by
    calc (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr; exact_mod_cast hℓ
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue hp hpt
    (hJ.of_le (by exact_mod_cast hℓ)) hJp hJ' hJ'c hJC hJ'K hJ'L (hH.of_le hℓ2) hHp hG hG'c hG'K
    hG'L hx hxp (hu.of_le (by exact_mod_cast hℓ)) (hv.of_le (by exact_mod_cast hℓ)) hup hvp huB
    hvB hκ hux hdux hvx hdvx huF hvF hQu hQv
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ℓ) (by exact_mod_cast hH) hx).of_le
      (by exact_mod_cast le_self_add)
  refine ⟨C', hC'.mono fun R ⟨ξ, hξn, hξ⟩ ↦ ⟨ξ, hξn, ?_, hξ⟩⟩
  -- Elliptic regularity for the Floer equation, written with the vanishing `ds` term.
  refine ω.contDiff_add_continuousValue_of_ae_floer hp hpt hℓ (J := fun z ↦ J z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) contDiff_const
    (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ t ↦ hJp t) (fun _ _ ↦ rfl)
    (fun _ t ↦ hHp t) (contDiff_preglue hxℓ hu hv)
    (fun s t ↦ periodic_preglue hxp (fun s t ↦ hup s t) (fun s t ↦ hvp s t) s t) ξ
    (Eventually.of_forall fun z ↦ hJ2 _ _) ?_
  filter_upwards [hξ] with z hz
  simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hz

end TauCeti.SymplecticForm
