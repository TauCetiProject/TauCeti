/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Analytic.Multiset
public import TauCeti.Analysis.Polynomial.SymmetricPower
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Holomorphic functions summed over the roots of a polynomial

Let `g` be holomorphic near the roots of a monic complex polynomial `P₀`. This file proves that the
sum `∑ g(z)` over the roots `z` of a monic polynomial `P`, counted with multiplicity, depends
analytically on the coefficients of `P` near those of `P₀`, **with no assumption that the roots of
`P₀` are distinct**. By Newton's identities the same then holds for the elementary symmetric
functions of the values `g(z)`, that is, for the coefficients of `∏ (X - g(z))`.

Read through the elementary symmetric chart `Sym.coeffEquiv`, which identifies `Sym^n ℂ`
with `Fin n → ℂ`, this says that a holomorphic change of coordinate `φ` acts analytically on
elementary symmetric coordinates everywhere, including along the diagonal where points collide:
`Sym.analyticAt_coeffEquiv_map_coeffEquiv_symm_of_analyticAt`. This is the local analytic
input needed to prove that the transition maps of the elementary symmetric atlas on the symmetric
power of a Riemann surface are holomorphic (Ozsváth--Szabó,
[arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1). At tuples of distinct points the
same local conclusion is
`Sym.analyticAt_coeffEquiv_map_coeffEquiv_symm`, obtained there from the implicit function
theorem, which is unavailable once roots collide.

## The argument

Around each distinct root `w` of `P₀` choose a small circle `C(w, r)`, the closed discs being
pairwise disjoint and inside the region where `g` is holomorphic. By the argument principle weighted
by `g` (Ahlfors, *Complex Analysis*, Ch. 4, §5.2),

`(2πi)⁻¹ ∮_{C(w, r)} g(t) P'(t) / P(t) dt = ∑_{z root of P, |z - w| < r} g(z)`,

and for `P` near `P₀` every root of `P` lies in one of the discs, by continuity of the roots
(`Sym.coeffHomeomorph`). Summing over `w` expresses `∑ g(z)` as a finite sum of contour
integrals; summing only over the `w` lying in a region `U` whose frontier contains no root of
`P₀` expresses the sum over the roots in `U`. Each of these is analytic in the coefficients `c` of
`P`: restricted to the circle, `P` and `P'` are affine functions of `c` with values in the Banach
algebra `C(sphere w r, ℂ)`, `P₀` is a unit there since it does not vanish on the circle, inversion
is analytic on the units of a Banach algebra (`analyticAt_inverse`), and integration over the
circle is a continuous linear functional on `C(sphere w r, ℂ)`.

## Main results

* `Polynomial.circleIntegral_mul_derivative_div_eval`: the argument principle for a polynomial,
  weighted by a holomorphic function.
* `Polynomial.sum_circleIntegral_eq_sum_map_filter_roots`: for roots confined to separated discs,
  the sum of a holomorphic function over the roots in a region is the sum of the normalised contour
  integrals about the disc centres lying in the region.
* `TauCeti.Polynomial.analyticAt_circleIntegral_mul_derivative_div_monicOfCoeff`: such a contour
  integral depends analytically on the coefficients of a monic polynomial not vanishing on the
  circle.
* `TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow`: analyticity passes from the power
  sums of a family of multisets to its elementary symmetric functions.
* `Sym.analyticAt_sum_map_filter_coeffEquiv_symm`: **sums of a holomorphic function over
  the roots lying in a region are analytic in the coefficients**, colliding roots included, provided
  no root lies on the frontier of the region; `Sym.analyticAt_sum_map_coeffEquiv_symm` is
  the case of the whole plane.
* `Sym.analyticAt_coeffEquiv_map_coeffEquiv_symm_of_analyticAt`: **a holomorphic
  coordinate change acts analytically on elementary symmetric coordinates**, colliding points
  included.
* `TauCeti.prod_nthRoots`: the product of the `m`-th roots of `s` is `(-1) ^ (m + 1) * s`.
* `TauCeti.eventually_forall_mem_nthRoots`: for `s` near `0`, all the `m`-th roots of `s` lie in
  any prescribed neighbourhood of `0`.
* `TauCeti.analyticAt_sum_map_nthRoots`: the sum of a holomorphic function over the `m`-th roots
  of `s` is analytic in `s` at `0`, where all the roots collide.
* `TauCeti.analyticAt_prod_map_nthRoots` and `TauCeti.analyticOrderAt_prod_map_nthRoots`: so is
  the product, and it vanishes at `0` to the order of the function at `0`.
-/

public section

open Complex Filter Metric Polynomial Real Topology

namespace TauCeti

namespace Polynomial

section Circle

variable {w : ℂ} {r : ℝ}

/-- The circle `C(w, r)` as a continuous map into the sphere it parametrizes. -/
private noncomputable def sphereCircleMap (w : ℂ) {r : ℝ} (hr : 0 ≤ r) : C(ℝ, sphere w r) :=
  ⟨fun θ => ⟨circleMap w r θ, circleMap_mem_sphere w hr θ⟩,
    (continuous_circleMap w r).subtype_mk _⟩

private theorem coe_sphereCircleMap (hr : 0 ≤ r) (θ : ℝ) :
    (sphereCircleMap w hr θ : ℂ) = circleMap w r θ :=
  rfl

/-- Integration over the circle `C(w, r)`, as a continuous linear functional on the continuous
functions on the sphere. -/
private noncomputable def sphereIntegral (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    C(sphere w r, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ θ in 0..2 * π, circleMap 0 r θ * I * f (sphereCircleMap w hr θ)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
      map_smul' := fun a f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ a]
        exact intervalIntegral.integral_const_mul a _ }
    (r * (2 * π)) fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc _ ≤ r * ‖f‖ * |2 * π - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
              rw [norm_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_nonneg hr]
              exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hr
        _ = r * (2 * π) * ‖f‖ := by
            rw [sub_zero, abs_of_pos two_pi_pos]
            ring

/-- `sphereIntegral` computes the circle integral of any function agreeing with its argument on the
sphere. -/
private theorem sphereIntegral_apply (hr : 0 ≤ r) {f : C(sphere w r, ℂ)} {F : ℂ → ℂ}
    (hF : ∀ t : sphere w r, f t = F t) : sphereIntegral w hr f = ∮ t in C(w, r), F t := by
  simp only [sphereIntegral, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    circleIntegral, deriv_circleMap, smul_eq_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [hF, coe_sphereCircleMap]

variable {n : ℕ}

/-- **Contour integrals against the logarithmic derivative of a monic polynomial depend
analytically on its coefficients.** If the monic polynomial with lower coefficients `c₀` does not
vanish on the circle `C(w, r)`, and `g` is continuous there, then
`c ↦ ∮_{C(w, r)} g(t) P_c'(t) / P_c(t) dt`, where `P_c` is the monic polynomial with lower
coefficients `c`, is analytic at `c₀`. -/
theorem analyticAt_circleIntegral_mul_derivative_div_monicOfCoeff {g : ℂ → ℂ} (hr : 0 ≤ r)
    (hg : ContinuousOn g (sphere w r)) {c₀ : Fin n → ℂ}
    (hc₀ : ∀ t ∈ sphere w r, (monicOfCoeff c₀).eval t ≠ 0) :
    AnalyticAt ℂ (fun c => ∮ t in C(w, r),
      g t * ((monicOfCoeff c).derivative.eval t / (monicOfCoeff c).eval t)) c₀ := by
  -- Restricted to the sphere, `P_c` and `P_c'` are affine in `c`, with values in the Banach
  -- algebra `C(sphere w r, ℂ)`, where `P_{c₀}` is a unit.
  let Λ : ℂ[X] →ₗ[ℂ] C(sphere w r, ℂ) := (toContinuousMapOnAlgHom (sphere w r)).toLinearMap
  let B : (Fin n → ℂ) → C(sphere w r, ℂ) := fun c => Λ (monicOfCoeff c)
  let D : (Fin n → ℂ) → C(sphere w r, ℂ) := fun c => (Λ ∘ₗ derivative) (monicOfCoeff c)
  let G : C(sphere w r, ℂ) := ⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hB : AnalyticAt ℂ B c₀ := Polynomial.analyticAt_linearMap_monicOfCoeff Λ c₀
  have hD : AnalyticAt ℂ D c₀ := Polynomial.analyticAt_linearMap_monicOfCoeff _ c₀
  have hunit : IsUnit (B c₀) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun t => by simpa [B, Λ] using hc₀ t t.property
  have hinv : AnalyticAt ℂ (fun c => Ring.inverse (B c)) c₀ := by
    have h := analyticAt_inverse (𝕜 := ℂ) hunit.unit
    rw [hunit.unit_spec] at h
    exact h.comp hB
  refine ((sphereIntegral w hr).analyticAt _ |>.comp
    (analyticAt_const (v := G) |>.mul (hD.mul hinv))).congr ?_
  -- Near `c₀`, `B c` is still a unit, and its inverse is computed pointwise.
  filter_upwards [hB.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit)] with c hc
  refine sphereIntegral_apply hr fun t => ?_
  have hinvt : Ring.inverse (B c) t = (B c t)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← ContinuousMap.mul_apply, Ring.inverse_mul_cancel _ hc, ContinuousMap.one_apply]
  rw [Pi.mul_apply, Pi.mul_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply, hinvt]
  have hG : G t = g t := rfl
  simp [hG, D, B, Λ, div_eq_mul_inv]

end Circle

end Polynomial

section Trace

variable {w : ℂ} {r : ℝ} {g : ℂ → ℂ}

open scoped Classical in
/-- The Cauchy integral formula, summed over a multiset of points off the circle `C(w, r)`: the
points inside contribute `2πi g(z)`, those outside nothing. -/
private theorem circleIntegral_sum_map_inv_sub_mul (hr : 0 < r) (hg : DiffContOnCl ℂ g (ball w r))
    (m : Multiset ℂ) (hm : ∀ z ∈ m, z ∉ sphere w r) :
    CircleIntegrable (fun t => (m.map fun z => (t - z)⁻¹ * g t).sum) w r ∧
      ∮ t in C(w, r), (m.map fun z => (t - z)⁻¹ * g t).sum =
        2 * π * I * ((m.filter (· ∈ ball w r)).map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [circleIntegrable_const, circleIntegral]
  | cons z m ih =>
    obtain ⟨hint, heq⟩ := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
    have hz : z ∉ sphere w r := hm z (Multiset.mem_cons_self z m)
    have hgc : ContinuousOn g (sphere w r) :=
      hg.continuousOn.mono (closure_ball w hr.ne' ▸ sphere_subset_closedBall)
    have hzint : CircleIntegrable (fun t => (t - z)⁻¹ * g t) w r :=
      ((continuousOn_id.sub continuousOn_const).inv₀
        (fun t ht => sub_ne_zero.2 (ne_of_mem_of_not_mem ht hz))).mul hgc |>.circleIntegrable hr.le
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    refine ⟨hzint.add hint, ?_⟩
    rw [circleIntegral.integral_add hzint hint, heq]
    by_cases hzb : z ∈ ball w r
    · have hcauchy := hg.circleIntegral_sub_inv_smul hzb
      simp only [smul_eq_mul] at hcauchy
      simp [hzb, hcauchy, mul_add]
    · have hzc : z ∉ closedBall w r := by
        rw [← ball_union_sphere]
        exact fun h => h.elim hzb hz
      have hdiff : DiffContOnCl ℂ (fun t => (t - z)⁻¹) (ball w r) := by
        refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball w hr.ne']
        exact (differentiableOn_id.sub_const z).inv fun t ht =>
          sub_ne_zero.2 (ne_of_mem_of_not_mem ht hzc)
      have hzero := DiffContOnCl.circleIntegral_eq_zero hr.le (hdiff.smul hg)
      simp only [smul_eq_mul] at hzero
      simp [hzb, hzero]

open scoped Classical in
/-- **The argument principle for a polynomial, weighted by a holomorphic function.** If `g` is
holomorphic on the disc `ball w r` and continuous up to its boundary, and no root of `p` lies on the
circle `C(w, r)`, then integrating `g` against the logarithmic derivative `p' / p` over the circle
gives `2πi` times the sum of the values of `g` at the roots of `p` inside, counted with
multiplicity. -/
theorem _root_.Polynomial.circleIntegral_mul_derivative_div_eval (p : ℂ[X]) (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (ball w r)) (hp : ∀ z ∈ p.roots, z ∉ sphere w r) :
    ∮ t in C(w, r), g t * (p.derivative.eval t / p.eval t) =
      2 * π * I * ((p.roots.filter (· ∈ ball w r)).map g).sum := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [circleIntegral]
  rw [← (circleIntegral_sum_map_inv_sub_mul hr hg p.roots hp).2]
  refine circleIntegral.integral_congr hr.le fun t ht => ?_
  have hpt : p.eval t ≠ 0 := fun h => hp t ((mem_roots hp0).2 h) ht
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpt, ← Multiset.sum_map_mul_left]
  simp [mul_comm]

end Trace

section Separated

variable {T : Finset ℂ} {r : ℝ}

variable (hsep : ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w')
include hsep

/-- A point of one of the separated discs lies on none of their boundary circles. -/
private theorem notMem_sphere_of_mem_ball {z w w' : ℂ} (hw : w ∈ T) (hw' : w' ∈ T)
    (hz : z ∈ ball w' r) : z ∉ sphere w r := by
  intro hzs
  rw [mem_sphere] at hzs
  rw [mem_ball] at hz
  rcases eq_or_ne w w' with rfl | hww
  · exact hz.ne hzs
  · have := hsep w hw w' hw' hww
    have := dist_triangle_left w w' z
    linarith

/-- A point lies in at most one of the separated discs. -/
private theorem eq_of_mem_ball_of_mem_ball {z w w' : ℂ} (hw : w ∈ T) (hw' : w' ∈ T)
    (hzw : z ∈ ball w r) (hzw' : z ∈ ball w' r) : w = w' := by
  by_contra hww
  have := hsep w hw w' hw' hww
  have := dist_triangle_left w w' z
  rw [mem_ball] at hzw hzw'
  linarith

open scoped Classical in
/-- A sum over a multiset of points of the separated discs splits as a sum over the discs. -/
private theorem sum_sum_map_filter_mem_ball (g : ℂ → ℂ) {m : Multiset ℂ}
    (hm : ∀ z ∈ m, ∃ w ∈ T, z ∈ ball w r) :
    ∑ w ∈ T, ((m.filter (· ∈ ball w r)).map g).sum = (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    obtain ⟨w₀, hw₀, hzw₀⟩ := hm z (Multiset.mem_cons_self z m)
    simp only [Multiset.filter_cons, Multiset.map_add, Multiset.sum_add, Finset.sum_add_distrib,
      Multiset.map_cons, Multiset.sum_cons]
    rw [ih fun y hy => hm y (Multiset.mem_cons_of_mem hy),
      Finset.sum_eq_single_of_mem w₀ hw₀ fun w hw hne => ?_]
    · simp [hzw₀]
    · have hzw : z ∉ ball w r := fun h => hne (eq_of_mem_ball_of_mem_ball hsep hw hw₀ h hzw₀)
      simp [hzw]

end Separated

/-- If every root of the polynomial `p` lies in one of the separated discs `ball w r` about the
points `w` of `T`, with `g` holomorphic on the open discs centred in `U` and continuous up to
their boundary, and the open discs centred in `U` inside `U` while the other open discs miss `U`,
then the sum of `g` over the roots of `p` in `U` is the sum, over the points `w ∈ T ∩ U`, of
`(2πi)⁻¹` times the contour integral of `g · p' / p` about `w`. -/
theorem _root_.Polynomial.sum_circleIntegral_eq_sum_map_filter_roots {T : Finset ℂ} {r : ℝ}
    (hsep : ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → 2 * r < dist w w') {g : ℂ → ℂ} {U : Set ℂ}
    [DecidablePred (· ∈ U)] (hr : 0 < r)
    (hin : ∀ w ∈ T, w ∈ U → ball w r ⊆ U)
    (hout : ∀ w ∈ T, w ∉ U → ball w r ⊆ Uᶜ)
    (hgd : ∀ w ∈ T, w ∈ U → DiffContOnCl ℂ g (ball w r)) (p : ℂ[X])
    (hc : ∀ z ∈ p.roots, ∃ w ∈ T, z ∈ ball w r) :
    ∑ w ∈ T with w ∈ U, (2 * π * I)⁻¹ * ∮ t in C(w, r),
      g t * (p.derivative.eval t / p.eval t) = ((p.roots.filter (· ∈ U)).map g).sum := by
  classical
  rw [← sum_sum_map_filter_mem_ball hsep g (m := p.roots.filter (· ∈ U))
    (fun z hz => hc z (Multiset.mem_of_mem_filter hz)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs with hwU
  · have hfilter : (p.roots.filter (· ∈ U)).filter (· ∈ ball w r) =
        p.roots.filter (· ∈ ball w r) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ => and_iff_left_of_imp fun hz => hin w hw hwU hz
    rw [Polynomial.circleIntegral_mul_derivative_div_eval _ hr (hgd w hw hwU) fun z hz => by
        obtain ⟨w', hw', hzw'⟩ := hc z hz
        exact notMem_sphere_of_mem_ball hsep hw hw' hzw',
      inv_mul_cancel_left₀ two_pi_I_ne_zero, hfilter]
  · rw [Multiset.filter_eq_nil.2 fun z hz hzw =>
      hout w hw hwU hzw (Multiset.mem_filter.1 hz).2]
    simp

end TauCeti

namespace Sym

variable {n : ℕ}

/-- **Sums of a holomorphic function over the roots in a region depend analytically on the
coefficients.** Let `U` be a set of complex numbers whose frontier contains no point of the
unordered tuple with elementary symmetric coordinates `c₀`, and let `g` be holomorphic at every
point of that tuple lying in `U`. Then `c ↦ ∑ g(z)`, the sum running over the points `z` of the
tuple with coordinates `c` that lie in `U`, counted with multiplicity, is analytic at `c₀`. No
distinctness is assumed: the points of the tuple may collide. -/
theorem analyticAt_sum_map_filter_coeffEquiv_symm {g : ℂ → ℂ} {U : Set ℂ} [DecidablePred (· ∈ U)]
    {c₀ : Fin n → ℂ} (hU : ∀ z ∈ (coeffEquiv ℂ n).symm c₀, z ∉ frontier U)
    (hg : ∀ z ∈ (coeffEquiv ℂ n).symm c₀, z ∈ U → AnalyticAt ℂ g z) :
    AnalyticAt ℂ
      (fun c => ((((coeffEquiv ℂ n).symm c : Multiset ℂ).filter (· ∈ U)).map g).sum) c₀ := by
  classical
  set T := ((coeffEquiv ℂ n).symm c₀ : Multiset ℂ).toFinset
  have hmemT : ∀ z, z ∈ T ↔ z ∈ (coeffEquiv ℂ n).symm c₀ := fun z =>
    Multiset.mem_toFinset.trans Sym.mem_coe
  -- Separated discs `ball w r` about the distinct points `w` of the tuple: for `w ∈ U`, inside
  -- `U` and inside the region where `g` is holomorphic; for `w ∉ U`, outside the closure of `U`.
  obtain ⟨r, hr, hrU, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist (T := T)
    (U := fun w => if w ∈ U then interior U ∩ {z | AnalyticAt ℂ g z} else (closure U)ᶜ)
    fun w hw => by
      have hwT := (hmemT w).1 hw
      split_ifs with hwU
      · exact (isOpen_interior.inter (isOpen_analyticAt ℂ g)).mem_nhds
          ⟨(mem_interior_iff_notMem_frontier hwU).2 (hU w hwT), hg w hwT hwU⟩
      · exact isClosed_closure.isOpen_compl.mem_nhds fun hwc =>
          hU w hwT ⟨hwc, fun hwi => hwU (interior_subset hwi)⟩
  have hin : ∀ w ∈ T, w ∈ U → closedBall w r ⊆ interior U ∩ {z | AnalyticAt ℂ g z} :=
    fun w hw hwU => by simpa [hwU] using hrU w hw
  have hout : ∀ w ∈ T, w ∉ U → closedBall w r ⊆ (closure U)ᶜ :=
    fun w hw hwU => by simpa [hwU] using hrU w hw
  have hgd : ∀ w ∈ T, w ∈ U → DifferentiableOn ℂ g (closedBall w r) := fun w hw hwU z hz =>
    (hin w hw hwU hz).2.differentiableAt.differentiableWithinAt
  set V := ⋃ w ∈ T, ball w r
  have hV : ∀ z ∈ V, ∃ w ∈ T, z ∈ ball w r := fun z hz => by simpa [V] using hz
  -- Near `c₀`, every point of the tuple lies in one of the discs.
  have hN : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ (coeffEquiv ℂ n).symm c, z ∈ V := by
    have hcont : ContinuousAt (fun c => (coeffEquiv ℂ n).symm c) c₀ := by
      have h : (fun c => (coeffEquiv ℂ n).symm c) = (coeffHomeomorph ℂ n).symm :=
        funext fun c => (coeffHomeomorph_symm_apply ℂ n c).symm
      rw [h]
      exact (coeffHomeomorph ℂ n).symm.continuous.continuousAt
    refine hcont.preimage_mem_nhds ((Sym.isOpen_setOf_forall_mem (n := n) ?_).mem_nhds
      fun z hz => ?_)
    · exact isOpen_biUnion fun _ _ => isOpen_ball
    · exact Set.mem_iUnion₂.2 ⟨z, (hmemT z).2 hz, mem_ball_self hr⟩
  -- There, the sum over the points of the tuple in `U` is a sum of contour integrals, one about
  -- each disc centred in `U`: the discs centred outside `U` do not meet `U`.
  have hsum : ∀ᶠ c in 𝓝 c₀, ∑ w ∈ T with w ∈ U, (2 * π * I)⁻¹ * ∮ t in C(w, r),
      g t * ((TauCeti.Polynomial.monicOfCoeff c).derivative.eval t /
        (TauCeti.Polynomial.monicOfCoeff c).eval t) =
      ((((coeffEquiv ℂ n).symm c : Multiset ℂ).filter (· ∈ U)).map g).sum := by
    filter_upwards [hN] with c hc
    rw [coeffEquiv_symm_apply]
    exact Polynomial.sum_circleIntegral_eq_sum_map_filter_roots hsep hr
      (fun w hw hwU => (ball_subset_closedBall.trans (hin w hw hwU)).trans
        (Set.inter_subset_left.trans interior_subset))
      (fun w hw hwU => (ball_subset_closedBall.trans (hout w hw hwU)).trans
        (Set.compl_subset_compl.2 subset_closure))
      (fun w hw hwU => ((hgd w hw hwU).mono (closure_ball w hr.ne').subset).diffContOnCl) _
      fun z hz => hV z <|
      hc z (by rwa [← Sym.mem_coe, coeffEquiv_symm_apply])
  -- Each contour integral is analytic in the coefficients.
  refine AnalyticAt.congr (Finset.analyticAt_fun_sum _ fun w hw => ?_) hsum
  obtain ⟨hw, hwU⟩ := Finset.mem_filter.1 hw
  refine analyticAt_const.mul
    (TauCeti.Polynomial.analyticAt_circleIntegral_mul_derivative_div_monicOfCoeff hr.le
      ((hgd w hw hwU).mono sphere_subset_closedBall).continuousOn fun t ht h0 => ?_)
  have ht0 : t ∈ T := by
    rw [hmemT, ← Sym.mem_coe, coeffEquiv_symm_apply,
      mem_roots (TauCeti.Polynomial.monic_monicOfCoeff c₀).ne_zero]
    exact h0
  exact TauCeti.notMem_sphere_of_mem_ball hsep hw ht0 (mem_ball_self hr) ht

/-- **Sums of a holomorphic function over the roots depend analytically on the coefficients.**
If `g` is holomorphic at every point of the unordered tuple with elementary symmetric coordinates
`c₀`, then `c ↦ ∑ g(z)`, the sum running over the points `z` of the tuple with coordinates `c`,
counted with multiplicity, is analytic at `c₀`. No distinctness is assumed: the points of the tuple
may collide. -/
theorem analyticAt_sum_map_coeffEquiv_symm {g : ℂ → ℂ} {c₀ : Fin n → ℂ}
    (hg : ∀ z ∈ (coeffEquiv ℂ n).symm c₀, AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun c => (((coeffEquiv ℂ n).symm c : Multiset ℂ).map g).sum) c₀ := by
  simpa only [Multiset.filter_eq_self.2 fun _ _ => Set.mem_univ _] using
    analyticAt_sum_map_filter_coeffEquiv_symm (U := Set.univ) (fun z _ => by simp)
      fun z hz _ => hg z hz

/-- **A holomorphic coordinate change acts analytically on elementary symmetric coordinates, also
where points collide.** A map `φ` of `ℂ` induces a map of coefficient tuples, sending the lower
coefficients of a monic polynomial to those of the monic polynomial whose roots are the `φ`-images
of its roots. This induced map is analytic at every coefficient tuple `c₀` at each of whose roots
`φ` is analytic, whether or not those roots are distinct.

Read on the symmetric power of a Riemann surface, this is the local analytic input for the
holomorphy of the corresponding transition map of elementary symmetric charts. -/
theorem analyticAt_coeffEquiv_map_coeffEquiv_symm_of_analyticAt {φ : ℂ → ℂ} {c₀ : Fin n → ℂ}
    (hφ : ∀ z ∈ (coeffEquiv ℂ n).symm c₀, AnalyticAt ℂ φ z) :
    AnalyticAt ℂ (fun c => coeffEquiv ℂ n (Sym.map φ ((coeffEquiv ℂ n).symm c))) c₀ := by
  have hpow (j : ℕ) (_ : 0 < j) : AnalyticAt ℂ
      (fun c => (((((coeffEquiv ℂ n).symm c : Multiset ℂ)).map φ).map (· ^ j)).sum) c₀ := by
    simpa only [Multiset.map_map, Function.comp_def] using
      analyticAt_sum_map_coeffEquiv_symm fun z hz => (hφ z hz).fun_pow j
  refine AnalyticAt.pi fun i => ?_
  simp only [coeffEquiv_apply, Sym.coe_map]
  exact analyticAt_const.mul
    (TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow _ fun j hj _ => hpow j hj)

end Sym

namespace TauCeti

/-! ### Sums and products over the roots of `X ^ m - s` -/

/-- **The product of the `m`-th roots.** Over an algebraically closed field and for `0 < m`, the
product of the `m`-th roots of `s`, counted with multiplicity, is `(-1) ^ (m + 1) * s`: up to the
sign `(-1) ^ m`, it is the constant coefficient `-s` of `X ^ m - s`. -/
theorem prod_nthRoots {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) (s : K) :
    (nthRoots m s).prod = (-1) ^ (m + 1) * s := by
  have hc := (IsAlgClosed.splits (X ^ m - C s)).coeff_zero_eq_prod_roots_of_monic
    (monic_X_pow_sub_C s hm.ne')
  simp only [natDegree_X_pow_sub_C, coeff_sub, coeff_X_pow, hm.ne, ↓reduceIte, coeff_C_zero,
    zero_sub] at hc
  rw [nthRoots]
  -- Multiply `hc : -s = (-1) ^ m * ∏ roots` by `(-1) ^ m`, using `(-1) ^ (2 * m) = 1`.
  linear_combination -(-1 : K) ^ m * hc -
    (X ^ m - C s).roots.prod * (even_two_mul m).neg_one_pow (α := K)

/-- **Small radicands have small roots.** For `0 < m`, if a property holds near `0`, then for
every `s` near `0` it holds at all the `m`-th roots of `s`: those roots have norm `‖s‖ ^ (1 / m)`.
-/
theorem eventually_forall_mem_nthRoots {K : Type*} [NormedField K] {m : ℕ} (hm : 0 < m)
    {P : K → Prop} (hP : ∀ᶠ w in 𝓝 0, P w) : ∀ᶠ s in 𝓝 0, ∀ w ∈ nthRoots m s, P w := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hP
  filter_upwards [Metric.ball_mem_nhds 0 (pow_pos hr m)] with s hs w hw
  refine hball w ?_
  rw [Metric.mem_ball, dist_zero_right] at hs ⊢
  refine lt_of_pow_lt_pow_left₀ m hr.le ?_
  rwa [← norm_pow, (mem_nthRoots hm).1 hw]

/-- **Sums over the `m`-th roots depend analytically on the radicand.** If `G` is holomorphic at
the origin, then `s ↦ ∑ G(w)`, the sum running over the `m`-th roots `w` of `s` counted with
multiplicity, is analytic at `s = 0`. At `s = 0` all `m` roots collide at the origin, and for
`m ≥ 2` no single root is a holomorphic function of `s` near `0`; only their symmetric combinations
are. -/
theorem analyticAt_sum_map_nthRoots {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (m : ℕ) :
    AnalyticAt ℂ (fun s ↦ ((nthRoots m s).map G).sum) 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa only [nthRoots_zero, Multiset.map_zero, Multiset.sum_zero] using analyticAt_const
  -- `nthRoots m s` is the root multiset of the monic polynomial `X ^ m - C s`, whose lower
  -- coefficients depend affinely on `s`.
  set c : ℂ → Fin m → ℂ := fun s i ↦ (X ^ m - C s).coeff i
  have hroots (s : ℂ) : nthRoots m s = ((Sym.coeffEquiv ℂ m).symm (c s) : Multiset ℂ) := by
    rw [Sym.coeffEquiv_symm_apply,
      Polynomial.monicOfCoeff_coeff (monic_X_pow_sub_C s hm.ne') (natDegree_X_pow_sub_C s)]
    rfl
  have hc : AnalyticAt ℂ c 0 := AnalyticAt.pi fun i ↦ by
    simp only [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> fun_prop
  simp_rw [hroots]
  refine AnalyticAt.comp (g := fun c ↦ (((Sym.coeffEquiv ℂ m).symm c : Multiset ℂ).map G).sum)
    (Sym.analyticAt_sum_map_coeffEquiv_symm fun z hz ↦ ?_) hc
  rw [← Sym.mem_coe, ← hroots, nthRoots_zero_right] at hz
  rwa [Multiset.eq_of_mem_replicate hz]

/-- **Products over the `m`-th roots depend analytically on the radicand.** If `G` is holomorphic
at the origin, then `s ↦ ∏ G(w)`, the product running over the `m`-th roots `w` of `s` counted with
multiplicity, is analytic at `s = 0`. It is the top elementary symmetric function of the values
`G(w)`. -/
theorem analyticAt_prod_map_nthRoots {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (m : ℕ) :
    AnalyticAt ℂ (fun s ↦ ((nthRoots m s).map G).prod) 0 := by
  -- Over `ℂ` there are exactly `m` roots, so the product is the `m`-th elementary symmetric
  -- function of the values.
  have hprod (s : ℂ) : ((nthRoots m s).map G).prod = ((nthRoots m s).map G).esymm m := by
    have hcard : Multiset.card ((nthRoots m s).map G) = m := by
      rw [Multiset.card_map, nthRoots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
        natDegree_X_pow_sub_C]
    rw [← Multiset.esymm_card_eq_prod, hcard]
  simp_rw [hprod]
  exact analyticAt_esymm_of_forall_analyticAt_sum_map_pow m fun j _ _ ↦ by
    simpa only [Multiset.map_map, Function.comp_def] using
      analyticAt_sum_map_nthRoots (hG.fun_pow j) m

/-- **The product over the `m`-th roots vanishes to the order of the factor.** For `G` holomorphic
at the origin and `0 < m`, the product `s ↦ ∏ G(w)` over the `m`-th roots `w` of `s`, counted with
multiplicity, vanishes at `s = 0` to the same order as `G` at `0`, whatever the number `m` of
colliding roots. -/
theorem analyticOrderAt_prod_map_nthRoots {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) {m : ℕ}
    (hm : 0 < m) :
    analyticOrderAt (fun s ↦ ((nthRoots m s).map G).prod) 0 = analyticOrderAt G 0 := by
  cases h : analyticOrderAt G 0 with
  | top =>
    -- `G` vanishes near `0`, so every product over the (nonempty) set of roots vanishes.
    rw [analyticOrderAt_eq_top] at h ⊢
    filter_upwards [eventually_forall_mem_nthRoots hm h] with s hs
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq s hm
    have hw' : w ∈ nthRoots m s := (mem_nthRoots hm).2 hw
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨w, hw', hs w hw'⟩)
  | coe r =>
    obtain ⟨H, hH, hH0, hGH⟩ := hG.analyticOrderAt_eq_natCast.1 h
    refine (analyticAt_prod_map_nthRoots hG m).analyticOrderAt_eq_natCast.2
      ⟨fun s ↦ (-1) ^ ((m + 1) * r) * ((nthRoots m s).map H).prod,
        analyticAt_const.mul (analyticAt_prod_map_nthRoots hH m), ?_, ?_⟩
    · dsimp only
      rw [nthRoots_zero_right, Multiset.map_replicate, Multiset.prod_replicate]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (pow_ne_zero _ hH0)
    · filter_upwards [eventually_forall_mem_nthRoots hm hGH] with s hs
      rw [Multiset.map_congr rfl hs]
      simp only [sub_zero, smul_eq_mul, Multiset.prod_map_mul, Multiset.prod_map_pow,
        Multiset.map_id', prod_nthRoots hm, pow_mul]
      ring

end TauCeti
