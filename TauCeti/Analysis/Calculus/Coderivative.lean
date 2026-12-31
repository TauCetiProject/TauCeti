/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LimitingNormalCone
public import TauCeti.Topology.MetricSpace.MetricRegularity
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The coderivative of a set-valued map and the Mordukhovich criterion

Let `F` be a set-valued map between real normed spaces and `y ∈ F x`. The **coderivative** of `F`
at `x` for `y` assigns to a functional `w` on the target the set of functionals `v` on the source
for which `(v, -w)` is a limiting normal to the graph of `F` at `(x, y)`.

The **Mordukhovich criterion** says that a set-valued map between finite-dimensional spaces, with
graph closed near `(x₀, y₀)`, is metrically regular at `x₀` for `y₀` with some modulus exactly when
`0 ∈ coderivative F x₀ y₀ w` only for `w = 0`.

If `F` is metrically regular with modulus `κ`, then `‖w‖ ≤ κ ‖v‖` for `v ∈ coderivative F x₀ y₀ w`,
in all normed spaces: points `y + t h` are attained by `F` at distance about `κ t ‖h‖` from `x`, and
regular normals satisfy the estimate in the limit `t → 0`.

Conversely, suppose that the inverse of `F` does not have the Aubin property with a large modulus
`κ`. Then near `(x₀, y₀)` there are `y ∈ F x` and `z` such that all solutions `x'` of `z ∈ F x'`
have distance more than `κ ‖y - z‖` from `x`. For Euclidean norms, minimize
`‖y' - z‖ + ‖x' - x‖² / c`, with `c` a small multiple of `κ² ‖y - z‖`, over the points `(x', y')` of
the graph near `(x₀, y₀)`. At a minimizer `y' ≠ z`, so the function is differentiable there, its
derivative in `y'` is a unit vector and its derivative in `x'` is of order `1/κ`. The negative of
the derivative is a regular normal to the graph, and for `κ → ∞` a limit point of these normals is a
limiting normal `(0, -w)` at `(x₀, y₀)` with `w ≠ 0`.

## Main definitions and results

* `TauCeti.coderivative F x y w`: the coderivative.
* `TauCeti.neg_mem_coderivative_inverse_iff`: the coderivative of the inverse map.
* `TauCeti.MetricallyRegularAt.norm_le_mul_norm_of_mem_coderivative`: `‖w‖ ≤ κ ‖v‖` for
  `v ∈ coderivative F x₀ y₀ w`, if `F` is metrically regular at `x₀` for `y₀` with modulus `κ`.
* `TauCeti.exists_metricallyRegularAt_iff_coderivative`: the Mordukhovich criterion.
* `TauCeti.exists_hasAubinPropertyAt_iff_coderivative`: the criterion for the Aubin property.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften 317, Springer, 1998, Definition 8.33, p. 324, Theorem 9.40, pp. 379–380, and
  Theorem 9.43, pp. 386–387.
* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from
  Variational Analysis*, Springer, 2009, Theorem 4H.1, p. 246.
* B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I*, Grundlehren der
  mathematischen Wissenschaften 330, Springer, 2006, Theorem 4.18, p. 394.
-/

public section

open Filter Metric Set Topology

open scoped NNReal

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F : E → Set E'} {x x₀ : E} {y y₀ : E'} {v : StrongDual ℝ E}
  {w : StrongDual ℝ E'}

/-- The (limiting) coderivative of the set-valued map `F` at `x` for `y`: `v ∈ coderivative F x y w`
when `(v, -w)` is a limiting normal to the graph of `F` at `(x, y)`. It is empty when `y ∉ F x`. -/
def coderivative (F : E → Set E') (x : E) (y : E') (w : StrongDual ℝ E') : Set (StrongDual ℝ E) :=
  {v | v.coprod (-w) ∈ limitingNormalCone {p : E × E' | p.2 ∈ F p.1} (x, y)}

/-- The defining condition of the coderivative. -/
theorem mem_coderivative_iff :
    v ∈ coderivative F x y w ↔
      v.coprod (-w) ∈ limitingNormalCone {p : E × E' | p.2 ∈ F p.1} (x, y) :=
  Iff.rfl

/-- The coderivative is taken at a point of the graph. -/
theorem mem_of_mem_coderivative (hv : v ∈ coderivative F x y w) : y ∈ F x :=
  mem_of_mem_limitingNormalCone (C := {p : E × E' | p.2 ∈ F p.1}) (mem_coderivative_iff.1 hv)

/-- The coderivative is empty at a point outside the graph. -/
@[simp]
theorem coderivative_of_notMem (h : y ∉ F x) (w : StrongDual ℝ E') : coderivative F x y w = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ h (mem_of_mem_coderivative hv)

/-- At a point of the graph, `0` belongs to the coderivative at `0`. -/
theorem zero_mem_coderivative_zero (h : y ∈ F x) : 0 ∈ coderivative F x y 0 := by
  rw [mem_coderivative_iff]
  convert zero_mem_limitingNormalCone (C := {p : E × E' | p.2 ∈ F p.1}) (x := (x, y)) h using 1
  ext <;> simp

/-- The coderivative is positively homogeneous. -/
theorem smul_mem_coderivative {t : ℝ} (ht : 0 ≤ t) (hv : v ∈ coderivative F x y w) :
    t • v ∈ coderivative F x y (t • w) := by
  rw [mem_coderivative_iff] at hv ⊢
  convert smul_mem_limitingNormalCone ht hv using 1
  ext <;> simp

/-- The values of the coderivative are closed. -/
theorem isClosed_coderivative : IsClosed (coderivative F x y w) := by
  have h : Continuous fun v : StrongDual ℝ E ↦ v.coprod (-w) := by
    simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
    fun_prop
  exact isClosed_limitingNormalCone.preimage h

/-- The coderivative of the inverse map: `-w ∈ coderivative F⁻¹ y x (-v)` exactly when
`v ∈ coderivative F x y w`. -/
theorem neg_mem_coderivative_inverse_iff :
    -w ∈ coderivative (fun y ↦ {x | y ∈ F x}) y x (-v) ↔ v ∈ coderivative F x y w := by
  have key := comp_mem_limitingNormalCone_preimage_iff (ContinuousLinearEquiv.prodComm ℝ E E')
    (D := {p : E' × E | p.2 ∈ {x | p.1 ∈ F x}}) (x := (x, y))
    (w := ContinuousLinearMap.coprod (-w) (- -v))
  have h : (ContinuousLinearMap.coprod (-w) (- -v)).comp
      (ContinuousLinearEquiv.prodComm ℝ E E' : E × E' →L[ℝ] E' × E) = v.coprod (-w) := by
    ext <;> simp
  rw [h] at key
  simpa [mem_coderivative_iff] using key.symm

/-! ### Metric regularity bounds the coderivative -/

/-- The estimate for regular normals at a point of the graph. -/
private theorem norm_le_mul_norm_of_mem_regularNormalCone {b k : ℝ}
    (hopen : ∀ u ∈ ball x₀ b, ∀ z ∈ ball y₀ b, ∀ t > 0, (∃ w ∈ F u, dist z w < t) →
      ∃ u', z ∈ F u' ∧ dist u u' < k * t) (hx : x ∈ ball x₀ b) (hy : y ∈ ball y₀ b)
    (h : v.coprod (-w) ∈ regularNormalCone {p : E × E' | p.2 ∈ F p.1} (x, y)) :
    ‖w‖ ≤ k * ‖v‖ := by
  obtain ⟨hxy, h⟩ := mem_regularNormalCone_iff.1 h
  have hk : 0 ≤ k := by
    obtain ⟨u', -, hu'⟩ := hopen x hx y hy 1 one_pos ⟨y, hxy, by simp⟩
    linarith [dist_nonneg (x := x) (y := u')]
  have key (z : E') : -w z ≤ k * ‖v‖ * ‖z‖ := by
    have hη (η : ℝ) (hη : 0 < η) :
        -w z ≤ ‖v‖ * (k * (‖z‖ + η)) + η * (k * (‖z‖ + η) + ‖z‖) := by
      have hev := eventually_nhdsWithin_iff.1 (h η hη)
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set C := k * (‖z‖ + η) + ‖z‖ with hC
      -- a small `s > 0`
      have hs1 : ∀ᶠ s : ℝ in 𝓝[>] 0, y + s • z ∈ ball y₀ b :=
        ((by fun_prop : Continuous fun s : ℝ ↦ y + s • z).tendsto' 0 y (by simp)).eventually
          (isOpen_ball.mem_nhds hy) |>.filter_mono nhdsWithin_le_nhds
      have hs2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * C < ρ :=
        ((by fun_prop : Continuous fun s : ℝ ↦ s * C).tendsto' 0 0 (by simp)).eventually_lt_const
          hρ |>.filter_mono nhdsWithin_le_nhds
      obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ :=
        ((hs1.and hs2).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      replace hs := mem_Ioi.1 hs
      obtain ⟨x', hx', hxx'⟩ := hopen x hx _ hs1 (s * (‖z‖ + η)) (by positivity)
        ⟨y, hxy, by rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le]; gcongr; linarith⟩
      have hx1 : ‖x' - x‖ ≤ s * (k * (‖z‖ + η)) := by
        rw [← dist_eq_norm, dist_comm]
        linarith
      have hn : ‖((x', y + s • z) : E × E') - (x, y)‖ ≤ s * C := by
        rw [Prod.mk_sub_mk, add_sub_cancel_left, Prod.norm_mk, norm_smul, Real.norm_of_nonneg hs.le]
        refine max_le (hx1.trans ?_) ?_ <;> rw [hC] <;> gcongr
        · linarith [norm_nonneg z]
        · linarith [show 0 ≤ k * (‖z‖ + η) by positivity]
      have h1 := hball (y := (x', y + s • z)) (by rw [dist_eq_norm]; exact hn.trans_lt hs2) hx'
      have h2 : -(‖v‖ * ‖x' - x‖) ≤ v (x' - x) :=
        (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (v.le_opNorm _))).1
      have h3 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg v)
      have h4 := mul_le_mul_of_nonneg_left hn hη.le
      simp only [Prod.mk_sub_mk, add_sub_cancel_left, ContinuousLinearMap.coprod_apply, neg_apply,
        map_smul, smul_eq_mul] at h1
      refine le_of_mul_le_mul_left ?_ hs
      rw [Prod.mk_sub_mk, add_sub_cancel_left] at h4
      linarith
    have hlim : Tendsto (fun η : ℝ ↦ ‖v‖ * (k * (‖z‖ + η)) + η * (k * (‖z‖ + η) + ‖z‖)) (𝓝[>] 0)
        (𝓝 (k * ‖v‖ * ‖z‖)) :=
      ((by fun_prop : Continuous _).tendsto' 0 _ (by ring)).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hη)
  refine w.opNorm_le_bound (by positivity) fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_le']
  exact ⟨by simpa using key (-z), key z⟩

/-- If `F` is metrically regular at `x₀` for `y₀` with modulus `κ`, then `‖w‖ ≤ κ ‖v‖` for every
`v ∈ coderivative F x₀ y₀ w`. -/
theorem MetricallyRegularAt.norm_le_mul_norm_of_mem_coderivative {κ : ℝ≥0}
    (hF : MetricallyRegularAt F x₀ y₀ κ) (hv : v ∈ coderivative F x₀ y₀ w) : ‖w‖ ≤ κ * ‖v‖ := by
  obtain ⟨-, u, n, hun, hu, hn⟩ := mem_limitingNormalCone_iff.1 (mem_coderivative_iff.1 hv)
  -- split the regular normals `n i` into their two components
  set a : ℕ → StrongDual ℝ E := fun i ↦ (n i).comp (.inl ℝ E E')
  set c : ℕ → StrongDual ℝ E' := fun i ↦ -(n i).comp (.inr ℝ E E')
  have hac (i : ℕ) : n i = (a i).coprod (-(c i)) := by ext <;> simp [a, c]
  have ha : Tendsto a atTop (𝓝 v) :=
    ((by fun_prop : Continuous fun f : StrongDual ℝ (E × E') ↦ f.comp (.inl ℝ E E')).tendsto' _ _
      (by ext; simp)).comp hn
  have hc : Tendsto c atTop (𝓝 w) :=
    ((by fun_prop : Continuous fun f : StrongDual ℝ (E × E') ↦ -f.comp (.inr ℝ E E')).tendsto' _ _
      (by ext; simp)).comp hn
  have hk (k : ℝ) (hk : κ < k) : ‖w‖ ≤ k * ‖v‖ := by
    obtain ⟨b, hb, hopen⟩ := hF.exists_dist_lt hk
    refine le_of_tendsto_of_tendsto hc.norm (ha.norm.const_mul k) ?_
    filter_upwards [hu (ball_mem_nhds _ hb)] with i hi
    rw [mem_preimage, ← ball_prod_same] at hi
    exact norm_le_mul_norm_of_mem_regularNormalCone hopen hi.1 hi.2
      (hac i ▸ (hun i).2)
  exact ge_of_tendsto (((by fun_prop : Continuous fun k : ℝ ↦ k * ‖v‖).tendsto κ).mono_left
    nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := Ioi (κ : ℝ)) hk)

/-! ### The Mordukhovich criterion -/

section Euclidean

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- Fermat's rule on a set: at a local minimum on `C`, the negative of the derivative is a regular
normal to `C`. -/
private theorem neg_mem_regularNormalCone_of_isLocalMinOn {C : Set E} {f : E → ℝ}
    {f' : StrongDual ℝ E} (h : IsLocalMinOn f C x) (hf : HasFDerivAt f f' x) (hx : x ∈ C) :
    -f' ∈ regularNormalCone C x := by
  refine mem_regularNormalCone_iff.2 ⟨hx, fun ε hε ↦ ?_⟩
  filter_upwards [h, nhdsWithin_le_nhds (hf.isLittleO.bound hε)] with y hy hbound
  rw [Real.norm_eq_abs, abs_le] at hbound
  rw [neg_apply]
  linarith [hbound.2]

/-- The derivative of the function minimized on the graph. -/
private theorem hasFDerivAt_norm_add_mul_norm_sq (T : E →L[ℝ] H) (T' : E' →L[ℝ] H') (μ : ℝ)
    {z : E'} {p : E × E'} (h : T' (p.2 - z) ≠ 0) :
    HasFDerivAt (fun p : E × E' ↦ ‖T' (p.2 - z)‖ + μ * ‖T (p.1 - x)‖ ^ 2)
      (((innerSL ℝ ((2 * μ) • T (p.1 - x))).comp T).coprod
        ((innerSL ℝ (‖T' (p.2 - z)‖⁻¹ • T' (p.2 - z))).comp T')) p := by
  have h₁ : HasFDerivAt (fun p : E × E' ↦ T' (p.2 - z)) (T'.comp (.snd ℝ E E')) p :=
    T'.hasFDerivAt.comp p (hasFDerivAt_snd.sub_const z)
  have h₂ : HasFDerivAt (fun p : E × E' ↦ T (p.1 - x)) (T.comp (.fst ℝ E E')) p :=
    T.hasFDerivAt.comp p (hasFDerivAt_fst.sub_const x)
  have h₃ := h₁.norm_sq.sqrt (by simpa using h)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h₃
  refine (h₃.add (h₂.norm_sq.const_mul μ)).congr_fderiv ?_
  ext u <;> simp <;> ring

/-- **The variational step.** If all solutions `x'` of `z ∈ F x'` are farther than `κ ‖y - z‖` from
`x`, where `y ∈ F x`, then there is a regular normal to the graph near `(x, y)` whose first
component is of order `1/κ` and whose second component is a unit vector for a Euclidean norm. -/
private theorem exists_mem_regularNormalCone_of_forall_lt (T : E →L[ℝ] H) (T' : E' →L[ℝ] H')
    {M κ : ℝ} (hκ : 0 < κ) (hT : ∀ u, ‖u‖ ≤ M * ‖T u‖) (hT' : ∀ u, ‖u‖ ≤ M * ‖T' u‖)
    (hT'M : ∀ u, ‖T' u‖ ≤ M * ‖u‖) {B : Set (E × E')}
    (hK : IsCompact ({p : E × E' | p.2 ∈ F p.1} ∩ B)) (hxy : y ∈ F x) (hB : (x, y) ∈ B) {z : E'}
    (hz : ∀ x', z ∈ F x' → κ * dist y z < dist x x') :
    ∃ p : E × E', ∃ a : H, ∃ e : H', ‖e‖ = 1 ∧ ‖a‖ ≤ 2 * M ^ 2 / κ ∧
      dist x p.1 ≤ κ * dist y z ∧ dist p.2 z ≤ M ^ 2 * dist y z ∧
      (B ∈ 𝓝 p → (-(innerSL ℝ a).comp T).coprod (-(innerSL ℝ e).comp T') ∈
        regularNormalCone {p : E × E' | p.2 ∈ F p.1} p) := by
  have hd : 0 < dist y z := dist_pos.2 fun h ↦ by
    have := hz x (h ▸ hxy)
    simp [h] at this
  have hεM : ‖T' (y - z)‖ ≤ M * dist y z := by simpa [dist_eq_norm] using hT'M (y - z)
  have hMε : 0 < M * ‖T' (y - z)‖ := hd.trans_le (by simpa [dist_eq_norm] using hT' (y - z))
  have hM : 0 < M := pos_of_mul_pos_left hMε (norm_nonneg _)
  have hε : 0 < ‖T' (y - z)‖ := pos_of_mul_pos_right hMε hM.le
  set ε := ‖T' (y - z)‖
  set μ := M ^ 4 / (κ ^ 2 * ε) with hμ
  obtain ⟨p, ⟨hpG, -⟩, hmin⟩ := hK.exists_isMinOn ⟨(x, y), hxy, hB⟩
    (f := fun p ↦ ‖T' (p.2 - z)‖ + μ * ‖T (p.1 - x)‖ ^ 2) (by fun_prop)
  have hval : ‖T' (p.2 - z)‖ + μ * ‖T (p.1 - x)‖ ^ 2 ≤ ε := by
    simpa [ε] using isMinOn_iff.1 hmin (x, y) ⟨hxy, hB⟩
  -- the bounds for the minimizer
  have ht : M ^ 2 * ‖T (p.1 - x)‖ ≤ κ * ε := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : μ * ‖T (p.1 - x)‖ ^ 2 ≤ ε := by linarith [norm_nonneg (T' (p.2 - z))]
    rw [hμ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have hp1 : dist x p.1 ≤ κ * dist y z := by
    rw [dist_comm, dist_eq_norm]
    refine (hT _).trans (le_of_mul_le_mul_left ?_ hM)
    linarith [mul_le_mul_of_nonneg_left hεM hκ.le]
  have hp2 : dist p.2 z ≤ M ^ 2 * dist y z := by
    have h1 : ‖T' (p.2 - z)‖ ≤ ε := by linarith [show 0 ≤ μ * ‖T (p.1 - x)‖ ^ 2 by positivity]
    rw [dist_eq_norm, sq, mul_assoc]
    exact (hT' _).trans (mul_le_mul_of_nonneg_left (h1.trans hεM) hM.le)
  have hne : T' (p.2 - z) ≠ 0 := fun h ↦ by
    have h1 : p.2 = z := by simpa [h, sub_eq_zero] using hT' (p.2 - z)
    exact (hz p.1 (h1 ▸ hpG)).not_ge hp1
  refine ⟨p, (2 * μ) • T (p.1 - x), ‖T' (p.2 - z)‖⁻¹ • T' (p.2 - z), norm_smul_inv_norm hne, ?_,
    hp1, hp2, fun hBp ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), hμ, le_div_iff₀ hκ]
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * M ^ 2 / (κ * ε))
    calc _ = 2 * M ^ 2 / (κ * ε) * (M ^ 2 * ‖T (p.1 - x)‖) := by field_simp
      _ ≤ _ := h1
      _ = _ := by field_simp
  · have hloc : IsLocalMinOn (fun p : E × E' ↦ ‖T' (p.2 - z)‖ + μ * ‖T (p.1 - x)‖ ^ 2)
        {p : E × E' | p.2 ∈ F p.1} p := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hBp] with q hq hqB
      exact isMinOn_iff.1 hmin q ⟨hq, hqB⟩
    convert neg_mem_regularNormalCone_of_isLocalMinOn hloc
      (hasFDerivAt_norm_add_mul_norm_sq T T' μ hne) hpG using 1
    ext <;> simp

/-- One constant for the bounds between two pairs of norms. -/
private theorem exists_pos_forall_norm_le (T : E ≃L[ℝ] H) (T' : E' ≃L[ℝ] H') :
    ∃ M > 0, (∀ u, ‖u‖ ≤ M * ‖T u‖) ∧ (∀ u, ‖u‖ ≤ M * ‖T' u‖) ∧ ∀ u, ‖T' u‖ ≤ M * ‖u‖ := by
  have h1 := norm_nonneg (T.symm : H →L[ℝ] E)
  have h2 := norm_nonneg (T'.symm : H' →L[ℝ] E')
  have h3 := norm_nonneg (T' : E' →L[ℝ] H')
  refine ⟨1 + ‖(T.symm : H →L[ℝ] E)‖ + ‖(T'.symm : H' →L[ℝ] E')‖ + ‖(T' : E' →L[ℝ] H')‖,
    by positivity, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · simpa using (T.symm : H →L[ℝ] E).le_of_opNorm_le (by linarith) (T u)
  · simpa using (T'.symm : H' →L[ℝ] E').le_of_opNorm_le (by linarith) (T' u)
  · exact (T' : E' →L[ℝ] H').le_of_opNorm_le (by linarith) u

/-- If `F` is not metrically regular at `x₀` for `y₀`, there are regular normals to its graph at
points near `(x₀, y₀)` whose first component is small and whose second component is a unit
vector. -/
private theorem exists_mem_regularNormalCone_of_forall_not [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (T : E ≃L[ℝ] H) (T' : E' ≃L[ℝ] H') (hy₀ : y₀ ∈ F x₀)
    (hcl : ∃ r > 0, IsClosed ({p : E × E' | p.2 ∈ F p.1} ∩ closedBall (x₀, y₀) r))
    (h : ∀ κ, ¬MetricallyRegularAt F x₀ y₀ κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : E × E', ∃ a : H, ∃ e : H', ‖e‖ = 1 ∧ ‖a‖ ≤ δ ∧ dist p (x₀, y₀) ≤ δ ∧
      (-(innerSL ℝ a).comp (T : E →L[ℝ] H)).coprod (-(innerSL ℝ e).comp (T' : E' →L[ℝ] H')) ∈
        regularNormalCone {p : E × E' | p.2 ∈ F p.1} p := by
  obtain ⟨r, hr, hcl⟩ := hcl
  obtain ⟨M, hM0, hTM, hTM', hTM''⟩ := exists_pos_forall_norm_le T T'
  -- a large modulus `κ` and a small radius `ρ`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0, (κ : ℝ) = 2 * M ^ 2 / δ := ⟨⟨_, by positivity⟩, rfl⟩
  have hκ0 : (0 : ℝ) < κ := by rw [hκ]; positivity
  have hD : 0 < 2 * κ + 2 * M ^ 2 + 1 := by positivity
  set ρ := min δ (r / 2) / (2 * κ + 2 * M ^ 2 + 1)
  have hρ : 0 < ρ := div_pos (lt_min hδ (half_pos hr)) hD
  have hρD : ρ * (2 * κ + 2 * M ^ 2 + 1) = min δ (r / 2) := div_mul_cancel₀ _ hD.ne'
  obtain ⟨x, hx, y, hy, z, hz, hxy, hfar⟩ :=
    exists_forall_mul_dist_lt_of_not_metricallyRegularAt (by exact_mod_cast hκ0) hy₀ (h κ) hρ
  rw [mem_ball] at hx hy hz
  have hd : dist y z ≤ 2 * ρ := by linarith [dist_triangle_right y z y₀]
  have hρr : ρ ≤ r := by
    nlinarith [min_le_right δ (r / 2), mul_pos hρ hκ0, mul_pos hρ (pow_pos hM0 2)]
  have hK : IsCompact ({p : E × E' | p.2 ∈ F p.1} ∩ closedBall (x₀, y₀) r) := by
    have := FiniteDimensional.proper_real (E × E')
    exact (isCompact_closedBall (x₀, y₀) r).of_isClosed_subset hcl inter_subset_right
  obtain ⟨p, a, e, he, ha, hp1, hp2, hn⟩ := exists_mem_regularNormalCone_of_forall_lt
    (T : E →L[ℝ] H) (T' : E' →L[ℝ] H') hκ0 hTM hTM' hTM'' hK hxy
    (mem_closedBall.2 (max_le (hx.le.trans hρr) (hy.le.trans hρr))) hfar
  have hp : dist p (x₀, y₀) ≤ min δ (r / 2) := by
    rw [← hρD, Prod.dist_eq]
    have h1 := mul_le_mul_of_nonneg_left hd hκ0.le
    have h2 := mul_le_mul_of_nonneg_left hd (sq_nonneg M)
    refine max_le ?_ ?_
    · nlinarith [dist_triangle_left p.1 x₀ x, mul_nonneg hρ.le (sq_nonneg M)]
    · nlinarith [dist_triangle p.2 z y₀, mul_pos hρ hκ0]
  refine ⟨p, a, e, he, ha.trans_eq (by rw [hκ]; field_simp), hp.trans (min_le_left _ _), hn ?_⟩
  exact closedBall_mem_nhds_of_mem (mem_ball.2 (hp.trans_lt ((min_le_right _ _).trans_lt
    (half_lt_self hr))))

private theorem continuous_coprod_neg_innerSL (T : E →L[ℝ] H) (T' : E' →L[ℝ] H') :
    Continuous fun q : H × H' ↦
      (-(innerSL ℝ q.1).comp T).coprod (-(innerSL ℝ q.2).comp T') := by
  simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
  fun_prop

end Euclidean

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The Mordukhovich criterion.** Let `F` be a set-valued map between finite-dimensional spaces,
let `y₀ ∈ F x₀`, and let the graph of `F` have closed intersection with some closed ball of positive
radius about `(x₀, y₀)`. Then `F` is metrically regular at `x₀` for `y₀` with some modulus if and
only if `0 ∈ coderivative F x₀ y₀ w` holds only for `w = 0`. -/
theorem exists_metricallyRegularAt_iff_coderivative (hy₀ : y₀ ∈ F x₀)
    (hcl : ∃ r > 0, IsClosed ({p : E × E' | p.2 ∈ F p.1} ∩ closedBall (x₀, y₀) r)) :
    (∃ κ : ℝ≥0, MetricallyRegularAt F x₀ y₀ κ) ↔
      ∀ w : StrongDual ℝ E', (0 : StrongDual ℝ E) ∈ coderivative F x₀ y₀ w → w = 0 := by
  refine ⟨fun ⟨κ, hκ⟩ w hw ↦ by simpa using hκ.norm_le_mul_norm_of_mem_coderivative hw, fun h ↦ ?_⟩
  by_contra! hnot
  let T : E ≃L[ℝ] _ := toEuclidean
  let T' : E' ≃L[ℝ] _ := toEuclidean
  choose p a e he ha hp hn using fun n : ℕ ↦
    exists_mem_regularNormalCone_of_forall_not T T' hy₀ hcl hnot (Nat.one_div_pos_of_nat (n := n))
  have hzero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hp' : Tendsto p atTop (𝓝 (x₀, y₀)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hp hzero)
  have ha' : Tendsto a atTop (𝓝 0) := squeeze_zero_norm ha hzero
  -- a limit point `e₀` of the unit vectors `e n` gives the normal `(0, -⟪e₀, T' ·⟫)`
  obtain ⟨e₀, he₀, φ, hφ, hlim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ _) 1).tendsto_subseq
    fun n ↦ mem_sphere_zero_iff_norm.2 (he n)
  set w : StrongDual ℝ E' := (innerSL ℝ e₀).comp (T' : E' →L[ℝ] _) with hw
  have hcont := continuous_coprod_neg_innerSL T.toContinuousLinearMap T'.toContinuousLinearMap
  have hmem : (0 : StrongDual ℝ E) ∈ coderivative F x₀ y₀ w := by
    refine mem_coderivative_iff.2 (mem_limitingNormalCone_iff_mem_closure.2 ⟨hy₀, ?_⟩)
    have h1 := (hp'.comp hφ.tendsto_atTop).prodMk_nhds
      ((hcont.tendsto (0, e₀)).comp ((ha'.comp hφ.tendsto_atTop).prodMk_nhds hlim))
    simp only [map_zero, ContinuousLinearMap.zero_comp, neg_zero] at h1
    exact mem_closure_of_tendsto h1 (.of_forall fun n ↦ hn (φ n))
  have h0 := DFunLike.congr_fun (h w hmem) (T'.symm e₀)
  rw [mem_sphere_zero_iff_norm] at he₀
  simp [hw, he₀] at h0

/-- **The Mordukhovich criterion for the Aubin property.** Let `F` be a set-valued map between
finite-dimensional spaces whose graph has closed intersection with some closed ball of positive
radius about `(x₀, y₀)`. Then `F` has the Aubin property at `x₀` for
`y₀` with some modulus if and only if `coderivative F x₀ y₀ 0 = {0}`. -/
theorem exists_hasAubinPropertyAt_iff_coderivative
    (hcl : ∃ r > 0, IsClosed ({p : E × E' | p.2 ∈ F p.1} ∩ closedBall (x₀, y₀) r)) :
    (∃ κ : ℝ≥0, HasAubinPropertyAt F x₀ y₀ κ) ↔ coderivative F x₀ y₀ 0 = {0} := by
  by_cases hy₀ : y₀ ∈ F x₀
  swap
  · exact iff_of_false (fun ⟨_, h⟩ ↦ hy₀ h.mem) (by simp [hy₀])
  obtain ⟨r, hr, hcl⟩ := hcl
  have hcl' : IsClosed ({p : E' × E | p.2 ∈ {x | p.1 ∈ F x}} ∩ closedBall (y₀, x₀) r) := by
    convert hcl.preimage continuous_swap using 1
    ext p
    simp [Prod.dist_eq, max_comm]
  have h1 : (∃ κ : ℝ≥0, HasAubinPropertyAt F x₀ y₀ κ) ↔
      ∃ κ : ℝ≥0, MetricallyRegularAt (fun y ↦ {x | y ∈ F x}) y₀ x₀ κ :=
    ⟨fun ⟨κ, h⟩ ↦ ⟨κ + 1, (h.mono le_self_add).metricallyRegularAt (by positivity)⟩,
      fun ⟨κ, h⟩ ↦ ⟨κ, h.hasAubinPropertyAt⟩⟩
  rw [h1, exists_metricallyRegularAt_iff_coderivative (F := fun y ↦ {x | y ∈ F x}) hy₀
    ⟨r, hr, hcl'⟩, eq_singleton_iff_unique_mem, and_iff_right (zero_mem_coderivative_zero hy₀)]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · refine neg_eq_zero.1 (h (-v) ?_)
    simpa using neg_mem_coderivative_inverse_iff.2 hv
  · refine neg_eq_zero.1 (h (-v) (neg_mem_coderivative_inverse_iff.1 ?_))
    simpa using hv

end TauCeti
