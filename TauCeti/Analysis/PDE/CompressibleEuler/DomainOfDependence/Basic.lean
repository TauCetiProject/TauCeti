/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Function.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.MeanValue.CompLipschitz
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Causal curves and domains of dependence of a sound-cone field

A sound-cone field `κ = (c, v)` on the Galilean spacetime `ℝ × E` allows at each point the
velocities `w` with `‖w - v‖ ≤ c`. A *causal curve* in `D ⊆ ℝ × E` is a locally Lipschitz curve
`t ↦ (t, x t)` in `D` over an interval whose velocity is allowed at almost every time. The *future
domain of dependence* `D⁺_D(S)` is the set of points `p ∈ D` such that every past-inextendible
causal curve in `D` ending at `p` meets `S`.

The main results are:

* `TauCeti.CompressibleEuler.IsCausalCurve.monotoneOn`: an acoustical function is nondecreasing
  along every causal curve;
* `TauCeti.CompressibleEuler.isPastCausalCurve_segment` and
  `TauCeti.CompressibleEuler.isPastInextendible_Icc`: segments with a velocity in the cone of a
  constant field are causal, and curves reaching the initial time are past-inextendible;
* `TauCeti.CompressibleEuler.IsPastInextendible.left_mem_of_slab`: let `E` be finite-dimensional
  and `(c, v)` a continuous cone field with `c > 0` on a slab `[t₀, t₁) × E`, with `c` and `‖v‖`
  bounded on every closed subslab `[t₀, t₂] × E`. Then past-inextendible causal curves in the slab
  reach the time `t₀`;
* `TauCeti.CompressibleEuler.futureDomainOfDependence_eq_setOf_neg` and
  `TauCeti.CompressibleEuler.characteristicBoundary_setOf_neg`: the eikonal description of a
  domain of dependence. Let `E` be finite-dimensional, `(c, v)` a `C¹` cone field with `c > 0` on
  a slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on every closed subslab `[t₀, t₂] × E`, and `u`
  a `C²` acoustical function of this field on the slab. Then the domain of dependence of
  `{t₀} × {u(t₀, ·) < 0}` is `{u < 0}`, and its characteristic boundary within `{t < t₁}` is the
  front `{u = 0}` in `{t₀ < t < t₁}`;
* `TauCeti.CompressibleEuler.futureDomainOfDependence_comp_smul_add`: domains of dependence are
  covariant under the maps `q ↦ k q + b`, `k > 0`, of spacetime;
* `TauCeti.CompressibleEuler.add_mem_futureDomainOfDependence_iff`: if `D`, `S` and the restriction
  of the cone field to `D` are invariant under a translation of spacetime, then so is the domain of
  dependence of `S` in `D`.

## References

* Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*, Surveys of
  Modern Mathematics 9, 2014 (arXiv:1212.2867): acoustical functions (§2.1) and the domains of
  dependence of initial data for the compressible Euler equations.
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*, 1973,
  §6.5: future Cauchy developments, defined with past-inextendible causal curves.
* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), Definition 3.1:
  the future domain of dependence.
* Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves II: existence
  of solutions and applications to the Riemann problem* (arXiv:2305.06308): the domain of
  dependence `𝒟₀` of the right state of a rarefaction wave and its characteristic boundary `C₀`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace TauCeti.CompressibleEuler

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A time-parametrised causal curve of the cone field `κ = (c, v)` in `D`: an interval `J` (a
single point allowed) and a map `x`, locally Lipschitz on `J`, with `(t, x t) ∈ D` for `t ∈ J` and
`‖x′(t) - v(t, x t)‖ ≤ c(t, x t)` at almost every `t ∈ J`. -/
structure IsCausalCurve (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (J : Set ℝ) (x : ℝ → E) : Prop where
  /-- The parameter set is an interval. -/
  ordConnected : J.OrdConnected
  /-- The curve lies in `D`. -/
  mem : ∀ t ∈ J, (t, x t) ∈ D
  /-- The curve is locally Lipschitz. -/
  locallyLipschitzOn : LocallyLipschitzOn J x
  /-- At almost every time the velocity lies in the cone. -/
  ae_norm_sub_le : ∀ᵐ t, t ∈ J → DifferentiableWithinAt ℝ x J t ∧
    ‖derivWithin x J t - (κ (t, x t)).2‖ ≤ (κ (t, x t)).1

/-- A past causal curve in `D` ending at `p`: a causal curve whose interval has the greatest
element `p.1`, with `x p.1 = p.2`. -/
structure IsPastCausalCurve (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (p : ℝ × E) (J : Set ℝ)
    (x : ℝ → E) : Prop extends IsCausalCurve κ D J x where
  /-- The curve ends at the time of `p`. -/
  isGreatest : IsGreatest J p.1
  /-- The curve ends at `p`. -/
  apply_fst : x p.1 = p.2

/-- Past-inextendibility in `D`: no past causal curve in `D` ending at `p`, on an interval
containing `J`, agrees with `x` on `J` unless its interval is `J`. -/
def IsPastInextendible (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (p : ℝ × E) (J : Set ℝ)
    (x : ℝ → E) : Prop :=
  ∀ ⦃J' : Set ℝ⦄ ⦃y : ℝ → E⦄, IsPastCausalCurve κ D p J' y → J ⊆ J' → EqOn y x J → J' = J

/-- The future domain of dependence `D⁺_D(S)`: the points `p ∈ D` such that every
past-inextendible past causal curve in `D` ending at `p` meets `S`. -/
def futureDomainOfDependence (κ : ℝ × E → ℝ × E) (D S : Set (ℝ × E)) : Set (ℝ × E) :=
  {p ∈ D | ∀ (J : Set ℝ) (x : ℝ → E), IsPastCausalCurve κ D p J x →
    IsPastInextendible κ D p J x → ∃ t ∈ J, (t, x t) ∈ S}

/-- The characteristic boundary of `D` after the time `t₀`: its frontier in `ℝ × E` within
`{t > t₀}`. -/
def characteristicBoundary (t₀ : ℝ) (D : Set (ℝ × E)) : Set (ℝ × E) :=
  frontier D ∩ {p | t₀ < p.1}

variable {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ : ℝ}

/-- A past causal curve is past-inextendible exactly when every past causal curve extending it
has the same interval. -/
theorem isPastInextendible_iff : IsPastInextendible κ D p J x ↔ ∀ (J' : Set ℝ) (y : ℝ → E),
    IsPastCausalCurve κ D p J' y → J ⊆ J' → EqOn y x J → J' = J := Iff.rfl

/-- Membership in the future domain of dependence. -/
theorem mem_futureDomainOfDependence : p ∈ futureDomainOfDependence κ D S ↔
    p ∈ D ∧ ∀ (J : Set ℝ) (x : ℝ → E), IsPastCausalCurve κ D p J x →
      IsPastInextendible κ D p J x → ∃ t ∈ J, (t, x t) ∈ S := Iff.rfl

/-- A domain of dependence in `D` is contained in `D`. -/
theorem futureDomainOfDependence_subset : futureDomainOfDependence κ D S ⊆ D := fun _ h ↦ h.1

/-- A past causal curve in a subset of the half-space `[t₀, ∞) × E` which is defined at the time
`t₀` is defined exactly on `[t₀, p.1]`. By `isPastInextendible_Icc` it is past-inextendible. -/
theorem IsPastCausalCurve.eq_Icc_of_left_mem (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hx : IsPastCausalCurve κ D p J x) (ht₀ : t₀ ∈ J) : J = Icc t₀ p.1 :=
  Subset.antisymm (fun s hs ↦ ⟨(hD (hx.mem s hs)).1, hx.isGreatest.2 hs⟩)
    (hx.ordConnected.out ht₀ hx.isGreatest.1)

/-- Let `D ⊆ [t₀, ∞) × E` and let `p` depend on a subset `S` of the slice at the time `t₀`. Then
every past-inextendible causal curve in `D` ending at `p` is defined on `[t₀, p.1]`, and it starts
in `S`. -/
theorem IsPastInextendible.eq_Icc_and_mem_of_mem_futureDomainOfDependence
    (hinext : IsPastInextendible κ D p J x) (hx : IsPastCausalCurve κ D p J x)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hS : S ⊆ {t₀} ×ˢ univ) (hp : p ∈ futureDomainOfDependence κ D S) :
    J = Icc t₀ p.1 ∧ (t₀, x t₀) ∈ S := by
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J x hx hinext
  obtain rfl : t = t₀ := (hS htS).1
  exact ⟨hx.eq_Icc_of_left_mem hD ht, htS⟩

omit [NormedSpace ℝ E] in
/-- Membership in the characteristic boundary. -/
@[simp]
theorem mem_characteristicBoundary :
    p ∈ characteristicBoundary t₀ D ↔ p ∈ frontier D ∧ t₀ < p.1 := Iff.rfl

end Definitions

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ : ℝ}

/-- At almost every interior time of its interval, a causal curve has a velocity in the cone. -/
theorem IsCausalCurve.ae_hasDerivAt (hx : IsCausalCurve κ D J x) {a b : ℝ}
    (hab : Icc a b ⊆ J) : ∀ᵐ t, t ∈ Icc a b → ∃ w, HasDerivAt x w t ∧
      ‖w - (κ (t, x t)).2‖ ≤ (κ (t, x t)).1 := by
  filter_upwards [hx.ae_norm_sub_le, Measure.ae_ne volume a, Measure.ae_ne volume b]
    with t ht hta htb htI
  have hJ : J ∈ 𝓝 t := mem_of_superset
    (Icc_mem_nhds (lt_of_le_of_ne htI.1 hta.symm) (lt_of_le_of_ne htI.2 htb)) hab
  obtain ⟨hd, hw⟩ := ht (hab htI)
  exact ⟨_, hd.hasDerivWithinAt.hasDerivAt hJ, hw⟩

/-- **Comparison along a causal curve.** If a linear functional `g` is at most `φ t` on the
velocities in the cone at `(t, x t)`, then `g` grows along the curve at most by the integral
of `φ`. -/
theorem IsCausalCurve.apply_sub_le_integral_of_forall_le (hx : IsCausalCurve κ D J x)
    (g : StrongDual ℝ E) {φ : ℝ → ℝ} {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b)
    (hφ : IntervalIntegrable φ volume a b)
    (hgφ : ∀ t ∈ Icc a b, ∀ w, ‖w - (κ (t, x t)).2‖ ≤ (κ (t, x t)).1 → g w ≤ φ t) :
    g (x b) - g (x a) ≤ ∫ t in a..b, φ t := by
  have hac : AbsolutelyContinuousOnInterval (g ∘ x) a b :=
    g.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hx.locallyLipschitzOn.locallyAbsolutelyContinuousOn.absolutelyContinuousOnInterval
        hx.ordConnected ha hb)
  refine hac.integral_deriv_eq_sub.symm.trans_le
    (intervalIntegral.integral_mono_ae_restrict hab hac.intervalIntegrable_deriv hφ
      ((ae_restrict_iff' measurableSet_Icc).2 ?_))
  filter_upwards [hx.ae_hasDerivAt (hx.ordConnected.out ha hb)] with t ht htI
  obtain ⟨w, hw, hwκ⟩ := ht htI
  rw [(g.hasFDerivAt.comp_hasDerivAt t hw).deriv]
  exact hgφ t htI w hwκ

/-- **Causal curves are Lipschitz.** If `‖v‖ + c ≤ M` along a causal curve, then the curve is
`M`-Lipschitz. -/
theorem IsCausalCurve.norm_sub_le (hx : IsCausalCurve κ D J x) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a ≤ b) : ‖x b - x a‖ ≤ M * (b - a) := by
  have hsub : Icc a b ⊆ J := hx.ordConnected.out ha hb
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (x b - x a)
  have hle := hx.apply_sub_le_integral_of_forall_le g ha hb hab (φ := fun _ ↦ M)
    intervalIntegrable_const fun t ht w hw ↦
      calc g w ≤ ‖g‖ * ‖w‖ := (le_abs_self _).trans (g.le_opNorm w)
        _ ≤ 1 * ‖w‖ := by gcongr
        _ ≤ ‖(κ (t, x t)).2‖ + ‖w - (κ (t, x t)).2‖ := by
          rw [one_mul]; exact norm_le_insert' _ _
        _ ≤ M := (by gcongr : _ ≤ ‖(κ (t, x t)).2‖ + (κ (t, x t)).1).trans (hM t (hsub ht))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  simpa [← map_sub, hgx] using hle

/-- A curve on `[t₀, p.1]` in `D` that ends at `p`, is locally Lipschitz and has at every time a
velocity in the cone is a past causal curve ending at `p`. -/
theorem isPastCausalCurve_Icc (hp : t₀ ≤ p.1) (hmem : ∀ t ∈ Icc t₀ p.1, (t, x t) ∈ D)
    (hLip : LocallyLipschitzOn (Icc t₀ p.1) x)
    (hx : ∀ t ∈ Icc t₀ p.1, ∃ w, HasDerivWithinAt x w (Icc t₀ p.1) t ∧
      ‖w - (κ (t, x t)).2‖ ≤ (κ (t, x t)).1) (hxp : x p.1 = p.2) :
    IsPastCausalCurve κ D p (Icc t₀ p.1) x := by
  refine ⟨⟨ordConnected_Icc, hmem, hLip, ?_⟩, isGreatest_Icc hp, hxp⟩
  filter_upwards [Measure.ae_ne volume t₀] with t ht htI
  obtain ⟨w, hw, hwκ⟩ := hx t htI
  have hlt : t₀ < p.1 := (lt_of_le_of_ne htI.1 ht.symm).trans_le htI.2
  refine ⟨hw.differentiableWithinAt, ?_⟩
  rwa [hw.derivWithin (uniqueDiffOn_Icc hlt t htI)]

/-- If `D` lies in `{t₀ ≤ t}`, then no past causal curve in `D` extends a curve on `[t₀, p.1]` to a
larger interval. -/
theorem isPastInextendible_Icc (hD : ∀ q ∈ D, t₀ ≤ q.1) :
    IsPastInextendible κ D p (Icc t₀ p.1) x := fun _ _ hy hJ _ ↦
  Subset.antisymm (fun t ht ↦ ⟨hD _ (hy.mem t ht), hy.isGreatest.2 ht⟩) hJ

/-- A uniform motion of velocity `w` in `D` is a causal curve if `w` lies in the cones along it. -/
theorem isCausalCurve_add_smul (hJ : J.OrdConnected) (a : ℝ) (y w : E)
    (hD : ∀ t ∈ J, (t, y + (t - a) • w) ∈ D)
    (hw : ∀ t ∈ J, ‖w - (κ (t, y + (t - a) • w)).2‖ ≤ (κ (t, y + (t - a) • w)).1) :
    IsCausalCurve κ D J fun t ↦ y + (t - a) • w := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ y + (t - a) • w) w t := by
    simpa using (((hasDerivAt_id t).sub_const a).smul_const w).const_add y
  refine ⟨hJ, hD, ?_, ?_⟩
  · have : ContDiff ℝ 1 fun t : ℝ ↦ y + (t - a) • w := by fun_prop
    exact this.locallyLipschitz.locallyLipschitzOn
  · filter_upwards [hJ.convex.ae_mem_interior] with t hn htJ
    rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hn htJ)), (hd t).deriv]
    exact ⟨(hd t).differentiableAt.differentiableWithinAt, hw t htJ⟩

/-- For a constant field `(c₀, v₀)`, the segment on `[t₀, p.1]` that ends at `p` and has a constant
velocity `u` in the cone, `‖u - v₀‖ ≤ c₀`, is a past causal curve in every set containing it. -/
theorem isPastCausalCurve_segment {c₀ : ℝ} {u v₀ : E} (hu : ‖u - v₀‖ ≤ c₀) (hp : t₀ ≤ p.1)
    (hmem : ∀ t ∈ Icc t₀ p.1, (t, p.2 + (t - p.1) • u) ∈ D) :
    IsPastCausalCurve (fun _ ↦ (c₀, v₀)) D p (Icc t₀ p.1) fun t ↦ p.2 + (t - p.1) • u :=
  ⟨isCausalCurve_add_smul ordConnected_Icc _ _ _ hmem fun _ _ ↦ hu, isGreatest_Icc hp, by simp⟩

end Curves

section Acoustical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {J : Set ℝ} {x : ℝ → E} {u : ℝ × E → ℝ}

/-- **Acoustical functions are nondecreasing along causal curves.** If `u` is an acoustical
function of the field `κ` on a set `W` of unique differentiability and `t ↦ (t, x t)`, `t ∈ J`, is
a causal curve in `W`, then `t ↦ u (t, x t)` is nondecreasing on `J`. -/
theorem IsCausalCurve.monotoneOn (hx : IsCausalCurve κ W J x) (hu : IsAcousticalFunction κ W u)
    (hW : UniqueDiffOn ℝ W) : MonotoneOn (fun t ↦ u (t, x t)) J := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ J := hx.ordConnected.out ha hb
  obtain ⟨K, hK⟩ := (hx.locallyLipschitzOn.mono hsub).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  obtain ⟨C, hC⟩ := hu.contDiffOn.exists_lipschitzOnWith_comp hW (convex_Icc a b) isCompact_Icc
    (LipschitzWith.id.lipschitzOnWith.prodMk hK) fun t ht ↦ hx.mem t (hsub ht)
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ u (t, x t)) a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (uIcc_of_le hab ▸ hC)
  rw [← sub_nonneg, ← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab
    ((ae_restrict_iff' measurableSet_Icc).2 ?_)
  filter_upwards [hx.ae_hasDerivAt hsub, Measure.ae_ne volume a, Measure.ae_ne volume b]
    with t ht hta htb htI
  obtain ⟨w, hw, hwκ⟩ := ht htI
  have hJ : J ∈ 𝓝 t := mem_of_superset
    (Icc_mem_nhds (lt_of_le_of_ne htI.1 hta.symm) (lt_of_le_of_ne htI.2 htb)) hsub
  have hdu : HasDerivWithinAt (fun s ↦ u (s, x s)) (fderivWithin ℝ u W (t, x t) (1, w)) J t :=
    (hu.contDiffOn.differentiableOn one_ne_zero _ (hx.mem t (hsub htI))).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t J).prodMk hw.hasDerivWithinAt) hx.mem
  simpa only [Pi.zero_apply, (hdu.hasDerivAt hJ).deriv] using
    hu.fderivWithin_apply_nonneg (hx.mem t (hsub htI)) hwκ

end Acoustical

/-! ### The eikonal description of a domain of dependence on a slab -/

section Slab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : ℝ × E → ℝ × E} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ t₁ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Let `x` be a past causal curve in the slab ending at `p`, on an interval `J` with left end
`a`, and `g` a Lipschitz map with `g = x` on `J`. If the constant velocity `v₀` lies in the cones
along the segment `t ↦ (t, g a + (t - a) v₀)`, `a - δ ≤ t < a`, then this segment followed by `g`
is a past causal curve on `[a - δ, p.1]`. -/
private theorem IsPastCausalCurve.extend {a δ : ℝ}
    (hx : IsPastCausalCurve κ (Ico t₀ t₁ ×ˢ univ) p J x)
    (hJ : J ⊆ Icc a p.1) (hJ' : Ioc a p.1 ⊆ J) (hap : a ≤ p.1) {K : ℝ≥0} {g : ℝ → E}
    (hg : LipschitzWith K g) (hgx : EqOn x g J) (hδ : 0 ≤ δ) (hδ₀ : t₀ ≤ a - δ) {v₀ : E}
    (hv₀ : ∀ t ∈ Ico (a - δ) a, ‖v₀ - (κ (t, g a + (t - a) • v₀)).2‖ ≤
      (κ (t, g a + (t - a) • v₀)).1) :
    IsPastCausalCurve κ (Ico t₀ t₁ ×ˢ univ) p (Icc (a - δ) p.1)
        (fun t ↦ g (max t a) + (min t a - a) • v₀) ∧
      EqOn (fun t ↦ g (max t a) + (min t a - a) • v₀) x J := by
  have heq : EqOn (fun t ↦ g (max t a) + (min t a - a) • v₀) x J := fun t ht ↦ by
    simp [max_eq_left (hJ ht).1, min_eq_right (hJ ht).1, hgx ht]
  have hp : p.1 ∈ J := hx.isGreatest.1
  refine ⟨⟨⟨ordConnected_Icc, fun t ht ↦ ⟨⟨hδ₀.trans ht.1, ht.2.trans_lt (hx.mem _ hp).1.2⟩,
    mem_univ _⟩, ?_, ?_⟩, ⟨⟨by linarith, le_rfl⟩, fun t ht ↦ ht.2⟩,
    (heq hp).trans hx.apply_fst⟩, heq⟩
  · have h1 : LipschitzWith (K * 1) fun t ↦ g (max t a) := hg.comp (LipschitzWith.id.max_const a)
    have h2 : LipschitzWith ‖v₀‖₊ fun t ↦ (min t a - a) • v₀ :=
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, sub_sub_sub_cancel_right, coe_nnNorm]
        gcongr
        simpa [Real.dist_eq] using (LipschitzWith.id.min_const a).norm_sub_le s t
    exact (h1.add h2).locallyLipschitz.locallyLipschitzOn
  filter_upwards [hx.ae_norm_sub_le, Measure.ae_ne volume a] with t ht hta htI
  rcases lt_or_gt_of_ne hta with hlt | hgt
  · -- Before the time `a` the curve is the segment.
    have hev : (fun t ↦ g (max t a) + (min t a - a) • v₀) =ᶠ[𝓝 t]
        fun t ↦ g a + (t - a) • v₀ := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      rw [max_eq_right (le_of_lt hs), min_eq_left (le_of_lt hs)]
    have hd : HasDerivAt (fun t ↦ g (max t a) + (min t a - a) • v₀) v₀ t := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      simpa using (((hasDerivAt_id t).sub_const a).smul_const v₀).const_add (g a)
    have hu : UniqueDiffWithinAt ℝ (Icc (a - δ) p.1) t :=
      uniqueDiffOn_Icc (htI.1.trans_lt (hlt.trans_le hap)) t htI
    refine ⟨hd.differentiableAt.differentiableWithinAt, ?_⟩
    rw [hd.hasDerivWithinAt.derivWithin hu, max_eq_right hlt.le, min_eq_left hlt.le]
    exact hv₀ t ⟨htI.1, hlt⟩
  · -- After the time `a` the curve is `x`.
    have htJ : t ∈ J := hJ' ⟨hgt, htI.2⟩
    have hset : (Icc (a - δ) p.1 : Set ℝ) =ᶠ[𝓝 t] J := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact ⟨fun h ↦ hJ' ⟨hs, h.2⟩, fun h ↦ ⟨by linarith [(hJ h).1], (hJ h).2⟩⟩
    obtain ⟨h1, h2⟩ := ht htJ
    refine ⟨((differentiableWithinAt_congr_set hset).2 h1).congr_of_eventuallyEq ?_ (heq htJ), ?_⟩
    · filter_upwards [(nhdsWithin_eq_iff_eventuallyEqSet.2 hset).symm ▸
        self_mem_nhdsWithin (s := J)] with s hs
      exact heq hs
    · rw [derivWithin_congr_set hset, derivWithin_congr heq (heq htJ)]
      simpa only [heq htJ] using h2

omit [FiniteDimensional ℝ E] in
/-- Let `κ = (c, v)` be a continuous cone field with `c > 0` on the slab, and `a > t₀`. The segment
through `(a, y)` with the velocity `v(a, y)` lies in the cones for a short time before `a`. -/
private theorem exists_causal_segment (hκ : ContinuousOn κ (Ico t₀ t₁ ×ˢ univ))
    (hc : ∀ q ∈ Ico t₀ t₁ ×ˢ (univ : Set E), 0 < (κ q).1) {a : ℝ} (ha₀ : t₀ < a) (ha₁ : a < t₁)
    (y : E) : ∃ δ, 0 < δ ∧ t₀ ≤ a - δ ∧ ∀ t ∈ Ico (a - δ) a,
      ‖(κ (a, y)).2 - (κ (t, y + (t - a) • (κ (a, y)).2)).2‖ ≤
        (κ (t, y + (t - a) • (κ (a, y)).2)).1 := by
  set v₀ := (κ (a, y)).2
  have hcurve : ContinuousWithinAt (fun t : ℝ ↦ κ (t, y + (t - a) • v₀)) (Ico t₀ t₁) a := by
    have h1 : ContinuousWithinAt κ (Ico t₀ t₁ ×ˢ univ) (a, y + (a - a) • v₀) :=
      hκ _ ⟨⟨ha₀.le, ha₁⟩, mem_univ _⟩
    exact ContinuousWithinAt.comp (f := fun t : ℝ ↦ (t, y + (t - a) • v₀)) h1
      (by fun_prop) fun t ht ↦ ⟨ht, mem_univ _⟩
  have hev : ∀ᶠ t in 𝓝[Ico t₀ t₁] a, ‖v₀ - (κ (t, y + (t - a) • v₀)).2‖ <
      (κ (t, y + (t - a) • v₀)).1 := by
    refine Tendsto.eventually_lt (continuousWithinAt_const.sub hcurve.snd).norm hcurve.fst ?_
    simpa [v₀] using hc (a, y) ⟨⟨ha₀.le, ha₁⟩, mem_univ _⟩
  rw [nhdsWithin_eq_nhds.2 (Ico_mem_nhds ha₀ ha₁)] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / 2) (a - t₀), lt_min (by linarith) (by linarith),
    by linarith [min_le_right (ε / 2) (a - t₀)], fun t ht ↦ (hball ?_).le⟩
  rw [Real.dist_eq, abs_of_neg (by linarith [ht.2])]
  linarith [ht.1, min_le_left (ε / 2) (a - t₀)]

/-- **Past-inextendible causal curves on a slab reach the initial time.** Let `κ = (c, v)` be a
continuous cone field with `c > 0` on the slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on
`[t₀, t₂] × E` for every `t₂ < t₁`. Then every past-inextendible past causal curve in the slab is
defined at the time `t₀`. -/
theorem IsPastInextendible.left_mem_of_slab (hκ : ContinuousOn κ (Ico t₀ t₁ ×ˢ univ))
    (hc : ∀ q ∈ Ico t₀ t₁ ×ˢ (univ : Set E), 0 < (κ q).1)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), (κ q).1 ≤ M ∧ ‖(κ q).2‖ ≤ M)
    (hx : IsPastCausalCurve κ (Ico t₀ t₁ ×ˢ univ) p J x)
    (hinext : IsPastInextendible κ (Ico t₀ t₁ ×ˢ univ) p J x) : t₀ ∈ J := by
  by_contra ht₀
  have hp : p.1 ∈ J := hx.isGreatest.1
  have hJ₀ : ∀ t ∈ J, t₀ ≤ t := fun t ht ↦ (hx.mem t ht).1.1
  have hbelow : BddBelow J := ⟨t₀, hJ₀⟩
  -- The left end `a` of the interval.
  set a := sInf J
  have ha₀ : t₀ ≤ a := le_csInf ⟨_, hp⟩ hJ₀
  have hap : a ≤ p.1 := csInf_le hbelow hp
  have hJ : J ⊆ Icc a p.1 := fun t ht ↦ ⟨csInf_le hbelow ht, hx.isGreatest.2 ht⟩
  have hJ' : Ioc a p.1 ⊆ J := fun t ht ↦ by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨_, hp⟩ ht.1
    exact hx.ordConnected.out hs hp ⟨hst.le, ht.2⟩
  have ha₁ : a < t₁ := hap.trans_lt (hx.mem _ hp).1.2
  -- The curve is uniformly Lipschitz, so it extends to a Lipschitz map `g` on `ℝ`.
  obtain ⟨M, hM⟩ := hbdd p.1 (hx.mem _ hp).1.2
  have hM' (t : ℝ) (ht : t ∈ J) : ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ 2 * M := by
    have := hM (t, x t) ⟨⟨hJ₀ t ht, (hJ ht).2⟩, mem_univ _⟩
    linarith
  have hLip : LipschitzOnWith (2 * M).toNNReal x J := by
    have key {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
        ‖x t - x s‖ ≤ (2 * M).toNNReal * |t - s| := by
      rw [abs_of_nonneg (sub_nonneg.2 hst)]
      refine (hx.norm_sub_le hM' hs ht hst).trans ?_
      gcongr
      exact Real.le_coe_toNNReal _
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [norm_sub_rev, abs_sub_comm]; exact key hs ht hst
    · exact key ht hs hst
  obtain ⟨g, hg, hgx⟩ := hLip.extend_finite_dimension
  -- An extension of the curve to `[a - δ, p.1]` contradicts inextendibility.
  suffices h : ∃ δ, 0 ≤ δ ∧ t₀ ≤ a - δ ∧ a - δ ∉ J ∧ ∀ t ∈ Ico (a - δ) a,
      ‖(κ (a, g a)).2 - (κ (t, g a + (t - a) • (κ (a, g a)).2)).2‖ ≤
        (κ (t, g a + (t - a) • (κ (a, g a)).2)).1 by
    obtain ⟨δ, hδ, hδ₀, hδJ, hv₀⟩ := h
    obtain ⟨hy, hyx⟩ := hx.extend hJ hJ' hap hg hgx hδ hδ₀ hv₀
    have := hinext hy (hJ.trans (Icc_subset_Icc_left (by linarith))) hyx
    exact hδJ (this ▸ ⟨le_rfl, by linarith⟩)
  rcases ha₀.eq_or_lt with haeq | halt
  · exact ⟨0, le_rfl, by simp [ha₀], by simpa [← haeq] using ht₀, by simp⟩
  obtain ⟨δ, hδ, hδ₀, hv₀⟩ := exists_causal_segment hκ hc halt ha₁ (g a)
  exact ⟨δ, hδ.le, hδ₀, fun h ↦ by linarith [(hJ h).1], hv₀⟩

end Slab

section Eikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t₀ t₁ : ℝ}
  {u : ℝ × E → ℝ}

/-- **The domain of dependence of a sublevel set of initial values.** Let `(c, v)` be a `C¹` field
with `c > 0` on the slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on `[t₀, t₂] × E` for every
`t₂ < t₁`, and `u` a `C²` acoustical function of this field on the slab. The future domain of
dependence of `{t₀} × {u(t₀, ·) < 0}` in the slab is `{u < 0}`. -/
theorem futureDomainOfDependence_eq_setOf_neg [FiniteDimensional ℝ E] {c : ℝ × E → ℝ}
    {v : ℝ × E → E} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ)) (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ))
    (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ)) (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 < c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M) :
    futureDomainOfDependence (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ)
      ({t₀} ×ˢ {y | u (t₀, y) < 0}) = {p ∈ Ico t₀ t₁ ×ˢ univ | u p < 0} := by
  have hD : UniqueDiffOn ℝ (Ico t₀ t₁ ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Ico t₀ t₁).prod uniqueDiffOn_univ
  ext p
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hup⟩ ↦ ⟨hp, fun J x hx hinext ↦ ?_⟩⟩
  · -- From a point with `u ≥ 0` the null curve of constant `u` ends outside the set.
    obtain ⟨x, x', hxp, hx⟩ := hu.exists_null_curve_of_mem_slab hu₂ hc hv (fun q hq ↦ (hc₀ q hq).le)
      hbdd hp
    have hxD (t : ℝ) (ht : t ∈ Icc t₀ p.1) : (t, x t) ∈ Ico t₀ t₁ ×ˢ (univ : Set E) :=
      ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, mem_univ _⟩
    obtain ⟨M, hM⟩ := hbdd p.1 hp.1.2
    have hLip : LipschitzOnWith (2 * M).toNNReal x (Icc t₀ p.1) := by
      refine (convex_Icc t₀ p.1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ (hx t ht).1) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have h1 := hM (t, x t) ⟨ht, mem_univ _⟩
      have h2 := norm_le_insert' (x' t) (v (t, x t))
      rw [(hx t ht).2.1] at h2
      exact (by linarith : ‖x' t‖ ≤ 2 * M).trans (Real.le_coe_toNNReal _)
    obtain ⟨t, ht, hts, hut⟩ := h _ x (isPastCausalCurve_Icc hp.1.1 hxD hLip.locallyLipschitzOn
      (fun t ht ↦ ⟨x' t, (hx t ht).1, (hx t ht).2.1.le⟩) hxp)
      (isPastInextendible_Icc fun q hq ↦ hq.1.1)
    obtain rfl : t = t₀ := hts
    exact (hx t ht).2.2 ▸ hut
  · -- Along a causal curve into the past `u` does not increase.
    have hmem := hinext.left_mem_of_slab (hc.continuousOn.prodMk hv.continuousOn) hc₀ hbdd hx
    refine ⟨t₀, hmem, rfl, ?_⟩
    have := hx.monotoneOn hu hD hmem hx.isGreatest.1 (hx.isGreatest.2 hmem)
    simp only [hx.apply_fst] at this
    exact this.trans_lt hup

/-- **The characteristic boundary of a sublevel set of an acoustical function.** For an acoustical
function `u` on the slab `[t₀, t₁) × E`, the characteristic boundary of `{u < 0}` within
`{t < t₁}` is the front `{u = 0}` within `{t₀ < t < t₁}`. -/
theorem characteristicBoundary_setOf_neg {κ : ℝ × E → ℝ × E}
    (hu : IsAcousticalFunction κ (Ico t₀ t₁ ×ˢ univ) u) :
    characteristicBoundary t₀ {p ∈ Ico t₀ t₁ ×ˢ univ | u p < 0} ∩ {p | p.1 < t₁} =
      {p ∈ Ioo t₀ t₁ ×ˢ univ | u p = 0} := by
  ext p
  have hopen (hp : p ∈ Ioo t₀ t₁ ×ˢ univ) : Ico t₀ t₁ ×ˢ (univ : Set E) ∈ 𝓝 p :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) (prod_mono_left Ioo_subset_Ico_self)
  have hcont (hp : p ∈ Ioo t₀ t₁ ×ˢ univ) : ContinuousAt u p :=
    hu.contDiffOn.continuousOn.continuousAt (hopen hp)
  constructor
  · rintro ⟨⟨hfr, h0⟩, h1⟩
    have hp : p ∈ Ioo t₀ t₁ ×ˢ (univ : Set E) := ⟨⟨h0, h1⟩, mem_univ _⟩
    refine ⟨hp, le_antisymm ?_ (not_lt.1 fun hneg ↦ hfr.2 ?_)⟩
    · refine not_lt.1 fun hpos ↦ ?_
      obtain ⟨q, hq, hq'⟩ := (mem_closure_iff_frequently.1 hfr.1).and_eventually
        ((hcont hp).eventually (lt_mem_nhds hpos)) |>.exists
      exact hq.2.not_gt hq'
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hopen hp, (hcont hp).eventually (gt_mem_nhds hneg)] with q h1 h2
      exact ⟨h1, h2⟩
  · rintro ⟨hp, h0⟩
    refine ⟨⟨⟨?_, fun hint ↦ (interior_subset hint).2.ne h0⟩, hp.1.1⟩, hp.1.2⟩
    by_contra hcl
    -- Otherwise `u` has a local minimum at `p`, where its spatial differential is not zero.
    have hmin : IsLocalMin u p := by
      filter_upwards [hopen hp, isClosed_closure.isOpen_compl.mem_nhds hcl] with q h1 h2
      exact h0.trans_le (not_lt.1 fun h ↦ h2 (subset_closure ⟨h1, h⟩))
    refine hu.fderivWithin_comp_inr_ne_zero p ⟨Ioo_subset_Ico_self hp.1, mem_univ _⟩ ?_
    rw [fderivWithin_of_mem_nhds (hopen hp), hmin.fderiv_eq_zero, ContinuousLinearMap.zero_comp]

end Eikonal

/-! ### Dilations and translations -/

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E}

/-- The preimage of a past causal curve under the map `q ↦ k q + b`, `k > 0`, of spacetime. -/
theorem IsPastCausalCurve.comp_smul_add {k : ℝ} (hk : 0 < k) (b : ℝ × E)
    (hx : IsPastCausalCurve κ D (k • p + b) J x) :
    IsPastCausalCurve (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' D) p
      ((fun t ↦ k * t + b.1) ⁻¹' J) (fun t ↦ k⁻¹ • (x (k * t + b.1) - b.2)) := by
  have hpt (t : ℝ) : k • ((t, k⁻¹ • (x (k * t + b.1) - b.2)) : ℝ × E) + b =
      (k * t + b.1, x (k * t + b.1)) := by
    ext <;> simp [smul_smul, hk.ne']
  have hmono : Monotone fun t ↦ k * t + b.1 := fun s t hst ↦ by simp only; gcongr
  refine ⟨⟨hx.ordConnected.preimage_mono hmono, fun t ht ↦ ?_, ?_, ?_⟩, ⟨hx.isGreatest.1,
    fun t ht ↦ ?_⟩, ?_⟩
  · rw [mem_preimage, hpt]
    exact hx.mem _ ht
  · have h1 : LocallyLipschitzOn ((fun t ↦ k * t + b.1) ⁻¹' J) (x ∘ fun t ↦ k * t + b.1) := by
      have h : LipschitzWith k.toNNReal fun t : ℝ ↦ k * t + b.1 :=
        LipschitzWith.of_dist_le_mul fun s t ↦ by
          simp [Real.dist_eq, abs_of_pos hk, hk.le]
      exact hx.locallyLipschitzOn.comp h.locallyLipschitz.locallyLipschitzOn fun t ht ↦ ht
    have h2 : LipschitzWith ‖k⁻¹‖₊ fun y : E ↦ k⁻¹ • (y - b.2) :=
      LipschitzWith.of_dist_le_mul fun y z ↦ by
        rw [dist_smul₀, dist_sub_right, coe_nnNorm]
    exact h2.locallyLipschitz.locallyLipschitzOn.comp h1 fun _ _ ↦ mem_univ _
  · have hq : QuasiMeasurePreserving (fun t : ℝ ↦ k * t + b.1) volume volume :=
      (measurePreserving_add_right volume b.1).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hk.ne')
    filter_upwards [hq.ae hx.ae_norm_sub_le, Measure.ae_ne volume p.1] with t ht htp htJ
    obtain ⟨hd, hw⟩ := ht htJ
    have hx' : HasDerivWithinAt (fun t ↦ k⁻¹ • (x (k * t + b.1) - b.2))
        (derivWithin x J (k * t + b.1)) ((fun t ↦ k * t + b.1) ⁻¹' J) t := by
      have h := (hd.hasDerivWithinAt.scomp t (h := fun t ↦ k * t + b.1)
        (((hasDerivAt_id t).const_mul k).add_const b.1).hasDerivWithinAt (mapsTo_preimage _ _))
        |>.sub_const b.2 |>.const_smul k⁻¹
      exact h.congr_deriv (by simp [smul_smul, hk.ne'])
    have hlt : t < p.1 := by
      refine lt_of_le_of_ne ?_ htp
      have := hx.isGreatest.2 htJ
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      exact le_of_mul_le_mul_left (by linarith) hk
    have hu : UniqueDiffWithinAt ℝ ((fun t ↦ k * t + b.1) ⁻¹' J) t :=
      (uniqueDiffOn_Icc hlt t ⟨le_rfl, hlt.le⟩).mono
        ((hx.ordConnected.preimage_mono hmono).out htJ hx.isGreatest.1)
    refine ⟨hx'.differentiableWithinAt, ?_⟩
    simpa only [hx'.derivWithin hu, hpt] using hw
  · have := hx.isGreatest.2 ht
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
    exact le_of_mul_le_mul_left (by linarith) hk
  · have := hx.apply_fst
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd] at this
    rw [this, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- The preimage of a domain of dependence under `q ↦ k q + b` is contained in the domain of
dependence of the preimages. -/
private theorem preimage_futureDomainOfDependence_subset {k : ℝ} (hk : 0 < k) (b : ℝ × E) :
    (fun q ↦ k • q + b) ⁻¹' futureDomainOfDependence κ D S ⊆
      futureDomainOfDependence (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' D)
        ((fun q ↦ k • q + b) ⁻¹' S) := by
  intro p hp
  refine ⟨hp.1, fun J x hx hinext ↦ ?_⟩
  -- The inverse of the map, and the image of the curve under the map.
  set b' : ℝ × E := -(k⁻¹ • b) with hb'
  have hinv (q : ℝ × E) : k • (k⁻¹ • q + b') + b = q := by simp [hb', smul_smul, hk.ne']
  have hinv' (q : ℝ × E) : k⁻¹ • (k • q + b) + b' = q := by simp [hb', smul_smul, hk.ne']
  have ht (t : ℝ) : k⁻¹ * (k * t + b.1) + b'.1 = t := by
    simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst (hinv' (t, 0))
  have ht' (t : ℝ) : k * (k⁻¹ * t + b'.1) + b.1 = t := by
    simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst (hinv (t, 0))
  have hx' := IsPastCausalCurve.comp_smul_add (p := k • p + b) (inv_pos.2 hk) b'
    (by rwa [hinv'])
  simp only [preimage_preimage, hinv, preimage_id'] at hx'
  have hval (t : ℝ) : k⁻¹⁻¹ • (x (k⁻¹ * (k * t + b.1) + b'.1) - b'.2) = k • x t + b.2 := by
    rw [ht, inv_inv]; simp [hb', smul_smul, hk.ne']
  obtain ⟨t, htJ, htS⟩ := hp.2 _ _ hx' fun J' y hy hJ' hyx ↦ by
    have h := hinext (IsPastCausalCurve.comp_smul_add hk b hy)
      (fun t htJ ↦ hJ' (by rwa [mem_preimage, ht])) fun t htJ ↦ by
        simp only [hyx (show k * t + b.1 ∈ _ by rwa [mem_preimage, ht]), hval,
          add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    ext t
    rw [mem_preimage, ← h, mem_preimage, ht']
  refine ⟨k⁻¹ * t + b'.1, htJ, ?_⟩
  have := hval (k⁻¹ * t + b'.1)
  rw [ht'] at this
  rw [mem_preimage]
  convert htS using 1
  ext1
  · simpa using ht' t
  · simpa using this.symm

/-- **Domains of dependence are covariant under dilations and translations of spacetime.** The
map `q ↦ k q + b`, `k > 0`, of `ℝ × E` preserves velocities, so the domain of dependence of the
preimages under it, for the pulled back cone field, is the preimage of the domain of dependence. -/
theorem futureDomainOfDependence_comp_smul_add {k : ℝ} (hk : 0 < k) (b : ℝ × E) :
    futureDomainOfDependence (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' D)
        ((fun q ↦ k • q + b) ⁻¹' S) =
      (fun q ↦ k • q + b) ⁻¹' futureDomainOfDependence κ D S := by
  refine Subset.antisymm (fun p hp ↦ ?_) (preimage_futureDomainOfDependence_subset hk b)
  have hinv (q : ℝ × E) : k • (k⁻¹ • q + -(k⁻¹ • b)) + b = q := by simp [smul_smul, hk.ne']
  have hinv' (q : ℝ × E) : k⁻¹ • (k • q + b) + -(k⁻¹ • b) = q := by simp [smul_smul, hk.ne']
  have h := preimage_futureDomainOfDependence_subset (inv_pos.2 hk) (-(k⁻¹ • b))
    (show k • p + b ∈ _ by rwa [mem_preimage, hinv'])
  simpa only [preimage_preimage, hinv, preimage_id', mem_preimage] using h

/-- **Domains of dependence of periodic cone fields.** If the sets `D` and `S` are invariant under
the translation by `b`, for example by an element of a period lattice, and the cone field is
invariant under it on `D`, then the domain of dependence of `S` in `D` is invariant under it. The
values of the field outside `D` do not matter. -/
theorem add_mem_futureDomainOfDependence_iff {b q : ℝ × E} (hκ : ∀ q ∈ D, κ (q + b) = κ q)
    (hD : ∀ q, q + b ∈ D ↔ q ∈ D) (hS : ∀ q, q + b ∈ S ↔ q ∈ S) :
    q + b ∈ futureDomainOfDependence κ D S ↔ q ∈ futureDomainOfDependence κ D S := by
  have h := futureDomainOfDependence_comp_smul_add (κ := κ) (D := D) (S := S) one_pos b
  simp only [one_smul] at h
  rw [show (· + b) ⁻¹' D = D from ext hD, show (· + b) ⁻¹' S = S from ext hS] at h
  -- The translated field and `κ` agree on `D`, so they have the same past causal curves in `D`.
  have hcurve (p : ℝ × E) (J : Set ℝ) (x : ℝ → E) :
      IsPastCausalCurve (fun q ↦ κ (q + b)) D p J x ↔ IsPastCausalCurve κ D p J x := by
    constructor <;> refine fun hx ↦ ⟨⟨hx.ordConnected, hx.mem, hx.locallyLipschitzOn, ?_⟩,
      hx.isGreatest, hx.apply_fst⟩ <;>
    · filter_upwards [hx.ae_norm_sub_le] with t ht htJ
      simpa only [hκ _ (hx.mem t htJ)] using ht htJ
  rw [← mem_preimage (f := (· + b)), ← h]
  simp only [mem_futureDomainOfDependence, isPastInextendible_iff, hcurve]

/-- The characteristic boundary of the preimage of a set under `q ↦ k q + b`, `k > 0`. -/
theorem characteristicBoundary_preimage_smul_add {k : ℝ} (hk : 0 < k) (b : ℝ × E) (t₀ : ℝ) :
    characteristicBoundary t₀ ((fun q ↦ k • q + b) ⁻¹' D) =
      (fun q ↦ k • q + b) ⁻¹' characteristicBoundary (k * t₀ + b.1) D := by
  ext q
  have hfr : (fun q : ℝ × E ↦ k • q + b) ⁻¹' frontier D =
      frontier ((fun q : ℝ × E ↦ k • q + b) ⁻¹' D) :=
    ((Homeomorph.smulOfNeZero k hk.ne').trans (Homeomorph.addRight b)).preimage_frontier D
  simp only [mem_characteristicBoundary, mem_preimage, ← hfr, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hk]

end Dilation

end TauCeti.CompressibleEuler
