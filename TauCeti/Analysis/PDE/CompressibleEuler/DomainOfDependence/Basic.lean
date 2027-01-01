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
public import TauCeti.Analysis.PDE.HalfSpaceDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Zorn
import Mathlib.Topology.ExtendFrom
import TauCeti.Analysis.Calculus.MeanValue.CompLipschitz
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Data.Set.Graph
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

* `IsCausalCurve.restrict` restricts a curve to a subinterval. Cutting a past-inextendible
  curve at the initial time preserves past-inextendibility in the truncated domain
  (`IsPastInextendible.inter_Ici`). Thus extending the field to earlier times and enlarging
  the data preserves dependence (`futureDomainOfDependence_subset_of_inter_Ici_prod`).
* `TauCeti.CompressibleEuler.IsCausalCurve.monotoneOn`: an acoustical function is nondecreasing
  along every causal curve;
* `TauCeti.CompressibleEuler.isPastCausalCurve_segment` and
  `TauCeti.CompressibleEuler.isPastInextendible_Icc`: segments with a velocity in the cone of a
  constant field are causal, and curves reaching the initial time are past-inextendible;
* `TauCeti.CompressibleEuler.IsPastCausalCurve.exists_isPastInextendible`: every past causal curve
  has a past-inextendible extension, so that no point depends on the empty set;
* `TauCeti.CompressibleEuler.IsPastInextendible.left_mem_of_isComplete`: let `(c, v)` be a
  continuous cone field with `c > 0` on a half-space domain `D ⊆ [t₀, ∞) × E`. Then a
  past-inextendible causal curve in `D` which stays in a complete subset of `D`, for example a
  compact one, on which `‖v‖ + c` is bounded reaches the time `t₀`;
* `TauCeti.CompressibleEuler.IsPastInextendible.left_mem_of_slab`: let `E` be a Banach space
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

/-- Causal curves in `D` only depend on the values of the cone field on `D`. -/
theorem isCausalCurve_congr {κ' : ℝ × E → ℝ × E} (h : EqOn κ κ' D) :
    IsCausalCurve κ D J x ↔ IsCausalCurve κ' D J x := by
  have key {κ κ' : ℝ × E → ℝ × E} (h : EqOn κ κ' D) (hx : IsCausalCurve κ D J x) :
      IsCausalCurve κ' D J x := by
    refine ⟨hx.ordConnected, hx.mem, hx.locallyLipschitzOn, ?_⟩
    filter_upwards [hx.ae_norm_sub_le] with t ht htJ
    rw [← h (hx.mem t htJ)]
    exact ht htJ
  exact ⟨key h, key h.symm⟩

/-- Past causal curves in `D` only depend on the values of the cone field on `D`. -/
theorem isPastCausalCurve_congr {κ' : ℝ × E → ℝ × E} (h : EqOn κ κ' D) :
    IsPastCausalCurve κ D p J x ↔ IsPastCausalCurve κ' D p J x :=
  ⟨fun hx ↦ ⟨(isCausalCurve_congr h).1 hx.toIsCausalCurve, hx.isGreatest, hx.apply_fst⟩,
    fun hx ↦ ⟨(isCausalCurve_congr h).2 hx.toIsCausalCurve, hx.isGreatest, hx.apply_fst⟩⟩

/-- The domain of dependence in `D` only depends on the values of the cone field on `D`. -/
theorem futureDomainOfDependence_congr {κ' : ℝ × E → ℝ × E} (h : EqOn κ κ' D) :
    futureDomainOfDependence κ D S = futureDomainOfDependence κ' D S := by
  ext p
  simp only [mem_futureDomainOfDependence, isPastInextendible_iff, isPastCausalCurve_congr h]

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

variable {κ' : ℝ × E → ℝ × E} {Ω S S' : Set (ℝ × E)} {K : Set ℝ}

/-- Restrict a causal curve to any subinterval, allowing a change of domain and field
provided the retained graph stays in the new domain with unchanged cones. -/
theorem IsCausalCurve.restrict (hx : IsCausalCurve κ D J x)
    (hK : K.OrdConnected) (hsub : K ⊆ J)
    (hmem : ∀ t ∈ K, (t, x t) ∈ Ω) (heq : ∀ t ∈ K, κ (t, x t) = κ' (t, x t)) :
    IsCausalCurve κ' Ω K x := by
  refine ⟨hK, hmem, hx.locallyLipschitzOn.mono hsub, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  -- Away from one null point, the interval contains two distinct points.
  filter_upwards [hx.ae_norm_sub_le, Measure.ae_ne volume a] with t ht hne htK
  obtain ⟨hd, hv⟩ := ht (hsub htK)
  have hu := hK.isPreconnected.uniqueDiffOn htK ha hne t htK
  exact ⟨hd.mono hsub, by rwa [derivWithin_subset hsub hu hd, ← heq t htK]⟩

/-- A causal curve survives extension of the cone field to a larger domain. -/
theorem IsCausalCurve.mono (hx : IsCausalCurve κ D J x) (hD : D ⊆ Ω)
    (heq : EqOn κ κ' D) : IsCausalCurve κ' Ω J x :=
  hx.restrict hx.ordConnected Subset.rfl
    (fun t ht ↦ hD (hx.mem t ht)) (fun t ht ↦ heq (hx.mem t ht))

/-- Restrict a past curve to a subinterval containing its endpoint. The domain and field
may change provided the retained graph stays in the new domain with unchanged cones. -/
theorem IsPastCausalCurve.restrict (hx : IsPastCausalCurve κ D p J x)
    (hK : K.OrdConnected) (hsub : K ⊆ J) (hp : p.1 ∈ K)
    (hmem : ∀ t ∈ K, (t, x t) ∈ Ω) (heq : ∀ t ∈ K, κ (t, x t) = κ' (t, x t)) :
    IsPastCausalCurve κ' Ω p K x := by
  exact ⟨hx.toIsCausalCurve.restrict hK hsub hmem heq,
    ⟨hp, fun _ ht ↦ hx.isGreatest.2 (hsub ht)⟩, hx.apply_fst⟩

/-- A past curve survives extension of the cone field to a larger domain. -/
theorem IsPastCausalCurve.mono (hx : IsPastCausalCurve κ D p J x) (hD : D ⊆ Ω)
    (heq : EqOn κ κ' D) : IsPastCausalCurve κ' Ω p J x :=
  ⟨hx.toIsCausalCurve.mono hD heq, hx.isGreatest, hx.apply_fst⟩

/-- Restrict a past curve ending at or above the initial slice to that half-space. -/
theorem IsPastCausalCurve.inter_Ici (hx : IsPastCausalCurve κ' Ω p J x)
    (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D) (heq : EqOn κ' κ D) (hp : t₀ ≤ p.1) :
    IsPastCausalCurve κ D p (J ∩ Ici t₀) x := by
  subst D
  have hm : ∀ t ∈ J ∩ Ici t₀, (t, x t) ∈ Ω ∩ (Ici t₀ ×ˢ univ) :=
    fun t h ↦ ⟨hx.mem t h.1, h.2, mem_univ _⟩
  exact hx.restrict (hx.ordConnected.inter ordConnected_Ici) inter_subset_left
    ⟨hx.isGreatest.1, hp⟩ hm (fun t h ↦ heq (hm t h))

/-- A past curve reaching the lower time bound of its domain cannot be extended further. -/
theorem IsPastCausalCurve.isPastInextendible_of_mem (hx : IsPastCausalCurve κ D p J x)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (ht : t₀ ∈ J) : IsPastInextendible κ D p J x := by
  rw [isPastInextendible_iff]
  intro K y hy hK _
  exact Subset.antisymm (fun t h ↦ hx.ordConnected.out ht hx.isGreatest.1
    ⟨(hD (hy.mem t h)).1, hy.isGreatest.2 h⟩) hK

/-- Past-inextendibility is preserved when the domain and curve are cut at the initial time. -/
theorem IsPastInextendible.inter_Ici (hi : IsPastInextendible κ' Ω p J x)
    (hx : IsPastCausalCurve κ' Ω p J x) (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D)
    (heq : EqOn κ' κ D) (hp : t₀ ≤ p.1) : IsPastInextendible κ D p (J ∩ Ici t₀) x := by
  subst D
  by_cases ht : t₀ ∈ J
  · exact (hx.inter_Ici rfl heq hp).isPastInextendible_of_mem inter_subset_right ⟨ht, le_rfl⟩
  -- If the curve never reached the slice, the cut did not remove any part of it.
  have hs : J ⊆ Ici t₀ := fun t h ↦ le_of_not_ge fun hle ↦
    ht (hx.ordConnected.out h hx.isGreatest.1 ⟨hle, hp⟩)
  rw [inter_eq_self_of_subset_left hs, isPastInextendible_iff]
  exact fun K y hy ↦ isPastInextendible_iff.mp hi K y (hy.mono inter_subset_left heq.symm)

/-- Data determining an event still determine it after extending the field to earlier times
and enlarging the data set. No regularity or boundedness below the slice is required. -/
theorem futureDomainOfDependence_subset_of_inter_Ici_prod
    (hD : Ω ∩ (Ici t₀ ×ˢ univ) = D) (heq : EqOn κ' κ D) (hS : S ⊆ S') :
    futureDomainOfDependence κ D S ⊆ futureDomainOfDependence κ' Ω S' := by
  intro p h
  rw [mem_futureDomainOfDependence] at h ⊢
  obtain ⟨hp, h⟩ := h
  have hm : p ∈ Ω ∩ (Ici t₀ ×ˢ univ) := hD.symm ▸ hp
  refine ⟨hm.1, fun J x hx hi ↦ ?_⟩
  obtain ⟨t, ht, hs⟩ := h _ x (hx.inter_Ici hD heq hm.2.1) (hi.inter_Ici hx hD heq hm.2.1)
  exact ⟨t, ht.1, hS hs⟩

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

/-- **Causal curves stay close to a uniform motion.** If `‖v - v₀‖ + c ≤ M` along a causal curve,
then its displacement over a time interval differs from that of the uniform motion of velocity `v₀`
by at most `M` times the duration. -/
theorem IsCausalCurve.norm_sub_sub_smul_le (hx : IsCausalCurve κ D J x) {M : ℝ} {v₀ : E}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2 - v₀‖ + (κ (t, x t)).1 ≤ M) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a ≤ b) : ‖x b - x a - (b - a) • v₀‖ ≤ M * (b - a) := by
  have hsub : Icc a b ⊆ J := hx.ordConnected.out ha hb
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (x b - x a - (b - a) • v₀)
  have hle := hx.apply_sub_le_integral_of_forall_le g ha hb hab (φ := fun _ ↦ M + g v₀)
    intervalIntegrable_const fun t ht w hw ↦ by
      rw [← sub_le_iff_le_add, ← map_sub]
      calc g (w - v₀) ≤ ‖g‖ * ‖w - v₀‖ := (le_abs_self _).trans (g.le_opNorm _)
        _ ≤ 1 * ‖w - v₀‖ := by gcongr
        _ ≤ ‖w - (κ (t, x t)).2‖ + ‖(κ (t, x t)).2 - v₀‖ := by
          rw [one_mul]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M := by linarith [hM t (hsub ht)]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_add] at hle
  have hgx' : g (x b) - g (x a) - (b - a) * g v₀ = ‖x b - x a - (b - a) • v₀‖ := by
    simpa using hgx
  linarith

/-- **Past causal curves stay in a cone about an axis.** If `‖v - v₀‖ + c ≤ M` along a past causal
curve ending at `p`, then its distance at the time `t` from the axis `x₀ + (t - t₀) v₀` is at most
the distance of `p` from this axis plus `M (p.1 - t)`. For a field of constant speed `c₀` and
constant velocity `v₀` one can take `M = c₀`. -/
theorem IsPastCausalCurve.norm_sub_sub_smul_le_add {p : ℝ × E} (hx : IsPastCausalCurve κ D p J x)
    {M : ℝ} {v₀ : E} (hM : ∀ t ∈ J, ‖(κ (t, x t)).2 - v₀‖ + (κ (t, x t)).1 ≤ M) {t : ℝ}
    (ht : t ∈ J) (x₀ : E) (t₀ : ℝ) :
    ‖x t - x₀ - (t - t₀) • v₀‖ ≤ ‖p.2 - x₀ - (p.1 - t₀) • v₀‖ + M * (p.1 - t) := by
  have h := hx.norm_sub_sub_smul_le hM ht hx.isGreatest.1 (hx.isGreatest.2 ht)
  rw [hx.apply_fst] at h
  calc ‖x t - x₀ - (t - t₀) • v₀‖
      = ‖(p.2 - x₀ - (p.1 - t₀) • v₀) - (p.2 - x t - (p.1 - t) • v₀)‖ := by
        congr 1
        module
    _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)

/-- **Causal curves are Lipschitz.** If `‖v‖ + c ≤ M` along a causal curve, then the curve is
`M`-Lipschitz. -/
theorem IsCausalCurve.norm_sub_le (hx : IsCausalCurve κ D J x) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a ≤ b) : ‖x b - x a‖ ≤ M * (b - a) := by
  simpa using hx.norm_sub_sub_smul_le (v₀ := 0) (by simpa using hM) ha hb hab

/-- If `‖v‖ + c ≤ M` along a causal curve, then the curve is Lipschitz with constant `M` on its
interval. -/
theorem IsCausalCurve.lipschitzOnWith (hx : IsCausalCurve κ D J x) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) : LipschitzOnWith M.toNNReal x J := by
  have key {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
      ‖x t - x s‖ ≤ M.toNNReal * |t - s| := by
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    refine (hx.norm_sub_le hM hs ht hst).trans ?_
    gcongr
    exact Real.le_coe_toNNReal _
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total s t with hst | hst
  · rw [norm_sub_rev, abs_sub_comm]; exact key hs ht hst
  · exact key ht hs hst

/-- **Being a causal curve is a local property.** A curve over an interval is causal if near each
time it agrees with a causal curve over a neighbourhood of this time in the interval. -/
theorem isCausalCurve_of_forall_exists_mem_nhdsWithin (hJ : J.OrdConnected)
    (h : ∀ t ∈ J, ∃ J' ⊆ J, J' ∈ 𝓝[J] t ∧ ∃ x', IsCausalCurve κ D J' x' ∧ EqOn x x' J') :
    IsCausalCurve κ D J x := by
  choose! I hIJ hI y hy hxy using h
  have htI (t : ℝ) (ht : t ∈ J) : t ∈ I t := mem_of_mem_nhdsWithin ht (hI t ht)
  refine ⟨hJ, fun t ht ↦ hxy t ht (htI t ht) ▸ (hy t ht).mem t (htI t ht), fun t ht ↦ ?_, ?_⟩
  · obtain ⟨K, s, hs, hK⟩ := (hy t ht).locallyLipschitzOn (htI t ht)
    refine ⟨K, s ∩ I t, inter_mem (nhdsWithin_le_of_mem (hI t ht) hs) (hI t ht), ?_⟩
    exact (hK.mono inter_subset_left).congr fun r hr ↦ hxy t ht hr.2
  · -- Each time has a neighbourhood in which almost every time is good.
    refine measure_null_of_locally_null _ fun t ht ↦ ?_
    obtain ⟨htJ, -⟩ := Classical.not_imp.1 ht
    obtain ⟨o, ho, hto, hoI⟩ := mem_nhdsWithin.1 (hI t htJ)
    refine ⟨_, inter_mem_nhdsWithin _ (ho.mem_nhds hto),
      measure_mono_null ?_ (hy t htJ).ae_norm_sub_le⟩
    rintro r ⟨hr, hro⟩ hr'
    refine hr fun hrJ ↦ ?_
    have hrI : r ∈ I t := hoI ⟨hro, hrJ⟩
    have hset : I t =ᶠ[𝓝 r] J := by
      filter_upwards [ho.mem_nhds hro] with q hq
      exact ⟨fun h ↦ hIJ t htJ h, fun h ↦ hoI ⟨hq, h⟩⟩
    obtain ⟨hd, hw⟩ := hr' hrI
    refine ⟨((differentiableWithinAt_congr_set hset).1
      (hd.congr (hxy t htJ) (hxy t htJ hrI))), ?_⟩
    rwa [← derivWithin_congr_set hset, derivWithin_congr (hxy t htJ) (hxy t htJ hrI),
      hxy t htJ hrI]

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

section Inextendible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E}

/-- A uniform motion ending at `p` is a past causal curve in `D` if it stays in `D` and its velocity
`w` lies in the cones along it before the time of `p`. -/
theorem isPastCausalCurve_const_add_smul (hJ : J.OrdConnected) (hp : IsGreatest J p.1) (w : E)
    (hD : ∀ t ∈ J, (t, p.2 + (t - p.1) • w) ∈ D)
    (hw : ∀ t ∈ J, t < p.1 → ‖w - (κ (t, p.2 + (t - p.1) • w)).2‖ ≤
      (κ (t, p.2 + (t - p.1) • w)).1) :
    IsPastCausalCurve κ D p J fun t ↦ p.2 + (t - p.1) • w := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ p.2 + (t - p.1) • w) w t := by
    simpa using (((hasDerivAt_id t).sub_const p.1).smul_const w).const_add p.2
  have hC : ContDiff ℝ 1 fun t : ℝ ↦ p.2 + (t - p.1) • w := by fun_prop
  refine ⟨⟨hJ, hD, hC.locallyLipschitz.locallyLipschitzOn, ?_⟩, hp, by simp⟩
  filter_upwards [Measure.ae_ne volume p.1] with t htp htJ
  have hlt : t < p.1 := lt_of_le_of_ne (hp.2 htJ) htp
  have hu : UniqueDiffWithinAt ℝ J t :=
    (uniqueDiffOn_Icc hlt t ⟨le_rfl, hlt.le⟩).mono (hJ.out htJ hp.1)
  refine ⟨(hd t).differentiableAt.differentiableWithinAt, ?_⟩
  rw [(hd t).hasDerivWithinAt.derivWithin hu]
  exact hw t htJ hlt

/-- The one-point curve at a point of `D` is a past causal curve in `D`, for every cone field. -/
theorem isPastCausalCurve_singleton (κ : ℝ × E → ℝ × E) (hp : p ∈ D) :
    IsPastCausalCurve κ D p {p.1} fun _ ↦ p.2 := by
  simpa using isPastCausalCurve_const_add_smul (κ := κ) (p := p) ordConnected_singleton
    isGreatest_singleton 0 (by simpa using hp) (by simp)

/-- The curves of a chain of past causal curves ending at `p`, ordered by inclusion of their graphs,
glue to a past causal curve extending all of them. -/
private theorem exists_isPastCausalCurve_of_isChain {c : Set (Set (ℝ × E))}
    (hc : ∀ G ∈ c, ∃ J x, IsPastCausalCurve κ D p J x ∧ J.graphOn x = G)
    (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∃ J x, IsPastCausalCurve κ D p J x ∧ ∀ G ∈ c, G ⊆ J.graphOn x := by
  obtain ⟨G₀, hG₀⟩ := hne
  choose! I y hy hG using hc
  have heq {G G' : Set (ℝ × E)} (h : G ∈ c) (h' : G' ∈ c) : EqOn (y G) (y G') (I G ∩ I G') := by
    rintro t ⟨ht, ht'⟩
    rcases hchain.total h h' with hsub | hsub <;> rw [← hG G h, ← hG G' h'] at hsub
    · exact ((graphOn_subset_graphOn_iff.1 hsub).2 ht).symm
    · exact (graphOn_subset_graphOn_iff.1 hsub).2 ht'
  choose! F hF hFI using fun (t : ℝ) (ht : t ∈ ⋃ G ∈ c, I G) ↦ mem_iUnion₂.1 ht |>.imp
    fun G h ↦ (⟨h.1, h.2⟩ : G ∈ c ∧ t ∈ I G)
  have hz {G : Set (ℝ × E)} (h : G ∈ c) : EqOn (fun t ↦ y (F t) t) (y G) (I G) := fun t ht ↦
    heq (hF t (mem_biUnion h ht)) h ⟨hFI t (mem_biUnion h ht), ht⟩
  have hp {G : Set (ℝ × E)} (h : G ∈ c) : IsGreatest (I G) p.1 := (hy G h).isGreatest
  have hgreat : IsGreatest (⋃ G ∈ c, I G) p.1 :=
    ⟨mem_biUnion hG₀ (hp hG₀).1, fun t ht ↦ (hp (hF t ht)).2 (hFI t ht)⟩
  have hIcc {s t : ℝ} {G : Set (ℝ × E)} (h : G ∈ c) (hs : s ∈ I G) (hst : s ≤ t)
      (ht : t ∈ ⋃ G ∈ c, I G) : t ∈ I G :=
    (hy G h).ordConnected.out hs (hp h).1 ⟨hst, hgreat.2 ht⟩
  refine ⟨⋃ G ∈ c, I G, fun t ↦ y (F t) t, ⟨?_, hgreat, ?_⟩, fun G h ↦ ?_⟩
  · refine isCausalCurve_of_forall_exists_mem_nhdsWithin ⟨fun s hs t ht r hr ↦ ?_⟩ fun t ht ↦ ?_
    · exact mem_biUnion (hF s hs) ((hy _ (hF s hs)).ordConnected.out (hFI s hs) (hp (hF s hs)).1
        ⟨hr.1, hr.2.trans (hgreat.2 ht)⟩)
    · by_cases h : ∃ s ∈ ⋃ G ∈ c, I G, s < t
      · obtain ⟨s, hs, hst⟩ := h
        refine ⟨I (F s), subset_biUnion_of_mem (hF s hs), ?_, _, (hy _ (hF s hs)).toIsCausalCurve,
          hz (hF s hs)⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)]
          with r hr hsr
        exact hIcc (hF s hs) (hFI s hs) (le_of_lt hsr) hr
      · push Not at h
        refine ⟨I (F t), subset_biUnion_of_mem (hF t ht), ?_, _, (hy _ (hF t ht)).toIsCausalCurve,
          hz (hF t ht)⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hIcc (hF t ht) (hFI t ht) (h r hr) hr
  · exact (hz hG₀ (hp hG₀).1).trans (hy G₀ hG₀).apply_fst
  · rw [← hG G h]
    exact graphOn_subset_graphOn_iff.2 ⟨subset_biUnion_of_mem h, hz h⟩

/-- **Existence of past-inextendible extensions.** Every past causal curve in `D` ending at `p` is
the restriction of a past-inextendible one. -/
theorem IsPastCausalCurve.exists_isPastInextendible (hx : IsPastCausalCurve κ D p J x) :
    ∃ (J' : Set ℝ) (y : ℝ → E), J ⊆ J' ∧ EqOn y x J ∧ IsPastCausalCurve κ D p J' y ∧
      IsPastInextendible κ D p J' y := by
  obtain ⟨m, hxm, ⟨J', y, hy, rfl⟩, hmax⟩ := zorn_subset_nonempty
    {G | ∃ J x, IsPastCausalCurve κ D p J x ∧ J.graphOn x = G} (fun c hc hchain hne ↦ by
      obtain ⟨J, x, hx, hub⟩ := exists_isPastCausalCurve_of_isChain hc hchain hne
      exact ⟨_, ⟨J, x, hx, rfl⟩, hub⟩) _ ⟨J, x, hx, rfl⟩
  obtain ⟨hJ, hyx⟩ := graphOn_subset_graphOn_iff.1 hxm
  exact ⟨J', y, hJ, hyx, hy, fun J'' z hz hsub hzy ↦ (graphOn_subset_graphOn_iff.1
    (hmax ⟨J'', z, hz, rfl⟩ (graphOn_subset_graphOn_iff.2 ⟨hsub, hzy⟩))).1.antisymm hsub⟩

/-- No point depends on the empty set: a past-inextendible causal curve ends at each point. -/
@[simp]
theorem futureDomainOfDependence_empty_right (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) :
    futureDomainOfDependence κ D ∅ = ∅ := by
  refine eq_empty_of_forall_notMem fun p ⟨hp, h⟩ ↦ ?_
  obtain ⟨J, x, -, -, hx, hinext⟩ := (isPastCausalCurve_singleton κ hp).exists_isPastInextendible
  obtain ⟨t, -, ht⟩ := h J x hx hinext
  exact ht

/-- A point which depends on a subset of the slice at the time `t₀` is not before this time. -/
theorem le_fst_of_mem_futureDomainOfDependence {t₀ : ℝ} (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) : t₀ ≤ p.1 := by
  obtain ⟨J, x, -, -, hx, hinext⟩ :=
    (isPastCausalCurve_singleton κ (futureDomainOfDependence_subset hp)).exists_isPastInextendible
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J x hx hinext
  exact (hS htS).1.symm.trans_le (hx.isGreatest.2 ht)

/-- **Curves leaving `D` are past-inextendible.** A past causal curve in `D` over a half-open
interval `(a, p.1]`, whose limit point at the time `a` is not in `D`, is past-inextendible. -/
theorem IsPastCausalCurve.isPastInextendible_of_notMem {a : ℝ}
    (hx : IsPastCausalCurve κ D p (Ioc a p.1) x) (hxa : ContinuousWithinAt x (Ioi a) a)
    (ha : (a, x a) ∉ D) : IsPastInextendible κ D p (Ioc a p.1) x := by
  have hap : a < p.1 := hx.isGreatest.1.1
  intro J y hy hJ hyx
  refine Subset.antisymm (fun t ht ↦ ⟨?_, hy.isGreatest.2 ht⟩) hJ
  by_contra! hta
  have haJ : a ∈ J := hy.ordConnected.out ht hy.isGreatest.1 ⟨hta, hap.le⟩
  have hya : Tendsto y (𝓝[>] a) (𝓝 (y a)) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hap]
    exact ((hy.locallyLipschitzOn.continuousOn a haJ).mono hJ).tendsto
  have hxa' : Tendsto y (𝓝[>] a) (𝓝 (x a)) := by
    refine hxa.tendsto.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hap] with r hr using (hyx hr).symm
  exact ha (tendsto_nhds_unique hya hxa' ▸ hy.mem a haJ)

end Inextendible

section Acoustical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {J : Set ℝ} {x : ℝ → E} {u : ℝ × E → ℝ}

/-- **Functions nondecreasing along causal curves.** Let `u` be a `C¹` function on a set `W` of
unique differentiability and `t ↦ (t, x t)`, `t ∈ J`, a causal curve in `W`. If `du (1, w) ≥ 0` at
the points of the curve for all velocities `w` in the cone, then `t ↦ u (t, x t)` is nondecreasing
on `J`. -/
theorem IsCausalCurve.monotoneOn_of_fderivWithin_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {J : Set ℝ} {x : ℝ → E}
    {u : ℝ × E → ℝ} (hx : IsCausalCurve κ W J x) (hu : ContDiffOn ℝ 1 u W) (hW : UniqueDiffOn ℝ W)
    (h : ∀ t ∈ J, ∀ w, ‖w - (κ (t, x t)).2‖ ≤ (κ (t, x t)).1 →
      0 ≤ fderivWithin ℝ u W (t, x t) (1, w)) : MonotoneOn (fun t ↦ u (t, x t)) J := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ J := hx.ordConnected.out ha hb
  obtain ⟨K, hK⟩ := (hx.locallyLipschitzOn.mono hsub).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  obtain ⟨C, hC⟩ := hu.exists_lipschitzOnWith_comp hW (convex_Icc a b) isCompact_Icc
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
    (hu.differentiableOn one_ne_zero _ (hx.mem t (hsub htI))).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t J).prodMk hw.hasDerivWithinAt) hx.mem
  simpa only [Pi.zero_apply, (hdu.hasDerivAt hJ).deriv] using h t (hsub htI) w hwκ

/-- **Acoustical functions are nondecreasing along causal curves.** If `u` is an acoustical
function of the field `κ` on a set `W` of unique differentiability and `t ↦ (t, x t)`, `t ∈ J`, is
a causal curve in `W`, then `t ↦ u (t, x t)` is nondecreasing on `J`. -/
theorem IsCausalCurve.monotoneOn (hx : IsCausalCurve κ W J x) (hu : IsAcousticalFunction κ W u)
    (hW : UniqueDiffOn ℝ W) : MonotoneOn (fun t ↦ u (t, x t)) J :=
  hx.monotoneOn_of_fderivWithin_nonneg hu.contDiffOn hW fun t ht _ hw ↦
    hu.fderivWithin_apply_nonneg (hx.mem t ht) hw

end Acoustical

/-! ### Past-inextendible curves reach the initial time -/

section InitialTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p : ℝ × E} {J : Set ℝ} {x : ℝ → E} {t₀ t₁ : ℝ}

/-- Let `x` be a past causal curve in `D` ending at `p`, on an interval `J` with left end `a`, and
`g` a Lipschitz map with `g = x` on `J`. If the segment `t ↦ (t, g a + (t - a) v₀)`,
`a - δ ≤ t ≤ a`, lies in `D` and its velocity `v₀` lies in the cones along it before the time `a`,
then this segment followed by `g` is a past causal curve on `[a - δ, p.1]`. -/
private theorem IsPastCausalCurve.extend {a δ : ℝ} (hx : IsPastCausalCurve κ D p J x)
    (hJ : J ⊆ Icc a p.1) (hJ' : Ioc a p.1 ⊆ J) (hap : a ≤ p.1) {K : ℝ≥0} {g : ℝ → E}
    (hg : LipschitzWith K g) (hgx : EqOn x g J) (hδ : 0 ≤ δ) {v₀ : E}
    (hD : ∀ t ∈ Icc (a - δ) a, (t, g a + (t - a) • v₀) ∈ D)
    (hv₀ : ∀ t ∈ Ico (a - δ) a, ‖v₀ - (κ (t, g a + (t - a) • v₀)).2‖ ≤
      (κ (t, g a + (t - a) • v₀)).1) :
    IsPastCausalCurve κ D p (Icc (a - δ) p.1)
        (fun t ↦ g (max t a) + (min t a - a) • v₀) ∧
      EqOn (fun t ↦ g (max t a) + (min t a - a) • v₀) x J := by
  have heq : EqOn (fun t ↦ g (max t a) + (min t a - a) • v₀) x J := fun t ht ↦ by
    simp [max_eq_left (hJ ht).1, min_eq_right (hJ ht).1, hgx ht]
  have hp : p.1 ∈ J := hx.isGreatest.1
  refine ⟨⟨⟨ordConnected_Icc, fun t ht ↦ ?_, ?_, ?_⟩, ⟨⟨by linarith, le_rfl⟩, fun t ht ↦ ht.2⟩,
    (heq hp).trans hx.apply_fst⟩, heq⟩
  · rcases le_or_gt t a with hta | hat
    · rw [max_eq_right hta, min_eq_left hta]
      exact hD t ⟨ht.1, hta⟩
    · have htJ : t ∈ J := hJ' ⟨hat, ht.2⟩
      simpa only [heq htJ] using hx.mem t htJ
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

/-- Let `κ = (c, v)` be a continuous cone field with `c > 0` on a half-space domain `D`, and
`(a, y) ∈ D` with `a > t₀`. The segment through `(a, y)` with the velocity `v(a, y)` lies in `D` and
in the cones for a short time before `a`. -/
private theorem exists_causal_segment (hD : IsHalfSpaceDomain t₀ D) (hκ : ContinuousOn κ D)
    (hc : ∀ q ∈ D, 0 < (κ q).1) {a : ℝ} {y : E} (hy : (a, y) ∈ D) (ha : t₀ < a) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc (a - δ) a, (t, y + (t - a) • (κ (a, y)).2) ∈ D ∧
      ‖(κ (a, y)).2 - (κ (t, y + (t - a) • (κ (a, y)).2)).2‖ ≤
        (κ (t, y + (t - a) • (κ (a, y)).2)).1 := by
  set v₀ := (κ (a, y)).2
  have hseg : Tendsto (fun t : ℝ ↦ (t, y + (t - a) • v₀)) (𝓝 a) (𝓝 (a, y)) := by
    have h : Continuous fun t : ℝ ↦ (t, y + (t - a) • v₀) := by fun_prop
    simpa using h.tendsto a
  have hmem : D ∈ 𝓝 (a, y) := hD.mem_nhds hy ha
  have hcone : ∀ᶠ q in 𝓝 (a, y), ‖v₀ - (κ q).2‖ < (κ q).1 := by
    have hcont := hκ.continuousAt hmem
    refine Tendsto.eventually_lt (tendsto_const_nhds.sub hcont.snd).norm hcont.fst ?_
    simpa [v₀] using hc _ hy
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hseg.eventually (hcone.and hmem))
  refine ⟨ε / 2, by positivity, fun t ht ↦ ?_⟩
  have := hball (y := t) (by rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1])
  exact ⟨this.2, this.1.le⟩

/-- **Limits of causal curves.** Let `x` be a causal curve whose graph stays in a complete set `C`,
with `‖v‖ + c ≤ M` along the curve. At each time in the closure of its interval the curve has a
limit, and the limit point lies in `C`. -/
theorem IsCausalCurve.exists_tendsto (hx : IsCausalCurve κ D J x) {C : Set (ℝ × E)}
    (hC : IsComplete C) (hxC : ∀ t ∈ J, (t, x t) ∈ C) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) {a : ℝ} (ha : a ∈ closure J) :
    ∃ y, Tendsto x (𝓝[J] a) (𝓝 y) ∧ (a, y) ∈ C := by
  have := mem_closure_iff_nhdsWithin_neBot.1 ha
  have huc : UniformContinuousOn (fun t ↦ (t, x t)) J :=
    (LipschitzWith.id.lipschitzOnWith.prodMk (hx.lipschitzOnWith hM)).uniformContinuousOn
  have hcauchy : Cauchy (map (fun t ↦ (t, x t)) (𝓝[J] a)) :=
    (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le huc inf_le_right
  obtain ⟨⟨a', y⟩, hy, hlim⟩ := hC _ hcauchy <| le_principal_iff.2 <|
    eventually_map.2 (eventually_mem_nhdsWithin.mono hxC)
  have hlim' : Tendsto (fun t ↦ (t, x t)) (𝓝[J] a) (𝓝 (a', y)) := hlim
  obtain rfl : a = a' :=
    tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) hlim'.fst_nhds
  exact ⟨y, hlim'.snd_nhds, hy⟩

/-- A causal curve on an interval `J` with left end `a` and right end `b`, whose graph stays in a
complete set `C` with `‖v‖ + c ≤ M` along it, extends to a Lipschitz map on `ℝ` whose value at `a`
gives a point of `C`. -/
private theorem IsCausalCurve.exists_lipschitzWith (hx : IsCausalCurve κ D J x) {C : Set (ℝ × E)}
    (hC : IsComplete C) (hxC : ∀ t ∈ J, (t, x t) ∈ C) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) {a b : ℝ} (hab : a ≤ b)
    (hJ : J ⊆ Icc a b) (ha : a ∈ closure J) (hJ' : Ioc a b ⊆ J) :
    ∃ g : ℝ → E, LipschitzWith M.toNNReal g ∧ EqOn x g J ∧ (a, g a) ∈ C := by
  have hlim (t : ℝ) (ht : t ∈ closure J) := hx.exists_tendsto hC hxC hM ht
  have heq : ∀ t ∈ J, extendFrom J x t = x t :=
    extendFrom_extends hx.locallyLipschitzOn.continuousOn
  have hLip : LipschitzOnWith M.toNNReal (extendFrom J x) (closure J) :=
    LipschitzOnWith.closure (continuousOn_extendFrom Subset.rfl fun t ht ↦ (hlim t ht).imp
      fun _ h ↦ h.1) ((hx.lipschitzOnWith hM).congr heq)
  have hcl : Icc a b ⊆ closure J := fun t ht ↦ ht.1.eq_or_lt.elim (fun h ↦ h ▸ ha)
    fun h ↦ subset_closure (hJ' ⟨h, ht.2⟩)
  refine ⟨fun t ↦ extendFrom J x (projIcc a b hab t), ?_, fun t ht ↦ ?_, ?_⟩
  · have h : LipschitzWith 1 fun t ↦ (projIcc a b hab t : ℝ) :=
      LipschitzWith.subtypeVal _ |>.comp (LipschitzWith.projIcc hab) |>.weaken (by simp)
    simpa [Function.comp_def] using
      hLip.comp h.lipschitzOnWith (s := univ) fun t _ ↦ hcl (projIcc a b hab t).property
  · simp only [projIcc_of_mem hab (hJ ht), heq t ht]
  · obtain ⟨y, hy, hyC⟩ := hlim a ha
    simpa only [projIcc_left, extendFrom_eq ha hy] using hyC

/-- A past causal curve over an interval `J` which is bounded below, whose graph stays in a complete
set `C` with `‖v‖ + c ≤ M` along it, extends to a Lipschitz map on `ℝ` whose value at the left end
`inf J` gives a point of `C`. The interval `J` is `[inf J, p.1]` with or without its left end. -/
private theorem IsPastCausalCurve.exists_lipschitzWith_sInf (hx : IsPastCausalCurve κ D p J x)
    (hbelow : BddBelow J) {C : Set (ℝ × E)} (hC : IsComplete C) (hxC : ∀ t ∈ J, (t, x t) ∈ C)
    {M : ℝ} (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) :
    sInf J ≤ p.1 ∧ J ⊆ Icc (sInf J) p.1 ∧ Ioc (sInf J) p.1 ⊆ J ∧
      ∃ g : ℝ → E, LipschitzWith M.toNNReal g ∧ EqOn x g J ∧ (sInf J, g (sInf J)) ∈ C := by
  have hp : p.1 ∈ J := hx.isGreatest.1
  have hap : sInf J ≤ p.1 := csInf_le hbelow hp
  have hJ : J ⊆ Icc (sInf J) p.1 := fun t ht ↦ ⟨csInf_le hbelow ht, hx.isGreatest.2 ht⟩
  have hJ' : Ioc (sInf J) p.1 ⊆ J := fun t ht ↦ by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨_, hp⟩ ht.1
    exact hx.ordConnected.out hs hp ⟨hst.le, ht.2⟩
  exact ⟨hap, hJ, hJ', hx.exists_lipschitzWith hC hxC hM hap hJ
    (csInf_mem_closure ⟨_, hp⟩ hbelow) hJ'⟩

/-- **Past-inextendible causal curves contain their left end.** A past-inextendible past causal
curve in `D` over an interval `J` which is bounded below, which stays in a complete subset of `D`
and along which `‖v‖ + c` is bounded, is defined at the time `inf J`. Nothing is assumed on `D` or
on the cone field `κ = (c, v)`. -/
theorem IsPastInextendible.sInf_mem_of_isComplete (hx : IsPastCausalCurve κ D p J x)
    (hinext : IsPastInextendible κ D p J x) (hbelow : BddBelow J) {C : Set (ℝ × E)}
    (hC : IsComplete C) (hCD : C ⊆ D) (hxC : ∀ t ∈ J, (t, x t) ∈ C) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) : sInf J ∈ J := by
  obtain ⟨hap, hJ, hJ', g, hg, hgx, hgC⟩ := hx.exists_lipschitzWith_sInf hbelow hC hxC hM
  -- Adding the limit point `(a, g a)` at the left end `a` extends the curve to `[a, p.1]`.
  obtain ⟨hy, hyx⟩ := hx.extend hJ hJ' hap hg hgx le_rfl (v₀ := 0)
    (by simpa using hCD hgC) (by simp)
  rw [sub_zero] at hy
  exact (hinext hy hJ hyx).subset (left_mem_Icc.2 hap)

/-- **Past-inextendible causal curves reach the initial time.** Let `κ = (c, v)` be a continuous
cone field with `c > 0` on a half-space domain `D ⊆ [t₀, ∞) × E`. A past-inextendible past causal
curve in `D` which stays in a complete subset of `D`, for example a compact one, and along which
`‖v‖ + c` is bounded is defined at the time `t₀`. -/
theorem IsPastInextendible.left_mem_of_isComplete (hD : IsHalfSpaceDomain t₀ D)
    (hκ : ContinuousOn κ D) (hc : ∀ q ∈ D, 0 < (κ q).1) (hx : IsPastCausalCurve κ D p J x)
    (hinext : IsPastInextendible κ D p J x) {C : Set (ℝ × E)} (hC : IsComplete C) (hCD : C ⊆ D)
    (hxC : ∀ t ∈ J, (t, x t) ∈ C) {M : ℝ}
    (hM : ∀ t ∈ J, ‖(κ (t, x t)).2‖ + (κ (t, x t)).1 ≤ M) : t₀ ∈ J := by
  have hJ₀ : ∀ t ∈ J, t₀ ≤ t := fun t ht ↦ hD.le_fst (hx.mem t ht)
  have hbelow : BddBelow J := ⟨t₀, hJ₀⟩
  have haJ := hinext.sInf_mem_of_isComplete hx hbelow hC hCD hxC hM
  rcases (hJ₀ _ haJ).eq_or_lt with haeq | halt
  · exact haeq ▸ haJ
  -- After the time `t₀` a causal segment before the left end contradicts inextendibility.
  obtain ⟨hap, hJ, hJ', g, hg, hgx, hgC⟩ := hx.exists_lipschitzWith_sInf hbelow hC hxC hM
  obtain ⟨δ, hδ, h⟩ := exists_causal_segment hD hκ hc (hCD hgC) halt
  obtain ⟨hy, hyx⟩ := hx.extend hJ hJ' hap hg hgx hδ.le (fun t ht ↦ (h t ht).1)
    fun t ht ↦ (h t (Ico_subset_Icc_self ht)).2
  have hJeq := hinext hy (hJ.trans (Icc_subset_Icc_left (by linarith))) hyx
  have hmem := (hJ (hJeq.subset ⟨le_rfl, by linarith⟩)).1
  linarith

/-- **A criterion for dependence on the initial slice.** Let `κ = (c, v)` be a continuous cone field
with `c > 0` on a half-space domain `D ⊆ [t₀, ∞) × E`. If all past causal curves in `D` ending at
`p` stay in one complete subset of `D` on which `‖v‖ + c` is bounded, then `p` lies in the domain of
dependence of every set containing the initial slice of `D`. -/
theorem mem_futureDomainOfDependence_of_isComplete (hD : IsHalfSpaceDomain t₀ D)
    (hκ : ContinuousOn κ D) (hc : ∀ q ∈ D, 0 < (κ q).1) (hp : p ∈ D) {C : Set (ℝ × E)}
    (hC : IsComplete C) (hCD : C ⊆ D) {M : ℝ} (hM : ∀ q ∈ C, ‖(κ q).2‖ + (κ q).1 ≤ M)
    (h : ∀ ⦃J : Set ℝ⦄ ⦃x : ℝ → E⦄, IsPastCausalCurve κ D p J x → ∀ t ∈ J, (t, x t) ∈ C)
    (hS : D ∩ {t₀} ×ˢ univ ⊆ S) : p ∈ futureDomainOfDependence κ D S := by
  refine ⟨hp, fun J x hx hinext ↦ ?_⟩
  have ht₀ := hinext.left_mem_of_isComplete hD hκ hc hx hC hCD (h hx) fun t ht ↦ hM _ (h hx t ht)
  exact ⟨t₀, ht₀, hS ⟨hx.mem t₀ ht₀, rfl, mem_univ _⟩⟩

/-- **Past-inextendible causal curves on a slab reach the initial time.** Let `κ = (c, v)` be a
continuous cone field with `c > 0` on the slab `[t₀, t₁) × E` over a Banach space `E`, with `c` and
`‖v‖` bounded on `[t₀, t₂] × E` for every `t₂ < t₁`. Then every past-inextendible past causal curve
in the slab is defined at the time `t₀`. -/
theorem IsPastInextendible.left_mem_of_slab [CompleteSpace E]
    (hκ : ContinuousOn κ (Ico t₀ t₁ ×ˢ univ))
    (hc : ∀ q ∈ Ico t₀ t₁ ×ˢ (univ : Set E), 0 < (κ q).1)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), (κ q).1 ≤ M ∧ ‖(κ q).2‖ ≤ M)
    (hx : IsPastCausalCurve κ (Ico t₀ t₁ ×ˢ univ) p J x)
    (hinext : IsPastInextendible κ (Ico t₀ t₁ ×ˢ univ) p J x) : t₀ ∈ J := by
  have hp₁ : p.1 < t₁ := (hx.mem _ hx.isGreatest.1).1.2
  have hC (t : ℝ) (ht : t ∈ J) : (t, x t) ∈ Icc t₀ p.1 ×ˢ (univ : Set E) :=
    ⟨⟨(hx.mem t ht).1.1, hx.isGreatest.2 ht⟩, mem_univ _⟩
  obtain ⟨M, hM⟩ := hbdd p.1 hp₁
  exact hinext.left_mem_of_isComplete (isHalfSpaceDomain_Ico_prod_univ t₀ t₁) hκ hc hx
    (isClosed_Icc.prod isClosed_univ).isComplete
    (prod_mono (Icc_subset_Ico_right hp₁) (subset_univ _)) hC (M := M + M)
    fun t ht ↦ add_le_add (hM _ (hC t ht)).2 (hM _ (hC t ht)).1

end InitialTime

/-! ### The eikonal description of a domain of dependence on a slab -/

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
    have := FiniteDimensional.completeSpace ℝ E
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
