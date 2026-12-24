/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# The Choquet order

Let `K` be a compact convex set in a real vector space `V` with a topology. The Choquet order
compares finite measures on `K` by their integrals of convex functions: `μ` precedes `ν` if
`∫ f dμ ≤ ∫ f dν` for every continuous convex function `f` on `K`. A larger measure has the same
mass and the same barycenter, and lies closer to the extreme points of `K`. This file defines the
order and its maximal elements, and proves Mokobodzki's criterion: `μ` is maximal exactly when the
integral of every continuous convex function is the infimum of the integrals of its continuous
concave majorants. The criterion needs `K` to be Hausdorff, but neither local convexity of `V` nor
metrizability of `K`.

## Main definitions

* `TauCeti.ChoquetLE μ ν`: `μ` precedes `ν` in the Choquet order.
* `TauCeti.IsChoquetMaximal μ`: `μ` is maximal in the Choquet order among finite measures.

## Main results

* `TauCeti.ChoquetLE.integral_strongDual_eq` and `TauCeti.ChoquetLE.measureReal_univ_eq`:
  comparable measures have the same integrals of continuous linear functionals and the same mass.
* `TauCeti.ChoquetLE.antisymm`: the relation is antisymmetric on the finite Borel measures of a
  compact metrizable convex set, if the continuous linear functionals separate the points of `V`.
* `IsCompact.exists_choquetLE_isGLB_integral`: for continuous `f`, some measure above `μ` gives `f`
  the infimum of `∫ g dμ` over the continuous concave `g ≥ f`.
* `TauCeti.isChoquetMaximal_iff_exists_concaveOn`: Mokobodzki's criterion.
* `TauCeti.isChoquetMaximal_iff_ae_exists_concaveOn_lt`: the pointwise form of the criterion for
  second countable `K`. Here `μ` is maximal iff every continuous convex function is `μ`-almost
  everywhere the pointwise infimum of its continuous concave majorants.
* `IsCompact.ext_of_forall_integral_exp_strongDual_eq`: finite Borel measures on a compact
  metrizable set are determined by the integrals of `exp ∘ φ` for continuous linear functionals `φ`,
  if these separate the points of `V`.

## References

* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge University Press, 2011, Chapter 10.
* R. R. Phelps, *Lectures on Choquet's Theorem*, second edition, Lecture Notes in Mathematics 1757,
  Springer, 2001.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {K : Set V}
  [MeasurableSpace K]

/-- The **Choquet order** on measures on a convex set `K`: `μ` precedes `ν` if `∫ f dμ ≤ ∫ f dν` for
every function `f` that is convex and continuous on `K`. It is meant for finite measures on a
compact convex set, where all these integrals exist. If `K` is not convex, no function is convex on
`K` and the relation always holds. -/
def ChoquetLE (μ ν : Measure K) : Prop :=
  ∀ f : V → ℝ, ConvexOn ℝ K f → ContinuousOn f K → ∫ y : K, f y ∂μ ≤ ∫ y : K, f y ∂ν

/-- A measure on `K` is maximal in the Choquet order if every finite measure on `K` above it is
also below it. On a compact metrizable convex set in a space whose continuous linear functionals
separate points, a finite Borel measure is maximal iff no other finite measure is above it
(`TauCeti.isChoquetMaximal_iff_forall_eq`). -/
def IsChoquetMaximal (μ : Measure K) : Prop :=
  ∀ ν : Measure K, IsFiniteMeasure ν → ChoquetLE μ ν → ChoquetLE ν μ

variable {μ ν ρ : Measure K}

theorem choquetLE_iff : ChoquetLE μ ν ↔
    ∀ f : V → ℝ, ConvexOn ℝ K f → ContinuousOn f K → ∫ y : K, f y ∂μ ≤ ∫ y : K, f y ∂ν :=
  .rfl

theorem isChoquetMaximal_iff : IsChoquetMaximal μ ↔
    ∀ ν : Measure K, IsFiniteMeasure ν → ChoquetLE μ ν → ChoquetLE ν μ :=
  .rfl

namespace ChoquetLE

@[refl, simp]
protected theorem refl (μ : Measure K) : ChoquetLE μ μ := fun _ _ _ ↦ le_rfl

protected theorem trans (h : ChoquetLE μ ν) (h' : ChoquetLE ν ρ) : ChoquetLE μ ρ :=
  fun f hf hfc ↦ (h f hf hfc).trans (h' f hf hfc)

/-- A larger measure in the Choquet order gives smaller integrals to continuous concave
functions. -/
theorem integral_le_of_concaveOn (h : ChoquetLE μ ν) {g : V → ℝ} (hg : ConcaveOn ℝ K g)
    (hgc : ContinuousOn g K) : ∫ y : K, g y ∂ν ≤ ∫ y : K, g y ∂μ := by
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using h (-g) hg.neg hgc.neg

/-- Measures comparable in the Choquet order of a convex set have the same integral of every
continuous linear functional, so they have the same barycenter if they are probability measures. -/
theorem integral_strongDual_eq (h : ChoquetLE μ ν) (hK : Convex ℝ K) (φ : StrongDual ℝ V) :
    ∫ y : K, φ y ∂μ = ∫ y : K, φ y ∂ν :=
  (h φ (φ.toLinearMap.convexOn hK) φ.continuous.continuousOn).antisymm
    (h.integral_le_of_concaveOn (φ.toLinearMap.concaveOn hK) φ.continuous.continuousOn)

/-- Measures comparable in the Choquet order of a convex set have the same total mass. -/
theorem measureReal_univ_eq (h : ChoquetLE μ ν) (hK : Convex ℝ K) :
    μ.real univ = ν.real univ := by
  have hle := h (fun _ ↦ 1) (convexOn_const 1 hK) continuousOn_const
  have hge := h.integral_le_of_concaveOn (concaveOn_const 1 hK) continuousOn_const
  simp only [integral_const, smul_eq_mul, mul_one] at hle hge
  exact hle.antisymm hge

end ChoquetLE

/-- Finite Borel measures on a compact metrizable set `K` are equal if they give the same integral
to `exp ∘ φ` for every continuous linear functional `φ`, and these functionals separate the points
of `V`. -/
theorem _root_.IsCompact.ext_of_forall_integral_exp_strongDual_eq [SeparatingDual ℝ V]
    [TopologicalSpace.MetrizableSpace K] [BorelSpace K] (hK : IsCompact K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : StrongDual ℝ V, ∫ y : K, Real.exp (φ y) ∂μ = ∫ y : K, Real.exp (φ y) ∂ν) :
    μ = ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let := TopologicalSpace.metrizableSpaceMetric K
  -- The functions `exp ∘ φ` form a multiplicative submonoid `M` of `C(K, ℝ)`.
  let e : StrongDual ℝ V → C(K, ℝ) := fun φ ↦ ⟨fun y ↦ Real.exp (φ y), by fun_prop⟩
  let M : Submonoid C(K, ℝ) :=
    { carrier := range e
      one_mem' := ⟨0, by ext y; simp [e]⟩
      mul_mem' := by
        rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
        exact ⟨φ + ψ, by ext y; simp [e, Real.exp_add]⟩ }
  -- The algebra `M` generates is its linear span, and it is dense by Stone–Weierstrass.
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ M
  have hdense : Dense (A : Set C(K, ℝ)) := by
    have hsep : A.SeparatesPoints := fun x y hxy ↦ by
      obtain ⟨φ, hφ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) (Subtype.coe_ne_coe.2 hxy)
      exact ⟨e φ, ⟨e φ, Algebra.subset_adjoin ⟨φ, rfl⟩, rfl⟩, fun h ↦ hφ (Real.exp_injective h)⟩
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep, Algebra.coe_top]
  have hA : ∀ f ∈ A, ∫ y, f y ∂μ = ∫ y, f y ∂ν := fun f hf ↦ by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ, rfl⟩ := hf
      exact h φ
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [add_apply]
      rw [integral_add (f.integrable μ) (g.integrable μ),
        integral_add (f.integrable ν) (g.integrable ν), hf, hg]
    | smul c f _ hf => simp only [smul_apply, integral_smul, hf]
  have hall : (fun f : C(K, ℝ) ↦ ∫ y, f y ∂μ) = fun f ↦ ∫ y, f y ∂ν :=
    continuous_integral_continuousMap.ext_on hdense continuous_integral_continuousMap hA
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ congrFun hall f.toContinuousMap

/-- The Choquet order is antisymmetric on finite Borel measures on a compact metrizable convex set,
if the continuous linear functionals separate the points of `V`. -/
theorem ChoquetLE.antisymm [SeparatingDual ℝ V] [TopologicalSpace.MetrizableSpace K] [BorelSpace K]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ChoquetLE μ ν) (h' : ChoquetLE ν μ)
    (hK : IsCompact K) (hKc : Convex ℝ K) : μ = ν :=
  hK.ext_of_forall_integral_exp_strongDual_eq fun φ ↦ by
    have hφ : ConvexOn ℝ K fun y ↦ Real.exp (φ y) :=
      (convexOn_exp.comp_linearMap φ.toLinearMap).subset (subset_univ K) hKc
    have hφc : ContinuousOn (fun y ↦ Real.exp (φ y)) K := by fun_prop
    exact (h _ hφ hφc).antisymm (h' _ hφ hφc)

/-- On a compact metrizable convex set, a finite Borel measure is maximal in the Choquet order iff
no other finite measure is above it. -/
theorem isChoquetMaximal_iff_forall_eq [SeparatingDual ℝ V] [TopologicalSpace.MetrizableSpace K]
    [BorelSpace K] [IsFiniteMeasure μ] (hK : IsCompact K) (hKc : Convex ℝ K) :
    IsChoquetMaximal μ ↔ ∀ ν : Measure K, IsFiniteMeasure ν → ChoquetLE μ ν → ν = μ :=
  ⟨fun h ν _ hν ↦ (h ν ‹_› hν).antisymm hν hK hKc, fun h ν _ hν ↦ h ν ‹_› hν ▸ .refl ν⟩

section Mokobodzki

omit [AddCommGroup V] [Module ℝ V] in
/-- A continuous function on a compact set `K` is integrable for every finite measure on `K`. -/
private theorem integrable_of_continuousOn [OpensMeasurableSpace K] (hK : IsCompact K)
    [IsFiniteMeasure μ] {f : V → ℝ} (hf : ContinuousOn f K) : Integrable (fun y : K ↦ f y) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact hf.domRestrict.integrable_of_compactSpace

/-- For a finite measure `μ` on a compact convex set `K` and `f ∈ C(K, ℝ)`, some linear functional
`L` on `C(K, ℝ)` is bounded above at every `h` by `∫ g dμ` for all continuous concave majorants `g`
of `h`, and equals the infimum of these integrals at `h = f`. -/
private theorem exists_linearMap_le_integral_concaveOn [CompactSpace K] [OpensMeasurableSpace K]
    (hKc : Convex ℝ K) (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℝ)) :
    ∃ L : C(K, ℝ) →ₗ[ℝ] ℝ,
      (∀ (h : C(K, ℝ)) (g : V → ℝ), ConcaveOn ℝ K g → ContinuousOn g K → (∀ y : K, h y ≤ g y) →
        L h ≤ ∫ y : K, g y ∂μ) ∧
      IsGLB {r | ∃ g : V → ℝ, ConcaveOn ℝ K g ∧ ContinuousOn g K ∧ (∀ y : K, f y ≤ g y) ∧
        ∫ y : K, g y ∂μ = r} (L f) := by
  have hint {g : V → ℝ} (hg : ContinuousOn g K) : Integrable (fun y : K ↦ g y) μ :=
    integrable_of_continuousOn (isCompact_iff_compactSpace.2 ‹_›) hg
  -- `S h` is the set of integrals of continuous concave majorants of `h`, and `N h` its infimum.
  let S : C(K, ℝ) → Set ℝ := fun h ↦ {r | ∃ g : V → ℝ, ConcaveOn ℝ K g ∧ ContinuousOn g K ∧
    (∀ y : K, h y ≤ g y) ∧ ∫ y : K, g y ∂μ = r}
  let N : C(K, ℝ) → ℝ := fun h ↦ sInf (S h)
  have hS : ∀ h, IsGLB (S h) (N h) := fun h ↦ by
    refine isGLB_csInf ⟨_, fun _ ↦ ‖h‖, concaveOn_const _ hKc, continuousOn_const,
      fun y ↦ (le_abs_self _).trans (h.norm_coe_le_norm y), rfl⟩ ⟨∫ y, h y ∂μ, ?_⟩
    rintro _ ⟨g, -, hgc, hg, rfl⟩
    exact integral_mono (h.integrable μ) (hint hgc) hg
  have hN_smul_le : ∀ c : ℝ, 0 < c → ∀ h, N (c • h) ≤ c * N h := fun c hc h ↦ by
    rw [← div_le_iff₀' hc]
    refine (hS h).2 ?_
    rintro _ ⟨g, hg, hgc, hhg, rfl⟩
    rw [div_le_iff₀' hc, ← integral_const_mul]
    exact (hS (c • h)).1 ⟨fun y ↦ c * g y, hg.smul hc.le, continuousOn_const.mul hgc,
      fun y ↦ mul_le_mul_of_nonneg_left (hhg y) hc.le, rfl⟩
  have hN_smul : ∀ c : ℝ, 0 < c → ∀ h, N (c • h) = c * N h := fun c hc h ↦ by
    refine (hN_smul_le c hc h).antisymm ?_
    have := hN_smul_le c⁻¹ (inv_pos.2 hc) (c • h)
    rwa [inv_smul_smul₀ hc.ne', le_inv_mul_iff₀ hc] at this
  have hN_add : ∀ h₁ h₂, N (h₁ + h₂) ≤ N h₁ + N h₂ := fun h₁ h₂ ↦ by
    rw [← sub_le_iff_le_add]
    refine (hS h₁).2 ?_
    rintro _ ⟨g₁, hg₁, hgc₁, hhg₁, rfl⟩
    rw [sub_le_comm]
    refine (hS h₂).2 ?_
    rintro _ ⟨g₂, hg₂, hgc₂, hhg₂, rfl⟩
    rw [sub_le_iff_le_add', ← integral_add (hint hgc₁) (hint hgc₂)]
    exact (hS (h₁ + h₂)).1 ⟨g₁ + g₂, hg₁.add hg₂, hgc₁.add hgc₂,
      fun y ↦ add_le_add (hhg₁ y) (hhg₂ y), rfl⟩
  obtain ⟨L, hLN, hLf⟩ := exists_linearMap_le_sublinear_apply_eq N hN_smul hN_add f
  exact ⟨L, fun h g hg hgc hhg ↦ (hLN h).trans ((hS h).1 ⟨g, hg, hgc, hhg, rfl⟩), hLf ▸ hS f⟩

/-- Let `f` be continuous on a compact convex set `K` and `μ` a finite measure on `K`. Some finite
measure `ν` above `μ` in the Choquet order has `∫ f dν` equal to the infimum of `∫ g dμ` over the
continuous concave majorants `g` of `f` on `K`. -/
theorem _root_.IsCompact.exists_choquetLE_isGLB_integral [T2Space K] [BorelSpace K]
    (hK : IsCompact K) (hKc : Convex ℝ K) (μ : Measure K) [IsFiniteMeasure μ] {f : V → ℝ}
    (hf : ContinuousOn f K) :
    ∃ ν : Measure K, IsFiniteMeasure ν ∧ ChoquetLE μ ν ∧
      IsGLB {r | ∃ g : V → ℝ, ConcaveOn ℝ K g ∧ ContinuousOn g K ∧ (∀ y ∈ K, f y ≤ g y) ∧
        ∫ y : K, g y ∂μ = r} (∫ y : K, f y ∂ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let F : C(K, ℝ) := ⟨K.domRestrict f, hf.domRestrict⟩
  obtain ⟨L, hL, hLF⟩ := exists_linearMap_le_integral_concaveOn hKc μ F
  -- `L` is positive, since `0` is a concave majorant of `-h` for `h ≥ 0`. Let `ν` represent it.
  have hLpos : ∀ h, 0 ≤ h → 0 ≤ L h := fun h hh ↦ by
    simpa using hL (-h) (fun _ ↦ 0) (concaveOn_const _ hKc) continuousOn_const
      fun y ↦ neg_nonpos.2 (hh y)
  obtain ⟨ν, hνreg, hν⟩ := L.exists_regular_integral_eq hLpos
  refine ⟨ν, inferInstance, fun h hh hhc ↦ ?_, ?_⟩
  · -- `-h` is its own concave majorant, so `-∫ h dν = L (-h) ≤ -∫ h dμ`.
    let H : C(K, ℝ) := ⟨K.domRestrict h, hhc.domRestrict⟩
    have hle : L (-H) ≤ ∫ y : K, (-h) y ∂μ := hL (-H) (-h) hh.neg hhc.neg fun _ ↦ le_rfl
    rw [map_neg, ← hν H] at hle
    simpa only [H, ContinuousMap.coe_mk, domRestrict_apply, Pi.neg_apply, integral_neg,
      neg_le_neg_iff] using hle
  · rw [← hν F] at hLF
    simpa only [F, ContinuousMap.coe_mk, domRestrict_apply, Subtype.forall] using hLF

/-- **Mokobodzki's criterion.** A finite measure `μ` on a compact Hausdorff set `K` is maximal in
the Choquet order iff the integral of every continuous convex function on `K` is the infimum of the
integrals of its continuous concave majorants. -/
theorem isChoquetMaximal_iff_exists_concaveOn [T2Space K] [BorelSpace K] (hK : IsCompact K)
    [IsFiniteMeasure μ] :
    IsChoquetMaximal μ ↔ ∀ f : V → ℝ, ConvexOn ℝ K f → ContinuousOn f K → ∀ ε > 0,
      ∃ g : V → ℝ, ConcaveOn ℝ K g ∧ ContinuousOn g K ∧ (∀ y ∈ K, f y ≤ g y) ∧
        ∫ y : K, g y ∂μ < ∫ y : K, f y ∂μ + ε := by
  refine ⟨fun hμ f hf hfc ε hε ↦ ?_, fun h ν _ hν f hf hfc ↦ ?_⟩
  · obtain ⟨ν, hνfin, hμν, hglb⟩ := hK.exists_choquetLE_isGLB_integral hf.1 μ hfc
    have hlt : ∫ y : K, f y ∂ν < ∫ y : K, f y ∂μ + ε :=
      (hμ ν hνfin hμν f hf hfc).trans_lt (lt_add_of_pos_right _ hε)
    obtain ⟨_, ⟨g, hg, hgc, hfg, rfl⟩, hgε⟩ := (isGLB_lt_iff hglb).1 hlt
    exact ⟨g, hg, hgc, hfg, hgε⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨g, hg, hgc, hfg, hgε⟩ := h f hf hfc ε hε
    calc ∫ y : K, f y ∂ν ≤ ∫ y : K, g y ∂ν :=
          integral_mono (integrable_of_continuousOn hK hfc) (integrable_of_continuousOn hK hgc)
            fun y ↦ hfg y y.property
      _ ≤ ∫ y : K, g y ∂μ := hν.integral_le_of_concaveOn hg hgc
      _ < ∫ y : K, f y ∂μ + ε := hgε

/-- If `μ` is maximal in the Choquet order of a compact Hausdorff set `K`, then `μ`-almost
everywhere a continuous convex function on `K` is the pointwise infimum of its continuous concave
majorants. -/
theorem IsChoquetMaximal.ae_exists_concaveOn_lt [T2Space K] [BorelSpace K] [IsFiniteMeasure μ]
    (hμ : IsChoquetMaximal μ) (hK : IsCompact K) {f : V → ℝ} (hf : ConvexOn ℝ K f)
    (hfc : ContinuousOn f K) :
    ∀ᵐ x : K ∂μ, ∀ ε > 0, ∃ g : V → ℝ, ConcaveOn ℝ K g ∧ ContinuousOn g K ∧
      (∀ y ∈ K, f y ≤ g y) ∧ g x < f x + ε := by
  choose g hg hgc hfg hgε using fun n : ℕ ↦ (isChoquetMaximal_iff_exists_concaveOn hK).1 hμ f hf hfc
    (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hint {h : V → ℝ} (hh : ContinuousOn h K) : Integrable (fun y : K ↦ h y) μ :=
    integrable_of_continuousOn hK hh
  -- The excesses `u n = g n - f ≥ 0` have integrals tending to `0`, so their infimum is `0` a.e.
  let u : ℕ → K → ℝ≥0∞ := fun n y ↦ ENNReal.ofReal (g n y - f y)
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦
    ((hgc n).sub hfc).domRestrict.measurable.ennreal_ofReal
  have hu_lint : ∀ n, ∫⁻ y, u n y ∂μ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hsub : Integrable (fun y : K ↦ g n y - f y) μ := (hint (hgc n)).sub (hint hfc)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub
      (ae_of_all _ fun y ↦ sub_nonneg.2 (hfg n y y.property)),
      integral_sub (hint (hgc n)) (hint hfc)]
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2 (hgε n).le)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : ∫⁻ y, ⨅ n, u n y ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim fun n ↦
      (lintegral_mono fun y ↦ iInf_le (fun n ↦ u n y) n).trans (hu_lint n)) zero_le
  filter_upwards [(lintegral_eq_zero_iff (.iInf hu_meas)).1 hzero] with x hx ε hε
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 (hx.trans_lt (ENNReal.ofReal_pos.2 hε))
  exact ⟨g n, hg n, hgc n, hfg n, sub_lt_iff_lt_add'.1 ((ENNReal.ofReal_lt_ofReal_iff hε).1 hn)⟩

/-- Let `f` be continuous on a compact set `K` and `g 0, g 1, …` continuous concave majorants of `f`
on `K`, such that for almost every `y` some `g k y` is less than `f y + δ`. Then for every `ε > 0`,
the minimum `v` of finitely many of them has `∫ v dμ < ∫ f dμ + δ * μ(K) + ε`. -/
private theorem exists_concaveOn_integral_lt_add [OpensMeasurableSpace K] [IsFiniteMeasure μ]
    (hK : IsCompact K) {f : V → ℝ} (hfc : ContinuousOn f K) {g : ℕ → V → ℝ}
    (hg : ∀ n, ConcaveOn ℝ K (g n)) (hgc : ∀ n, ContinuousOn (g n) K)
    (hfg : ∀ n, ∀ y ∈ K, f y ≤ g n y) {δ ε : ℝ} (hae : ∀ᵐ y : K ∂μ, ∃ k, g k y < f y + δ)
    (hε : 0 < ε) :
    ∃ v : V → ℝ, ConcaveOn ℝ K v ∧ ContinuousOn v K ∧ (∀ y ∈ K, f y ≤ v y) ∧
      ∫ y : K, v y ∂μ < ∫ y : K, f y ∂μ + δ * μ.real univ + ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hint {h : V → ℝ} (hh : ContinuousOn h K) : Integrable (fun y : K ↦ h y) μ :=
    integrable_of_continuousOn hK hh
  -- `v n` is the minimum of `g 0, …, g n`, and `w n` is the excess of `v n` over `f + δ`.
  let v : ℕ → V → ℝ := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one g
  have hv : ∀ n, ConcaveOn ℝ K (v n) ∧ ContinuousOn (v n) K ∧ ∀ y ∈ K, f y ≤ v n y := fun n ↦
    Finset.inf'_induction (p := fun h ↦ ConcaveOn ℝ K h ∧ ContinuousOn h K ∧ ∀ y ∈ K, f y ≤ h y)
      _ _ (fun g₁ h₁ g₂ h₂ ↦ ⟨h₁.1.inf h₂.1, h₁.2.1.inf h₂.2.1,
        fun y hy ↦ le_inf (h₁.2.2 y hy) (h₂.2.2 y hy)⟩)
      fun k _ ↦ ⟨hg k, hgc k, hfg k⟩
  have hv_le {n k : ℕ} (hk : k ≤ n) (y : V) : v n y ≤ g k y :=
    Finset.inf'_le g (Finset.mem_range_succ_iff.2 hk) y
  let w : ℕ → K → ℝ := fun n y ↦ max (v n y - (f y + δ)) 0
  have hw_cont : ∀ n, Continuous (w n) := fun n ↦
    ((hv n).2.1.domRestrict.sub (hfc.domRestrict.add continuous_const)).max continuous_const
  have hw_lim : Tendsto (fun n ↦ ∫ y, w n y ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero K ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ |g 0 y - (f y + δ)|)
      (fun n ↦ (hw_cont n).aestronglyMeasurable)
      (hint ((hgc 0).sub (hfc.add continuousOn_const))).abs (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_sub_right (hv_le (Nat.zero_le n) y) _).trans (le_abs_self _))
        (abs_nonneg _)
    · filter_upwards [hae] with y ⟨k, hk⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (max_eq_right (sub_nonpos.2 ((hv_le hn y).trans hk.le))).symm
  obtain ⟨n, hn⟩ := (hw_lim.eventually_lt_const hε).exists
  refine ⟨v n, (hv n).1, (hv n).2.1, (hv n).2.2, ?_⟩
  have hfδ : Integrable (fun y : K ↦ f y + δ) μ := (hint hfc).add (integrable_const δ)
  have hwn : Integrable (w n) μ := (hw_cont n).integrable_of_compactSpace
  calc ∫ y : K, v n y ∂μ ≤ ∫ y : K, f y + δ + w n y ∂μ :=
        integral_mono (hint (hv n).2.1) (hfδ.add hwn)
          fun y ↦ sub_le_iff_le_add'.1 (le_max_left _ _)
    _ = ∫ y : K, f y ∂μ + δ * μ.real univ + ∫ y, w n y ∂μ := by
        rw [integral_add hfδ hwn, integral_add (hint hfc) (integrable_const δ), integral_const,
          smul_eq_mul, mul_comm δ]
    _ < ∫ y : K, f y ∂μ + δ * μ.real univ + ε := by linarith

/-- Let `μ` be a finite measure on a compact set `K` that is Hausdorff and second countable. Then
`μ` is maximal in the Choquet order iff every continuous convex function on `K` is `μ`-almost
everywhere the pointwise infimum of its continuous concave majorants. -/
theorem isChoquetMaximal_iff_ae_exists_concaveOn_lt [T2Space K] [SecondCountableTopology K]
    [BorelSpace K] [IsFiniteMeasure μ] (hK : IsCompact K) :
    IsChoquetMaximal μ ↔ ∀ f : V → ℝ, ConvexOn ℝ K f → ContinuousOn f K →
      ∀ᵐ x : K ∂μ, ∀ ε > 0, ∃ g : V → ℝ, ConcaveOn ℝ K g ∧ ContinuousOn g K ∧
        (∀ y ∈ K, f y ≤ g y) ∧ g x < f x + ε := by
  refine ⟨fun hμ f hf hfc ↦ hμ.ae_exists_concaveOn_lt hK hf hfc, fun h ↦
    (isChoquetMaximal_iff_exists_concaveOn hK).2 fun f hf hfc ε hε ↦ ?_⟩
  -- `P` is the set of continuous concave majorants of `f`. It contains a constant.
  let P : Set (V → ℝ) := {g | ConcaveOn ℝ K g ∧ ContinuousOn g K ∧ ∀ y ∈ K, f y ≤ g y}
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hfc).bddAbove
  have hCP : (fun _ ↦ C) ∈ P := ⟨concaveOn_const _ hf.1, continuousOn_const,
    fun y hy ↦ hC (mem_image_of_mem f hy)⟩
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * μ.real univ < ε / 2 := by
    refine ⟨ε / 2 / (μ.real univ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) (half_pos hε)
  -- Countably many elements of `P` come within `δ` of `f` at almost every point.
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun g : P ↦ {y : K | g.val y < f y + δ})
    fun g ↦ isOpen_lt g.property.2.1.domRestrict (hfc.domRestrict.add continuous_const)
  obtain ⟨g, hgT⟩ := (hT.insert ⟨_, hCP⟩).exists_eq_range (insert_nonempty _ _)
  have hae : ∀ᵐ y : K ∂μ, ∃ k, (g k).val y < f y + δ := by
    filter_upwards [h f hf hfc] with y hy
    obtain ⟨g₁, hg₁, hgc₁, hfg₁, hgy⟩ := hy δ hδ
    have hyT : y ∈ ⋃ g ∈ T, {y : K | g.val y < f y + δ} :=
      hTU ▸ mem_iUnion.2 ⟨⟨g₁, hg₁, hgc₁, hfg₁⟩, hgy⟩
    obtain ⟨g₂, hg₂T, hg₂y⟩ := mem_iUnion₂.1 hyT
    obtain ⟨k, rfl⟩ : g₂ ∈ range g := hgT ▸ mem_insert_of_mem _ hg₂T
    exact ⟨k, hg₂y⟩
  obtain ⟨v, hv, hvc, hfv, hvε⟩ := exists_concaveOn_integral_lt_add hK hfc
    (fun n ↦ (g n).property.1) (fun n ↦ (g n).property.2.1) (fun n ↦ (g n).property.2.2) hae
    (half_pos hε)
  exact ⟨v, hv, hvc, hfv, by linarith⟩

end Mokobodzki

end TauCeti
