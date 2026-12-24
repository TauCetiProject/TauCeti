/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Analytic.ConstantOrder.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Analytic.Germ
import TauCeti.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Maximal
import TauCeti.Algebra.Prime.Basic

/-!
# Graph divisors of analytic germs

The equation `y - g x` of an analytic graph generates the kernel of restriction to
the graph over the real or complex numbers. It is prime at every point of the graph.
Inverting any germ with nonzero restriction preserves divisibility by every power of
this prime. This includes other graph germs tangent to the given one at the base point.

For instance no power of `y` clears the pole of `1 / (y - x)` at the origin.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.analyticGerms
section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : E} {b : 𝕜} {g : E → 𝕜}

/-- The equation of the graph as a germ at an arbitrary point of the fibre. -/
def graphEquation (b : 𝕜) (hg : AnalyticAt 𝕜 g a) : analyticGerms 𝕜 (a, b) :=
  ofAnalyticAt (fun p ↦ p.2 - g p.1) (analyticAt_snd.sub (hg.comp analyticAt_fst))

/-- The equation is represented by the difference of the fibre coordinate and the function. -/
theorem graphEquation_def (b : 𝕜) (hg : AnalyticAt 𝕜 g a) :
    graphEquation b hg = ofAnalyticAt (fun p ↦ p.2 - g p.1)
      (analyticAt_snd.sub (hg.comp analyticAt_fst)) := by
  rw [graphEquation]

/-- Two graph equations coincide exactly when the functions agree as germs. -/
@[simp]
theorem graphEquation_eq_graphEquation_iff (b : 𝕜) (hg : AnalyticAt 𝕜 g a)
    {f : E → 𝕜} (hf : AnalyticAt 𝕜 f a) :
    graphEquation b hg = graphEquation b hf ↔ g =ᶠ[𝓝 a] f := by
  rw [graphEquation_def, graphEquation_def, ofAnalyticAt_eq_ofAnalyticAt_iff]
  constructor
  · intro he
    have hh : Tendsto (fun x ↦ (x, b)) (𝓝 a) (𝓝 (a, b)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hh.eventually he] with x hx
    exact sub_right_inj.mp hx
  · intro he
    filter_upwards [continuousAt_fst.eventually he] with p hp
    exact congrArg (p.2 - ·) hp

/-- A graph equation is invertible exactly away from its graph. -/
@[simp]
theorem isUnit_graphEquation_iff (b : 𝕜) (hg : AnalyticAt 𝕜 g a) :
    IsUnit (graphEquation b hg) ↔ g a ≠ b := by
  rw [graphEquation, isUnit_ofAnalyticAt_iff]
  exact sub_ne_zero.trans ne_comm

/-- No graph equation vanishes on an entire neighbourhood. -/
@[simp]
theorem graphEquation_ne_zero (b : 𝕜) (hg : AnalyticAt 𝕜 g a) :
    graphEquation b hg ≠ 0 := by
  rw [graphEquation, Ne, ofAnalyticAt_eq_zero_iff]
  intro he
  have hh : Tendsto (fun t ↦ (a, t)) (𝓝[≠] b) (𝓝 (a, b)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨t, ht, hne⟩ := ((hh.eventually he).and self_mem_nhdsWithin).exists
  exact hne ((sub_eq_zero.mp ht).trans (sub_eq_zero.mp he.self_of_nhds).symm)

/-- Restriction of scalar germs to the graph. -/
def graphEval (hg : AnalyticAt 𝕜 g a) (h : g a = b) :
    analyticGerms 𝕜 (a, b) →+* analyticGerms 𝕜 a :=
  pullback (fun x ↦ (x, g x)) (analyticAt_id.prod hg) (by simp [h])

/-- Graph restriction is pullback along the graph map. -/
theorem graphEval_def (hg : AnalyticAt 𝕜 g a) (h : g a = b) :
    graphEval hg h = pullback (fun x ↦ (x, g x)) (analyticAt_id.prod hg) (by simp [h]) := by
  rw [graphEval]

/-- Restricting a representative to the graph amounts to substituting the graph function. -/
@[simp]
theorem graphEval_ofAnalyticAt (hg : AnalyticAt 𝕜 g a) (h : g a = b)
    (F : E × 𝕜 → 𝕜) (hF : AnalyticAt 𝕜 F (a, b)) :
    graphEval hg h (ofAnalyticAt F hF) = ofAnalyticAt (fun x ↦ F (x, g x))
      (hF.comp_of_eq (analyticAt_id.prod hg) (by simp [h])) := by
  rw [graphEval_def, pullback_ofAnalyticAt]
  rfl

/-- Restriction to a graph is surjective on scalar analytic germs. -/
theorem graphEval_surjective (hg : AnalyticAt 𝕜 g a) (h : g a = b) :
    Function.Surjective (graphEval hg h) := by
  intro F
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt F
  exact ⟨ofAnalyticAt (fun p ↦ f p.1) (hf.comp analyticAt_fst), by
    rw [graphEval_ofAnalyticAt]⟩

/-- Restriction of one graph equation to another graph gives the difference of the functions. -/
@[simp]
theorem graphEval_graphEquation (hg : AnalyticAt 𝕜 g a) (h : g a = b) {f : E → 𝕜}
    (hf : AnalyticAt 𝕜 f a) :
    graphEval hg h (graphEquation b hf) = ofAnalyticAt g hg - ofAnalyticAt f hf := by
  rw [graphEquation_def, graphEval_ofAnalyticAt, ← ofAnalyticAt_sub]
  rfl

/-- For a graph through the base point, a positive power of its equation divides a power
of another graph equation exactly when the graphs agree as germs and the second exponent
is at least the first. -/
theorem graphEquation_pow_dvd_pow_iff (hg : AnalyticAt 𝕜 g a) (h : g a = b)
    {f : E → 𝕜} (hf : AnalyticAt 𝕜 f a) (m n : ℕ) :
    graphEquation b hg ^ m ∣ graphEquation b hf ^ n ↔ m = 0 ∨ m ≤ n ∧ g =ᶠ[𝓝 a] f := by
  by_cases hm : m = 0
  · simp [hm]
  rw [or_iff_right hm]
  by_cases he : g =ᶠ[𝓝 a] f
  · have heq := (graphEquation_eq_graphEquation_iff b hg hf).mpr he
    have hn : ¬ IsUnit (graphEquation b hg) := by
      simp [h]
    rw [← heq, pow_dvd_pow_iff (graphEquation_ne_zero _ _) hn, and_iff_left he]
  · refine iff_of_false (fun hd ↦ he ?_) (fun hh ↦ he hh.2)
    have H := map_dvd (graphEval hg h) ((dvd_pow_self _ hm).trans hd)
    rw [map_pow, graphEval_graphEquation, graphEval_graphEquation, sub_self, zero_dvd_iff] at H
    exact ofAnalyticAt_eq_ofAnalyticAt_iff.mp
      (sub_eq_zero.mp (eq_zero_of_pow_eq_zero H))

/-- The equation of a graph through the base point divides another graph equation
precisely when the two graphs agree as germs. -/
@[simp]
theorem graphEquation_dvd_graphEquation_iff (hg : AnalyticAt 𝕜 g a) (h : g a = b)
    {f : E → 𝕜} (hf : AnalyticAt 𝕜 f a) :
    graphEquation b hg ∣ graphEquation b hf ↔ g =ᶠ[𝓝 a] f := by
  simpa using graphEquation_pow_dvd_pow_iff hg h hf 1 1

/-- Inverting one graph equation makes another through the point invertible exactly
when the two graphs agree as germs. -/
theorem isUnit_algebraMap_graphEquation_iff (hg : AnalyticAt 𝕜 g a) (h : g a = b)
    {f : E → 𝕜} (hf : AnalyticAt 𝕜 f a)
    (S : Type*) [CommRing S] [Algebra (analyticGerms 𝕜 (a, b)) S]
    [IsLocalization.Away (graphEquation b hf) S] :
    IsUnit (algebraMap (analyticGerms 𝕜 (a, b)) S (graphEquation b hg)) ↔ g =ᶠ[𝓝 a] f := by
  rw [IsLocalization.Away.algebraMap_isUnit_iff (graphEquation b hf)]
  constructor
  · rintro ⟨n, hn⟩
    rw [← pow_one (graphEquation b hg), graphEquation_pow_dvd_pow_iff hg h] at hn
    exact (hn.resolve_left one_ne_zero).2
  · intro he
    exact ⟨1, by rw [pow_one, graphEquation_dvd_graphEquation_iff hg h hf]; exact he⟩

end

section
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : E} {b : 𝕜} {g : E → 𝕜}

/-- A germ is divisible by the graph equation exactly when its restriction vanishes. -/
theorem graphEquation_dvd_iff (hg : AnalyticAt 𝕜 g a) (h : g a = b)
    (F : analyticGerms 𝕜 (a, b)) :
    graphEquation b hg ∣ F ↔ graphEval hg h F = 0 := by
  subst b
  constructor
  · rintro ⟨K, rfl⟩
    rw [map_mul, graphEval_graphEquation, sub_self, zero_mul]
  · obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt F
    rw [graphEval_ofAnalyticAt, ofAnalyticAt_eq_zero_iff]
    intro he
    obtain ⟨k, hk, hfk⟩ := hf.exists_eventuallyEq_sub_smul_of_graph hg he
    refine ⟨ofAnalyticAt k hk, ?_⟩
    rw [graphEquation, ← ofAnalyticAt_mul, ofAnalyticAt_eq_ofAnalyticAt_iff]
    filter_upwards [hfk] with p hp
    simpa only [Pi.mul_apply, smul_eq_mul] using hp

/-- The ideal of the graph is generated by its equation. -/
theorem ker_graphEval (hg : AnalyticAt 𝕜 g a) (h : g a = b) :
    RingHom.ker (graphEval hg h) = Ideal.span {graphEquation b hg} := by
  ext F
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, graphEquation_dvd_iff hg h]

/-- The equation of a graph through the base point is prime. -/
theorem prime_graphEquation (hg : AnalyticAt 𝕜 g a) (h : g a = b) :
    Prime (graphEquation b hg) := by
  rw [← Ideal.span_singleton_prime (graphEquation_ne_zero _ _), ← ker_graphEval hg h]
  exact RingHom.ker_isPrime _

/-- A factor with nonzero restriction cannot cancel a pole along the graph. -/
theorem graphEquation_pow_dvd_pow_mul_iff (hg : AnalyticAt 𝕜 g a) (h : g a = b)
    {D : analyticGerms 𝕜 (a, b)} (hD : graphEval hg h D ≠ 0)
    (F : analyticGerms 𝕜 (a, b)) (m n : ℕ) :
    graphEquation b hg ^ m ∣ D ^ n * F ↔ graphEquation b hg ^ m ∣ F := by
  exact (prime_graphEquation hg h).pow_dvd_pow_mul_iff_of_not_dvd
    (mt (graphEquation_dvd_iff hg h D).mp hD) m n

/-- Inverting a germ with nonzero restriction preserves divisibility by every power
of the graph equation. -/
theorem algebraMap_graphEquation_pow_dvd_iff (hg : AnalyticAt 𝕜 g a) (h : g a = b)
    {D : analyticGerms 𝕜 (a, b)} (hD : graphEval hg h D ≠ 0)
    (S : Type*) [CommRing S] [Algebra (analyticGerms 𝕜 (a, b)) S]
    [IsLocalization.Away D S]
    (F : analyticGerms 𝕜 (a, b)) (m : ℕ) :
    algebraMap _ S (graphEquation b hg) ^ m ∣ algebraMap _ S F ↔
      graphEquation b hg ^ m ∣ F := by
  exact IsLocalization.Away.algebraMap_pow_dvd_algebraMap_iff_of_prime D
    (prime_graphEquation hg h) (mt (graphEquation_dvd_iff hg h D).mp hD) m

end

end TauCeti.analyticGerms
