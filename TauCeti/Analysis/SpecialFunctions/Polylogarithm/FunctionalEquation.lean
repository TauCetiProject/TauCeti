/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Distribution
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Inversion
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.Conformal.Continuation.Log
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Abel
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Boundary
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Reflection

/-!
# Polylogarithm identities on coherent branches

Continue each term of a functional equation along its own argument path, obtained from
one common path in the variables of the equation. Agreement with the principal functions
is required as germs only at the start. At later times the resulting values can differ
from the principal ones, but the equation persists, even after winding around a puncture.

The classical identities are those of J. Oesterlé, *Polylogarithmes*, Astérisque 216
(1993), §§1.2–1.3 and 4.1, equations (4), (5), (29) and (30). For the one-variable
identities, pulling the continuations back to the common path allows direct use of
`TauCeti.IsAnalyticContinuationAlong.eq_of_eventuallyEq`.
For Abel's identity the common base is `ℂ × ℂ`. The seven entries carry five dilogarithms
followed by two logarithms. The times at which the defect vanishes as a germ form a
clopen set by `AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq`.
-/

public section

open Filter Set Topology
open scoped Real

namespace TauCeti.Polylog

variable {c : unitInterval → ℂ} {f g l r : unitInterval → ℂ → ℂ}

/-- Distribution in every integer weight along a path and its rotations by the powers
of a primitive root of unity. The left side follows the power of the same path. -/
theorem polylog_distribution_continuation (n : ℤ) {m : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    {g : Fin m → unitInterval → ℂ → ℂ}
    (hf : IsAnalyticContinuationAlong f (fun t ↦ c t ^ m) univ)
    (hg : ∀ j, IsAnalyticContinuationAlong (g j) (fun t ↦ ζ ^ j.val * c t) univ)
    (hf₀ : f 0 =ᶠ[𝓝 (c 0 ^ m)] polylog n)
    (hg₀ : ∀ j, g j 0 =ᶠ[𝓝 (ζ ^ j.val * c 0)] polylog n) (t : unitInterval) :
    f t (c t ^ m) = (m : ℂ) ^ (n - 1) * ∑ j, g j t (ζ ^ j.val * c t) := by
  have hc : ContinuousOn c univ := by simpa using (hg ⟨0, hm⟩).continuousOn
  have hL := hf.comp_analyticAt (ψ := fun z ↦ z ^ m) hc fun _ _ ↦ analyticAt_id.pow m
  have hG : IsAnalyticContinuationAlong (fun u z j ↦ g j u (ζ ^ j.val * z)) c univ :=
    .pi hc fun j ↦ (hg j).comp_analyticAt (ψ := fun z ↦ ζ ^ j.val * z) hc
      fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have hR := hG.analyticAt_comp (Φ := fun v ↦ (m : ℂ) ^ (n - 1) * ∑ j, v j)
    fun _ _ ↦ analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ ↦
      analyticAt_pi_iff.mp analyticAt_id j)
  refine hL.eq_of_eventuallyEq hR isPreconnected_univ (mem_univ 0) (mem_univ t) ?_
  have hpow : ContinuousAt (fun z : ℂ ↦ z ^ m) (c 0) := continuousAt_id.pow m
  have hn := (continuousAt_polylog_iff.mp
    ((hf.analyticAt 0 (mem_univ _)).continuousAt.congr hf₀)).1
  have hdom : ∀ᶠ z in 𝓝 (c 0), z ^ m ≠ 1 ∨ 2 ≤ n := by
    rcases hn with h | h
    · exact (hpow.eventually (eventually_ne_nhds h)).mono fun _ hz ↦ .inl hz
    exact Eventually.of_forall fun _ ↦ .inr h
  have hrot : ∀ᶠ z in 𝓝 (c 0), ∀ j, g j 0 (ζ ^ j.val * z) = polylog n (ζ ^ j.val * z) :=
    eventually_all.mpr fun j ↦ (continuousAt_const.mul continuousAt_id).eventually (hg₀ j)
  filter_upwards [hpow.eventually hf₀, hdom, hrot] with z hz hd hr
  simp_rw [hz, hr, polylog_distribution_of_isPrimitiveRoot n hζ hm.ne' hd,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ polylog n (ζ ^ j * z))]

/-- Bernoulli inversion along a path, its reciprocal and its negative. The logarithm
starts at the principal germ at the negated argument, which can be `1` even though no
positive-height polylogarithm tower is regular there. -/
theorem polylog_inversion_continuation (n : ℕ)
    (hf : IsAnalyticContinuationAlong f c univ)
    (hg : IsAnalyticContinuationAlong g (fun t ↦ (c t)⁻¹) univ)
    (hl : IsAnalyticContinuationAlong l (fun t ↦ -c t) univ)
    (hf₀ : f 0 =ᶠ[𝓝 (c 0)] polylog n)
    (hg₀ : g 0 =ᶠ[𝓝 (c 0)⁻¹] polylog n)
    (hl₀ : l 0 =ᶠ[𝓝 (-c 0)] Complex.log) (t : unitInterval) :
    f t (c t) + (-1 : ℂ) ^ n * g t (c t)⁻¹ =
      -(2 * π * Complex.I) ^ n / (n.factorial : ℂ) *
        Polynomial.aeval (1 / 2 + l t (-c t) / (2 * π * Complex.I)) (Polynomial.bernoulli n) := by
  have hn (u) : c u ≠ 0 :=
    neg_ne_zero.mp (hl.ne_zero_of_log isPreconnected_univ (mem_univ 0) (mem_univ u) hl₀)
  have hG := hg.comp_analyticAt (ψ := fun z ↦ z⁻¹) hf.continuousOn
    fun u _ ↦ analyticAt_id.inv (hn u)
  have hL := hf.add (hG.analyticAt_comp (Φ := fun z ↦ (-1 : ℂ) ^ n * z)
    fun _ _ ↦ analyticAt_const.mul analyticAt_id)
  have hlog := hl.comp_analyticAt (ψ := fun z ↦ -z) hf.continuousOn fun _ _ ↦ analyticAt_id.neg
  have hR := hlog.analyticAt_comp (Φ := fun z ↦ -(2 * π * Complex.I) ^ n / (n.factorial : ℂ) *
      Polynomial.aeval (1 / 2 + z / (2 * π * Complex.I)) (Polynomial.bernoulli n))
    fun _ _ ↦ analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id.div_const).aeval_polynomial _)
  refine hL.eq_of_eventuallyEq hR isPreconnected_univ (mem_univ 0) (mem_univ t) ?_
  -- Continuity of the initial logarithm forces its argument off the cut.
  have hslit : -c 0 ∈ Complex.slitPlane := by
    have hcont := (hl.analyticAt 0 (mem_univ _)).continuousAt.congr hl₀
    have h : ContinuousAt (polylog 1) (1 - -c 0) := by
      simp_rw [funext polylog_one]
      exact (hcont.comp_of_eq (continuousAt_const.sub continuousAt_id) (sub_sub_cancel _ _)).neg
    simpa using continuousAt_polylog_one_iff.mp h
  filter_upwards [hf₀, (continuousAt_id.inv₀ (hn 0)).eventually hg₀,
    continuousAt_id.neg.eventually hl₀,
    continuousAt_id.neg.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)] with z hz hw hv hs
  simp only [Pi.inv_apply, Pi.neg_apply, id_eq] at hw hv
  simpa only [Pi.add_apply, id_eq, hz, hw, hv] using polylog_inversion_of_neg_mem_slitPlane n hs

/-- Euler reflection along the paths `c` and `1 - c`, with both logarithms continued
on the same paths as the corresponding dilogarithms. -/
theorem polylog_reflection_continuation
    (hf : IsAnalyticContinuationAlong f c univ)
    (hg : IsAnalyticContinuationAlong g (fun t ↦ 1 - c t) univ)
    (hl : IsAnalyticContinuationAlong l c univ)
    (hr : IsAnalyticContinuationAlong r (fun t ↦ 1 - c t) univ)
    (hf₀ : f 0 =ᶠ[𝓝 (c 0)] polylog 2)
    (hg₀ : g 0 =ᶠ[𝓝 (1 - c 0)] polylog 2)
    (hl₀ : l 0 =ᶠ[𝓝 (c 0)] Complex.log)
    (hr₀ : r 0 =ᶠ[𝓝 (1 - c 0)] Complex.log) (t : unitInterval) :
    f t (c t) + g t (1 - c t) = (π : ℂ) ^ 2 / 6 - l t (c t) * r t (1 - c t) := by
  have ha (u) : AnalyticAt ℂ (fun z ↦ 1 - z) (c u) :=
    analyticAt_const.sub analyticAt_id
  have hL := hf.add (hg.comp_analyticAt (ψ := fun z ↦ 1 - z) hf.continuousOn (fun u _ ↦ ha u))
  have hprod := hl.mul (hr.comp_analyticAt (ψ := fun z ↦ 1 - z) hf.continuousOn (fun u _ ↦ ha u))
  have hR := hprod.analyticAt_comp (Φ := fun z ↦ (π : ℂ) ^ 2 / 6 - z)
    fun _ _ ↦ analyticAt_const.sub analyticAt_id
  refine hL.eq_of_eventuallyEq hR isPreconnected_univ (mem_univ 0) (mem_univ t) ?_
  have hsub := (ha 0).continuousAt
  filter_upwards [hf₀, hl₀, hsub.eventually hg₀, hsub.eventually hr₀] with z hf' hl' hg' hr'
  simp only [Pi.add_apply, Pi.mul_apply, hf', hg', hl', hr', polylog_reflection]

/-- Abel's identity persists for seven analytic germs on the two-variable base.
The initial point may be anywhere in the domain of the principal five-term identity.
Once the germs are supplied, no further restrictions on the path are needed. -/
theorem abel_functionalEquation_continuation {c : unitInterval → ℂ × ℂ}
    (hc : Continuous c) (hc₀ : ‖(c 0).1‖ + ‖(c 0).2‖ < 1)
    {F : unitInterval → ℂ × ℂ → Fin 7 → ℂ}
    (hFa : ∀ t, AnalyticAt ℂ (F t) (c t))
    (hFl : ∀ t, ∀ᶠ u in 𝓝 t, F u =ᶠ[𝓝 (c u)] F t)
    (hF₀ : F 0 =ᶠ[𝓝 (c 0)] fun z ↦
      ![polylog 2 (z.1 * z.2 / ((1 - z.1) * (1 - z.2))),
        polylog 2 (z.1 / (1 - z.2)), polylog 2 (z.2 / (1 - z.1)),
        polylog 2 z.1, polylog 2 z.2, Complex.log (1 - z.1), Complex.log (1 - z.2)])
    (t : unitInterval) :
    F t (c t) 0 = F t (c t) 1 + F t (c t) 2 - F t (c t) 3 - F t (c t) 4 -
      F t (c t) 5 * F t (c t) 6 := by
  let D (v : Fin 7 → ℂ) := v 0 - (v 1 + v 2 - v 3 - v 4 - v 5 * v 6)
  let S := {u | D ∘ F u =ᶠ[𝓝 (c u)] 0}
  have hzero : 0 ∈ S := by
    have hd : IsOpen {z : ℂ × ℂ | ‖z.1‖ + ‖z.2‖ < 1} :=
      isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const
    filter_upwards [hF₀, hd.mem_nhds hc₀] with z hz hxy
    have he := polylog_abel (x := z.1) (y := z.2) hxy
    simp [D, hz, he]
  have hclosed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro u hu
    have ha := analyticAt_pi_iff.mp (hFa u)
    have hsum := (((ha 1).add (ha 2)).sub (ha 3)).sub (ha 4)
    have hD : AnalyticAt ℂ (D ∘ F u) (c u) :=
      (ha 0).sub (hsum.sub ((ha 5).mul (ha 6)))
    apply hD.eventuallyEq_zero_of_frequently_eventuallyEq
    apply (hc.tendsto u).frequently
    refine ((mem_closure_iff_frequently.mp hu).and_eventually (hFl u)).mono ?_
    rintro v ⟨hv, he⟩
    exact (he.fun_comp D).symm.trans hv
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have he : D ∘ F u =ᶠ[𝓝 (c u)] 0 := hu
    filter_upwards [hFl u, (hc.tendsto u).eventually he.eventuallyEq_nhds] with v hv h
    exact (hv.fun_comp D).trans h
  have he : D ∘ F t =ᶠ[𝓝 (c t)] 0 :=
    Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hzero⟩) t
  exact sub_eq_zero.mp he.eq_of_nhds

/-- Abel's five-term identity for scalar continuations along the five dilogarithm
and two logarithm argument paths. Their common parameter ensures that the seven
branches evolve coherently, including when the path leaves the initial domain. -/
theorem polylog_abel_continuation {x y : unitInterval → ℂ}
    (hxy : ‖x 0‖ + ‖y 0‖ < 1) {a b d : unitInterval → ℂ → ℂ}
    (hd : IsAnalyticContinuationAlong d
      (fun t ↦ x t * y t / ((1 - x t) * (1 - y t))) univ)
    (ha : IsAnalyticContinuationAlong a (fun t ↦ x t / (1 - y t)) univ)
    (hb : IsAnalyticContinuationAlong b (fun t ↦ y t / (1 - x t)) univ)
    (hf : IsAnalyticContinuationAlong f x univ)
    (hg : IsAnalyticContinuationAlong g y univ)
    (hl : IsAnalyticContinuationAlong l (fun t ↦ 1 - x t) univ)
    (hr : IsAnalyticContinuationAlong r (fun t ↦ 1 - y t) univ)
    (hd₀ : d 0 =ᶠ[𝓝 (x 0 * y 0 / ((1 - x 0) * (1 - y 0)))] polylog 2)
    (ha₀ : a 0 =ᶠ[𝓝 (x 0 / (1 - y 0))] polylog 2)
    (hb₀ : b 0 =ᶠ[𝓝 (y 0 / (1 - x 0))] polylog 2)
    (hf₀ : f 0 =ᶠ[𝓝 (x 0)] polylog 2) (hg₀ : g 0 =ᶠ[𝓝 (y 0)] polylog 2)
    (hl₀ : l 0 =ᶠ[𝓝 (1 - x 0)] Complex.log) (hr₀ : r 0 =ᶠ[𝓝 (1 - y 0)] Complex.log)
    (t : unitInterval) :
    d t (x t * y t / ((1 - x t) * (1 - y t))) =
      a t (x t / (1 - y t)) + b t (y t / (1 - x t)) - f t (x t) - g t (y t) -
        l t (1 - x t) * r t (1 - y t) := by
  let c (u) := (x u, y u)
  have hc : Continuous c := (continuousOn_univ.mp hf.continuousOn).prodMk
    (continuousOn_univ.mp hg.continuousOn)
  -- Pair each argument map with the branch carried along its image of c.
  let p (z : ℂ × ℂ) : Fin 7 → ℂ :=
    ![z.1 * z.2 / ((1 - z.1) * (1 - z.2)), z.1 / (1 - z.2), z.2 / (1 - z.1),
      z.1, z.2, 1 - z.1, 1 - z.2]
  let G : Fin 7 → unitInterval → ℂ → ℂ := ![d, a, b, f, g, l, r]
  have hG (j) : IsAnalyticContinuationAlong (G j) (fun u ↦ p (c u) j) univ := by
    fin_cases j <;> assumption
  have hp (u) (j) : AnalyticAt ℂ (fun z ↦ p z j) (c u) := by
    have hx := hl.ne_zero_of_log isPreconnected_univ (mem_univ 0) (mem_univ u) hl₀
    have hy := hr.ne_zero_of_log isPreconnected_univ (mem_univ 0) (mem_univ u) hr₀
    have h₁ : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ 1 - z.1) (c u) := analyticAt_const.sub analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ 1 - z.2) (c u) := analyticAt_const.sub analyticAt_snd
    fin_cases j
    · exact (analyticAt_fst.mul analyticAt_snd).div (h₁.mul h₂) (mul_ne_zero hx hy)
    · exact analyticAt_fst.div h₂ hy
    · exact analyticAt_snd.div h₁ hx
    · exact analyticAt_fst
    · exact analyticAt_snd
    · exact h₁
    · exact h₂
  let F (u) (z : ℂ × ℂ) (j) := G j u (p z j)
  refine abel_functionalEquation_continuation hc hxy (F := F) ?_ ?_ ?_ t
  · exact fun u ↦ analyticAt_pi_iff.mpr fun j ↦
      ((hG j).analyticAt u (mem_univ _)).comp (f := fun z ↦ p z j) (hp u j)
  · intro u
    have he := eventually_all.mpr fun j ↦ (hG j).locallyEq u (mem_univ _)
    rw [nhdsWithin_univ] at he
    filter_upwards [he] with v hv
    exact (eventually_all.mpr fun j ↦ (hp v j).continuousAt.eventually (hv j)).mono
      fun _ ↦ funext
  · have h₀ (j) : G j 0 =ᶠ[𝓝 (p (c 0) j)] (if j.val < 5 then polylog 2 else Complex.log) := by
      fin_cases j <;> assumption
    filter_upwards [eventually_all.mpr fun j ↦ (hp 0 j).continuousAt.eventually (h₀ j)] with z hz
    funext j
    exact (hz j).trans (by fin_cases j <;> rfl)

end TauCeti.Polylog
