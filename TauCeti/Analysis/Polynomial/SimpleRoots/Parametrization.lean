/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
public import TauCeti.Topology.Covering.Punctured.Decomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.Puiseux.Extension
import TauCeti.Topology.ContinuousOn.Extension

/-!
# Analytic parametrizations of the components of a root covering

Let `F s` be a monic polynomial of degree `n` varying analytically on the unit disc,
with simple roots away from the origin. Each connected component of the root space over
the punctured disc admits a parametrization `z ↦ (z ^ d, g z)`. The function `g` extends
analytically across zero and still solves the equation there. The exponent `d` is the
degree of that component, and the sum of the exponents is `n`.

The componentwise choice of exponent matters for normalization. A common multiple of all
the local degrees also makes branches single-valued, but can traverse one component many
times. Here the parametrization on the punctured disc is a homeomorphism onto its component.
Different components can still meet at the same point of the central fibre of the plane curve.

We combine `isCoveringMap_fst_isRoot` with the classification of punctured-disc coverings
(`IsCoveringMap.exists_puncturedDiscPow_components`) and the extension theorem
`exists_analyticOnNhd_isRoot_monicOfCoeff`. See Forster, *Lectures on Riemann Surfaces*,
§8, on the Riemann surface of an algebraic function.
-/

public section

open Metric Polynomial Set

namespace TauCeti.Polynomial

variable {F : ℂ → ℂ[X]} {n : ℕ}

/-- A continuous choice of simple root after a power substitution extends analytically over zero.
The root equation persists at the centre even if the specialized polynomial has repeated
roots there. -/
theorem exists_analyticOnNhd_isRoot_puncturedDiscPow
    (hF : ∀ i < n, AnalyticOnNhd ℂ (fun s ↦ (F s).coeff i) (ball 0 1))
    (hm : ∀ s ∈ ball (0 : ℂ) 1, (F s).Monic)
    (hn : ∀ s ∈ ball (0 : ℂ) 1, (F s).natDegree = n)
    {d : ℕ} (hd : d ≠ 0) {r : ↥(ball (0 : ℂ) 1 \ {0}) → ℂ} (hr : Continuous r)
    (hroot : ∀ z : ↥(ball (0 : ℂ) 1 \ {0}), (F ((z : ℂ) ^ d)).IsRoot (r z))
    (hs : ∀ z : ↥(ball (0 : ℂ) 1 \ {0}), (derivative (F ((z : ℂ) ^ d))).eval (r z) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧
      (∀ z : ↥(ball (0 : ℂ) 1 \ {0}), g z = r z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (F (z ^ d)).IsRoot (g z) := by
  have hpow : MapsTo (fun z : ℂ ↦ z ^ d) (ball 0 1) (ball 0 1) := by
    intro z hz
    exact mem_ball_zero_iff.mpr (norm_pow_lt_one (mem_ball_zero_iff.mp hz) hd)
  have hp z (hz : z ∈ ball (0 : ℂ) 1 \ {0}) := (pow_mem_ball_zero_one_diff_singleton_iff hd).2 hz
  obtain ⟨u, hu, hur⟩ := hr.exists_continuousOn_eq
  have hru (z) (hz : z ∈ ball (0 : ℂ) 1 \ {0}) : (F (z ^ d)).IsRoot (u z) := by
    simpa only [← hur] using hroot ⟨z, hz⟩
  have ha : AnalyticOnNhd ℂ u (ball 0 1 \ {0}) := by
    refine analyticOnNhd_of_continuousOn_isRoot (F := fun z ↦ F (z ^ d)) (d := n)
      (isOpen_ball.sdiff isClosed_singleton) ?_ (fun z hz ↦ (hn _ (hp z hz).1).le) hu hru ?_
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · refine AnalyticOnNhd.congr (isOpen_ball.sdiff isClosed_singleton)
          (analyticOnNhd_const (v := (1 : ℂ))) fun z hz ↦ ?_
        simpa only [hn _ (hp z hz).1] using (hm _ (hp z hz).1).coeff_natDegree.symm
      · exact fun z hz ↦ (hF i hi _ (hp z hz).1).comp (f := fun w : ℂ ↦ w ^ d)
          (analyticAt_id.fun_pow d)
    · intro z hz
      simpa only [← hur] using hs ⟨z, hz⟩
  -- Use the extension theorem with a constant auxiliary parameter.
  let c : ℂ × ℂ → Fin n → ℂ := fun b i ↦ (F (b.2 ^ d)).coeff i
  have hc : ContinuousOn c (univ ×ˢ ball 0 1) := continuousOn_pi.2 fun i ↦
    (hF i i.isLt).continuousOn.comp (by fun_prop) (fun _ hb ↦ hpow hb.2)
  have heq (b : ℂ × ℂ) (hb : b.2 ∈ ball (0 : ℂ) 1) : monicOfCoeff (c b) = F (b.2 ^ d) :=
    monicOfCoeff_coeff (hm _ (hpow hb)) (hn _ (hpow hb))
  obtain ⟨g, hg, hgu, hgr⟩ := exists_analyticOnNhd_isRoot_monicOfCoeff c
    (r := fun b ↦ u b.2) (c₀ := 0) isOpen_univ isOpen_ball hc
    (fun b hb ↦ (ha _ hb.2).comp analyticAt_snd) (fun b hb ↦ by
      rw [heq b hb.2.1]
      exact hru _ hb.2)
  refine ⟨fun z ↦ g (0, z), fun z hz ↦ (hg (0, z) ⟨trivial, hz⟩).comp
    (analyticAt_const.prod analyticAt_id), fun z ↦ (hgu (x := (0, z)) ⟨trivial, z.property⟩).trans
      (hur z), fun z hz ↦ ?_⟩
  simpa only [heq (0, z) hz] using hgr (0, z) ⟨trivial, hz⟩

/-- **Parametrization of the connected components of the root covering.**
Suppose a monic analytic family has simple roots throughout the punctured disc. Its root
space over that disc has finitely many components with positive degrees summing to the
polynomial degree. Each component admits a homeomorphism from the punctured disc given
by `z ↦ (z ^ d, g z)`, where `g` is analytic and solves the equation on the full disc.
The result also applies to the monic constant family of degree zero. -/
theorem exists_analyticOnNhd_isRoot_components
    (hF : ∀ i < n, AnalyticOnNhd ℂ (fun s ↦ (F s).coeff i) (ball 0 1))
    (hm : ∀ s ∈ ball (0 : ℂ) 1, (F s).Monic)
    (hn : ∀ s ∈ ball (0 : ℂ) 1, (F s).natDegree = n)
    (hs : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, (F s).Separable) :
    let V : Set (↥(ball (0 : ℂ) 1 \ {0}) × ℂ) := {q | (F q.1).IsRoot q.2}
    Finite (ConnectedComponents ↥V) ∧
      ∃ d : ConnectedComponents ↥V → ℕ+, (∑ᶠ i, (d i : ℕ)) = n ∧
        ∀ i, ∃ (h : ↥(ball (0 : ℂ) 1 \ {0}) ≃ₜ ↥(ConnectedComponents.mk ⁻¹' {i} : Set ↥V))
          (g : ℂ → ℂ), AnalyticOnNhd ℂ g (ball 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1, (F (z ^ (d i : ℕ))).IsRoot (g z)) ∧
            ∀ z, (h z).val.val = (puncturedDiscPow (d i).ne_zero z, g z) := by
  intro V
  let G : ↥(ball (0 : ℂ) 1 \ {0}) → ℂ[X] := fun s ↦ F s
  have hc : ∀ i ≤ n, Continuous fun s ↦ (G s).coeff i := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · refine (continuous_const (y := (1 : ℂ))).congr fun s ↦ ?_
      simpa only [hn _ s.property.1] using (hm _ s.property.1).coeff_natDegree.symm
    · exact (hF i hi).continuousOn.comp_continuous continuous_subtypeVal fun s ↦ s.property.1
  have hp := isCoveringMap_fst_isRoot hc (fun s ↦ hn _ s.property.1) (fun s ↦ hs _ s.property)
  have hfin := finite_preimage_fst_isRoot (F := G) (b := puncturedDiscBasepoint)
    (hm _ puncturedDiscBasepoint.property.1).ne_zero
  obtain ⟨hV, d, hsum, hcomp⟩ := hp.exists_puncturedDiscPow_components _ hfin
  refine ⟨hV, d, hsum.trans (natCard_preimage_fst_isRoot (F := G) (b := puncturedDiscBasepoint)
    (hn _ puncturedDiscBasepoint.property.1) (hs _ puncturedDiscBasepoint.property)), fun i ↦ ?_⟩
  obtain ⟨h, hh⟩ := hcomp i
  have hfst (z) : (h z).val.val.1 = puncturedDiscPow (d i).ne_zero z := hh z
  have hroot (z : ↥(ball (0 : ℂ) 1 \ {0})) : (F ((z : ℂ) ^ (d i : ℕ))).IsRoot (h z).val.val.2 := by
    rw [← coe_puncturedDiscPow_apply (d i).ne_zero, ← hfst]
    exact (h z).val.property
  obtain ⟨g, hg, hgr, hgF⟩ := exists_analyticOnNhd_isRoot_puncturedDiscPow hF hm hn
    (d i).ne_zero (r := fun z ↦ (h z).val.val.2) (by fun_prop) hroot (fun z ↦ by
      have hp := (pow_mem_ball_zero_one_diff_singleton_iff (d i).ne_zero).2 z.property
      simpa only [eval₂_id] using (hs _ hp).eval₂_derivative_ne_zero (RingHom.id ℂ) (hroot z))
  exact ⟨h, g, hg, hgF, fun z ↦ Prod.ext (hfst z) (hgr z).symm⟩

end TauCeti.Polynomial
