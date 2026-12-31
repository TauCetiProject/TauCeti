/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Sectorial
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector

/-!
# Poincaré expansions of Gevrey asymptotic functions

In the coordinate `x = exp ζ`, a Gevrey remainder estimate gives a Poincaré expansion in
`exp (n ζ)` as `Re ζ → -∞`, uniformly on each closed angular interval inside the sector.
`TauCeti.IsGevreyAsymp.hasAsymptoticExpansion` expresses this using
`Asymptotics.HasAsymptoticExpansion` and `TauCeti.logSubsectorFilter`. Points near the vertex of
a closed proper subsector lie in the open sector (`TauCeti.eventually_mem_logSector`), so a
sectorial expansion depends only on the values on the sector
(`TauCeti.HasSectorialExpansion.congr`). Two sectors of the same radius intersect in a sector
(`TauCeti.logSector_inter_logSector`).

On a sector of positive radius and positive opening, even a single interior ray
determines all the coefficients. For two expansions of the same order `s > 0` on this
sector, `TauCeti.IsGevreyAsymp.isExpFlat_sub_iff` characterizes equality of the coefficients
by exponential flatness of order `1/s` of the difference of the functions.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definitions 1.1.1 and
  1.2.7 and Proposition 1.2.17.
-/

public section

open Asymptotics Complex Filter
open scoped Nat Topology

/-- Two sectors of the same radius intersect in the sector over the common part of their arcs. -/
theorem TauCeti.logSector_inter_logSector (α₁ β₁ α₂ β₂ ρ : ℝ) :
    logSector α₁ β₁ ρ ∩ logSector α₂ β₂ ρ = logSector (max α₁ α₂) (min β₁ β₂) ρ := by
  ext ζ
  simp only [Set.mem_inter_iff, mem_logSector, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  tauto

/-- Points near the vertex of a closed proper subsector lie in the open sector, of any radius. -/
theorem TauCeti.eventually_mem_logSector {α β α' β' : ℝ} (hα : α < α') (hβ : β' < β) (ρ : ℝ) :
    ∀ᶠ ζ in TauCeti.logSubsectorFilter α' β', ζ ∈ TauCeti.logSector α β ρ := by
  filter_upwards [(tendsto_re_logSubsectorFilter α' β').eventually_lt_atBot (Real.log ρ),
    eventually_im_mem_logSubsectorFilter α' β'] with ζ hre him
  exact mem_logSector.2 ⟨hre, hα.trans_le him.1, him.2.trans_lt hβ⟩

/-- A sectorial expansion on `α < arg z < β` depends only on the values of the family on the
sector `TauCeti.logSector α β ρ`, of any radius, over the parameter set. -/
theorem TauCeti.HasSectorialExpansion.congr {P E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    {α β ρ : ℝ} {U : Set P} {c : ℕ → P → E} {f g : ℂ → P → E}
    (h : HasSectorialExpansion α β U c f) (hfg : ∀ u ∈ U, ∀ ζ ∈ logSector α β ρ, f ζ u = g ζ u) :
    HasSectorialExpansion α β U c g := hasSectorialExpansion_iff.2 fun α' β' hα hβ N ↦ by
  refine (hasSectorialExpansion_iff.1 h α' β' hα hβ N).congr' ?_ .rfl
  filter_upwards [prod_mem_prod (eventually_mem_logSector hα hβ ρ) (mem_principal_self U)]
    with p hp
  rw [hfg p.2 hp.2 p.1 hp.1]

namespace TauCeti.IsGevreyAsymp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s t α β ρ α' β' : ℝ} {a b : ℕ → E} {f g : ℂ → E}

/-- A Gevrey asymptotic series is a Poincaré expansion with the same coefficients on
every closed angular interval strictly inside the sector. -/
theorem hasAsymptoticExpansion (hf : IsGevreyAsymp s a f α β ρ)
    (hρ : 0 < ρ) (hα : α < α') (hβ : β' < β) :
    HasAsymptoticExpansion (logSubsectorFilter α' β') (fun n ζ ↦ cexp (n * ζ)) a f := by
  obtain ⟨r, hr, hrρ⟩ := exists_between hρ
  obtain ⟨C, A, h⟩ := hf.exists_bound hα hβ hr hrρ
  refine HasAsymptoticExpansion.of_isBigO fun N ↦ IsBigO.of_bound (C * A ^ N * (N ! : ℝ) ^ s)
    (mem_logSubsectorFilter_iff.2 ⟨Real.log r, fun ζ hre him ↦ ?_⟩)
  rw [Set.mem_ofPred_eq, norm_exp]
  simpa using h N ζ hre him

/-- Dividing the remainder after `N` terms by `x^N` recovers the next coefficient in the
limit, uniformly on any closed angular interval inside the sector. -/
theorem tendsto_coeff (hf : IsGevreyAsymp s a f α β ρ)
    (hρ : 0 < ρ) (hα : α < α') (hβ : β' < β) (N : ℕ) :
    Tendsto (fun ζ ↦ cexp (-(N * ζ)) • (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n))
      (logSubsectorFilter α' β') (𝓝 (a N)) := by
  simp only [exp_neg]
  exact ((isAsymptoticScale_cexp_logSubsectorFilter α' β').hasAsymptoticExpansion_iff_tendsto
    (fun _ ↦ Eventually.of_forall fun _ ↦ exp_ne_zero _)).mp
      (hf.hasAsymptoticExpansion hρ hα hβ) N

/-- Agreement with an independently given Poincaré expansion on one nonempty closed
subsector, possibly a single ray, forces agreement of all the coefficients. -/
theorem eq_coeff_of_hasAsymptoticExpansion (hf : IsGevreyAsymp s a f α β ρ)
    (hρ : 0 < ρ) (hα : α < α') (hab : α' ≤ β') (hβ : β' < β)
    (hb : HasAsymptoticExpansion (logSubsectorFilter α' β') (fun n ζ ↦ cexp (n * ζ)) b f) :
    a = b := by
  have := logSubsectorFilter_neBot hab
  exact (hf.hasAsymptoticExpansion hρ hα hβ).unique
    (isAsymptoticScale_cexp_logSubsectorFilter α' β')
    (fun _ ↦ (Eventually.of_forall fun _ ↦ exp_ne_zero _).frequently) hb

/-- The coefficients of a Gevrey asymptotic expansion on a nonempty sector of positive
radius are unique, even across different Gevrey orders. -/
theorem eq_coeff (ha : IsGevreyAsymp s a f α β ρ) (hb : IsGevreyAsymp t b f α β ρ)
    (hαβ : α < β) (hρ : 0 < ρ) : a = b := by
  obtain ⟨θ, hα, hβ⟩ := exists_between hαβ
  exact ha.eq_coeff_of_hasAsymptoticExpansion hρ hα le_rfl hβ
    (hb.hasAsymptoticExpansion hρ hα hβ)

/-- For two expansions of order `s > 0`, exponential flatness of order `1/s` of the
difference is equivalent to equality of the coefficients. -/
theorem isExpFlat_sub_iff (hf : IsGevreyAsymp s a f α β ρ) (hg : IsGevreyAsymp s b g α β ρ)
    (hs : 0 < s) (hαβ : α < β) (hρ : 0 < ρ) :
    IsExpFlat (1 / s) (f - g) α β ρ ↔ a = b := by
  have h := hf.sub hg
  constructor
  · intro hflat
    exact sub_eq_zero.mp (h.eq_coeff
      ((isGevreyAsymp_zero_iff hs).2 ⟨h.differentiableOn, hflat⟩) hαβ hρ)
  · rintro rfl
    rw [sub_self] at h
    exact ((isGevreyAsymp_zero_iff hs).1 h).2

end TauCeti.IsGevreyAsymp
