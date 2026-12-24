/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.KummerChart.Basic
public import TauCeti.RingTheory.Perfectoid.Chart.Letters
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action

/-!
# The letters of a Kummer chart

A Kummer chart `k` of a group `Γ` over `Gal(PadicAlgCl p / ℚ_p)` has a chart `k.chart` with
constants `Λ = W(𝔽_{p^f})`, for `f = k.f`, and a subgroup `Γ' ⊆ Γ`. Its letters are the units `i` of
`𝔽_{p^f}`, `TauCeti.Perfectoid.Letter 𝓞_ℂ_[p] p k.f`, with Teichmüller lifts `[i]`,
`k.chart.letterTeich i`, in the ring of the chart. As `Γ'` fixes `Λ` pointwise, it fixes every
`[i]`. Hence, for an operator commuting with the action of `Γ'`, the eigenspaces with eigenvalues
`[i]` are stable under `Γ'`.

## Main statements

* `TauCeti.PadicComplexInt.KummerChart.smul_letterTeich`: the chart subgroup fixes every `[i]`.

## Provenance

Adapted from `src/Lib/PadicHodge/Kisin/Modules.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

public section

namespace TauCeti.PadicComplexInt.KummerChart

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ε : PreTilt 𝓞_ℂ_[p] p} (k : KummerChart j ε)

/-- The residue degree `f` of a Kummer chart is nonzero, so its letters form a finite cyclic
group. -/
instance : NeZero k.f := ⟨k.chart.f_ne_zero⟩

/-- The chart subgroup fixes the Teichmüller lifts of the letters. -/
theorem smul_letterTeich {g : Γ} (hg : g ∈ k.subgroup) (i : Perfectoid.Letter 𝓞_ℂ_[p] p k.f) :
    j g • (k.chart.letterTeich i : WittVector p (PreTilt 𝓞_ℂ_[p] p)) = k.chart.letterTeich i := by
  have h := ((fixesConstAndThetaZ_iff _ _).mp (k.mem_subgroup_iff.mp hg)).1
    (WittVector.teichmuller p i)
  simp only [WittVector.map_teichmuller] at h
  rw [Perfectoid.Chart.coe_letterTeich, WittVector.smul_teichmuller, PreTilt.smul_def,
    toRingHom_eq_galoisEquiv]
  simpa using h

end TauCeti.PadicComplexInt.KummerChart
