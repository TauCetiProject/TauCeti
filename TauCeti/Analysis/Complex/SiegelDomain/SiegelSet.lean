/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.Heisenberg

/-!
# Siegel sets in the Siegel domain

The Heisenberg group acts simply transitively on every horosphere of the Siegel domain
`{(u, v) | Im v > ‖u‖²}`, so a point is given by its Heisenberg coordinate and its height
(`TauCeti.SiegelHeisenberg.horosphericalCoords`). A *Siegel set* consists of the points whose
Heisenberg coordinate lies in a fixed set `Ω`, usually compact, and whose height is at least `c`.
For `c > 0` it lies in the domain. In dimension one, where the domain is the upper half plane, the
Siegel sets for an interval are the strips `{z | Re z ∈ [a, b], Im z ≥ c}`.

## Main definitions

* `TauCeti.siegelSet`: the Siegel set `Σ(Ω, c)`.

## Main results

* `TauCeti.isCompact_siegelSet_inter`: the part of bounded height of a Siegel set over a compact
  set is compact.
* `TauCeti.exists_forall_mem_siegelSet_norm_le`: the horizontal coordinate is bounded on a Siegel
  set over a compact set.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), §3.4.
-/

public section

open Set TauCeti.SiegelHeisenberg

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Ω Ω' : Set (SiegelHeisenberg E)} {c c' : ℝ} {p : E × ℂ}

/-- **The Siegel set `Σ(Ω, c)`** of the Siegel domain: the points whose Heisenberg coordinate lies
in `Ω` and whose height is at least `c`. In the intended use `Ω` is compact and `c > 0`. -/
noncomputable def siegelSet (Ω : Set (SiegelHeisenberg E)) (c : ℝ) : Set (E × ℂ) :=
  horosphericalCoords ⁻¹' (Ω ×ˢ Ici c)

@[simp]
theorem mem_siegelSet :
    p ∈ siegelSet Ω c ↔ SiegelHeisenberg.of p.1 p.2.re ∈ Ω ∧ c ≤ siegelHeight p := by
  rw [siegelSet, mem_preimage, horosphericalCoords_apply, mem_prod, mem_Ici]

/-- A Siegel set grows with `Ω` and shrinks when the level rises. -/
theorem siegelSet_subset_siegelSet (hΩ : Ω ⊆ Ω') (hc : c' ≤ c) :
    siegelSet Ω c ⊆ siegelSet Ω' c' :=
  preimage_mono (prod_mono hΩ (Ici_subset_Ici.2 hc))

/-- A Siegel set of positive level lies in the Siegel domain. -/
theorem siegelSet_subset_siegelDomain (hc : 0 < c) : siegelSet Ω c ⊆ siegelDomain E :=
  fun _ hp ↦ mem_siegelDomain.2 (hc.trans_le (mem_siegelSet.1 hp).2)

/-- A Siegel set over a closed set is closed. -/
theorem isClosed_siegelSet (hΩ : IsClosed Ω) : IsClosed (siegelSet Ω c) :=
  (hΩ.prod isClosed_Ici).preimage horosphericalCoords.continuous

/-- **The part of bounded height of a Siegel set over a compact set is compact.** -/
theorem isCompact_siegelSet_inter (hΩ : IsCompact Ω) (C : ℝ) :
    IsCompact (siegelSet Ω c ∩ {p | siegelHeight p ≤ C}) := by
  have h : siegelSet Ω c ∩ {p | siegelHeight p ≤ C} =
      horosphericalCoords ⁻¹' (Ω ×ˢ Icc c C) := by
    ext p
    simp [and_assoc]
  rw [h]
  exact horosphericalCoords.isCompact_preimage.2 (hΩ.prod isCompact_Icc)

/-- On a Siegel set over a compact set the horizontal coordinate is bounded. -/
theorem exists_forall_mem_siegelSet_norm_le (hΩ : IsCompact Ω) :
    ∃ R, ∀ c, ∀ p ∈ siegelSet Ω c, ‖p.1‖ ≤ R := by
  obtain ⟨R, hR⟩ := hΩ.exists_bound_of_continuousOn (f := fun n ↦ n.right.toAdd)
    (continuous_toAdd.comp FactorSet.Extension.continuous_right).continuousOn
  exact ⟨R, fun c p hp ↦ by simpa using hR _ (mem_siegelSet.1 hp).1⟩

end TauCeti
