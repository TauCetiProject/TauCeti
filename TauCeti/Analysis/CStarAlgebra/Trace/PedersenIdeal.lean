/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.PedersenIdeal
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
import TauCeti.Analysis.CStarAlgebra.Trace.Density

/-!
# Traces and the Pedersen ideal

Let `τ` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`), possibly unbounded. Its domain `𝔪_τ`
is a two-sided ideal, and the Pedersen ideal `Ped(B)` is the smallest dense one. Hence `τ` is
densely defined iff `Ped(B) ⊆ 𝔪_τ`
(`TauCeti.IsTrace.isDenselyDefined_iff_pedersenIdeal_le_domainIdeal`), that is, iff `τ` is finite
on the positive elements of `Ped(B)`
(`TauCeti.IsTrace.isDenselyDefined_iff_forall_mem_pedersenIdeal`).

A lower semicontinuous trace is determined by its values on the positive elements of `Ped(B)`,
whether or not it is densely defined (`TauCeti.IsTrace.eqOn_of_eqOn_pedersenIdeal`). Indeed, a
positive `x` is a norm limit of elements `0 ≤ y ≤ x` of `Ped(B)`
(`TauCeti.mem_closure_pedersenIdeal_inter_Icc`), so
`τ(x) = sup{τ(y) : y ∈ Ped(B), 0 ≤ y ≤ x}` (`TauCeti.IsTrace.eq_iSup_pedersenIdeal`): the supremum
is at most `τ(x)` by monotonicity and at least `τ(x)` by lower semicontinuity at `x`. This fails
without lower semicontinuity: on `c₀`, whose Pedersen ideal consists of the finitely supported
sequences, the trace equal to `0` on these and to `∞` on all other positive sequences agrees with
the zero trace on `Ped(c₀)`.

## Main results

* `TauCeti.IsTrace.isDenselyDefined_iff_pedersenIdeal_le_domainIdeal`,
  `TauCeti.IsTrace.isDenselyDefined_iff_forall_mem_pedersenIdeal`: densely defined traces are
  those which are finite on the Pedersen ideal.
* `TauCeti.IsTrace.map_lt_top_of_mem_pedersenIdeal`: a densely defined trace is finite on the
  positive elements of the Pedersen ideal.
* `TauCeti.exists_mem_pedersenIdeal_inter_Icc_lt`: a lower semicontinuous function is approximated
  from below at `x` by its values on elements `0 ≤ y ≤ x` of the Pedersen ideal.
* `TauCeti.IsTrace.eq_iSup_pedersenIdeal`: a lower semicontinuous trace is the supremum of its
  values on smaller elements of the Pedersen ideal.
* `TauCeti.IsTrace.le_of_forall_mem_pedersenIdeal`, `TauCeti.IsTrace.eqOn_of_eqOn_pedersenIdeal`:
  comparison of traces on the Pedersen ideal.

## References

* G. K. Pedersen, *Measure theory for C⋆-algebras*, Math. Scand. 19 (1966), 131–145.
* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262.
-/

public section

open scoped ENNReal
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {σ τ : B → ℝ≥0∞}

/-- If `σ` is lower semicontinuous on `B₊` at a positive `x`, then every `t < σ(x)` is less than
`σ(y)` for some `0 ≤ y ≤ x` in the Pedersen ideal. -/
theorem exists_mem_pedersenIdeal_inter_Icc_lt {x : B}
    (hσ : LowerSemicontinuousWithinAt σ {x | 0 ≤ x} x) (hx : 0 ≤ x) {t : ℝ≥0∞} (ht : t < σ x) :
    ∃ y ∈ (pedersenIdeal B : Set B) ∩ Set.Icc 0 x, t < σ y := by
  have hcl := mem_closure_pedersenIdeal_inter_Icc hx
  rw [mem_closure_iff_nhdsWithin_neBot] at hcl
  have hev : ∀ᶠ y in 𝓝[(pedersenIdeal B : Set B) ∩ Set.Icc 0 x] x, t < σ y :=
    (hσ t ht).filter_mono <| nhdsWithin_mono _ <|
      Set.inter_subset_right.trans Set.Icc_subset_Ici_self
  exact (eventually_mem_nhdsWithin.and hev).exists

namespace IsTrace

/-- A trace is densely defined iff its domain contains the Pedersen ideal. -/
theorem isDenselyDefined_iff_pedersenIdeal_le_domainIdeal (hτ : IsTrace τ) :
    IsDenselyDefined τ ↔ pedersenIdeal B ≤ hτ.domainIdeal := by
  rw [hτ.isDenselyDefined_iff_dense_domain, ← hτ.coe_domainIdeal]
  exact ⟨pedersenIdeal_le_of_dense, fun h ↦ dense_pedersenIdeal.mono h⟩

/-- A trace is densely defined iff it is finite on the positive elements of the Pedersen ideal. -/
theorem isDenselyDefined_iff_forall_mem_pedersenIdeal (hτ : IsTrace τ) :
    IsDenselyDefined τ ↔ ∀ x ∈ pedersenIdeal B, 0 ≤ x → τ x < ∞ := by
  refine ⟨fun hd x hx hx₀ ↦ ?_, fun h ↦ isDenselyDefined_iff.2 fun x hx ↦ ?_⟩
  · have hmem := hτ.isDenselyDefined_iff_pedersenIdeal_le_domainIdeal.1 hd hx
    exact (mem_finitePart.1 ((hτ.mem_domain_iff_of_nonneg hx₀).1 (hτ.mem_domainIdeal.1 hmem))).2
  · refine closure_mono (fun y hy ↦ ?_) (mem_closure_pedersenIdeal_inter_Icc hx)
    exact mem_finitePart.2 ⟨hy.2.1, h y hy.1 hy.2.1⟩

/-- A densely defined trace is finite on the positive elements of the Pedersen ideal. -/
theorem map_lt_top_of_mem_pedersenIdeal (hτ : IsTrace τ) (hd : IsDenselyDefined τ) {x : B}
    (hx : x ∈ pedersenIdeal B) (hx₀ : 0 ≤ x) : τ x < ∞ :=
  hτ.isDenselyDefined_iff_forall_mem_pedersenIdeal.1 hd x hx hx₀

/-- A lower semicontinuous trace is given on every positive `x` by
`τ(x) = sup{τ(y) : y ∈ Ped(B), 0 ≤ y ≤ x}`. -/
theorem eq_iSup_pedersenIdeal (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    {x : B} (hx : 0 ≤ x) : τ x = ⨆ y ∈ (pedersenIdeal B : Set B) ∩ Set.Icc 0 x, τ y := by
  refine le_antisymm (le_of_forall_lt fun t ht ↦ ?_) (iSup₂_le fun _ hy ↦ hτ.mono hy.2.1 hy.2.2)
  obtain ⟨y, hy, hty⟩ := exists_mem_pedersenIdeal_inter_Icc_lt (hlsc x hx) hx ht
  exact hty.trans_le (le_iSup₂_of_le y hy le_rfl)

/-- A lower semicontinuous function which is at most a trace `τ` on the positive elements of the
Pedersen ideal is at most `τ` on `B₊`. -/
theorem le_of_forall_mem_pedersenIdeal (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn σ {x | 0 ≤ x})
    (h : ∀ y ∈ pedersenIdeal B, 0 ≤ y → σ y ≤ τ y) {x : B} (hx : 0 ≤ x) : σ x ≤ τ x := by
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨y, hy, hty⟩ := exists_mem_pedersenIdeal_inter_Icc_lt (hlsc x hx) hx ht
  exact hty.trans_le ((h y hy.1 hy.2.1).trans (hτ.mono hy.2.1 hy.2.2))

/-- Lower semicontinuous traces which agree on the positive elements of the Pedersen ideal agree
on `B₊`. -/
theorem eqOn_of_eqOn_pedersenIdeal (hσ : IsTrace σ) (hτ : IsTrace τ)
    (hσlsc : LowerSemicontinuousOn σ {x | 0 ≤ x}) (hτlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    (h : Set.EqOn σ τ ((pedersenIdeal B : Set B) ∩ {x | 0 ≤ x})) : Set.EqOn σ τ {x | 0 ≤ x} :=
  fun _ hx ↦ le_antisymm
    (hτ.le_of_forall_mem_pedersenIdeal hσlsc (fun _ hy hy₀ ↦ (h ⟨hy, hy₀⟩).le) hx)
    (hσ.le_of_forall_mem_pedersenIdeal hτlsc (fun _ hy hy₀ ↦ (h ⟨hy, hy₀⟩).ge) hx)

end IsTrace

end TauCeti
