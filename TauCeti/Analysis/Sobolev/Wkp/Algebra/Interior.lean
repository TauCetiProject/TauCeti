/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Algebra
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz

/-!
# Interior products in `W^{k,p}(Ω)` for `k p > dim E`

Let `E` be a finite-dimensional real inner product space of dimension `n`, let `Ω ⊆ E` be open, and
let `k p > n`. On an arbitrary open set `Ω` the space `W^{k,p}(Ω)` need not be closed under
multiplication, since nothing controls the behaviour of its elements near `∂Ω`. Away from the
boundary it is: if `u, v ∈ W^{k,p}(Ω)` and `Q` is open with compact closure inside `Ω`, then the
pointwise product `u v` restricted to `Q` lies in `W^{k,p}(Q)`
(`TauCeti.Wkp.exists_value_ae_eq_mul_of_isCompact_closure`).

This is the interior form of the algebra property of `W^{k,p}(E)`
(`TauCeti.Wkp.mulOfFinrankLtL`), and it is what the algebra property of Sobolev sections on a
compact manifold, read in finitely many charts, needs.

## The argument

Choose a smooth cutoff `ψ` with compact support inside `Ω`, equal to `1` near `closure Q`. Then
`ψ u` lies in `W^{k,p}(Ω)` (`TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport`) and vanishes
off the closed set `tsupport ψ ⊆ Ω`, so its extension by zero lies in `W^{k,p}(E)`
(`TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed`). On `Q` it agrees with `u`. The product of
the two extensions is in `W^{k,p}(E)`, and its restriction to `Q` has value `u v` there.

## Main results

* `TauCeti.Wkp.exists_value_ae_eq_mul_of_isCompact_closure`: the interior algebra property.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- A Sobolev function on `Ω` agrees on `Q`, an open set with compact closure inside `Ω`, with an
element of `W^{k,p}(E)`: its product with a cutoff equal to `1` near `closure Q`, extended by
zero. -/
private theorem exists_value_ae_eq_of_isCompact_closure {Ω Q : Opens E}
    (hQc : IsCompact (closure (Q : Set E))) (hQΩ : closure (Q : Set E) ⊆ Ω)
    (u : Wkp (volume : Measure E) Ω p k) :
    ∃ g : Wkp (volume : Measure E) ⊤ p k,
      (value k g : E → ℝ) =ᵐ[volume.restrict (Q : Set E)] value k u := by
  obtain ⟨ψ, hψ, -, hψ1, hψc, hψΩ⟩ := hQc.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen hQΩ
  obtain ⟨u', hu'⟩ := exists_value_ae_eq_mul_of_hasCompactSupport k hψ hψc u
  obtain ⟨g, hg⟩ := exists_value_ae_eq_indicator_of_isClosed (V := ⊤) (isClosed_tsupport ψ)
    (inter_subset_right.trans hψΩ) k u' (by
      filter_upwards [hu'] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  have hQ : (Q : Set E) ⊆ Ω := subset_closure.trans hQΩ
  refine ⟨g, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 le_top) hg,
    ae_restrict_of_ae_restrict_of_subset hQ hu',
    ae_restrict_mem Q.isOpen.measurableSet] with x h₁ h₂ hxQ
  rw [h₁, indicator_of_mem (hQ hxQ), h₂, (hψ1 x (subset_closure hxQ)).self_of_nhds, one_mul]

/-- **Interior products in `W^{k,p}(Ω)`.** Let `k p > dim E`, let `Ω` be open and let `Q` be open
with compact closure inside `Ω`. For `u, v ∈ W^{k,p}(Ω)`, the pointwise product of their values
restricted to `Q` is the value of an element of `W^{k,p}(Q)`. No regularity of `∂Ω` is assumed. -/
theorem exists_value_ae_eq_mul_of_isCompact_closure (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    {Ω Q : Opens E} (hQc : IsCompact (closure (Q : Set E))) (hQΩ : closure (Q : Set E) ⊆ Ω)
    (u v : Wkp (volume : Measure E) Ω p k) :
    ∃ w : Wkp (volume : Measure E) Q p k,
      (value k w : E → ℝ) =ᵐ[volume.restrict (Q : Set E)] fun x ↦ value k u x * value k v x := by
  obtain ⟨g, hg⟩ := exists_value_ae_eq_of_isCompact_closure hQc hQΩ u
  obtain ⟨g', hg'⟩ := exists_value_ae_eq_of_isCompact_closure hQc hQΩ v
  refine ⟨restrictL le_top k (mulOfFinrankLtL hk g g'), ?_⟩
  filter_upwards [value_restrictL_ae le_top k (mulOfFinrankLtL hk g g'),
    ae_restrict_of_ae (value_mulOfFinrankLtL_ae hk g g'), hg, hg'] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

end Wkp

end TauCeti
