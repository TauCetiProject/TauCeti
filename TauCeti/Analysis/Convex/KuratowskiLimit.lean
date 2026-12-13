/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Convexity of inner and Kuratowski limits

`TauCeti.convex_innerLimit` and `TauCeti.IsKuratowskiLimit.convex` show that eventual convexity
passes to the inner and Kuratowski limits from `TauCeti.Topology.Sets.OuterInnerLimit` when
addition and multiplication by fixed scalars are continuous. The Kuratowski result assumes
a nontrivial index filter.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Proposition 4.15 (p. 119).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X ι : Type*} [TopologicalSpace X] {l : Filter ι} {C : ι → Set X} {D : Set X}
variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid X] [SMul 𝕜 X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]

/-- The inner limit of an eventually convex family of sets is convex. Addition and multiplication
by fixed scalars suffice for passing convex combinations to the limit. This generalizes the
inner-limit assertion of Rockafellar–Wets, Proposition 4.15. -/
theorem convex_innerLimit (hC : ∀ᶠ i in l, Convex 𝕜 (C i)) : Convex 𝕜 (innerLimit l C) := by
  intro x hx y hy a b ha hb hab
  refine mem_innerLimit_iff.mpr fun U hU => ?_
  have hcont : Continuous (fun p : X × X => a • p.1 + b • p.2) :=
    (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
  have hpre : (fun p : X × X => a • p.1 + b • p.2) ⁻¹' U ∈ 𝓝 (x, y) :=
    hcont.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hpre
  filter_upwards [hC, mem_innerLimit_iff.mp hx V hV, mem_innerLimit_iff.mp hy W hW]
    with i hi ⟨u, huC, huV⟩ ⟨v, hvC, hvW⟩
  exact ⟨a • u + b • v, hi huC hvC ha hb hab, hVW (mk_mem_prod huV hvW)⟩

/-- A Kuratowski limit of an eventually convex family of sets along a nontrivial filter is convex,
since it equals the inner limit. -/
theorem IsKuratowskiLimit.convex [l.NeBot] (h : IsKuratowskiLimit l C D)
    (hC : ∀ᶠ i in l, Convex 𝕜 (C i)) : Convex 𝕜 D :=
  h.innerLimit_eq ▸ convex_innerLimit hC

end TauCeti
