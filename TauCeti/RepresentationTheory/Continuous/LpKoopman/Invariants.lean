/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback

/-!
# Invariant vectors of the `Lᵖ` pullback representation, and factors

Let a monoid `M` act on `X` preserving `μ`. A class `f ∈ Lᵖ(μ; E)`, for a second-countable Borel
normed space `E`, is fixed by every Koopman operator `C_m f = f ∘ (m • ·)` of
`TauCeti.lpPullback` exactly when it is almost everywhere strongly measurable for the invariant
σ-algebra `TauCeti.aeSMulInvariants M μ`
(`TauCeti.mem_invariants_lpPullback_iff_aestronglyMeasurable`). One direction holds because the
preimages under a representative of `f` are then invariant up to null sets; for the other, a
function measurable for the invariant σ-algebra is almost everywhere fixed by each `m • ·`, since
countably many measurable sets separate the points of `E`. No finiteness of `μ` is needed.

For an equivariant measure-preserving map `π` from `(X, μ)` to `(Y, ν)` (a factor map), pulling
back along `π` intertwines the two pullback representations
(`TauCeti.lpPullback_compMeasurePreserving`), so it sends invariant vectors to invariant vectors.

## Main results

* `TauCeti.mem_invariants_lpPullback_iff_aestronglyMeasurable`: the invariant vectors are the
  classes measurable for the invariant σ-algebra.
* `TauCeti.lpPullback_compMeasurePreserving`, `TauCeti.compMeasurePreserving_mem_invariants`:
  compatibility with factor maps.
-/

public section

namespace TauCeti

open MeasureTheory MulOpposite Filter
open scoped ENNReal

variable {M X Y 𝕜 E : Type*} [Monoid M] [MulAction M X] [MeasurableSpace X] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X} {hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ}

/-- **Invariant vectors are the invariant-measurable classes.** A class `f ∈ Lᵖ` is fixed by every
Koopman operator `C_m` exactly when it is almost everywhere strongly measurable for the invariant
σ-algebra of the action. -/
theorem mem_invariants_lpPullback_iff_aestronglyMeasurable [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : Lp E p μ} :
    f ∈ (lpPullback 𝕜 E p μ hμ).invariants ↔
      AEStronglyMeasurable[aeSMulInvariants M μ] f μ := by
  rw [mem_invariants_lpPullback_iff]
  constructor
  · intro h
    refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
    exact measurable_aeSMulInvariants_dom.2 ⟨(Lp.stronglyMeasurable f).measurable,
      fun m t _ ↦ (h m).preimage t⟩
  · rintro ⟨g, hg, hfg⟩ m
    have hinv := (measurable_aeSMulInvariants_dom.1 hg.measurable).2 m
    have hgg : g ∘ (m • ·) =ᵐ[μ] g :=
      EventuallyEq.of_forall_separating_preimage MeasurableSet fun U hU ↦ hinv U hU
    exact ((hμ m).quasiMeasurePreserving.ae_eq_comp hfg).trans (hgg.trans hfg.symm)

variable [MulAction M Y] [MeasurableSpace Y] {ν : Measure Y}
  {hν : ∀ m : M, MeasurePreserving (m • ·) ν ν} {π : X → Y}

/-- **Factor compatibility.** Pulling back along an equivariant measure-preserving map `π`
intertwines the pullback representations: `C_m (f ∘ π) = (C_m f) ∘ π`. -/
theorem lpPullback_compMeasurePreserving (hπ : MeasurePreserving π μ ν)
    (hequiv : ∀ (m : M) (x : X), π (m • x) = m • π x) (m : Mᵐᵒᵖ) (f : Lp E p ν) :
    lpPullback 𝕜 E p μ hμ m (Lp.compMeasurePreserving π hπ f) =
      Lp.compMeasurePreserving π hπ (lpPullback 𝕜 E p ν hν m f) := by
  refine Lp.ext ?_
  have hL := (coeFn_lpPullback (𝕜 := 𝕜) (hμ := hμ) m (Lp.compMeasurePreserving π hπ f)).trans
    ((hμ m.unop).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hπ))
  have hR := (Lp.coeFn_compMeasurePreserving (lpPullback 𝕜 E p ν hν m f) hπ).trans
    (hπ.quasiMeasurePreserving.ae_eq_comp (coeFn_lpPullback (hμ := hν) m f))
  refine hL.trans (EventuallyEq.trans ?_ hR.symm)
  exact Eventually.of_forall fun x ↦ by simp [hequiv]

/-- Pulling back an invariant vector along an equivariant measure-preserving map gives an
invariant vector. -/
theorem compMeasurePreserving_mem_invariants (hπ : MeasurePreserving π μ ν)
    (hequiv : ∀ (m : M) (x : X), π (m • x) = m • π x) {f : Lp E p ν}
    (hf : f ∈ (lpPullback 𝕜 E p ν hν).invariants) :
    Lp.compMeasurePreserving π hπ f ∈ (lpPullback 𝕜 E p μ hμ).invariants :=
  (ContRepresentation.mem_invariants _).2 fun m ↦ by
    rw [lpPullback_compMeasurePreserving (hν := hν) hπ hequiv,
      (ContRepresentation.mem_invariants _).1 hf m]

end TauCeti
